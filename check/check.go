// Package check verifies pact contracts.
//
// A contract is written in //pact: comments. It speaks of tokens, which are
// facts (once true, always true) or permits (unique, used up), and of simple
// comparisons between values that can't change. The analyzer follows each
// function body, keeping the tokens held and the comparisons known on every
// path, including the paths where something panics.
//
// Nothing is guessed. If a requirement can't be proven it is reported.
package check

import (
	"cmp"
	_ "embed"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"io/fs"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/types/typeutil"
	"golang.org/x/tools/refactor/satisfy"
)

// Analyzer checks contracts without any that apply to the whole workspace.
var Analyzer = New("", nil)

// New returns an analyzer that also applies the contracts in files, which are
// the Go files of package path, to every package it checks, whether or not the
// package imports them. These contracts have the last word: they may use any
// token on any function, and //pact:distrust there rejects what a dependency
// assumes about a function.
func New(path string, files fs.FS) *analysis.Analyzer {
	var audit bool
	var contractsFlag string
	a := &analysis.Analyzer{
		Name:      "pact",
		Doc:       "check //pact: contracts",
		FactTypes: []analysis.Fact{new(exports)},
	}
	a.Run = func(pass *analysis.Pass) (any, error) {
		wsPath, wsFiles := path, files
		if wsFiles == nil && contractsFlag != "" {
			wsPath, wsFiles = resolveWorkspaceFlag(contractsFlag, pass)
		}
		return run(pass, wsPath, wsFiles, audit)
	}
	a.Flags.BoolVar(&audit, "audit", false, "list everything that is trusted, instead of errors")
	a.Flags.StringVar(&contractsFlag, "contracts", "", "workspace contracts as dir or importpath=dir")
	return a
}

func resolveWorkspaceFlag(spec string, pass *analysis.Pass) (string, fs.FS) {
	wsPath, dir, hasEq := strings.Cut(spec, "=")
	if !hasEq {
		dir = spec
	}
	if !filepath.IsAbs(dir) {
		if _, err := os.Stat(dir); err != nil && len(pass.Files) > 0 {
			if root := findModRoot(filepath.Dir(pass.Fset.Position(pass.Files[0].Pos()).Filename)); root != "" {
				if cand := filepath.Join(root, dir); true {
					if _, err := os.Stat(cand); err == nil {
						dir = cand
					}
				}
			}
		}
	}
	if !hasEq {
		wsPath = inferImportPath(dir)
	}
	return wsPath, os.DirFS(dir)
}

func findModRoot(dir string) string {
	abs, err := filepath.Abs(dir)
	if err != nil {
		return ""
	}
	cur := abs
	for {
		if _, err := os.Stat(filepath.Join(cur, "go.mod")); err == nil {
			return cur
		}
		parent := filepath.Dir(cur)
		if parent == cur {
			return ""
		}
		cur = parent
	}
}

func inferImportPath(dir string) string {
	abs, err := filepath.Abs(dir)
	if err != nil {
		return filepath.Base(dir)
	}
	cur := abs
	for {
		if b, err := os.ReadFile(filepath.Join(cur, "go.mod")); err == nil {
			for line := range strings.Lines(string(b)) {
				line = strings.TrimSpace(line)
				if mod, ok := strings.CutPrefix(line, "module "); ok {
					mod = strings.Trim(strings.Fields(mod)[0], "\"`")
					rel, err := filepath.Rel(cur, abs)
					if err == nil && rel != "." {
						return mod + "/" + filepath.ToSlash(rel)
					}
					return mod
				}
			}
		}
		parent := filepath.Dir(cur)
		if parent == cur {
			break
		}
		cur = parent
	}
	return filepath.Base(abs)
}

//go:embed prelude/prelude.go.txt
var prelude string

// exports is a package fact holding every declaration visible in a package,
// including those of its imports, but not those that are visible everywhere.
// Slices are sorted, so encoding is stable.
type exports struct {
	Contracts []named[Contract]
	Tokens    []named[TokenDecl]
	Defs      []named[Def]    // by token@field
	Ops       []named[TypeOp] // by type#operation
	Rules     []Rule
	Consts    []string
	Owned     []string
	Recovers  []string
}

type named[T any] struct {
	Key string
	V   T
}

func (*exports) AFact()           {}
func (e *exports) String() string { return fmt.Sprintf("%d contracts", len(e.Contracts)) }

// A Def says what an abstract token means for one field, over ‹recv›, a
// pointer to the struct.
type Def struct {
	Token, Field string
	A            []Assert
}

// A TypeOp is what an operation on a type demands or gives, over ‹v›, the
// value (or a pointer to it), ‹c›, the channel, and ‹ok›.
type TypeOp struct {
	Never   bool
	Clauses []Clause
}

// A Rule derives one assert from others, or turns one into another. Its terms
// are pattern variables.
type Rule struct {
	If      []Assert
	Then    Assert
	Becomes bool
}

const (
	valuePH = idOpen + "v" + idClose
	chanPH  = idOpen + "c" + idClose
	okPH    = idOpen + "ok" + idClose
)

type checker struct {
	pass  *analysis.Pass
	pkg   *types.Package // being read: the one under analysis, or a side package
	info  *types.Info
	files []*ast.File

	contracts map[string]*Contract
	tokens    map[string]*TokenDecl
	defs      map[string]*Def
	ops       map[string]*TypeOp
	rules     *[]Rule
	consts    map[string]bool
	owned     map[string]bool
	recovers  map[string]bool
	special   map[string]bool // types with operations or marked fields

	side       map[string]*types.Package // packages whose contracts apply everywhere
	sidePaths  map[string]bool
	sideDefs   map[string]bool
	sideOps    map[string]bool
	sideConsts map[string]bool
	sideOwned  map[string]bool
	distrust   map[string]bool
	workspace  string
	reading    string // the side package being read, or ""

	externs   map[ast.Expr]bool
	body      map[token.Pos]directive // directives inside function bodies
	used      map[token.Pos]bool
	seen      map[errKey]bool
	addrs     map[*types.Var]*types.Var
	auditMode bool
}

type errKey struct {
	pos token.Pos
	msg string
}

type directive struct {
	pos    token.Pos
	assume bool
	verb   string
	text   string
}

var contractVerbs = []string{"requires", "provides", "always", "borrows", "reads", "writes", "nopanic", "noreturn", "noescape", "never", "fn", "free"}

func parseDirectives(groups ...*ast.CommentGroup) (ds []directive) {
	for _, g := range groups {
		if g == nil {
			continue
		}
		for _, c := range g.List {
			rest, ok := strings.CutPrefix(c.Text, "//pact:")
			if !ok {
				continue
			}
			rest = stripLineComment(rest)
			verb, text := cutWord(rest)
			d := directive{pos: c.Pos(), verb: verb, text: text}
			if verb == "assume" {
				d.assume = true
				if v, t := cutWord(d.text); slices.Contains(contractVerbs, v) {
					d.verb, d.text = v, t
				}
			}
			ds = append(ds, d)
		}
	}
	return ds
}

func run(pass *analysis.Pass, workspace string, files fs.FS, auditMode bool) (any, error) {
	if len(pass.Files) == 0 {
		return nil, nil
	}
	c := &checker{
		pass: pass, pkg: pass.Pkg, info: pass.TypesInfo, files: pass.Files, workspace: workspace, auditMode: auditMode,
		contracts: map[string]*Contract{}, tokens: map[string]*TokenDecl{}, defs: map[string]*Def{}, ops: map[string]*TypeOp{}, rules: new([]Rule),
		consts: map[string]bool{}, owned: map[string]bool{}, recovers: map[string]bool{}, special: map[string]bool{},
		side: map[string]*types.Package{}, sidePaths: map[string]bool{},
		sideDefs: map[string]bool{}, sideOps: map[string]bool{}, sideConsts: map[string]bool{}, sideOwned: map[string]bool{},
		distrust: map[string]bool{},
		externs:  map[ast.Expr]bool{}, body: map[token.Pos]directive{}, used: map[token.Pos]bool{}, seen: map[errKey]bool{},
		addrs: map[*types.Var]*types.Var{},
	}
	at := pass.Files[0].Name.Pos()

	graph := map[string]*types.Package{}
	var visit func(p *types.Package)
	visit = func(p *types.Package) {
		if graph[p.Path()] == nil {
			graph[p.Path()] = p
			for _, q := range p.Imports() {
				visit(q)
			}
		}
	}
	visit(pass.Pkg)
	c.readSide(graph, preludePath, map[string]string{"prelude.go": prelude})
	if files != nil && workspace != pass.Pkg.Path() {
		srcs := map[string]string{}
		names, _ := fs.Glob(files, "*.go")
		for _, n := range names {
			if b, err := fs.ReadFile(files, n); err == nil && !strings.HasSuffix(n, "_test.go") {
				srcs[n] = string(b)
			}
		}
		if len(srcs) == 0 {
			c.errorf(at, "the workspace contracts %s have no Go files", workspace)
		}
		c.readSide(graph, workspace, srcs)
	}

	for _, imp := range pass.Pkg.Imports() {
		var e exports
		if !pass.ImportPackageFact(imp, &e) {
			continue
		}
		for i := range e.Contracts {
			k := e.Contracts[i].Key
			c.contracts[k] = c.contracts[k].merge(&e.Contracts[i].V)
		}
		merge(c, at, "declarations", c.tokens, e.Tokens, tokenDeclEqual)
		merge(c, at, "definitions", c.defs, e.Defs, defEqual)
		merge(c, at, "type rules", c.ops, e.Ops, typeOpEqual)
		for _, r := range e.Rules {
			c.addRule(r)
		}
		for _, l := range []struct {
			from []string
			to   map[string]bool
		}{{e.Consts, c.consts}, {e.Owned, c.owned}, {e.Recovers, c.recovers}} {
			for _, s := range l.from {
				l.to[s] = true
			}
		}
	}
	decls := c.collect()
	c.export()
	for k := range c.distrust {
		if ct := c.contracts[k]; ct != nil {
			out := &Contract{Fns: ct.Fns}
			for _, cl := range ct.Clauses {
				if !cl.Assumed || cl.From == workspace {
					out.Clauses = append(out.Clauses, cl)
				}
			}
			c.contracts[k] = out
		}
	}
	for k := range c.owned {
		c.special[k] = true
	}
	for k := range c.consts {
		c.special[k[:strings.LastIndex(k, ".")]] = true
	}
	for k := range c.ops {
		c.special[k[:strings.Index(k, "#")]] = true
	}
	if c.auditMode {
		c.audit()
		return nil, nil
	}
	if len(c.contracts) > 0 || len(c.defs) > 0 {
		c.conversions()
	}
	if len(c.special) == 0 && !c.anyDirective() && !c.anyContract() {
		return nil, nil // nothing here to check
	}

	for _, file := range pass.Files {
		for _, d := range file.Decls {
			switch d := d.(type) {
			case *ast.FuncDecl:
				if d.Body != nil {
					fn := c.info.Defs[d.Name].(*types.Func)
					c.function(d, d.Body, fn.Signature(), decls[d], fn.Name())
				}
			case *ast.GenDecl:
				c.packageVars(d)
			}
		}
	}
	for _, file := range pass.Files {
		for _, g := range file.Comments {
			for _, d := range parseDirectives(g) {
				if !c.used[d.pos] {
					c.errorf(d.pos, "misplaced //pact:%s", d.verb)
				}
			}
		}
	}
	return nil, nil
}

type importMap map[string]*types.Package

func (m importMap) Import(path string) (*types.Package, error) {
	if p := m[path]; p != nil {
		return p, nil
	}
	return nil, fmt.Errorf("not visible here")
}

// readSide reads contracts that apply everywhere. The package under analysis
// may not be able to see everything they mention. What it can't see, it can't
// call, so those parts are skipped.
func (c *checker) readSide(graph map[string]*types.Package, path string, srcs map[string]string) {
	sub := *c
	sub.reading = path
	sub.files, sub.externs = nil, map[ast.Expr]bool{}
	sub.body, sub.used = map[token.Pos]directive{}, map[token.Pos]bool{}
	for _, name := range slices.Sorted(maps.Keys(srcs)) {
		f, err := parser.ParseFile(c.pass.Fset, path+"/"+name, srcs[name], parser.ParseComments|parser.SkipObjectResolution)
		if err != nil {
			c.errorf(c.pass.Files[0].Name.Pos(), "contracts: %v", err)
			return
		}
		sub.files = append(sub.files, f)
	}
	if len(sub.files) == 0 {
		return
	}
	sub.info = &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{}, Selections: map[*ast.SelectorExpr]*types.Selection{}}
	conf := types.Config{Importer: importMap(graph), Error: func(error) {}, FakeImportC: true, IgnoreFuncBodies: true}
	sub.pkg, _ = conf.Check(path, c.pass.Fset, sub.files, sub.info)
	if sub.pkg == nil {
		return
	}
	if path != preludePath {
		c.side[sub.pkg.Name()] = sub.pkg
	}
	c.sidePaths[path] = true
	sub.collect()
}

// export publishes what importers should see.
func (c *checker) export() {
	e := &exports{
		Recovers: slices.Sorted(maps.Keys(c.recovers)),
	}
	for _, k := range slices.Sorted(maps.Keys(c.consts)) {
		if !c.sideConsts[k] {
			e.Consts = append(e.Consts, k)
		}
	}
	for _, k := range slices.Sorted(maps.Keys(c.owned)) {
		if !c.sideOwned[k] {
			e.Owned = append(e.Owned, k)
		}
	}
	fromSide := func(key string) bool {
		i := strings.LastIndex(key, ".")
		return i >= 0 && c.sidePaths[key[:i]]
	}
	filterContract := func(ct Contract) Contract {
		ct.Clauses = slices.DeleteFunc(slices.Clone(ct.Clauses), func(cl Clause) bool { return c.sidePaths[cl.From] })
		var fns []FnSpec
		for _, fn := range ct.Fns {
			sub := slices.DeleteFunc(slices.Clone(fn.C[0].Clauses), func(cl Clause) bool { return c.sidePaths[cl.From] })
			if len(sub) > 0 {
				fns = append(fns, FnSpec{fn.Param, []Contract{{Clauses: sub}}})
			}
		}
		ct.Fns = fns
		return ct
	}
	for _, x := range sorted(c.contracts) {
		x.V = filterContract(x.V)
		if len(x.V.Clauses) > 0 || len(x.V.Fns) > 0 {
			e.Contracts = append(e.Contracts, x)
		}
	}
	for _, x := range sorted(c.tokens) {
		if !fromSide(x.Key) {
			e.Tokens = append(e.Tokens, x)
		}
	}
	for _, x := range sorted(c.defs) {
		if !c.sideDefs[x.Key] {
			e.Defs = append(e.Defs, x)
		}
	}
	for _, x := range sorted(c.ops) {
		if !c.sideOps[x.Key] {
			e.Ops = append(e.Ops, x)
		}
	}
	for _, r := range *c.rules {
		if !fromSide(strings.TrimPrefix(r.Then.Token, readPrefix)) {
			e.Rules = append(e.Rules, r)
		}
	}
	if len(e.Contracts) == 0 && len(e.Tokens) == 0 && len(e.Defs) == 0 && len(e.Ops) == 0 &&
		len(e.Rules) == 0 && len(e.Consts) == 0 && len(e.Owned) == 0 && len(e.Recovers) == 0 {
		return
	}
	c.pass.ExportPackageFact(e)
}

func (c *checker) addRule(r Rule) {
	if !slices.ContainsFunc(*c.rules, func(o Rule) bool { return ruleEqual(o, r) }) {
		*c.rules = append(*c.rules, r)
	}
}

func (c *checker) anyContract() bool {
	for _, ct := range c.contracts {
		if c.matters(ct) {
			return true
		}
	}
	return false
}

// matters reports whether calling a function with this contract could lead to
// an error, as opposed to only telling the caller something.
func (c *checker) matters(ct *Contract) bool {
	if ct == nil {
		return false
	}
	for _, cl := range ct.Clauses {
		if slices.ContainsFunc(cl.A, func(a Assert) bool { return c.abstract(a.Token) }) {
			continue // void, unless a field of a special type defines it
		}
		switch cl.Verb {
		case "requires", "borrows":
			return true
		case "provides", "always":
			if slices.ContainsFunc(cl.A, c.hasMust) {
				return true
			}
		}
	}
	return len(ct.Fns) > 0
}

func merge[T any](c *checker, pos token.Pos, what string, into map[string]*T, from []named[T], eq func(T, T) bool) {
	for i := range from {
		k := from[i].Key
		if old := into[k]; old != nil && !eq(*old, from[i].V) {
			c.errorf(pos, "two imports disagree about the %s of %s", what, k)
			continue
		}
		into[k] = &from[i].V
	}
}

func sorted[T any](m map[string]*T) (out []named[T]) {
	for _, k := range slices.Sorted(maps.Keys(m)) {
		out = append(out, named[T]{k, *m[k]})
	}
	return out
}

func (c *checker) errorf(pos token.Pos, format string, args ...any) {
	msg := fmt.Sprintf(format, args...)
	if c.reading != "" { // point into the package under analysis
		p := c.pass.Fset.Position(pos)
		msg = fmt.Sprintf("%s:%d: %s", p.Filename, p.Line, msg)
		pos = c.pass.Files[0].Name.Pos()
	}
	if key := (errKey{pos, msg}); !c.seen[key] && !c.auditMode {
		c.seen[key] = true
		c.pass.Reportf(pos, "%s", msg)
	}
}

func funcKey(fn *types.Func) string {
	fn = fn.Origin()
	if recv := fn.Signature().Recv(); recv != nil {
		n := namedOf(recv.Type())
		if n == nil {
			return ""
		}
		o := n.Obj()
		if o.Pkg() != nil && o.Parent() != nil && o.Parent() != o.Pkg().Scope() {
			return "" // a local type
		}
		if o.Pkg() == nil {
			return "." + o.Name() + "." + fn.Name()
		}
		return o.Pkg().Path() + "." + o.Name() + "." + fn.Name()
	}
	if fn.Pkg() == nil {
		return ""
	}
	return fn.Pkg().Path() + "." + fn.Name()
}

func (c *checker) contract(fn *types.Func) *Contract {
	if fn != nil {
		if k := funcKey(fn); k != "" {
			return c.contracts[k]
		}
	}
	return nil
}

func (c *checker) collect() map[*ast.FuncDecl]*Contract {
	path := c.pkg.Path()
	last := c.reading != "" || path == c.workspace // may speak about anything
	noNames := func(name string) (symbol, error) { return symbol{}, fmt.Errorf("unknown name %s", name) }

	type fieldMark struct {
		st *types.Named
		f  *types.Var
		d  directive
	}
	type typeMark struct {
		n *types.Named
		d directive
	}
	var wheres []fieldMark
	var ops []typeMark
	type strictMark struct {
		n   *types.Named
		pos token.Pos
	}
	strict := map[string]strictMark{}
	var toks, rules []directive
	for _, file := range c.files {
		var spans [][2]token.Pos
		ast.Inspect(file, func(n ast.Node) bool {
			if b, ok := n.(*ast.BlockStmt); ok {
				spans = append(spans, [2]token.Pos{b.Pos(), b.End()})
				return false
			}
			return true
		})
		inBody := func(p token.Pos) bool {
			for _, sp := range spans {
				if p > sp[0] && p < sp[1] {
					return true
				}
			}
			return false
		}
		for _, g := range file.Comments {
			for _, d := range parseDirectives(g) {
				if inBody(d.pos) {
					c.body[d.pos] = d
					continue
				}
				switch d.verb {
				case Fact, Permit, Must, Abstract:
					c.used[d.pos] = true
					toks = append(toks, d)
				case "rule":
					c.used[d.pos] = true
					rules = append(rules, d)
				}
			}
		}
		for _, decl := range file.Decls {
			gd, ok := decl.(*ast.GenDecl)
			if !ok || gd.Tok != token.TYPE {
				continue
			}
			for _, spec := range gd.Specs {
				ts := spec.(*ast.TypeSpec)
				obj := c.info.Defs[ts.Name]
				if obj == nil {
					continue
				}
				n, _ := types.Unalias(obj.Type()).(*types.Named)
				if n == nil {
					continue
				}
				groups := []*ast.CommentGroup{ts.Doc}
				if !gd.Lparen.IsValid() {
					groups = append(groups, gd.Doc)
				}
				for _, d := range parseDirectives(groups...) {
					on := func(text string) { ops = append(ops, typeMark{n, directive{pos: d.pos, verb: "on", text: text}}) }
					switch d.verb {
					case "owned":
						k := typeKey(n)
						c.owned[k] = true
						if c.reading != "" {
							c.sideOwned[k] = true
						}
						on("new provides Own(v)")
						on("read borrows read Own(v)")
						on("write borrows Own(v)")
					case "carries":
						on("send requires " + d.text)
						on("recv provides " + d.text + " if ok")
					case "on":
						on(d.text)
					case "strict":
						strict[typeKey(n)] = strictMark{n, d.pos}
					default:
						continue
					}
					c.used[d.pos] = true
				}
				st, ok := ts.Type.(*ast.StructType)
				if !ok {
					continue
				}
				for _, f := range st.Fields.List {
					for _, d := range parseDirectives(f.Doc, f.Comment) {
						if d.verb != "const" && d.verb != "guards" && d.verb != "where" {
							continue
						}
						c.used[d.pos] = true
						for _, v := range c.fieldVars(n, f) {
							if d.verb == "const" {
								fk := fieldKey(n, v)
								c.consts[fk] = true
								if c.reading != "" {
									c.sideConsts[fk] = true
								}
							} else {
								wheres = append(wheres, fieldMark{n, v, d})
							}
						}
					}
				}
			}
		}
	}

	// Token declarations, then their definitions, which may use other tokens.
	defs := map[*TokenDecl]func(){}
	for _, d := range toks {
		head, def, hasDef := strings.Cut(d.text, " = ")
		name, params, ok := strings.Cut(head, "(")
		e, err := parser.ParseExpr("func(" + params)
		if !ok || err != nil || !token.IsIdentifier(name) {
			c.errorf(d.pos, "want //pact:%s Name(x Type, ...)", d.verb)
			continue
		}
		if path != preludePath && c.tokens[preludePath+"."+name] != nil {
			c.errorf(d.pos, "%s is already in the prelude", name)
			continue
		}
		info := &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{}}
		if err := types.CheckExpr(c.pass.Fset, c.pkg, d.pos, e, info); err != nil && c.reading == "" {
			c.errorf(d.pos, "%s: %v", name, err)
			continue
		}
		sig, _ := info.TypeOf(e).(*types.Signature)
		if sig == nil {
			continue
		}
		td := &TokenDecl{Key: path + "." + name, Kind: d.verb}
		for v := range sig.Params().Variables() {
			td.Params = append(td.Params, canonType(v.Type()))
			td.Loose = append(td.Loose, types.IsInterface(v.Type()) || v.Type() == types.Typ[types.Invalid])
			td.Masks = append(td.Masks, typeMask(v.Type()))
		}
		if c.tokens[td.Key] != nil {
			c.errorf(d.pos, "%s is declared twice", name)
		}
		if d.verb == Abstract && (hasDef || len(td.Params) == 0) {
			c.errorf(d.pos, "an abstract token needs a parameter, and gets its definition from a field")
		}
		c.tokens[td.Key] = td
		if hasDef {
			in := sigLookup(sig, "p", "r")
			defs[td] = func() {
				k := &compiler{c: c, pos: d.pos, lookup: func(n string) (symbol, error) {
					if s, ok := in(n); ok {
						return s, nil
					}
					return noNames(n)
				}}
				as, err := k.asserts(def)
				if err != nil {
					c.errorf(d.pos, "%s: %v", name, err)
					return
				}
				bad := false
				for _, a := range as {
					if len(a.Or) > 0 {
						c.errorf(d.pos, "a definition can't offer a choice")
						bad = true
					}
					if a.Token != "" && (td.Kind == Fact && c.kind(a.Token) != Fact || td.Kind == Permit && c.kind(a.Token) == Must) {
						c.errorf(d.pos, "a %s can't stand for the %s %s", td.Kind, c.kind(a.Token), c.show(a))
						bad = true
					}
				}
				if !bad {
					td.Def = as
				}
			}
		}
	}

	for _, w := range wheres {
		c.where(w.st, w.f, w.d)
	}
	for _, td := range sortedKeys(defs, func(t *TokenDecl) string { return t.Key }) {
		defs[td]()
	}
	for _, o := range ops {
		if err := c.typeOp(o.n, o.d); err != nil {
			c.errorf(o.d.pos, "%v", err)
		}
	}
	for _, d := range rules {
		r, err := c.rule(d, last)
		if err != nil {
			c.errorf(d.pos, "rule: %v", err)
			continue
		}
		c.addRule(r)
	}

	// Contracts.
	decls := map[*ast.FuncDecl]*Contract{}
	attach := func(fn *types.Func, where string, groups ...*ast.CommentGroup) *Contract {
		var ds []directive
		for _, d := range parseDirectives(groups...) {
			if !c.used[d.pos] {
				ds = append(ds, d)
			}
		}
		if len(ds) == 0 {
			return nil
		}
		key := funcKey(fn)
		foreign := fn.Pkg() != nil && fn.Pkg().Path() != path
		home := ""
		if foreign && !last {
			home = path
		}
		ct := new(Contract)
		in := sigLookup(fn.Signature(), "p", "r")
		for _, d := range ds {
			c.used[d.pos] = true
			if d.verb == "distrust" {
				if path != c.workspace {
					c.errorf(d.pos, "only the workspace contracts can distrust")
				}
				c.distrust[key] = true
				continue
			}
			k := &compiler{c: c, pos: d.pos, home: home, lookup: func(n string) (symbol, error) {
				if s, ok := in(n); ok {
					return s, nil
				}
				return noNames(n)
			}}
			one := new(Contract)
			if err := k.clause(one, d.verb, d.text, d.assume, fn.Signature()); err != nil {
				c.errorf(d.pos, "%s: %v", fn.Name(), err)
				continue
			}
			trusts := d.verb != "requires" && d.verb != "fn" && d.verb != "free"
			if where == "extern" && trusts && !d.assume {
				c.errorf(d.pos, "the body of %s can't be checked from here: use //pact:assume %s", fn.Name(), d.verb)
			}
			if d.assume && !trusts {
				c.errorf(d.pos, "%s is a demand on callers, so there is nothing to assume", d.verb)
			}
			if home != "" && d.assume {
				c.redundant(d, fn, key, one)
			}
			if len(one.Fns) > 0 && ct.fn(one.Fns[0].Param) != nil {
				have := ct.fn(one.Fns[0].Param)
				have.Clauses = append(have.Clauses, one.Fns[0].C[0].Clauses...)
			} else {
				ct.Fns = append(ct.Fns, one.Fns...)
			}
			ct.Clauses = append(ct.Clauses, one.Clauses...)
		}
		if key == "" {
			c.errorf(ds[0].pos, "%s has no package-level name, so it can't have a contract", fn.Name())
			return ct
		}
		c.contracts[key] = c.contracts[key].merge(ct)
		return ct
	}
	for _, file := range c.files {
		for _, decl := range file.Decls {
			switch d := decl.(type) {
			case *ast.FuncDecl:
				fn, ok := c.info.Defs[d.Name].(*types.Func)
				if !ok {
					continue
				}
				if d.Recv != nil || d.Name.Name != "init" && d.Name.Name != "_" {
					where := ""
					if d.Body == nil {
						where = "extern"
					}
					decls[d] = attach(fn, where, d.Doc)
					if recv := fn.Signature().Recv(); recv != nil && decls[d] == nil && c.contract(fn) == nil {
						if _, ok := strict[typeKey(recv.Type())]; ok {
							c.errorf(d.Name.Pos(), "%s has no contract, but its type is strict (use //pact:free if it needs none)", d.Name.Name)
						}
					}
				}
				if d.Body != nil && c.reading == "" && recovers(c.info, d.Body) {
					if k := funcKey(fn); k != "" {
						c.recovers[k] = true
					}
				}
			case *ast.GenDecl:
				for _, spec := range d.Specs {
					switch spec := spec.(type) {
					case *ast.TypeSpec:
						if it, ok := spec.Type.(*ast.InterfaceType); ok {
							for _, m := range it.Methods.List {
								if len(m.Names) == 1 {
									if fn, ok := c.info.Defs[m.Names[0]].(*types.Func); ok {
										attach(fn, "iface", m.Doc)
									}
								}
							}
						}
					case *ast.ValueSpec:
						groups := []*ast.CommentGroup{spec.Doc}
						if !d.Lparen.IsValid() {
							groups = append(groups, d.Doc)
						}
						if d.Tok != token.VAR || len(spec.Names) != 1 || spec.Names[0].Name != "_" || len(spec.Values) != 1 || len(parseDirectives(groups...)) == 0 {
							continue
						}
						if fn := c.funcRef(spec.Values[0]); fn != nil {
							c.externs[spec.Values[0]] = true
							where := "extern"
							if r := fn.Signature().Recv(); r != nil && types.IsInterface(r.Type()) {
								where = "iface"
							}
							attach(fn, where, groups...)
						} else if c.reading != "" && c.visible(spec.Values[0]) {
							c.errorf(spec.Pos(), "%s isn't a function", types.ExprString(spec.Values[0]))
						}
					}
				}
			}
		}
	}
	for _, k := range slices.Sorted(maps.Keys(strict)) {
		sm := strict[k]
		mset := types.NewMethodSet(types.NewPointer(sm.n))
		for sel := range mset.Methods() {
			if len(sel.Index()) <= 1 {
				continue
			}
			if fn, ok := sel.Obj().(*types.Func); ok && c.contract(fn) == nil {
				c.errorf(sm.pos, "%s has no contract, but its type %s is strict (use //pact:free if it needs none)", fn.Name(), sm.n.Obj().Name())
			}
		}
	}
	return decls
}

// visible reports whether the package under analysis imports every package that
// e mentions. Others may be only partly loaded. If they are all visible,
// to resolve e is a mistake.
func (c *checker) visible(e ast.Expr) bool {
	found, ok := false, true
	ast.Inspect(e, func(n ast.Node) bool {
		if id, isIdent := n.(*ast.Ident); isIdent {
			if pn, isPkg := c.info.Uses[id].(*types.PkgName); isPkg {
				found = true
				p := pn.Imported()
				ok = ok && (p == c.pass.Pkg || slices.Contains(c.pass.Pkg.Imports(), p))
			}
		}
		return true
	})
	return found && ok
}

// redundant applies the rule that a function's own package speaks first.
func (c *checker) redundant(d directive, fn *types.Func, key string, one *Contract) {
	own := c.contracts[key]
	if own == nil || !slices.ContainsFunc(own.Clauses, func(cl Clause) bool { return cl.From == fn.Pkg().Path() }) {
		return
	}
	for _, cl := range one.Clauses {
		if slices.ContainsFunc(cl.A, func(a Assert) bool { return a.Token != "" }) {
			continue // about our tokens, which its package can't know
		}
		if slices.ContainsFunc(own.Clauses, cl.same) {
			c.errorf(d.pos, "%s already promises this, so the assumption can go", fn.FullName())
		} else {
			c.errorf(d.pos, "%s has a contract of its own, which doesn't say this (the workspace contracts can overrule it)", fn.FullName())
		}
	}
}

// fieldVars returns the fields that one line of a struct declares.
func (c *checker) fieldVars(n *types.Named, f *ast.Field) (out []*types.Var) {
	for _, id := range f.Names {
		if v, ok := c.info.Defs[id].(*types.Var); ok {
			out = append(out, v)
		}
	}
	if len(f.Names) == 0 { // embedded
		st, ok := n.Underlying().(*types.Struct)
		if !ok {
			return out
		}
		for v := range st.Fields() {
			if v.Embedded() && v.Pos() >= f.Pos() && v.Pos() < f.End() {
				out = append(out, v)
			}
		}
	}
	return out
}

// where records what an abstract token means for one field.
func (c *checker) where(n *types.Named, v *types.Var, d directive) {
	text := d.text
	if d.verb == "guards" {
		text = "Inside(" + v.Name() + ") = " + text
	}
	head, def, ok := strings.Cut(text, " = ")
	name, arg, ok2 := strings.Cut(strings.TrimSuffix(strings.TrimSpace(head), ")"), "(")
	if !ok || !ok2 || strings.TrimSpace(arg) != v.Name() {
		c.errorf(d.pos, "want //pact:where Name(%s) = ...", v.Name())
		return
	}
	ptr := types.NewPointer(n)
	k := &compiler{c: c, pos: d.pos, lookup: func(name string) (symbol, error) {
		obj, idx, _ := types.LookupFieldOrMethod(ptr, true, c.pkg, name)
		if _, ok := obj.(*types.Var); !ok {
			return symbol{}, fmt.Errorf("unknown field %s", name)
		}
		t, typ, err := c.fieldPath(recvPH, ptr, idx)
		return symbol{t: t, typ: typ}, err
	}}
	ne, err := parser.ParseExpr(name)
	var td *TokenDecl
	if err == nil {
		td = k.resolve(ne)
	}
	if td == nil || td.Kind != Abstract {
		c.errorf(d.pos, "%s isn't an abstract token", name)
		return
	}
	field := fieldKey(n, v)
	was := c.consts[field]
	c.consts[field] = true // contracts name the field itself
	as, err := k.asserts(def)
	if err != nil {
		c.consts[field] = was
		c.errorf(d.pos, "%s: %v", d.verb, err)
		return
	}
	bad := false
	for _, a := range as {
		if a.Token == "" || c.kind(a.Token) != Permit {
			c.errorf(d.pos, "a field can only stand for permits, not %s", c.show(a))
			bad = true
		}
	}
	if bad {
		c.consts[field] = was
		return
	}
	if c.reading != "" {
		c.sideConsts[field] = true
		c.sideDefs[td.Key+"@"+field] = true
	}
	c.defs[td.Key+"@"+field] = &Def{td.Key, field, as}
}

// typeOp parses "op never" or "op verb asserts" for a type.
func (c *checker) typeOp(n *types.Named, d directive) error {
	op, rest := cutWord(d.text)
	key := typeKey(n) + "#" + op
	spec := c.ops[key]
	if spec == nil {
		spec = &TypeOp{}
	}
	ch, isChan := n.Underlying().(*types.Chan)
	_, isStruct := n.Underlying().(*types.Struct)
	verbs := map[string]string{"new": "provides requires", "read": "borrows", "write": "borrows", "send": "requires", "recv": "provides"}[op]
	switch op {
	case "new", "read", "write":
		if !isStruct {
			return fmt.Errorf("on %s is for struct types", op)
		}
	case "send", "recv":
		if !isChan {
			return fmt.Errorf("on %s is for channel types", op)
		}
	case "copy", "addr":
		if rest != "never" {
			return fmt.Errorf("on %s can only say never", op)
		}
	default:
		return fmt.Errorf("unknown operation %q: want new, read, write, copy, addr, send or recv", op)
	}
	if rest == "never" {
		if op != "copy" && op != "addr" {
			return fmt.Errorf("on %s can't say never", op)
		}
		spec.Never = true
		c.ops[key] = spec
		if c.reading != "" {
			c.sideOps[key] = true
		}
		return nil
	}
	verb, text := cutWord(rest)
	if verb == "" || !slices.Contains(strings.Fields(verbs), verb) {
		return fmt.Errorf("on %s can only say %s", op, strings.ReplaceAll(verbs, " ", " or "))
	}
	k := &compiler{c: c, pos: d.pos, lookup: func(name string) (symbol, error) {
		switch {
		case name == "v" && isChan:
			return symbol{t: valuePH, typ: ch.Elem()}, nil
		case name == "v":
			return symbol{t: valuePH, typ: types.NewPointer(n)}, nil
		case name == "c" && isChan:
			return symbol{t: chanPH, typ: n}, nil
		case name == "ok" && op == "recv":
			return symbol{t: okPH, typ: types.Typ[types.Bool]}, nil
		}
		return symbol{}, fmt.Errorf("unknown name %s (the value is called v)", name)
	}}
	ct := new(Contract)
	if err := k.clause(ct, verb, text, false, types.NewSignatureType(nil, nil, nil, nil, nil, false)); err != nil {
		return err
	}
	for _, cl := range ct.Clauses {
		if op == "send" && slices.ContainsFunc(cl.A, c.hasMust) {
			return fmt.Errorf("a channel can't carry a must, because an unread value would lose it")
		}
	}
	spec.Clauses = append(spec.Clauses, ct.Clauses...)
	c.ops[key] = spec
	if c.reading != "" {
		c.sideOps[key] = true
	}
	return nil
}

func (c *checker) op(t types.Type, op string) *TypeOp {
	if len(c.ops) == 0 || t == nil {
		return nil
	}
	return c.ops[typeKey(t)+"#"+op]
}

func (c *checker) hasAccess(t types.Type) bool {
	return c.op(t, "read") != nil || c.op(t, "write") != nil
}

// rule parses "A && B gives C" or "A becomes B".
func (c *checker) rule(d directive, last bool) (Rule, error) {
	lhs, rhs, ok := splitKeyword(d.text, "gives", false)
	r := Rule{}
	if !ok {
		lhs, rhs, ok = splitKeyword(d.text, "becomes", false)
		r.Becomes = true
	}
	if !ok {
		return r, fmt.Errorf("want \"A gives B\" or \"A becomes B\"")
	}
	k := &compiler{c: c, pos: d.pos, free: true, lookup: func(n string) (symbol, error) {
		if n == "nil" || n == "true" || n == "false" {
			return symbol{}, fmt.Errorf("a constant")
		}
		return symbol{t: idOpen + "x_" + n + idClose}, nil
	}}
	as, err := k.asserts(lhs)
	if err != nil {
		return r, err
	}
	if !last {
		k.home = c.pkg.Path()
	}
	then, err := k.asserts(rhs)
	if err != nil {
		return r, err
	}
	r.If = as
	if len(then) != 1 || then[0].Token == "" {
		return r, fmt.Errorf("the conclusion must be one token")
	}
	r.Then = then[0]
	if r.Becomes {
		if len(as) != 1 || as[0].Token == "" {
			return r, fmt.Errorf("only one token can become another")
		}
		if c.kind(as[0].Token) == Fact && c.kind(r.Then.Token) != Fact && !strings.HasPrefix(r.Then.Token, readPrefix) {
			return r, fmt.Errorf("a fact can't become the %s %s, because a fact can be used again and again", c.kind(r.Then.Token), c.show(r.Then))
		}
		return r, nil
	}
	if c.kind(r.Then.Token) != Fact && !strings.HasPrefix(r.Then.Token, readPrefix) {
		return r, fmt.Errorf("a rule can't give the permit %s, because it could be used again and again", c.show(r.Then))
	}
	for _, a := range as {
		if len(a.Or) > 0 || a.Token != "" && c.kind(a.Token) != Fact {
			return r, fmt.Errorf("a rule can only start from facts and comparisons")
		}
	}
	return r, nil
}

// recovers reports whether body calls recover directly.
func recovers(info *types.Info, body ast.Node) bool {
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.CallExpr:
			if b, ok := typeutil.Callee(info, n).(*types.Builtin); ok && b.Name() == "recover" {
				found = true
			}
		}
		return true
	})
	return found
}

func (c *checker) funcRef(e ast.Expr) *types.Func {
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		fn, _ := c.info.Uses[e].(*types.Func)
		return fn
	case *ast.SelectorExpr:
		fn, _ := c.info.Uses[e.Sel].(*types.Func)
		return fn
	case *ast.IndexExpr:
		return c.funcRef(e.X)
	case *ast.IndexListExpr:
		return c.funcRef(e.X)
	}
	return nil
}

func (c *checker) audit() {
	for _, file := range c.pass.Files {
		for _, g := range file.Comments {
			for _, d := range parseDirectives(g) {
				if d.verb == "rule" {
					c.pass.Reportf(d.pos, "audit: rule %s", d.text)
				} else if d.assume {
					s := d.text
					if d.verb != "assume" {
						s = strings.TrimSpace(d.verb + " " + s)
					}
					c.pass.Reportf(d.pos, "audit: assume %s", s)
				} else if d.verb == "use" {
					c.pass.Reportf(d.pos, "audit: use %s", d.text)
				} else if d.verb == "distrust" {
					c.pass.Reportf(d.pos, "audit: distrust")
				} else if d.verb == "on" {
					op, rest := cutWord(d.text)
					verb, _ := cutWord(rest)
					if op == "new" && verb == "provides" {
						c.pass.Reportf(d.pos, "audit: on %s", d.text)
					}
				}
			}
		}
	}
}

// conversions checks that contracts survive conversion to an interface, and
// use as a type argument whose constraint has methods.
func (c *checker) conversions() {
	for _, file := range c.pass.Files {
		for _, d := range file.Decls {
			finder := satisfy.Finder{Result: map[satisfy.Constraint]bool{}}
			finder.Find(c.info, []*ast.File{{Name: file.Name, Decls: []ast.Decl{d}}})
			cons := make([]satisfy.Constraint, 0, len(finder.Result))
			for con := range finder.Result {
				if _, ok := types.Unalias(con.LHS).(*types.TypeParam); !ok {
					cons = append(cons, con)
				}
			}
			slices.SortFunc(cons, func(a, b satisfy.Constraint) int {
				if r := strings.Compare(canonType(a.RHS), canonType(b.RHS)); r != 0 {
					return r
				}
				return strings.Compare(canonType(a.LHS), canonType(b.LHS))
			})
			for _, con := range cons {
				c.convert(d.Pos(), con.RHS, con.LHS)
			}
		}
	}
	instIDs := slices.SortedFunc(maps.Keys(c.info.Instances), func(a, b *ast.Ident) int {
		return cmp.Compare(a.Pos(), b.Pos())
	})
	for _, id := range instIDs {
		inst := c.info.Instances[id]
		var tps *types.TypeParamList
		switch obj := c.info.Uses[id].(type) {
		case *types.Func:
			tps = obj.Origin().Signature().TypeParams()
		case *types.TypeName:
			switch t := obj.Type().(type) {
			case *types.Named:
				tps = t.Origin().TypeParams()
			case *types.Alias:
				tps = t.Origin().TypeParams()
			}
		}
		for i := range min(tps.Len(), inst.TypeArgs.Len()) {
			c.convert(id.Pos(), inst.TypeArgs.At(i), tps.At(i).Constraint())
		}
	}
	for _, file := range c.pass.Files {
		ast.Inspect(file, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.TypeAssertExpr:
				if n.Type != nil {
					c.assertInterface(n.Pos(), c.info.TypeOf(n.X), c.info.TypeOf(n.Type))
				}
			case *ast.TypeSwitchStmt:
				var srcType types.Type
				switch a := n.Assign.(type) {
				case *ast.ExprStmt:
					if ta, ok := ast.Unparen(a.X).(*ast.TypeAssertExpr); ok {
						srcType = c.info.TypeOf(ta.X)
					}
				case *ast.AssignStmt:
					if len(a.Rhs) == 1 {
						if ta, ok := ast.Unparen(a.Rhs[0]).(*ast.TypeAssertExpr); ok {
							srcType = c.info.TypeOf(ta.X)
						}
					}
				}
				if srcType != nil {
					for _, stmt := range n.Body.List {
						cc := stmt.(*ast.CaseClause)
						for _, e := range cc.List {
							c.assertInterface(e.Pos(), srcType, c.info.TypeOf(e))
						}
					}
				}
			}
			return true
		})
	}
}

func (c *checker) assertInterface(pos token.Pos, from, to types.Type) {
	if from == nil || to == nil {
		return
	}
	it, ok := to.Underlying().(*types.Interface)
	if !ok {
		return
	}
	for im := range it.Methods() {
		spec := c.contract(im)
		if spec == nil {
			continue
		}
		obj, _, _ := types.LookupFieldOrMethod(from, true, im.Pkg(), im.Name())
		if cm, ok := obj.(*types.Func); ok {
			if cm == im || c.refines(c.contract(cm), spec) == "" {
				continue
			}
		}
		if why := c.refines(nil, spec); why != "" {
			c.errorf(pos, "asserting %s to %s can't prove method %s %s", c.str(from), c.str(to), im.Name(), why)
		}
	}
}

func (c *checker) convert(pos token.Pos, from, to types.Type) {
	it, ok := to.Underlying().(*types.Interface)
	if !ok {
		return
	}
	for im := range it.Methods() {
		obj, idx, _ := types.LookupFieldOrMethod(from, true, im.Pkg(), im.Name())
		cm, ok := obj.(*types.Func)
		if !ok || cm == im {
			continue
		}
		hidden := false
		for k := 1; k < len(idx); k++ {
			if field := embedded(from, idx[:k]); len(c.defsOf(field)) > 0 {
				c.errorf(pos, "using %s as %s would hide who uses what its field %s stands for", c.str(from), c.str(to), field[strings.LastIndex(field, ".")+1:])
				hidden = true
				break
			}
		}
		if hidden {
			continue
		}
		if why := c.refines(c.contract(cm), c.contract(im)); why != "" {
			c.errorf(pos, "%s can't be used as %s: method %s %s", c.str(from), c.str(to), im.Name(), why)
		}
	}
}

func (c *checker) str(t types.Type) string {
	return types.TypeString(t, func(p *types.Package) string {
		if p == c.pkg {
			return ""
		}
		return p.Name()
	})
}

func (c *checker) packageVars(d *ast.GenDecl) {
	if d.Tok != token.VAR {
		return
	}
	for _, spec := range d.Specs {
		spec := spec.(*ast.ValueSpec)
		if len(spec.Values) == 1 && c.externs[spec.Values[0]] {
			continue
		}
		if len(spec.Values) == 0 {
			for _, id := range spec.Names {
				if id.Name == "_" {
					continue
				}
				v, ok := c.info.Defs[id].(*types.Var)
				if !ok {
					continue
				}
				st, ok := v.Type().Underlying().(*types.Struct)
				if !ok {
					continue
				}
				if _, field := c.hasDefs(v.Type()); field == "" && c.op(v.Type(), "new") == nil {
					continue
				}
				f := newFn(c, spec, nil, types.NewSignatureType(nil, nil, nil, nil, nil, false), nil, "package initializer")
				f.reporting = true
				f.st = newState()
				t := f.fresh(id.Pos(), addrIndex, "&"+v.Name())
				f.learn(ne(t, "nil"))
				f.zeroConstFields(v.Type(), st, t, id.Pos())
				f.made(v.Type(), t, id.Pos())
				f.fill(v.Type(), st, t, id.Pos(), true)
				f.fillNested(v.Type(), st, t, id.Pos())
				f.leaks(id.Pos(), "in a package initializer")
			}
			continue
		}
		if !c.relevant(spec) {
			continue
		}
		f := newFn(c, spec, nil, types.NewSignatureType(nil, nil, nil, nil, nil, false), nil, "package initializer")
		f.reporting = true
		f.st = newState()
		for _, e := range spec.Values {
			f.multi(e)
		}
		f.leaks(spec.Pos(), "in a package initializer")
	}
}

func byPos(a, b *types.Var) int {
	return cmp.Or(cmp.Compare(a.Pos(), b.Pos()), strings.Compare(a.Name(), b.Name()))
}

func (c *checker) anyDirective() bool {
	for _, file := range c.pass.Files {
		for _, g := range file.Comments {
			if len(parseDirectives(g)) > 0 {
				return true
			}
		}
	}
	return false
}
