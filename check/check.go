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
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
	"io/fs"
	"maps"
	"slices"
	"strings"

	"github.com/zeebo/pact/internal/events"
	"github.com/zeebo/pact/internal/lower"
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
	var eventsFilter string
	a := &analysis.Analyzer{
		Name:      "pact",
		Doc:       "check //pact: contracts",
		FactTypes: []analysis.Fact{new(exports), new(noPanicFact), new(neverFact), new(zeroTypeParamFact)},
	}
	a.Run = func(pass *analysis.Pass) (any, error) {
		return run(pass, path, files, audit, eventsFilter)
	}
	a.Flags.BoolVar(&audit, "audit", false, "list everything that is trusted, instead of errors")
	a.Flags.StringVar(&eventsFilter, "events", "", "print lowered events for matching functions (use * for all)")
	return a
}

//go:embed prelude/prelude.go.txt
var prelude string

// exports is a package fact holding every declaration visible in a package,
// including those of its imports, but not those that are visible everywhere.
// Slices are sorted, so encoding is stable.
type exports struct {
	Contracts        []named[Contract]
	Tokens           []named[TokenDecl]
	Defs             []named[Def]    // by token@field
	Ops              []named[TypeOp] // by type#operation
	Invariants       []Invariant
	StructInvariants []Invariant
	ZeroUnsafeInv    []string
	ElemInvariants   []Invariant
	ZeroUnsafeElem   []string
	MapInvariants    []Invariant
	PureZero         []named[string]
	Rules            []Rule
	Consts           []string
	Confined         []string
	Owned            []string
	Recovers         []string
	HiddenStrict     []hiddenStrictMethod
}

// hiddenStrictMethod describes a strict method (or promoted defsOf method) on
// a concrete type that escaped to an interface in its defining or converting
// package.
type hiddenStrictMethod struct {
	FuncKey     string
	PkgPath     string
	TypeName    string
	Generic     bool
	Type        string
	Method      string
	Sig         string
	HiddenField string
	Why         string
}

type named[T any] struct {
	Key string
	V   T
}

func (*exports) AFact() {}

type minLenReq struct {
	Slot int   // 0 = receiver, i+1 = param i
	Min  int64 // required len(slot) >= Min (always >= 1)
}

type retBound struct {
	Result int // 0-based result index
	HasLo  bool
	Lo     int64
	HasHi  bool
	Hi     int64
}

// noPanicFact is an object fact attached to functions and methods whose Go
// bodies were proven not to panic whenever the receiver/parameters indicated
// by NonNil are non-nil (bit 0 = receiver, bit i+1 = parameter i), those in
// FnNoPanic are non-nil nopanic functions/literals, and those in MinLen have
// at least the required length. Bounds and RetNonNil record constant integer
// return bounds and non-nil results that hold under those same conditions.
type noPanicFact struct {
	NonNil    uint64
	FnNoPanic uint64
	MinLen    []minLenReq
	Bounds    []retBound
	RetNonNil uint64
}

func (*noPanicFact) AFact() {}

const (
	neverStore uint8 = 1 << iota
	neverReturn
	neverGo
	neverWrite
	neverAddr
	neverCopy
	neverAll = neverStore | neverReturn | neverGo | neverWrite | neverAddr | neverCopy
)

func neverOpBit(op string) uint8 {
	switch op {
	case "store":
		return neverStore
	case "return":
		return neverReturn
	case "go":
		return neverGo
	case "write":
		return neverWrite
	case "addr":
		return neverAddr
	case "copy":
		return neverCopy
	}
	return 0
}

// neverFact is an object fact attached to functions and methods whose Go bodies
// were proven never to perform certain operations on their receiver/parameters.
// Ops is indexed by param + 1 (0 = receiver, 1+i = parameter i).
type neverFact struct {
	Ops []uint8
}

func (*neverFact) AFact() {}

// zeroTypeParamFact is an object fact attached to generic functions and
// methods recording which type parameters (bit i = type param i, receiver
// type params first then function type params) have a zero value constructed
// or special operations performed on them inside the body.
type appendParamOp struct {
	Param  int
	TpMask uint64
}

type zeroTypeParamFact struct {
	Mask         uint64
	ReadsPtr     uint64
	WritesPtr    uint64
	Copies       uint64
	Addrs        uint64
	Asserts      uint64
	FreshRet     bool
	FreshIfNil   uint64
	AppendParams []appendParamOp
}

func (z zeroTypeParamFact) isZero() bool {
	return z.Mask == 0 && z.ReadsPtr == 0 && z.WritesPtr == 0 && z.Copies == 0 &&
		z.Addrs == 0 && z.Asserts == 0 && !z.FreshRet && z.FreshIfNil == 0 && len(z.AppendParams) == 0
}

func zeroOpsEqual(a, b zeroTypeParamFact) bool {
	return a.Mask == b.Mask && a.ReadsPtr == b.ReadsPtr && a.WritesPtr == b.WritesPtr &&
		a.Copies == b.Copies && a.Addrs == b.Addrs && a.Asserts == b.Asserts &&
		a.FreshRet == b.FreshRet && a.FreshIfNil == b.FreshIfNil &&
		slices.Equal(a.AppendParams, b.AppendParams)
}

func addAppendParam(list *[]appendParamOp, param int, mask uint64) {
	if mask == 0 {
		return
	}
	for i := range *list {
		if (*list)[i].Param == param {
			(*list)[i].TpMask |= mask
			return
		}
	}
	*list = append(*list, appendParamOp{Param: param, TpMask: mask})
	slices.SortFunc(*list, func(a, b appendParamOp) int {
		return cmp.Compare(a.Param, b.Param)
	})
}

func (*zeroTypeParamFact) AFact() {}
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
	Vars    [][2]string // optional typed binders: [patVar, canonType]
	If      []Assert
	Then    Assert
	Becomes bool
}

// An Invariant is a fact or comparison that always holds for a struct field's
// value, over ‹v›.
type Invariant struct {
	Field string // pkgpath.Type.Field
	A     []Assert
	If    []Atom
}

type pureDef struct {
	method string
	rhs    term   // over recvPH, when cmp is zero and conj/disj are empty
	cmp    Atom   // non-zero when body is a single comparison or !x
	conj   []Atom // non-empty when body is "return a && b ..."
	disj   []Atom // non-empty when body is "return a || b ..."
}

const (
	valuePH = idOpen + "v" + idClose
	keyPH   = idOpen + "k" + idClose
	chanPH  = idOpen + "c" + idClose
	okPH    = idOpen + "ok" + idClose
)

type checker struct {
	pass  *analysis.Pass
	pkg   *types.Package // being read: the one under analysis, or a side package
	info  *types.Info
	files []*ast.File

	contracts        map[string]*Contract
	tokens           map[string]*TokenDecl
	defs             map[string]*Def
	ops              map[string]*TypeOp
	invariants       map[string][]Invariant       // by fieldKey
	structInvariants map[string][]Invariant       // multi-field const invariants by struct typeKey
	zeroUnsafeInv    map[string]bool              // struct typeKeys whose zero value breaks an invariant
	elemInvariants   map[string][]Invariant       // by slice typeKey
	mapInvariants    map[string][]Invariant       // by map typeKey
	varInvariants    map[*types.Var][]Invariant   // by local variable
	loopInvs         map[ast.Stmt][]directive     // //pact:invariant on for/range loops
	noPanicSpans     [][2]token.Pos               // //pact:assume nopanic on statements or blocks
	litDirs          map[*ast.FuncLit][]directive // contract directives attached to a function literal
	litVar           map[*ast.FuncLit]*types.Var  // local variable declared with v := func(...) or var v = func(...)
	zeroUnsafeElem   map[string]bool              // slice typeKeys whose element zero value breaks an invariant
	pure             map[string]bool              // pure method funcKeys
	pureDefs         map[string][]pureDef         // intra-package pure defining equations by receiver typeKey
	pureZero         map[string]term              // constant result of pure method on zero receiver, by funcKey
	rules            *[]Rule
	consts           map[string]bool
	confined         map[string]bool
	owned            map[string]bool
	recovers         map[string]bool
	special          map[string]bool // types with operations or marked fields

	side                 map[string]*types.Package // packages whose contracts apply everywhere
	sidePaths            map[string]bool
	sideDefs             map[string]bool
	sideOps              map[string]bool
	sideConsts           map[string]bool
	sideConfined         map[string]bool
	sideOwned            map[string]bool
	sideInvariants       map[string]bool
	sideStructInvariants map[string]bool
	sideZeroUnsafeInv    map[string]bool
	sideElemInvariants   map[string]bool
	sideZeroUnsafeElem   map[string]bool
	sideMapInvariants    map[string]bool
	distrust             map[string]bool
	workspace            string
	reading              string // the side package being read, or ""

	externs         map[ast.Expr]bool
	body            map[token.Pos]directive // directives inside function bodies
	used            map[token.Pos]bool
	seen            map[errKey]bool
	addrs           map[*types.Var]*types.Var
	inferredNoPanic map[*types.Func]noPanicFact
	inferredNever   map[*types.Func]neverFact
	neverClosed     map[*types.Var]bool
	hiddenStrict    []hiddenStrictMethod
	strictTypes     []types.Type
	strictTypesDone bool
	pkgsCache       map[string]*types.Package
	zeroTypeParams  map[*types.Func]zeroTypeParamFact
	hasAnyNewReq    bool
	newReqCache     map[types.Type]bool
	specialCache    map[types.Type]bool
	auditMode       bool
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

var contractVerbs = []string{"requires", "provides", "always", "borrows", "clears", "reads", "writes", "nopanic", "noreturn", "goexit", "noescape", "never", "confined", "fn", "free", "pure"}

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

func run(pass *analysis.Pass, workspace string, files fs.FS, auditMode bool, eventsFilter string) (any, error) {
	if len(pass.Files) == 0 {
		return nil, nil
	}
	if eventsFilter != "" {
		return nil, dumpEvents(pass, eventsFilter)
	}
	c := &checker{
		pass: pass, pkg: pass.Pkg, info: pass.TypesInfo, files: pass.Files, workspace: workspace, auditMode: auditMode,
		contracts: map[string]*Contract{}, tokens: map[string]*TokenDecl{}, defs: map[string]*Def{}, ops: map[string]*TypeOp{},
		invariants: map[string][]Invariant{}, structInvariants: map[string][]Invariant{}, zeroUnsafeInv: map[string]bool{}, elemInvariants: map[string][]Invariant{}, zeroUnsafeElem: map[string]bool{}, mapInvariants: map[string][]Invariant{}, varInvariants: map[*types.Var][]Invariant{}, loopInvs: map[ast.Stmt][]directive{}, litDirs: map[*ast.FuncLit][]directive{}, litVar: map[*ast.FuncLit]*types.Var{}, pure: map[string]bool{}, pureDefs: map[string][]pureDef{}, pureZero: map[string]term{},
		rules:  new([]Rule),
		consts: map[string]bool{}, confined: map[string]bool{}, owned: map[string]bool{}, recovers: map[string]bool{}, special: map[string]bool{},
		side: map[string]*types.Package{}, sidePaths: map[string]bool{},
		sideDefs: map[string]bool{}, sideOps: map[string]bool{}, sideConsts: map[string]bool{}, sideConfined: map[string]bool{}, sideOwned: map[string]bool{},
		sideInvariants: map[string]bool{}, sideStructInvariants: map[string]bool{}, sideZeroUnsafeInv: map[string]bool{}, sideElemInvariants: map[string]bool{}, sideZeroUnsafeElem: map[string]bool{}, sideMapInvariants: map[string]bool{},
		distrust: map[string]bool{},
		externs:  map[ast.Expr]bool{}, body: map[token.Pos]directive{}, used: map[token.Pos]bool{}, seen: map[errKey]bool{},
		addrs: map[*types.Var]*types.Var{}, inferredNoPanic: map[*types.Func]noPanicFact{}, inferredNever: map[*types.Func]neverFact{}, neverClosed: map[*types.Var]bool{},
		zeroTypeParams: map[*types.Func]zeroTypeParamFact{}, newReqCache: map[types.Type]bool{}, specialCache: map[types.Type]bool{},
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
			if c.contracts[k].has("pure") {
				c.pure[k] = true
			}
		}
		merge(c, at, "declarations", c.tokens, e.Tokens, tokenDeclEqual)
		merge(c, at, "definitions", c.defs, e.Defs, defEqual)
		merge(c, at, "type rules", c.ops, e.Ops, typeOpEqual)
		for _, inv := range e.Invariants {
			c.addInvariant(inv)
		}
		for _, inv := range e.StructInvariants {
			c.addStructInvariant(inv)
		}
		for _, inv := range e.ElemInvariants {
			c.addElemInvariant(inv)
		}
		for _, inv := range e.MapInvariants {
			c.addMapInvariant(inv)
		}
		for _, pz := range e.PureZero {
			c.pureZero[pz.Key] = pz.V
		}
		for _, r := range e.Rules {
			c.addRule(r)
		}
		for _, l := range []struct {
			from []string
			to   map[string]bool
		}{{e.Consts, c.consts}, {e.Confined, c.confined}, {e.Owned, c.owned}, {e.Recovers, c.recovers}, {e.ZeroUnsafeInv, c.zeroUnsafeInv}, {e.ZeroUnsafeElem, c.zeroUnsafeElem}} {
			for _, s := range l.from {
				l.to[s] = true
			}
		}
		for _, hs := range e.HiddenStrict {
			if !slices.Contains(c.hiddenStrict, hs) {
				c.hiddenStrict = append(c.hiddenStrict, hs)
			}
		}
	}
	decls := c.collect()
	if !c.auditMode {
		c.analyzePure(decls)
	}
	c.computeZeroUnsafeInvariants()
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
			if !out.has("pure") {
				delete(c.pure, k)
			}
		}
	}
	markSpecial := func(k string) {
		c.special[k] = true
		if i := strings.IndexByte(k, '$'); i > 0 {
			c.special[k[:i]] = true
		}
	}
	for k := range c.owned {
		markSpecial(k)
	}
	for k := range c.consts {
		markSpecial(k[:strings.LastIndex(k, ".")])
	}
	for k := range c.confined {
		markSpecial(k[:strings.LastIndex(k, ".")])
	}
	for k := range c.invariants {
		markSpecial(k[:strings.LastIndex(k, ".")])
	}
	for k := range c.structInvariants {
		markSpecial(k)
	}
	for k := range c.elemInvariants {
		markSpecial(k)
	}
	for k := range c.mapInvariants {
		markSpecial(k)
	}
	if len(c.zeroUnsafeInv) > 0 {
		c.hasAnyNewReq = true
	}
	for k, op := range c.ops {
		markSpecial(k[:strings.Index(k, "#")])
		if strings.HasSuffix(k, "#new") && hasReqClause(op) {
			c.hasAnyNewReq = true
		}
	}
	if c.auditMode {
		c.audit()
		return nil, nil
	}
	c.inferNeverClosed()
	c.inferZeroTypeParams()
	needLocalBodies := len(c.special) > 0 || c.anyDirective() || c.anyContract()
	c.inferNever(decls, needLocalBodies)
	c.inferNoPanic(decls, needLocalBodies)
	c.conversions()
	if !needLocalBodies {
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

func stripDots(s string, n int) string {
	for range n {
		i := strings.LastIndexByte(s, '.')
		if i <= 0 {
			return ""
		}
		s = s[:i]
	}
	return s
}

func keyInReach(k string, reach map[string]bool, dots int) bool {
	if reach == nil || strings.HasPrefix(k, ".") {
		return true
	}
	return reach[stripDots(k, dots)]
}

func funcKeyInReach(k string, reach map[string]bool) bool {
	if reach == nil || strings.HasPrefix(k, ".") {
		return true
	}
	return reach[stripDots(k, 1)] || reach[stripDots(k, 2)]
}

func (c *checker) reachableExportPkgs() map[string]bool {
	if c.workspace != "" && c.pkg.Path() == c.workspace {
		return nil // workspace contract packages export everything they annotate
	}
	reach := map[string]bool{c.pkg.Path(): true}
	addPkg := func(p string) bool {
		if p == "" || c.sidePaths[p] || reach[p] {
			return false
		}
		reach[p] = true
		return true
	}
	seenTypes := map[types.Type]bool{}
	var walkType func(t types.Type)
	walkType = func(t types.Type) {
		if t == nil || seenTypes[t] {
			return
		}
		seenTypes[t] = true
		switch u := t.(type) {
		case *types.Alias:
			if o := u.Obj(); o != nil && o.Pkg() != nil {
				addPkg(o.Pkg().Path())
			}
			for ta := range u.TypeArgs().Types() {
				walkType(ta)
			}
			if orig := u.Origin(); orig != u {
				walkType(orig)
			} else {
				walkType(u.Rhs())
			}
		case *types.Named:
			if o := u.Obj(); o != nil && o.Pkg() != nil {
				addPkg(o.Pkg().Path())
			}
			for ta := range u.TypeArgs().Types() {
				walkType(ta)
			}
			if orig := u.Origin(); orig != u {
				walkType(orig)
			} else {
				for tp := range u.TypeParams().TypeParams() {
					walkType(tp.Constraint())
				}
				for m := range u.Methods() {
					walkType(m.Type())
				}
				walkType(u.Underlying())
			}
		case *types.Pointer:
			walkType(u.Elem())
		case *types.Slice:
			walkType(u.Elem())
		case *types.Array:
			walkType(u.Elem())
		case *types.Map:
			walkType(u.Key())
			walkType(u.Elem())
		case *types.Chan:
			walkType(u.Elem())
		case *types.Struct:
			for f := range u.Fields() {
				walkType(f.Type())
			}
		case *types.Interface:
			for m := range u.Methods() {
				walkType(m.Type())
			}
			for e := range u.EmbeddedTypes() {
				walkType(e)
			}
		case *types.Signature:
			if u.Recv() != nil {
				walkType(u.Recv().Type())
			}
			for tp := range u.TypeParams().TypeParams() {
				walkType(tp.Constraint())
			}
			for p := range u.Params().Variables() {
				walkType(p.Type())
			}
			for r := range u.Results().Variables() {
				walkType(r.Type())
			}
		case *types.Tuple:
			for v := range u.Variables() {
				walkType(v.Type())
			}
		case *types.Union:
			for term := range u.Terms() {
				walkType(term.Type())
			}
		case *types.TypeParam:
			walkType(u.Constraint())
		}
	}
	scope := c.pkg.Scope()
	for _, name := range scope.Names() {
		obj := scope.Lookup(name)
		if obj != nil && obj.Exported() {
			walkType(obj.Type())
		}
	}

	addCanonTypePkgs := func(ct string) bool {
		changed := false
		start := -1
		flush := func(end int) {
			if start < 0 {
				return
			}
			tok := ct[start:end]
			start = -1
			if !strings.HasPrefix(tok, ".") && strings.ContainsRune(tok, '.') {
				if addPkg(stripDots(tok, 1)) {
					changed = true
				}
			}
		}
		for i := 0; i < len(ct); i++ {
			switch ct[i] {
			case ' ', '\t', '*', '[', ']', '(', ')', ',', ';', '{', '}', '<', '-':
				flush(i)
			default:
				if start < 0 {
					start = i
				}
			}
		}
		flush(len(ct))
		return changed
	}
	var addAssertPkgs func(a Assert) bool
	addAssertPkgs = func(a Assert) bool {
		changed := false
		if a.Token != "" {
			if addPkg(stripDots(strings.TrimPrefix(a.Token, readPrefix), 1)) {
				changed = true
			}
		}
		if a.Place != "" {
			if addPkg(stripDots(a.Place, 2)) {
				changed = true
			}
		}
		for _, o := range a.Or {
			if addAssertPkgs(o) {
				changed = true
			}
		}
		return changed
	}
	addClausesPkgs := func(cls []Clause) bool {
		changed := false
		for _, cl := range cls {
			if c.sidePaths[cl.From] {
				continue
			}
			for _, a := range cl.A {
				if addAssertPkgs(a) {
					changed = true
				}
			}
		}
		return changed
	}
	canonTypeInReach := func(ct string) bool {
		start := -1
		check := func(end int) bool {
			if start < 0 {
				return false
			}
			tok := ct[start:end]
			start = -1
			return !strings.HasPrefix(tok, ".") && strings.ContainsRune(tok, '.') && reach[stripDots(tok, 1)]
		}
		for i := 0; i < len(ct); i++ {
			switch ct[i] {
			case ' ', '\t', '*', '[', ']', '(', ')', ',', ';', '{', '}', '<', '-':
				if check(i) {
					return true
				}
			default:
				if start < 0 {
					start = i
				}
			}
		}
		return check(len(ct))
	}
	ruleInReach := func(r Rule) bool {
		if r.Then.Token != "" && reach[stripDots(strings.TrimPrefix(r.Then.Token, readPrefix), 1)] {
			return true
		}
		for _, v := range r.Vars {
			if v[1] != "" && canonTypeInReach(v[1]) {
				return true
			}
		}
		for _, a := range r.If {
			if a.Token != "" && reach[stripDots(strings.TrimPrefix(a.Token, readPrefix), 1)] {
				return true
			}
		}
		return false
	}

	changed := true
	for changed {
		changed = false
		for k, ct := range c.contracts {
			local := slices.ContainsFunc(ct.Clauses, func(cl Clause) bool { return cl.From == c.pkg.Path() })
			if !local && !funcKeyInReach(k, reach) {
				continue
			}
			if addClausesPkgs(ct.Clauses) {
				changed = true
			}
			for _, fn := range ct.Fns {
				if addClausesPkgs(fn.C[0].Clauses) {
					changed = true
				}
			}
		}
		for k, td := range c.tokens {
			if !keyInReach(k, reach, 1) {
				continue
			}
			for _, p := range td.Params {
				if addCanonTypePkgs(p) {
					changed = true
				}
			}
		}
		for k, d := range c.defs {
			if c.sideDefs[k] || !keyInReach(d.Field, reach, 2) {
				continue
			}
			if addPkg(stripDots(strings.TrimPrefix(d.Token, readPrefix), 1)) {
				changed = true
			}
			for _, a := range d.A {
				if addAssertPkgs(a) {
					changed = true
				}
			}
		}
		for k, op := range c.ops {
			if c.sideOps[k] {
				continue
			}
			tk := k[:strings.IndexByte(k, '#')]
			if !keyInReach(tk, reach, 1) {
				continue
			}
			if addClausesPkgs(op.Clauses) {
				changed = true
			}
		}
		for k, invs := range c.invariants {
			if c.sideInvariants[k] || !keyInReach(k, reach, 2) {
				continue
			}
			for _, inv := range invs {
				for _, a := range inv.A {
					if addAssertPkgs(a) {
						changed = true
					}
				}
			}
		}
		for _, m := range []struct {
			invs map[string][]Invariant
			side map[string]bool
		}{
			{c.structInvariants, c.sideStructInvariants},
			{c.elemInvariants, c.sideElemInvariants},
			{c.mapInvariants, c.sideMapInvariants},
		} {
			for k, invs := range m.invs {
				if m.side[k] || !keyInReach(k, reach, 1) {
					continue
				}
				for _, inv := range invs {
					for _, a := range inv.A {
						if addAssertPkgs(a) {
							changed = true
						}
					}
				}
			}
		}
		for _, r := range *c.rules {
			if !ruleInReach(r) {
				continue
			}
			if addAssertPkgs(r.Then) {
				changed = true
			}
			for _, a := range r.If {
				if addAssertPkgs(a) {
					changed = true
				}
			}
			for _, v := range r.Vars {
				if v[1] != "" && addCanonTypePkgs(v[1]) {
					changed = true
				}
			}
		}
	}
	return reach
}

// export publishes what importers should see.
func (c *checker) export() {
	reach := c.reachableExportPkgs()
	e := &exports{}
	for _, k := range slices.Sorted(maps.Keys(c.recovers)) {
		if funcKeyInReach(k, reach) {
			e.Recovers = append(e.Recovers, k)
		}
	}
	for _, k := range slices.Sorted(maps.Keys(c.consts)) {
		if !c.sideConsts[k] && keyInReach(k, reach, 2) {
			e.Consts = append(e.Consts, k)
		}
	}
	for _, k := range slices.Sorted(maps.Keys(c.confined)) {
		if !c.sideConfined[k] && keyInReach(k, reach, 2) {
			e.Confined = append(e.Confined, k)
		}
	}
	for _, k := range slices.Sorted(maps.Keys(c.owned)) {
		if !c.sideOwned[k] && keyInReach(k, reach, 1) {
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
		if len(x.V.Clauses) == 0 && len(x.V.Fns) == 0 {
			continue
		}
		local := slices.ContainsFunc(x.V.Clauses, func(cl Clause) bool { return cl.From == c.pkg.Path() })
		if local || funcKeyInReach(x.Key, reach) {
			e.Contracts = append(e.Contracts, x)
		}
	}
	for _, x := range sorted(c.tokens) {
		if !fromSide(x.Key) && keyInReach(x.Key, reach, 1) {
			e.Tokens = append(e.Tokens, x)
		}
	}
	for _, x := range sorted(c.defs) {
		if !c.sideDefs[x.Key] && keyInReach(x.V.Field, reach, 2) {
			e.Defs = append(e.Defs, x)
		}
	}
	for _, x := range sorted(c.ops) {
		tk := x.Key[:strings.IndexByte(x.Key, '#')]
		if !c.sideOps[x.Key] && keyInReach(tk, reach, 1) {
			e.Ops = append(e.Ops, x)
		}
	}
	for _, k := range slices.Sorted(maps.Keys(c.invariants)) {
		if c.sideInvariants[k] || !keyInReach(k, reach, 2) {
			continue
		}
		invs := slices.Clone(c.invariants[k])
		slices.SortFunc(invs, func(a, b Invariant) int {
			return strings.Compare(invariantKey(a), invariantKey(b))
		})
		e.Invariants = append(e.Invariants, invs...)
	}
	for _, k := range slices.Sorted(maps.Keys(c.structInvariants)) {
		if c.sideStructInvariants[k] || !keyInReach(k, reach, 1) {
			continue
		}
		invs := slices.Clone(c.structInvariants[k])
		slices.SortFunc(invs, func(a, b Invariant) int {
			return strings.Compare(invariantKey(a), invariantKey(b))
		})
		e.StructInvariants = append(e.StructInvariants, invs...)
	}
	for _, k := range slices.Sorted(maps.Keys(c.zeroUnsafeInv)) {
		if !c.sideZeroUnsafeInv[k] && keyInReach(k, reach, 1) {
			e.ZeroUnsafeInv = append(e.ZeroUnsafeInv, k)
		}
	}
	for _, k := range slices.Sorted(maps.Keys(c.elemInvariants)) {
		if c.sideElemInvariants[k] || !keyInReach(k, reach, 1) {
			continue
		}
		invs := slices.Clone(c.elemInvariants[k])
		slices.SortFunc(invs, func(a, b Invariant) int {
			return strings.Compare(invariantKey(a), invariantKey(b))
		})
		e.ElemInvariants = append(e.ElemInvariants, invs...)
	}
	for _, k := range slices.Sorted(maps.Keys(c.zeroUnsafeElem)) {
		if !c.sideZeroUnsafeElem[k] && keyInReach(k, reach, 1) {
			e.ZeroUnsafeElem = append(e.ZeroUnsafeElem, k)
		}
	}
	for _, k := range slices.Sorted(maps.Keys(c.mapInvariants)) {
		if c.sideMapInvariants[k] || !keyInReach(k, reach, 1) {
			continue
		}
		invs := slices.Clone(c.mapInvariants[k])
		slices.SortFunc(invs, func(a, b Invariant) int {
			return strings.Compare(invariantKey(a), invariantKey(b))
		})
		e.MapInvariants = append(e.MapInvariants, invs...)
	}
	for _, k := range slices.Sorted(maps.Keys(c.pureZero)) {
		if keyInReach(k, reach, 2) {
			e.PureZero = append(e.PureZero, named[string]{Key: k, V: c.pureZero[k]})
		}
	}
	ruleInReach := func(r Rule) bool {
		if reach == nil {
			return true
		}
		if r.Then.Token != "" && reach[stripDots(strings.TrimPrefix(r.Then.Token, readPrefix), 1)] {
			return true
		}
		for _, v := range r.Vars {
			if v[1] != "" {
				start := -1
				for i := 0; i <= len(v[1]); i++ {
					delim := i == len(v[1])
					if !delim {
						switch v[1][i] {
						case ' ', '\t', '*', '[', ']', '(', ')', ',', ';', '{', '}', '<', '-':
							delim = true
						}
					}
					if delim {
						if start >= 0 {
							tok := v[1][start:i]
							start = -1
							if !strings.HasPrefix(tok, ".") && strings.ContainsRune(tok, '.') && reach[stripDots(tok, 1)] {
								return true
							}
						}
					} else if start < 0 {
						start = i
					}
				}
			}
		}
		for _, a := range r.If {
			if a.Token != "" && reach[stripDots(strings.TrimPrefix(a.Token, readPrefix), 1)] {
				return true
			}
		}
		return false
	}
	for _, r := range *c.rules {
		if !fromSide(strings.TrimPrefix(r.Then.Token, readPrefix)) && ruleInReach(r) {
			e.Rules = append(e.Rules, r)
		}
	}
	e.HiddenStrict = append(e.HiddenStrict, c.hiddenStrict...)
	e.HiddenStrict = append(e.HiddenStrict, c.localHiddenStrict()...)
	slices.SortFunc(e.HiddenStrict, func(a, b hiddenStrictMethod) int {
		if r := strings.Compare(a.FuncKey, b.FuncKey); r != 0 {
			return r
		}
		if r := strings.Compare(a.Type, b.Type); r != 0 {
			return r
		}
		if r := strings.Compare(a.Method, b.Method); r != 0 {
			return r
		}
		return strings.Compare(a.Sig, b.Sig)
	})
	e.HiddenStrict = slices.Compact(e.HiddenStrict)
	if len(e.HiddenStrict) > 0 {
		haveContract := map[string]bool{}
		for _, x := range e.Contracts {
			haveContract[x.Key] = true
		}
		for _, hs := range e.HiddenStrict {
			if hs.FuncKey != "" && !haveContract[hs.FuncKey] {
				if ct := c.contracts[hs.FuncKey]; ct != nil {
					fc := filterContract(*ct)
					if len(fc.Clauses) > 0 || len(fc.Fns) > 0 {
						e.Contracts = append(e.Contracts, named[Contract]{Key: hs.FuncKey, V: fc})
						haveContract[hs.FuncKey] = true
					}
				}
			}
		}
		slices.SortFunc(e.Contracts, func(a, b named[Contract]) int {
			return strings.Compare(a.Key, b.Key)
		})
	}
	if len(e.Contracts) == 0 && len(e.Tokens) == 0 && len(e.Defs) == 0 && len(e.Ops) == 0 &&
		len(e.Invariants) == 0 && len(e.StructInvariants) == 0 && len(e.ZeroUnsafeInv) == 0 &&
		len(e.ElemInvariants) == 0 && len(e.ZeroUnsafeElem) == 0 && len(e.MapInvariants) == 0 && len(e.PureZero) == 0 &&
		len(e.Rules) == 0 && len(e.Consts) == 0 && len(e.Confined) == 0 && len(e.Owned) == 0 && len(e.Recovers) == 0 &&
		len(e.HiddenStrict) == 0 {
		return
	}
	c.pass.ExportPackageFact(e)
}

func methodSigKey(sig *types.Signature) string {
	var b strings.Builder
	b.WriteString("func(")
	for i := range sig.Params().Len() {
		if i > 0 {
			b.WriteByte(',')
		}
		if sig.Variadic() && i == sig.Params().Len()-1 {
			if sl, ok := sig.Params().At(i).Type().(*types.Slice); ok {
				b.WriteString("...")
				b.WriteString(canonType(sl.Elem()))
				continue
			}
		}
		b.WriteString(canonType(sig.Params().At(i).Type()))
	}
	b.WriteString(")->(")
	for i := range sig.Results().Len() {
		if i > 0 {
			b.WriteByte(',')
		}
		b.WriteString(canonType(sig.Results().At(i).Type()))
	}
	b.WriteByte(')')
	return b.String()
}

func (c *checker) localHiddenStrict() []hiddenStrictMethod {
	if len(c.contracts) == 0 && len(c.defs) == 0 {
		return nil
	}
	// Collect concrete named types (exported, unexported, or instantiated
	// generics) converted to an interface in this package.
	escaped := map[string]types.Type{}
	noteIfaceConv := func(to, from types.Type) {
		if to == nil || from == nil || !types.IsInterface(to) {
			return
		}
		if _, ok := types.Unalias(to).(*types.TypeParam); ok {
			return
		}
		if types.IsInterface(from) {
			return
		}
		n := namedOf(from)
		if n == nil || n.Obj().Pkg() == nil {
			return
		}
		if _, isIface := n.Underlying().(*types.Interface); isIface {
			return
		}
		key := canonType(from)
		if _, ok := escaped[key]; !ok {
			escaped[key] = from
		}
	}
	finder := satisfy.Finder{Result: map[satisfy.Constraint]bool{}}
	finder.Find(c.info, c.pass.Files)
	for con := range finder.Result {
		noteIfaceConv(con.LHS, con.RHS)
	}
	for _, file := range c.pass.Files {
		ast.Inspect(file, func(n ast.Node) bool {
			if n == nil {
				return false
			}
			switch n := n.(type) {
			case *ast.FuncDecl:
				if fn, ok := c.info.Defs[n.Name].(*types.Func); ok && n.Body != nil {
					ast.Inspect(n.Body, func(m ast.Node) bool {
						if _, isLit := m.(*ast.FuncLit); isLit {
							return false
						}
						if ret, ok := m.(*ast.ReturnStmt); ok {
							res := fn.Signature().Results()
							if len(ret.Results) == res.Len() {
								for i, r := range ret.Results {
									noteIfaceConv(res.At(i).Type(), c.info.TypeOf(r))
								}
							}
						}
						return true
					})
				}
			case *ast.FuncLit:
				if lsig, ok := c.info.TypeOf(n).(*types.Signature); ok {
					ast.Inspect(n.Body, func(m ast.Node) bool {
						if m != n.Body {
							if _, isLit := m.(*ast.FuncLit); isLit {
								return false
							}
						}
						if ret, ok := m.(*ast.ReturnStmt); ok {
							res := lsig.Results()
							if len(ret.Results) == res.Len() {
								for i, r := range ret.Results {
									noteIfaceConv(res.At(i).Type(), c.info.TypeOf(r))
								}
							}
						}
						return true
					})
				}
			case *ast.AssignStmt:
				if len(n.Lhs) == len(n.Rhs) {
					for i := range n.Lhs {
						noteIfaceConv(c.info.TypeOf(n.Lhs[i]), c.info.TypeOf(n.Rhs[i]))
					}
				}
			case *ast.ValueSpec:
				if n.Type != nil {
					to := c.info.TypeOf(n.Type)
					for _, r := range n.Values {
						noteIfaceConv(to, c.info.TypeOf(r))
					}
				}
			case *ast.CallExpr:
				if tv := c.info.Types[n.Fun]; tv.IsType() && len(n.Args) == 1 {
					noteIfaceConv(tv.Type, c.info.TypeOf(n.Args[0]))
				} else if sig, ok := under(c.info.TypeOf(n.Fun)).(*types.Signature); ok && (len(n.Args) != 1 || !isTuple(c.info, n.Args[0])) {
					nParams := sig.Params().Len()
					for i, a := range n.Args {
						pi := i
						var pt types.Type
						if sig.Variadic() && pi >= nParams-1 && nParams > 0 {
							if sl, ok := sig.Params().At(nParams - 1).Type().(*types.Slice); ok && !n.Ellipsis.IsValid() {
								pt = sl.Elem()
							} else {
								pt = sig.Params().At(nParams - 1).Type()
							}
						} else if pi < nParams {
							pt = sig.Params().At(pi).Type()
						}
						noteIfaceConv(pt, c.info.TypeOf(a))
					}
				}
			case *ast.SendStmt:
				if ch, ok := under(c.info.TypeOf(n.Chan)).(*types.Chan); ok {
					noteIfaceConv(ch.Elem(), c.info.TypeOf(n.Value))
				}
			case *ast.CompositeLit:
				u := under(c.info.TypeOf(n))
				if p, ok := u.(*types.Pointer); ok {
					u = under(p.Elem())
				}
				switch u := u.(type) {
				case *types.Slice:
					for _, el := range n.Elts {
						if kv, ok := el.(*ast.KeyValueExpr); ok {
							el = kv.Value
						}
						noteIfaceConv(u.Elem(), c.info.TypeOf(el))
					}
				case *types.Array:
					for _, el := range n.Elts {
						if kv, ok := el.(*ast.KeyValueExpr); ok {
							el = kv.Value
						}
						noteIfaceConv(u.Elem(), c.info.TypeOf(el))
					}
				case *types.Map:
					for _, el := range n.Elts {
						if kv, ok := el.(*ast.KeyValueExpr); ok {
							noteIfaceConv(u.Key(), c.info.TypeOf(kv.Key))
							noteIfaceConv(u.Elem(), c.info.TypeOf(kv.Value))
						}
					}
				case *types.Struct:
					for i, el := range n.Elts {
						if kv, ok := el.(*ast.KeyValueExpr); ok {
							if id, ok := kv.Key.(*ast.Ident); ok {
								for fi := range u.NumFields() {
									if u.Field(fi).Name() == id.Name {
										noteIfaceConv(u.Field(fi).Type(), c.info.TypeOf(kv.Value))
										break
									}
								}
							}
						} else if i < u.NumFields() {
							noteIfaceConv(u.Field(i).Type(), c.info.TypeOf(el))
						}
					}
				}
			}
			return true
		})
	}
	if len(escaped) == 0 {
		return nil
	}
	var out []hiddenStrictMethod
	for _, typeStr := range slices.Sorted(maps.Keys(escaped)) {
		cand := escaped[typeStr]
		n := namedOf(cand)
		if n == nil || n.Obj().Pkg() == nil {
			continue
		}
		pkgPath := n.Obj().Pkg().Path()
		typeName := n.Obj().Name()
		isGeneric := n.Origin().TypeParams().Len() > 0
		ms := types.NewMethodSet(cand)
		for sel := range ms.Methods() {
			cm, ok := sel.Obj().(*types.Func)
			if !ok || !ast.IsExported(cm.Name()) {
				continue
			}
			sig := methodSigKey(cm.Signature())
			hiddenField := ""
			idx := sel.Index()
			for k := 1; k < len(idx); k++ {
				if field := embedded(cand, idx[:k]); len(c.defsOf(field)) > 0 {
					hiddenField = field[strings.LastIndex(field, ".")+1:]
					break
				}
			}
			if hiddenField != "" {
				out = append(out, hiddenStrictMethod{
					FuncKey:     funcKey(cm),
					PkgPath:     pkgPath,
					TypeName:    typeName,
					Generic:     isGeneric,
					Type:        typeStr,
					Method:      cm.Name(),
					Sig:         sig,
					HiddenField: hiddenField,
				})
				continue
			}
			if why := c.refines(c.effectiveMethodContract(cm), nil); why != "" {
				out = append(out, hiddenStrictMethod{
					FuncKey:  funcKey(cm),
					PkgPath:  pkgPath,
					TypeName: typeName,
					Generic:  isGeneric,
					Type:     typeStr,
					Method:   cm.Name(),
					Sig:      sig,
					Why:      why,
				})
			}
		}
	}
	return out
}

func (c *checker) addInvariant(inv Invariant) {
	if !slices.ContainsFunc(c.invariants[inv.Field], func(o Invariant) bool { return invariantEqual(o, inv) }) {
		c.invariants[inv.Field] = append(c.invariants[inv.Field], inv)
	}
}

func (c *checker) addStructInvariant(inv Invariant) {
	if !slices.ContainsFunc(c.structInvariants[inv.Field], func(o Invariant) bool { return invariantEqual(o, inv) }) {
		c.structInvariants[inv.Field] = append(c.structInvariants[inv.Field], inv)
	}
}

func (c *checker) addElemInvariant(inv Invariant) {
	if !slices.ContainsFunc(c.elemInvariants[inv.Field], func(o Invariant) bool { return invariantEqual(o, inv) }) {
		c.elemInvariants[inv.Field] = append(c.elemInvariants[inv.Field], inv)
	}
}

func (c *checker) addMapInvariant(inv Invariant) {
	if !slices.ContainsFunc(c.mapInvariants[inv.Field], func(o Invariant) bool { return invariantEqual(o, inv) }) {
		c.mapInvariants[inv.Field] = append(c.mapInvariants[inv.Field], inv)
	}
}

func (c *checker) isPure(fn *types.Func) bool {
	if fn == nil {
		return false
	}
	k := funcKey(fn)
	if k == "" {
		return false
	}
	return c.pure[k]
}

func (c *checker) addRule(r Rule) {
	if !slices.ContainsFunc(*c.rules, func(o Rule) bool { return ruleEqual(o, r) }) {
		*c.rules = append(*c.rules, r)
	}
}

// hasSpecObligation reports whether ct, if attached to an interface method,
// imposes a non-assumed obligation that refines(nil, ct) could reject.
func (c *checker) hasSpecObligation(ct *Contract) bool {
	if ct == nil {
		return false
	}
	for _, cl := range ct.Clauses {
		if cl.Assumed {
			continue
		}
		if slices.ContainsFunc(cl.A, func(a Assert) bool { return c.abstract(a.Token) }) {
			continue
		}
		switch cl.Verb {
		case "nopanic", "goexit", "never", "provides", "always":
			return true
		case "requires":
			if slices.ContainsFunc(cl.A, c.hasMust) {
				return true
			}
		}
	}
	return false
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
		case "requires", "borrows", "clears", "confined":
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

func (c *checker) inferredNoPanicInfo(fn *types.Func) (noPanicFact, bool) {
	if fn == nil {
		return noPanicFact{}, false
	}
	orig := fn.Origin()
	if orig.Pkg() == c.pkg {
		info, ok := c.inferredNoPanic[orig]
		return info, ok
	}
	var fact noPanicFact
	if c.pass.ImportObjectFact(orig, &fact) {
		return fact, true
	}
	return noPanicFact{}, false
}

func (c *checker) inferredNeverInfo(fn *types.Func) (neverFact, bool) {
	if fn == nil {
		return neverFact{}, false
	}
	orig := fn.Origin()
	if orig == nil {
		orig = fn
	}
	if orig.Pkg() == c.pkg {
		info, ok := c.inferredNever[orig]
		return info, ok
	}
	var fact neverFact
	if c.pass.ImportObjectFact(orig, &fact) {
		return fact, true
	}
	return neverFact{}, false
}

func (c *checker) funcNever(fn *types.Func, ct *Contract, param int, op string) bool {
	if ct != nil && ct.never(param, op) {
		return true
	}
	if fn == nil {
		return false
	}
	bit := neverOpBit(op)
	if bit == 0 {
		return false
	}
	info, ok := c.inferredNeverInfo(fn)
	if !ok {
		return false
	}
	slot := param + 1
	return slot >= 0 && slot < len(info.Ops) && info.Ops[slot]&bit != 0
}

func (c *checker) funcNoEscape(fn *types.Func, ct *Contract, param int) bool {
	return c.funcNever(fn, ct, param, "store") &&
		c.funcNever(fn, ct, param, "go") &&
		c.funcNever(fn, ct, param, "return")
}

func (c *checker) effectiveContract(fn *types.Func) *Contract {
	ct := c.contract(fn)
	info, ok := c.inferredNoPanicInfo(fn)
	addNoPanic := ok && info.NonNil == 0 && info.FnNoPanic == 0 && len(info.MinLen) == 0 && !ct.has("nopanic")
	ninfo, nok := c.inferredNeverInfo(fn)
	hasNewNever := false
	if nok {
		for slot, bits := range ninfo.Ops {
			if bits == 0 {
				continue
			}
			for _, op := range []string{"store", "return", "go", "write", "addr", "copy"} {
				if bits&neverOpBit(op) != 0 && !ct.never(slot-1, op) {
					hasNewNever = true
					break
				}
			}
			if hasNewNever {
				break
			}
		}
	}
	if !addNoPanic && !hasNewNever {
		return ct
	}
	var out Contract
	if ct != nil {
		out = *ct
		out.Clauses = slices.Clone(ct.Clauses)
	}
	from := ""
	if p := fn.Origin().Pkg(); p != nil {
		from = p.Path()
	}
	if addNoPanic {
		out.Clauses = append(out.Clauses, Clause{Verb: "nopanic", From: from})
	}
	if hasNewNever {
		for slot, bits := range ninfo.Ops {
			if bits == 0 {
				continue
			}
			for _, op := range []string{"store", "return", "go", "write", "addr", "copy"} {
				if bits&neverOpBit(op) != 0 && !ct.never(slot-1, op) {
					out.Clauses = append(out.Clauses, Clause{Verb: "never", Param: slot - 1, Op: op, From: from})
				}
			}
		}
	}
	return &out
}

func nilableForNoPanic(t types.Type) bool {
	switch under(t).(type) {
	case *types.Pointer, *types.Map, *types.Interface, *types.Signature:
		return true
	}
	return false
}

func hasLenForNoPanic(t types.Type) bool {
	switch u := under(t).(type) {
	case *types.Slice:
		return true
	case *types.Basic:
		return u.Kind() == types.String
	}
	return false
}

func canBeNil(t types.Type) bool {
	switch under(t).(type) {
	case *types.Pointer, *types.Interface, *types.Slice, *types.Map, *types.Chan, *types.Signature:
		return true
	}
	return false
}

func hasTrackedResult(sig *types.Signature) bool {
	for i := range sig.Results().Len() {
		t := sig.Results().At(i).Type()
		if b, ok := under(t).(*types.Basic); ok && b.Info()&types.IsInteger != 0 {
			return true
		}
		if i < 64 && canBeNil(t) {
			return true
		}
	}
	return false
}

func nilableMask(sig *types.Signature) uint64 {
	var mask uint64
	if r := sig.Recv(); r != nil && nilableForNoPanic(r.Type()) {
		mask |= 1
	}
	for i := range min(sig.Params().Len(), 63) {
		if nilableForNoPanic(sig.Params().At(i).Type()) {
			mask |= 1 << (i + 1)
		}
	}
	return mask
}

func fnParamMask(sig *types.Signature) uint64 {
	var mask uint64
	if r := sig.Recv(); r != nil {
		if _, ok := under(r.Type()).(*types.Signature); ok {
			mask |= 1
		}
	}
	for i := range min(sig.Params().Len(), 63) {
		if _, ok := under(sig.Params().At(i).Type()).(*types.Signature); ok {
			mask |= 1 << (i + 1)
		}
	}
	return mask
}

func mergeMinLen(cur []minLenReq, extra map[int]int64) []minLenReq {
	if len(extra) == 0 {
		return cur
	}
	m := make(map[int]int64, len(cur)+len(extra))
	for _, r := range cur {
		m[r.Slot] = r.Min
	}
	for slot, v := range extra {
		if v > m[slot] {
			m[slot] = v
		}
	}
	out := make([]minLenReq, 0, len(m))
	for _, slot := range slices.Sorted(maps.Keys(m)) {
		if m[slot] > 0 {
			out = append(out, minLenReq{Slot: slot, Min: m[slot]})
		}
	}
	return out
}

func minLenEqual(a, b []minLenReq) bool {
	return slices.Equal(a, b)
}

// inferNeverClosed finds unexported channel struct fields and package-level
// variables declared in this package that can never hold a closed channel:
// every write is make(...) or nil, their address is never taken, they do not
// escape via aliases/calls/returns/struct conversions, and close is never
// called on them.
func (c *checker) inferNeverClosed() {
	cand := map[*types.Var]bool{}
	fieldOwner := map[*types.Var]*types.Struct{}
	for _, obj := range c.info.Defs {
		switch o := obj.(type) {
		case *types.TypeName:
			if st, ok := o.Type().Underlying().(*types.Struct); ok && o.Pkg() == c.pkg {
				for i := range st.NumFields() {
					fv := st.Field(i)
					if !fv.Exported() {
						if _, ok := fv.Type().Underlying().(*types.Chan); ok {
							cand[fv] = true
							fieldOwner[fv] = st
						}
					}
				}
			}
		case *types.Var:
			if !o.Exported() && o.Pkg() == c.pkg && !o.IsField() && o.Parent() == c.pkg.Scope() {
				if _, ok := o.Type().Underlying().(*types.Chan); ok {
					cand[o] = true
				}
			}
		}
	}
	if len(cand) == 0 {
		return
	}

	isMakeOrNil := func(e ast.Expr) bool {
		e = ast.Unparen(e)
		if c.info.Types[e].IsNil() {
			return true
		}
		call, ok := e.(*ast.CallExpr)
		if !ok {
			return false
		}
		b, ok := typeutil.Callee(c.info, call).(*types.Builtin)
		return ok && b.Name() == "make"
	}

	var dropStructFields func(t types.Type, seen map[types.Type]bool)
	dropStructFields = func(t types.Type, seen map[types.Type]bool) {
		if t == nil || seen[t] {
			return
		}
		seen[t] = true
		if p, ok := under(t).(*types.Pointer); ok {
			t = p.Elem()
		}
		st, ok := under(t).(*types.Struct)
		if !ok {
			return
		}
		for i := range st.NumFields() {
			fv := st.Field(i)
			delete(cand, fv)
			dropStructFields(fv.Type(), seen)
		}
	}

	allowedUse := func(expr ast.Expr, stack []ast.Node) bool {
		// Climb past any enclosing ParenExprs.
		cur := expr
		pIdx := len(stack) - 1
		for pIdx >= 0 {
			if par, ok := stack[pIdx].(*ast.ParenExpr); ok {
				cur = par
				pIdx--
				continue
			}
			break
		}
		if pIdx < 0 {
			return false
		}
		switch p := stack[pIdx].(type) {
		case *ast.SendStmt:
			return p.Chan == cur
		case *ast.UnaryExpr:
			return p.Op == token.ARROW && p.X == cur
		case *ast.RangeStmt:
			return p.X == cur
		case *ast.BinaryExpr:
			if p.Op != token.EQL && p.Op != token.NEQ {
				return false
			}
			if p.X == cur {
				return c.info.Types[p.Y].IsNil()
			}
			if p.Y == cur {
				return c.info.Types[p.X].IsNil()
			}
			return false
		case *ast.CallExpr:
			if len(p.Args) == 1 && p.Args[0] == cur {
				if b, ok := typeutil.Callee(c.info, p).(*types.Builtin); ok && (b.Name() == "len" || b.Name() == "cap") {
					return true
				}
			}
			return false
		case *ast.AssignStmt:
			if p.Tok != token.ASSIGN || len(p.Lhs) != len(p.Rhs) {
				return false
			}
			for i, l := range p.Lhs {
				if l == cur {
					return isMakeOrNil(p.Rhs[i])
				}
			}
			return false
		}
		return false
	}

	var stack []ast.Node
	for _, file := range c.files {
		ast.Inspect(file, func(n ast.Node) bool {
			if n == nil {
				stack = stack[:len(stack)-1]
				return false
			}
			var parent ast.Node
			if len(stack) > 0 {
				parent = stack[len(stack)-1]
			}
			switch x := n.(type) {
			case *ast.ValueSpec:
				for i, name := range x.Names {
					v, ok := c.info.Defs[name].(*types.Var)
					if !ok || !cand[v] {
						continue
					}
					if len(x.Values) == 0 {
						continue
					}
					if len(x.Values) != len(x.Names) || !isMakeOrNil(x.Values[i]) {
						delete(cand, v)
					}
				}
			case *ast.CompositeLit:
				if st, ok := under(c.info.TypeOf(x)).(*types.Struct); ok {
					for i, elt := range x.Elts {
						if kv, ok := elt.(*ast.KeyValueExpr); ok {
							if id, ok := kv.Key.(*ast.Ident); ok {
								if v, ok := c.info.Uses[id].(*types.Var); ok && cand[v] && !isMakeOrNil(kv.Value) {
									delete(cand, v)
								}
							}
						} else if i < st.NumFields() {
							if v := st.Field(i); cand[v] && !isMakeOrNil(elt) {
								delete(cand, v)
							}
						}
					}
				}
			case *ast.StructType:
				if _, ok := parent.(*ast.TypeSpec); !ok {
					if st, ok := c.info.TypeOf(x).(*types.Struct); ok {
						for fv, owner := range fieldOwner {
							if cand[fv] && types.Identical(st, owner) {
								delete(cand, fv)
							}
						}
					}
				}
			case *ast.CallExpr:
				if tv := c.info.Types[x.Fun]; tv.IsType() && len(x.Args) == 1 {
					to, from := tv.Type, c.info.TypeOf(x.Args[0])
					if from != nil && !types.Identical(from, to) {
						dropStructFields(to, map[types.Type]bool{})
					}
				}
			case *ast.SelectorExpr:
				if sel := c.info.Selections[x]; sel != nil && sel.Kind() == types.FieldVal {
					if v, ok := sel.Obj().(*types.Var); ok && cand[v] && !allowedUse(x, stack) {
						delete(cand, v)
					}
				}
			case *ast.Ident:
				if sel, ok := parent.(*ast.SelectorExpr); ok && sel.Sel == x {
					break
				}
				if kv, ok := parent.(*ast.KeyValueExpr); ok && kv.Key == x {
					break
				}
				if vs, ok := parent.(*ast.ValueSpec); ok && slices.Contains(vs.Names, x) {
					break
				}
				if fl, ok := parent.(*ast.Field); ok && slices.Contains(fl.Names, x) {
					break
				}
				if v, ok := c.info.Uses[x].(*types.Var); ok && cand[v] && !allowedUse(x, stack) {
					delete(cand, v)
				}
			}
			stack = append(stack, n)
			return true
		})
	}
	c.neverClosed = cand
}

// inferNoPanic proves which Go-bodied functions in this package cannot panic
// (unconditionally or when selected nilable receiver/parameters are non-nil
// and selected slice/string slots have minimum lengths), using a greatest
// fixpoint over intra-package calls, and exports a noPanicFact for each
// proven function or method.
func (c *checker) inferNoPanic(decls map[*ast.FuncDecl]*Contract, needLocalBodies bool) {
	cand := map[*types.Func]*ast.FuncDecl{}
	explicitNoPanic := map[*types.Func]bool{}
	var order []*types.Func
	for _, file := range c.files {
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body == nil {
				continue
			}
			fn, _ := c.info.Defs[fd.Name].(*types.Func)
			if fn == nil || fn.Name() == "_" || fn.Name() == "init" {
				continue
			}
			orig := fn.Origin()
			if ct := c.contract(fn); ct != nil && ct.has("nopanic") {
				if slices.ContainsFunc(ct.Clauses, func(cl Clause) bool { return cl.Verb == "nopanic" && cl.Assumed }) ||
					!hasTrackedResult(fn.Signature()) {
					continue
				}
				explicitNoPanic[orig] = true
			}
			cand[orig] = fd
			order = append(order, orig)
			c.inferredNoPanic[orig] = noPanicFact{}
		}
	}
	if len(order) == 0 {
		return
	}

	callers := map[*types.Func][]*types.Func{}
	callees := map[*types.Func][]*types.Func{}
	for _, fn := range order {
		seen := map[*types.Func]bool{}
		ast.Inspect(cand[fn].Body, func(n ast.Node) bool {
			id, ok := n.(*ast.Ident)
			if !ok {
				return true
			}
			u, ok := c.info.Uses[id].(*types.Func)
			if !ok {
				return true
			}
			orig := u.Origin()
			if cand[orig] != nil && !seen[orig] {
				seen[orig] = true
				callers[orig] = append(callers[orig], fn)
				if orig != fn {
					callees[fn] = append(callees[fn], orig)
				}
			}
			return true
		})
	}

	if !needLocalBodies {
		keep := map[*types.Func]bool{}
		var mark func(*types.Func)
		mark = func(fn *types.Func) {
			if keep[fn] {
				return
			}
			keep[fn] = true
			for _, callee := range callees[fn] {
				mark(callee)
			}
		}
		for _, fn := range order {
			if fn.Exported() || fn.Signature().Recv() != nil {
				mark(fn)
			}
		}
		filtered := order[:0]
		for _, fn := range order {
			if keep[fn] {
				filtered = append(filtered, fn)
			} else {
				delete(cand, fn)
				delete(c.inferredNoPanic, fn)
			}
		}
		order = filtered
		if len(order) == 0 {
			return
		}
	}

	// Fast straight-line pre-filter: eliminate functions that unconditionally
	// panic or call a non-nopanic function before any control flow or defer.
	hasDefer := map[*types.Func]bool{}
	for _, fn := range order {
		found := false
		ast.Inspect(cand[fn].Body, func(n ast.Node) bool {
			if found {
				return false
			}
			switch n.(type) {
			case *ast.FuncLit:
				return false
			case *ast.DeferStmt:
				found = true
				return false
			}
			return true
		})
		if found {
			hasDefer[fn] = true
		}
	}
	var exprPanics func(e ast.Expr) (panics, stops bool)
	exprPanics = func(e ast.Expr) (bool, bool) {
		if e == nil || c.posInNoPanicSpan(e.Pos()) {
			return false, false
		}
		switch x := ast.Unparen(e).(type) {
		case *ast.FuncLit:
			return false, false
		case *ast.BinaryExpr:
			if p, s := exprPanics(x.X); p || s {
				return p, s
			}
			if x.Op == token.LAND || x.Op == token.LOR {
				return false, false
			}
			return exprPanics(x.Y)
		case *ast.UnaryExpr:
			return exprPanics(x.X)
		case *ast.StarExpr:
			return exprPanics(x.X)
		case *ast.SelectorExpr:
			return exprPanics(x.X)
		case *ast.IndexExpr:
			if p, s := exprPanics(x.X); p || s {
				return p, s
			}
			return exprPanics(x.Index)
		case *ast.SliceExpr:
			for _, sub := range []ast.Expr{x.X, x.Low, x.High, x.Max} {
				if p, s := exprPanics(sub); p || s {
					return p, s
				}
			}
		case *ast.TypeAssertExpr:
			return exprPanics(x.X)
		case *ast.CompositeLit:
			for _, el := range x.Elts {
				if kv, ok := el.(*ast.KeyValueExpr); ok {
					if p, s := exprPanics(kv.Key); p || s {
						return p, s
					}
					if p, s := exprPanics(kv.Value); p || s {
						return p, s
					}
				} else if p, s := exprPanics(el); p || s {
					return p, s
				}
			}
		case *ast.CallExpr:
			if !c.info.Types[x.Fun].IsType() {
				if p, s := exprPanics(x.Fun); p || s {
					return p, s
				}
			}
			for _, a := range x.Args {
				if p, s := exprPanics(a); p || s {
					return p, s
				}
			}
			if c.info.Types[x.Fun].IsType() {
				return false, false
			}
			if b, ok := typeutil.Callee(c.info, x).(*types.Builtin); ok {
				return b.Name() == "panic", false
			}
			if callee := calleeFunc(c.info, x); callee != nil {
				orig := callee.Origin()
				if _, alive := c.inferredNoPanic[orig]; alive {
					return false, false
				}
				if ct := c.contract(orig); ct != nil {
					if ct.has("noreturn") {
						return false, true
					}
					if ct.has("nopanic") {
						return false, false
					}
				}
				if _, ok := c.inferredNoPanicInfo(orig); ok {
					return false, false
				}
				switch funcKey(orig) {
				case "slices.Clone", "slices.Clip", "slices.Equal", "slices.Contains", "slices.Index",
					"maps.Clone", "maps.Copy", "maps.Equal":
					return false, false
				}
				return true, false
			}
		}
		return false, false
	}
	var stmtListPanics func(list []ast.Stmt) bool
	stmtListPanics = func(list []ast.Stmt) bool {
		for _, s := range list {
			if c.posInNoPanicSpan(s.Pos()) {
				continue
			}
			switch s := s.(type) {
			case *ast.EmptyStmt:
			case *ast.ExprStmt:
				if p, stop := exprPanics(s.X); p || stop {
					return p
				}
			case *ast.AssignStmt:
				for _, e := range s.Lhs {
					if p, stop := exprPanics(e); p || stop {
						return p
					}
				}
				for _, e := range s.Rhs {
					if p, stop := exprPanics(e); p || stop {
						return p
					}
				}
			case *ast.IncDecStmt:
				if p, stop := exprPanics(s.X); p || stop {
					return p
				}
			case *ast.SendStmt:
				if p, stop := exprPanics(s.Chan); p || stop {
					return p
				}
				if p, stop := exprPanics(s.Value); p || stop {
					return p
				}
			case *ast.DeclStmt:
				if gd, ok := s.Decl.(*ast.GenDecl); ok && gd.Tok == token.VAR {
					for _, sp := range gd.Specs {
						for _, v := range sp.(*ast.ValueSpec).Values {
							if p, stop := exprPanics(v); p || stop {
								return p
							}
						}
					}
				}
			case *ast.BlockStmt:
				if stmtListPanics(s.List) {
					return true
				}
				// A nested block might contain return/goto/break; stop after it.
				return false
			case *ast.ReturnStmt:
				for _, e := range s.Results {
					if p, stop := exprPanics(e); p || stop {
						return p
					}
				}
				return false
			case *ast.IfStmt:
				if s.Init != nil && stmtListPanics([]ast.Stmt{s.Init}) {
					return true
				}
				p, _ := exprPanics(s.Cond)
				return p
			case *ast.SwitchStmt:
				if s.Init != nil && stmtListPanics([]ast.Stmt{s.Init}) {
					return true
				}
				p, _ := exprPanics(s.Tag)
				return p
			case *ast.RangeStmt:
				p, _ := exprPanics(s.X)
				return p
			default:
				return false
			}
		}
		return false
	}
	hasBodyDir := func(fd *ast.FuncDecl) bool {
		for pos := range c.body {
			if pos >= fd.Body.Pos() && pos < fd.Body.End() {
				return true
			}
		}
		return false
	}
	for {
		pruned := false
		for _, fn := range order {
			if _, alive := c.inferredNoPanic[fn]; !alive || explicitNoPanic[fn] || hasDefer[fn] || decls[cand[fn]] != nil || hasBodyDir(cand[fn]) {
				continue
			}
			if stmtListPanics(cand[fn].Body.List) {
				delete(c.inferredNoPanic, fn)
				pruned = true
			}
		}
		if !pruned {
			break
		}
	}

	postOrder := make([]*types.Func, 0, len(order))
	visited := make(map[*types.Func]bool, len(order))
	var dfs func(*types.Func)
	dfs = func(fn *types.Func) {
		if visited[fn] {
			return
		}
		visited[fn] = true
		for _, callee := range callees[fn] {
			dfs(callee)
		}
		postOrder = append(postOrder, fn)
	}
	for _, fn := range order {
		dfs(fn)
	}

	queue := slices.Clone(postOrder)
	queued := make(map[*types.Func]bool, len(postOrder))
	for _, fn := range postOrder {
		queued[fn] = true
	}
	minLenBumps := map[*types.Func]int{}
	boundsBumps := map[*types.Func]int{}
	requeue := func(fn *types.Func) {
		for _, caller := range callers[fn] {
			if _, ok := c.inferredNoPanic[caller]; ok && !queued[caller] {
				queued[caller] = true
				queue = append(queue, caller)
			}
		}
	}
	for len(queue) > 0 {
		fn := queue[0]
		queue = queue[1:]
		queued[fn] = false
		cur, alive := c.inferredNoPanic[fn]
		if !alive {
			continue
		}
		fd := cand[fn]
		track := hasTrackedResult(fn.Signature()) && boundsBumps[fn] < 4
		res := c.probeNoPanic(fd, fd.Body, fn.Signature(), decls[fd], fn.Name(), cur.NonNil, cur.FnNoPanic, cur.MinLen, false, track)
		if !res.panicked {
			newBounds := res.bounds
			newRetNonNil := res.retNonNil
			if !track {
				newBounds = nil
				newRetNonNil = 0
			}
			if !slices.Equal(newBounds, cur.Bounds) || newRetNonNil != cur.RetNonNil {
				boundsBumps[fn]++
				cur.Bounds = newBounds
				cur.RetNonNil = newRetNonNil
				c.inferredNoPanic[fn] = cur
				requeue(fn)
			}
			continue
		}
		if explicitNoPanic[fn] {
			delete(c.inferredNoPanic, fn)
			requeue(fn)
			continue
		}
		all := nilableMask(fn.Signature())
		allFn := fnParamMask(fn.Signature())
		disc := c.probeNoPanic(fd, fd.Body, fn.Signature(), decls[fd], fn.Name(), all, allFn, cur.MinLen, true, false)
		changed := false
		if disc.panicked {
			delete(c.inferredNoPanic, fn)
			changed = true
		} else {
			candMinLen := mergeMinLen(cur.MinLen, disc.needMinLen)
			minLenGrew := !minLenEqual(candMinLen, cur.MinLen)
			if minLenGrew && minLenBumps[fn] >= 4 {
				delete(c.inferredNoPanic, fn)
				changed = true
			} else if cur.NonNil == all && cur.FnNoPanic == allFn && !minLenGrew {
				delete(c.inferredNoPanic, fn)
				changed = true
			} else if ver := c.probeNoPanic(fd, fd.Body, fn.Signature(), decls[fd], fn.Name(), all, allFn, candMinLen, false, track); ver.panicked {
				delete(c.inferredNoPanic, fn)
				changed = true
			} else {
				next := all
				nextFn := allFn
				bestBounds := ver.bounds
				bestRetNonNil := ver.retNonNil
				for b := allFn &^ cur.FnNoPanic; b != 0; b &= b - 1 {
					bit := b & -b
					if next != cur.NonNil || nextFn&^bit != cur.FnNoPanic || minLenGrew {
						if r := c.probeNoPanic(fd, fd.Body, fn.Signature(), decls[fd], fn.Name(), next, nextFn&^bit, candMinLen, false, track); !r.panicked {
							nextFn &^= bit
							bestBounds = r.bounds
							bestRetNonNil = r.retNonNil
						}
					}
				}
				for b := all &^ cur.NonNil &^ nextFn; b != 0; b &= b - 1 {
					bit := b & -b
					if next&^bit != cur.NonNil || nextFn != cur.FnNoPanic || minLenGrew {
						if r := c.probeNoPanic(fd, fd.Body, fn.Signature(), decls[fd], fn.Name(), next&^bit, nextFn, candMinLen, false, track); !r.panicked {
							next &^= bit
							bestBounds = r.bounds
							bestRetNonNil = r.retNonNil
						}
					}
				}
				if !track {
					bestBounds = nil
					bestRetNonNil = 0
				}
				boundsChanged := !slices.Equal(bestBounds, cur.Bounds) || bestRetNonNil != cur.RetNonNil
				if next != cur.NonNil || nextFn != cur.FnNoPanic || minLenGrew || boundsChanged {
					if minLenGrew {
						minLenBumps[fn]++
					}
					if boundsChanged {
						boundsBumps[fn]++
					}
					c.inferredNoPanic[fn] = noPanicFact{NonNil: next, FnNoPanic: nextFn, MinLen: candMinLen, Bounds: bestBounds, RetNonNil: bestRetNonNil}
					changed = true
				}
			}
		}
		if changed {
			requeue(fn)
		}
	}

	for _, fn := range order {
		if info, ok := c.inferredNoPanic[fn]; ok && (fn.Exported() || fn.Signature().Recv() != nil) {
			if explicitNoPanic[fn] && len(info.Bounds) == 0 && info.RetNonNil == 0 {
				continue
			}
			fact := info
			c.pass.ExportObjectFact(fn, &fact)
		}
	}
}

func (c *checker) collect() map[*ast.FuncDecl]*Contract {
	path := c.pkg.Path()
	last := c.reading != "" || path == c.workspace // may speak about anything
	noNames := func(name string) (symbol, error) { return symbol{}, fmt.Errorf("unknown name %s", name) }

	type fieldMark struct {
		st    types.Type
		stKey string
		f     *types.Var
		d     directive
	}
	type typeMark struct {
		n *types.Named
		d directive
	}
	type guardedMark struct {
		st    *types.Struct
		stKey string
		d     directive
	}
	var wheres []fieldMark
	var invs []fieldMark
	var confinedMarks []fieldMark
	var typeInvs []typeMark
	var ops []typeMark
	var guardeds []guardedMark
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
					case "guarded":
						st, ok := n.Underlying().(*types.Struct)
						if !ok {
							c.errorf(d.pos, "guarded is for struct types or anonymous struct fields")
							c.used[d.pos] = true
							continue
						}
						k := typeKey(n)
						c.owned[k] = true
						if c.reading != "" {
							c.sideOwned[k] = true
						}
						guardeds = append(guardeds, guardedMark{st, k, d})
					case "carries":
						on("send requires " + d.text)
						on("recv provides " + d.text + " if ok")
					case "on":
						on(d.text)
					case "strict":
						strict[typeKey(n)] = strictMark{n, d.pos}
					case "invariant":
						typeInvs = append(typeInvs, typeMark{n, d})
					case "assume":
						if v, _ := cutWord(d.text); v == "invariant" {
							c.used[d.pos] = true
							c.errorf(d.pos, "invariant can't be assumed")
						}
						continue
					default:
						continue
					}
					c.used[d.pos] = true
				}
				st, ok := ts.Type.(*ast.StructType)
				if !ok {
					continue
				}
				var scanStructFields func(stTyp types.Type, stKey string, astSt *ast.StructType)
				scanStructFields = func(stTyp types.Type, stKey string, astSt *ast.StructType) {
					for _, f := range astSt.Fields.List {
						anonAST, isAnonAST := f.Type.(*ast.StructType)
						vars := c.fieldVars(stTyp, f)
						for _, d := range parseDirectives(f.Doc, f.Comment) {
							if d.verb == "assume" {
								if v, _ := cutWord(d.text); v == "invariant" {
									c.used[d.pos] = true
									c.errorf(d.pos, "invariant can't be assumed")
								}
								continue
							}
							if d.verb != "const" && d.verb != "guards" && d.verb != "where" && d.verb != "invariant" && d.verb != "guarded" && d.verb != "owned" && d.verb != "confined" {
								continue
							}
							c.used[d.pos] = true
							for _, v := range vars {
								switch d.verb {
								case "const":
									fk := fieldKeyOf(stKey, v)
									c.consts[fk] = true
									if c.reading != "" {
										c.sideConsts[fk] = true
									}
								case "confined":
									if strings.TrimSpace(d.text) != "" {
										c.errorf(d.pos, "confined on a field takes no arguments")
										continue
									}
									if !isConfineableType(v.Type()) {
										c.errorf(d.pos, "confined field %s must be a map, slice, or pointer", v.Name())
										continue
									}
									fk := fieldKeyOf(stKey, v)
									c.confined[fk] = true
									if c.reading != "" {
										c.sideConfined[fk] = true
									}
									confinedMarks = append(confinedMarks, fieldMark{stTyp, stKey, v, d})
								case "invariant":
									invs = append(invs, fieldMark{stTyp, stKey, v, d})
								case "guarded":
									if !isAnonAST {
										c.errorf(d.pos, "guarded on a field is for an anonymous struct; put //pact:guarded on its type instead")
										continue
									}
									fst, ok := v.Type().Underlying().(*types.Struct)
									if !ok {
										continue
									}
									ak := fieldTypeKey(stKey, v)
									c.owned[ak] = true
									fk := fieldKeyOf(stKey, v)
									c.consts[fk] = true
									if c.reading != "" {
										c.sideOwned[ak] = true
										c.sideConsts[fk] = true
									}
									guardeds = append(guardeds, guardedMark{fst, ak, d})
								case "owned":
									if !isAnonAST {
										c.errorf(d.pos, "owned on a field is for an anonymous struct; put //pact:owned on its type instead")
										continue
									}
									ak := fieldTypeKey(stKey, v)
									c.owned[ak] = true
									fk := fieldKeyOf(stKey, v)
									c.consts[fk] = true
									if c.reading != "" {
										c.sideOwned[ak] = true
										c.sideConsts[fk] = true
									}
									c.installOwnedOps(ak)
								default:
									wheres = append(wheres, fieldMark{stTyp, stKey, v, d})
								}
							}
						}
						if isAnonAST {
							for _, v := range vars {
								if ak := fieldTypeKey(stKey, v); ak != "" {
									scanStructFields(v.Type(), ak, anonAST)
								}
							}
						}
					}
				}
				scanStructFields(n, typeKey(n), st)
			}
		}
	}

	// Pre-register //pact:pure methods so contracts, invariants, rules, and
	// token definitions anywhere in the package can reference them regardless of
	// declaration order.
	for _, file := range c.files {
		for _, decl := range file.Decls {
			switch d := decl.(type) {
			case *ast.FuncDecl:
				fn, ok := c.info.Defs[d.Name].(*types.Func)
				if !ok {
					continue
				}
				for _, dir := range parseDirectives(d.Doc) {
					if dir.verb == "pure" && validatePureSig(fn.Signature()) == nil {
						if k := funcKey(fn); k != "" {
							c.pure[k] = true
						}
					}
				}
			case *ast.GenDecl:
				if d.Tok != token.VAR {
					continue
				}
				for _, spec := range d.Specs {
					vs := spec.(*ast.ValueSpec)
					groups := []*ast.CommentGroup{vs.Doc}
					if !d.Lparen.IsValid() {
						groups = append(groups, d.Doc)
					}
					if len(vs.Names) != 1 || vs.Names[0].Name != "_" || len(vs.Values) != 1 {
						continue
					}
					for _, dir := range parseDirectives(groups...) {
						if dir.verb == "pure" {
							if fn := c.funcRef(vs.Values[0]); fn != nil && validatePureSig(fn.Signature()) == nil {
								if k := funcKey(fn); k != "" {
									c.pure[k] = true
								}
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
			in := sigLookup(sig, "p", "")
			defs[td] = func() {
				k := &compiler{c: c, pos: d.pos, lookup: func(n string) (symbol, error) {
					if m, ok, err := in(n); err != nil {
						return symbol{}, err
					} else if ok {
						return m.sym, nil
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
		c.where(w.st, w.stKey, w.f, w.d)
	}
	for _, td := range sortedKeys(defs, func(t *TokenDecl) string { return t.Key }) {
		defs[td]()
	}
	for _, inv := range invs {
		c.invariant(inv.stKey, inv.f, inv.d)
	}
	for _, inv := range typeInvs {
		c.typeInvariant(inv.n, inv.d)
	}
	if c.reading == "" {
		c.collectBodyDecls()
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
				if m, ok, err := in(n); err != nil {
					return symbol{}, err
				} else if ok {
					return m.sym, nil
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
	for _, g := range guardeds {
		c.applyGuarded(g.st, g.stKey, g.d)
	}
	for _, cm := range confinedMarks {
		if !c.hasAccessKey(cm.stKey) {
			c.errorf(cm.d.pos, "confined field %s must belong to a struct with access rules (//pact:guarded, //pact:owned, or //pact:on read/write)", cm.f.Name())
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

func (c *checker) installOwnedOps(tk string) {
	add := func(op, verb, tok string) {
		key := tk + "#" + op
		spec := c.ops[key]
		if spec == nil {
			spec = &TypeOp{}
		}
		spec.Clauses = append(spec.Clauses, Clause{
			Verb: verb,
			A:    []Assert{{Token: tok, Args: []term{valuePH}}},
		})
		c.ops[key] = spec
		if c.reading != "" {
			c.sideOps[key] = true
		}
	}
	add("new", "provides", Own)
	add("read", "borrows", readPrefix+Own)
	add("write", "borrows", Own)
}

func (c *checker) isLockType(t types.Type) bool {
	if t == nil {
		return false
	}
	insideKey := preludePath + ".Inside"
	mset := types.NewMethodSet(types.NewPointer(t))
	for sel := range mset.Methods() {
		fn, ok := sel.Obj().(*types.Func)
		if !ok {
			continue
		}
		ct := c.contract(fn)
		if ct == nil {
			continue
		}
		for _, cl := range ct.Clauses {
			for _, a := range cl.A {
				if strings.TrimPrefix(a.Token, readPrefix) == insideKey {
					return true
				}
			}
		}
	}
	return false
}

func (c *checker) applyGuarded(st *types.Struct, stKey string, d directive) {
	want := strings.TrimSpace(d.text)
	var lockFd *types.Var
	if want != "" {
		for fd := range st.Fields() {
			if fd.Name() == want {
				lockFd = fd
				break
			}
		}
		if lockFd == nil {
			c.errorf(d.pos, "guarded: no field named %s", want)
			return
		}
		if !c.isLockType(lockFd.Type()) {
			c.errorf(d.pos, "guarded: field %s is not a lock type (no method mentions Inside)", want)
			return
		}
	} else {
		var matches []*types.Var
		for fd := range st.Fields() {
			if c.isLockType(fd.Type()) {
				matches = append(matches, fd)
			}
		}
		switch len(matches) {
		case 0:
			c.errorf(d.pos, "guarded struct has no lock field")
			return
		case 1:
			lockFd = matches[0]
		default:
			c.errorf(d.pos, "guarded struct has multiple lock fields; write //pact:guarded <field>")
			return
		}
	}
	c.installOwnedOps(stKey)
	lockKey := fieldKeyOf(stKey, lockFd)
	c.consts[lockKey] = true
	insideKey := preludePath + ".Inside"
	defKey := insideKey + "@" + lockKey
	c.defs[defKey] = &Def{
		Token: insideKey,
		Field: lockKey,
		A:     []Assert{{Token: Own, Args: []term{recvPH}}},
	}
	if c.reading != "" {
		c.sideConsts[lockKey] = true
		c.sideDefs[defKey] = true
	}
}

// fieldVars returns the fields that one line of a struct declares.
func (c *checker) fieldVars(stTyp types.Type, f *ast.Field) (out []*types.Var) {
	for _, id := range f.Names {
		if v, ok := c.info.Defs[id].(*types.Var); ok {
			out = append(out, v)
		}
	}
	if len(f.Names) == 0 { // embedded
		st, ok := stTyp.Underlying().(*types.Struct)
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
func (c *checker) where(stTyp types.Type, stKey string, v *types.Var, d directive) {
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
	ptr := types.NewPointer(stTyp)
	k := &compiler{c: c, pos: d.pos, lookup: func(name string) (symbol, error) {
		obj, idx, _ := types.LookupFieldOrMethod(ptr, true, c.pkg, name)
		if _, ok := obj.(*types.Var); !ok {
			return symbol{}, fmt.Errorf("unknown field %s", name)
		}
		t, typ, tk, behindPtr, err := c.fieldPathWithKey(recvPH, ptr, stKey, false, idx, false)
		return symbol{t: t, typ: typ, typeKey: tk, behindPtr: behindPtr}, err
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
	field := fieldKeyOf(stKey, v)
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
	case "close":
		if !isChan {
			return fmt.Errorf("on close is for channel types")
		}
		if rest != "never" {
			return fmt.Errorf("on close can only say never")
		}
	case "copy", "addr":
		if rest != "never" {
			return fmt.Errorf("on %s can only say never", op)
		}
	default:
		return fmt.Errorf("unknown operation %q: want new, read, write, copy, addr, send, recv or close", op)
	}
	if rest == "never" {
		if op != "copy" && op != "addr" && op != "close" {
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
	return c.opKey(typeKey(t), op)
}

func (c *checker) opKey(tk, op string) *TypeOp {
	if len(c.ops) == 0 || tk == "" {
		return nil
	}
	return c.ops[tk+"#"+op]
}

func hasReqClause(op *TypeOp) bool {
	if op == nil {
		return false
	}
	for _, cl := range op.Clauses {
		if cl.Verb == "requires" {
			return true
		}
	}
	return false
}

func (c *checker) newReq(t types.Type) *TypeOp {
	if !c.hasAnyNewReq || t == nil || isPtr(t) {
		return nil
	}
	if op := c.op(t, "new"); hasReqClause(op) {
		return op
	}
	return nil
}

// hasNewReq reports whether constructing a zero value of t requires any
// //pact:on new requires rule (directly, or through struct fields or non-empty
// array elements).
func (c *checker) hasNewReq(t types.Type) bool {
	if !c.hasAnyNewReq || t == nil {
		return false
	}
	return c.hasNewReqWalk(t, map[*types.Named]bool{})
}

func (c *checker) hasNewReqWalk(t types.Type, seen map[*types.Named]bool) bool {
	if t == nil {
		return false
	}
	if c.newReq(t) != nil || (!isPtr(t) && c.zeroUnsafeInv[typeKey(t)]) {
		return true
	}
	t = types.Unalias(t)
	if n, ok := t.(*types.Named); ok {
		if seen[n] {
			return false
		}
		seen[n] = true
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for fd := range u.Fields() {
			if c.hasNewReqWalk(fd.Type(), seen) {
				return true
			}
		}
	case *types.Array:
		if u.Len() > 0 {
			return c.hasNewReqWalk(u.Elem(), seen)
		}
	}
	return false
}

func (c *checker) isSpecialType(t types.Type) bool {
	if len(c.special) == 0 || t == nil {
		return false
	}
	if c.special[typeKey(t)] {
		return true
	}
	if res, ok := c.specialCache[t]; ok {
		return res
	}
	res := c.isSpecialTypeWalk(t, map[types.Type]bool{})
	c.specialCache[t] = res
	return res
}

func (c *checker) isSpecialTypeWalk(t types.Type, seen map[types.Type]bool) bool {
	if t == nil {
		return false
	}
	if c.special[typeKey(t)] {
		return true
	}
	if res, ok := c.specialCache[t]; ok {
		return res
	}
	if seen[t] {
		return false
	}
	seen[t] = true
	t = types.Unalias(t)
	if p, ok := t.Underlying().(*types.Pointer); ok {
		return c.isSpecialTypeWalk(p.Elem(), seen)
	}
	if st, ok := t.Underlying().(*types.Struct); ok {
		for fd := range st.Fields() {
			if c.isSpecialTypeWalk(fd.Type(), seen) {
				return true
			}
		}
	}
	if arr, ok := t.Underlying().(*types.Array); ok {
		return c.isSpecialTypeWalk(arr.Elem(), seen)
	}
	if sl, ok := t.Underlying().(*types.Slice); ok {
		return c.isSpecialTypeWalk(sl.Elem(), seen)
	}
	if m, ok := t.Underlying().(*types.Map); ok {
		return c.isSpecialTypeWalk(m.Key(), seen) || c.isSpecialTypeWalk(m.Elem(), seen)
	}
	if ch, ok := t.Underlying().(*types.Chan); ok {
		return c.isSpecialTypeWalk(ch.Elem(), seen)
	}
	return false
}

// typeContainsNewReq reports whether t mentions any type with an on new
// requires rule anywhere in its structure (used by relevant() so wrapper
// structs, containers, and generic instantiations are not skipped).
func (c *checker) typeContainsNewReq(t types.Type) bool {
	if !c.hasAnyNewReq || t == nil {
		return false
	}
	if res, ok := c.newReqCache[t]; ok {
		return res
	}
	res := c.typeContainsNewReqWalk(t, map[types.Type]bool{})
	c.newReqCache[t] = res
	return res
}

func (c *checker) typeContainsNewReqWalk(t types.Type, seen map[types.Type]bool) bool {
	if t == nil {
		return false
	}
	if res, ok := c.newReqCache[t]; ok {
		return res
	}
	if seen[t] {
		return false
	}
	seen[t] = true
	if c.newReq(t) != nil || (!isPtr(t) && c.zeroUnsafeInv[typeKey(t)]) {
		return true
	}
	t = types.Unalias(t)
	if n, ok := t.(*types.Named); ok {
		if ta := n.TypeArgs(); ta != nil {
			for i := range ta.Len() {
				if c.typeContainsNewReqWalk(ta.At(i), seen) {
					return true
				}
			}
		}
	}
	switch u := t.Underlying().(type) {
	case *types.Pointer:
		return c.typeContainsNewReqWalk(u.Elem(), seen)
	case *types.Slice:
		return c.typeContainsNewReqWalk(u.Elem(), seen)
	case *types.Array:
		return c.typeContainsNewReqWalk(u.Elem(), seen)
	case *types.Chan:
		return c.typeContainsNewReqWalk(u.Elem(), seen)
	case *types.Map:
		return c.typeContainsNewReqWalk(u.Key(), seen) || c.typeContainsNewReqWalk(u.Elem(), seen)
	case *types.Struct:
		for fd := range u.Fields() {
			if c.typeContainsNewReqWalk(fd.Type(), seen) {
				return true
			}
		}
	case *types.Tuple:
		for v := range u.Variables() {
			if c.typeContainsNewReqWalk(v.Type(), seen) {
				return true
			}
		}
	case *types.Signature:
		return c.typeContainsNewReqWalk(u.Params(), seen) || c.typeContainsNewReqWalk(u.Results(), seen)
	}
	return false
}

func (c *checker) typeParamOps(fn *types.Func) zeroTypeParamFact {
	if fn == nil {
		return zeroTypeParamFact{}
	}
	orig := fn.Origin()
	if orig == nil {
		orig = fn
	}
	if m, ok := c.zeroTypeParams[orig]; ok {
		return m
	}
	var fact zeroTypeParamFact
	if c.pass.ImportObjectFact(orig, &fact) {
		return fact
	}
	return zeroTypeParamFact{}
}

func (c *checker) zeroTypeParamMask(fn *types.Func) uint64 {
	return c.typeParamOps(fn).Mask
}

func (c *checker) checkTypeParamArg(pos token.Pos, orig *types.Func, arg types.Type, ops zeroTypeParamFact, bit uint64, safeAppendArgs map[int]bool) {
	if arg == nil || isPtr(arg) {
		return
	}
	writesPtr := ops.WritesPtr&bit != 0
	if !writesPtr {
		for _, ap := range ops.AppendParams {
			if ap.TpMask&bit != 0 && !safeAppendArgs[ap.Param] {
				writesPtr = true
				break
			}
		}
	}
	if ops.ReadsPtr&bit != 0 || writesPtr {
		if at := c.hasAccessType(arg); at != nil {
			c.errorf(pos, "using %s as a type argument to %s would access *%s without its access rules", c.str(arg), orig.Name(), c.str(at))
		}
	}
	if writesPtr {
		if ct := c.hasConst(arg); ct != nil {
			c.errorf(pos, "using %s as a type argument to %s could overwrite a whole %s and change its const fields", c.str(arg), orig.Name(), c.str(ct))
		}
	}
	if ops.Copies&bit != 0 {
		if nc := c.hasNoCopy(arg); nc != nil {
			c.errorf(pos, "using %s as a type argument to %s could copy a %s, which must never be copied", c.str(arg), orig.Name(), c.str(nc))
		}
		if dt, field := c.hasDefs(arg); dt != nil {
			c.errorf(pos, "using %s as a type argument to %s could copy %s.%s, and what that stands for", c.str(arg), orig.Name(), c.str(dt), field)
		}
		if cf, field := c.hasConfined(arg); cf != nil {
			c.errorf(pos, "using %s as a type argument to %s could copy %s.%s, which is confined", c.str(arg), orig.Name(), c.str(cf), field)
		}
	}
	if ops.Addrs&bit != 0 {
		if na := c.hasNoAddr(arg); na != nil {
			c.errorf(pos, "using %s as a type argument to %s could take the address of a %s", c.str(arg), orig.Name(), c.str(na))
		}
		if ot := c.hasOwnedType(arg); ot != nil {
			c.errorf(pos, "using %s as a type argument to %s could take a pointer into owned %s", c.str(arg), orig.Name(), c.str(ot))
		}
	}
	if ops.Asserts&bit != 0 {
		if _, isIface := arg.Underlying().(*types.Interface); isIface {
			c.assertInterface(pos, types.Universe.Lookup("any").Type(), arg)
		}
	}
}

// instTypeArgs returns the concrete type arguments for an instantiated generic
// function or method, ordered receiver type params first, then function type params.
func (c *checker) instTypeArgs(fn *types.Func, instIdent *ast.Ident) []types.Type {
	if fn == nil {
		return nil
	}
	orig := fn.Origin()
	if orig == nil {
		orig = fn
	}
	var out []types.Type
	if rtp := orig.Signature().RecvTypeParams(); rtp.Len() > 0 {
		if recv := fn.Signature().Recv(); recv != nil {
			rt := types.Unalias(recv.Type())
			if p, ok := rt.(*types.Pointer); ok {
				rt = types.Unalias(p.Elem())
			}
			if n, ok := rt.(*types.Named); ok && n.TypeArgs() != nil {
				for i := range n.TypeArgs().Len() {
					out = append(out, n.TypeArgs().At(i))
				}
			}
		}
	}
	if orig.Signature().TypeParams().Len() > 0 && instIdent != nil {
		if inst, ok := c.info.Instances[instIdent]; ok && inst.TypeArgs != nil {
			for i := range inst.TypeArgs.Len() {
				out = append(out, inst.TypeArgs.At(i))
			}
		}
	}
	return out
}

func (c *checker) inferZeroTypeParams() {
	type edge struct {
		callee         *types.Func
		args           []types.Type
		safeAppendArgs map[int]bool
		argParamOf     map[int]int
	}
	type genInfo struct {
		fn    *types.Func
		fd    *ast.FuncDecl
		sig   *types.Signature
		tpBit map[*types.TypeParam]uint
		edges []edge
	}
	var gens []*genInfo
	byOrig := map[*types.Func]*genInfo{}

	for _, file := range c.files {
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body == nil {
				continue
			}
			fn, ok := c.info.Defs[fd.Name].(*types.Func)
			if !ok {
				continue
			}
			sig := fn.Signature()
			if sig.RecvTypeParams().Len() == 0 && sig.TypeParams().Len() == 0 {
				continue
			}
			tpBit := map[*types.TypeParam]uint{}
			var idx uint
			for i := range sig.RecvTypeParams().Len() {
				if idx < 64 {
					tpBit[sig.RecvTypeParams().At(i)] = idx
					idx++
				}
			}
			for i := range sig.TypeParams().Len() {
				if idx < 64 {
					tpBit[sig.TypeParams().At(i)] = idx
					idx++
				}
			}
			g := &genInfo{fn: fn, fd: fd, sig: sig, tpBit: tpBit}
			gens = append(gens, g)
			byOrig[fn] = g
		}
	}

	// Pre-pass: compute FreshRet / FreshIfNil (and initial sliceSafety) to a
	// fixed point so intra-package callers like slices.Concat -> slices.Grow(nil, ...)
	// see freshly allocated results.
	sliceInfo := map[*types.Func]sliceSafety{}
	for range 4 {
		changed := false
		for _, g := range gens {
			ss := c.analyzeSliceSafety(g.fd, g.fd.Body, g.sig, c.typeParamOps)
			sliceInfo[g.fn] = ss
			cur := c.zeroTypeParams[g.fn]
			next := cur
			next.FreshRet = ss.freshRet
			next.FreshIfNil = ss.freshIfNil
			if !zeroOpsEqual(next, cur) {
				c.zeroTypeParams[g.fn] = next
				changed = true
			}
		}
		if !changed {
			break
		}
	}

	for _, g := range gens {
		fn := g.fn
		fd := g.fd
		sig := g.sig
		tpBit := g.tpBit
		ss := sliceInfo[fn]

		var tpValMask func(t types.Type, seen map[*types.Named]bool) uint64
		tpValMask = func(t types.Type, seen map[*types.Named]bool) uint64 {
			if t == nil {
				return 0
			}
			t = types.Unalias(t)
			if tp, ok := t.(*types.TypeParam); ok {
				if bit, ok := tpBit[tp]; ok {
					return 1 << bit
				}
				return 0
			}
			if n, ok := t.(*types.Named); ok {
				if seen[n] {
					return 0
				}
				seen[n] = true
			}
			switch u := t.Underlying().(type) {
			case *types.Struct:
				var m uint64
				for field := range u.Fields() {
					m |= tpValMask(field.Type(), seen)
				}
				return m
			case *types.Array:
				if u.Len() > 0 {
					return tpValMask(u.Elem(), seen)
				}
			}
			return 0
		}
		valMask := func(t types.Type) uint64 {
			return tpValMask(t, map[*types.Named]bool{})
		}

		ops := zeroTypeParamFact{
			FreshRet:   ss.freshRet,
			FreshIfNil: ss.freshIfNil,
		}
		recovering := c.deferMayRecover(fd.Body)
		for v := range sig.Results().Variables() {
			if recovering || (v.Name() != "" && v.Name() != "_") {
				ops.Mask |= valMask(v.Type())
			}
		}

		discardExpr := map[ast.Expr]bool{}
		lhsSel := map[*ast.SelectorExpr]bool{}
		lhsIndex := map[*ast.IndexExpr]bool{}
		lhsStar := map[*ast.StarExpr]bool{}
		lhsCompoundStar := map[*ast.StarExpr]bool{}
		addrOperand := map[ast.Expr]bool{}
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.ExprStmt:
				if u, ok := ast.Unparen(n.X).(*ast.UnaryExpr); ok && u.Op == token.ARROW {
					discardExpr[u] = true
				}
			case *ast.UnaryExpr:
				if n.Op == token.AND {
					addrOperand[ast.Unparen(n.X)] = true
				}
			case *ast.IncDecStmt:
				ul := ast.Unparen(n.X)
				if ix, ok := ul.(*ast.IndexExpr); ok {
					lhsIndex[ix] = true
				}
				if sel, ok := ul.(*ast.SelectorExpr); ok {
					lhsSel[sel] = true
				}
				if st, ok := ul.(*ast.StarExpr); ok {
					lhsStar[st] = true
					lhsCompoundStar[st] = true
				}
			case *ast.AssignStmt:
				isCompound := n.Tok != token.ASSIGN && n.Tok != token.DEFINE
				for _, l := range n.Lhs {
					ul := ast.Unparen(l)
					if ix, ok := ul.(*ast.IndexExpr); ok {
						lhsIndex[ix] = true
					}
					if sel, ok := ul.(*ast.SelectorExpr); ok {
						lhsSel[sel] = true
					}
					if st, ok := ul.(*ast.StarExpr); ok {
						lhsStar[st] = true
						if isCompound {
							lhsCompoundStar[st] = true
						}
					}
				}
				if len(n.Rhs) == 1 && len(n.Lhs) == 2 && isBlank(n.Lhs[0]) {
					discardExpr[ast.Unparen(n.Rhs[0])] = true
				} else if len(n.Rhs) == len(n.Lhs) {
					for i, l := range n.Lhs {
						if isBlank(l) {
							discardExpr[ast.Unparen(n.Rhs[i])] = true
						}
					}
				}
			}
			return true
		})

		// indirect reports whether e names memory reached through a pointer,
		// a slice or a package variable, as opposed to a local variable held by value.
		var indirect func(e ast.Expr) bool
		indirect = func(e ast.Expr) bool {
			switch x := ast.Unparen(e).(type) {
			case *ast.Ident:
				v, ok := c.info.ObjectOf(x).(*types.Var)
				return ok && v.Parent() == c.pkg.Scope()
			case *ast.SelectorExpr:
				sel := c.info.Selections[x]
				if sel == nil || sel.Kind() != types.FieldVal {
					return true
				}
				return sel.Indirect() || indirect(x.X)
			case *ast.IndexExpr:
				switch under(c.info.TypeOf(x.X)).(type) {
				case *types.Array:
					return indirect(x.X)
				case *types.Map:
					return false
				}
				return true
			}
			return true
		}

		recordCallee := func(call *ast.CallExpr, callee *types.Func, instIdent *ast.Ident) {
			if callee == nil {
				return
			}
			orig := callee.Origin()
			if orig == nil {
				orig = callee
			}
			if orig.Signature().RecvTypeParams().Len() == 0 && orig.Signature().TypeParams().Len() == 0 {
				return
			}
			args := c.instTypeArgs(callee, instIdent)
			if len(args) == 0 {
				return
			}
			var callSafeArgs map[int]bool
			var callArgParams map[int]int
			if call != nil {
				callSafeArgs = ss.safeAppendArgs[call]
				callArgParams = ss.argParamOf[call]
				// Also recognize literal/nil/clipped args directly even if callee's AppendParams wasn't known during pre-pass.
				if len(call.Args) != 1 || !isTuple(c.info, call.Args[0]) {
					for i, a := range call.Args {
						if c.isSafeAppendBaseExpr(a, c.typeParamOps) {
							if callSafeArgs == nil {
								callSafeArgs = map[int]bool{}
							}
							callSafeArgs[i] = true
						}
					}
				}
			}
			if orig.Pkg() == c.pkg {
				g.edges = append(g.edges, edge{callee: orig, args: args, safeAppendArgs: callSafeArgs, argParamOf: callArgParams})
			} else if cm := c.typeParamOps(orig); !cm.isZero() {
				for i, a := range args {
					if i >= 64 {
						break
					}
					bit := uint64(1) << i
					if cm.Mask&bit != 0 {
						ops.Mask |= valMask(a)
					}
					if cm.ReadsPtr&bit != 0 {
						ops.ReadsPtr |= valMask(a)
					}
					if cm.WritesPtr&bit != 0 {
						ops.WritesPtr |= valMask(a)
					}
					if cm.Copies&bit != 0 {
						ops.Copies |= valMask(a)
					}
					if cm.Addrs&bit != 0 {
						ops.Addrs |= valMask(a)
					}
					if cm.Asserts&bit != 0 {
						ops.Asserts |= valMask(a)
					}
					for _, ap := range cm.AppendParams {
						if ap.TpMask&bit == 0 {
							continue
						}
						if callSafeArgs[ap.Param] {
							continue
						}
						if cp, ok := callArgParams[ap.Param]; ok {
							addAppendParam(&ops.AppendParams, cp, valMask(a))
						} else {
							ops.WritesPtr |= valMask(a)
						}
					}
				}
			}
		}

		isCopyableExpr := func(e ast.Expr) bool {
			switch ast.Unparen(e).(type) {
			case *ast.Ident, *ast.SelectorExpr, *ast.IndexExpr, *ast.StarExpr:
				return true
			}
			return false
		}

		ast.Inspect(fd.Body, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.FuncLit:
				if lsig, ok := c.info.TypeOf(n).(*types.Signature); ok {
					litRec := c.deferMayRecover(n.Body)
					for v := range lsig.Results().Variables() {
						if litRec || (v.Name() != "" && v.Name() != "_") {
							ops.Mask |= valMask(v.Type())
						}
					}
				}
			case *ast.IncDecStmt:
				ul := ast.Unparen(n.X)
				switch ul.(type) {
				case *ast.IndexExpr, *ast.SelectorExpr:
					if indirect(ul) {
						m := valMask(c.info.TypeOf(ul))
						ops.WritesPtr |= m
						ops.ReadsPtr |= m
					}
				}
			case *ast.AssignStmt:
				for _, r := range n.Rhs {
					if isCopyableExpr(r) {
						ops.Copies |= valMask(c.info.TypeOf(r))
					}
				}
				for _, l := range n.Lhs {
					switch ul := ast.Unparen(l).(type) {
					case *ast.IndexExpr:
						if sl, ok := under(c.info.TypeOf(ul.X)).(*types.Slice); ok {
							ops.WritesPtr |= valMask(sl.Elem())
						} else if indirect(ul) {
							ops.WritesPtr |= valMask(c.info.TypeOf(ul))
						}
					case *ast.SelectorExpr:
						if indirect(ul) {
							ops.WritesPtr |= valMask(c.info.TypeOf(ul))
						}
					}
				}
			case *ast.ReturnStmt:
				for _, r := range n.Results {
					if isCopyableExpr(r) {
						ops.Copies |= valMask(c.info.TypeOf(r))
					}
				}
			case *ast.RangeStmt:
				if n.Value != nil && !isBlank(n.Value) {
					ops.Copies |= valMask(c.info.TypeOf(n.Value))
				}
			case *ast.SendStmt:
				if isCopyableExpr(n.Value) {
					ops.Copies |= valMask(c.info.TypeOf(n.Value))
				}
			case *ast.StarExpr:
				if p, ok := under(c.info.TypeOf(n.X)).(*types.Pointer); ok {
					m := valMask(p.Elem())
					if lhsStar[n] {
						ops.WritesPtr |= m
						if lhsCompoundStar[n] {
							ops.ReadsPtr |= m
						}
					} else {
						ops.ReadsPtr |= m
						if !addrOperand[n] {
							ops.Copies |= m
						}
					}
				}
			case *ast.ValueSpec:
				if len(n.Values) == 0 {
					for _, id := range n.Names {
						if id.Name == "_" {
							continue
						}
						if v, ok := c.info.Defs[id].(*types.Var); ok {
							ops.Mask |= valMask(v.Type())
						}
					}
				} else {
					for _, r := range n.Values {
						if isCopyableExpr(r) {
							ops.Copies |= valMask(c.info.TypeOf(r))
						}
					}
				}
			case *ast.CompositeLit:
				typ := c.info.TypeOf(n)
				if typ == nil {
					return true
				}
				for _, el := range n.Elts {
					if kv, ok := el.(*ast.KeyValueExpr); ok {
						if isCopyableExpr(kv.Key) {
							if _, isMap := under(typ).(*types.Map); isMap {
								ops.Copies |= valMask(c.info.TypeOf(kv.Key))
							}
						}
						el = kv.Value
					}
					if isCopyableExpr(el) {
						ops.Copies |= valMask(c.info.TypeOf(el))
					}
				}
				u := under(typ)
				if p, ok := u.(*types.Pointer); ok {
					u = under(p.Elem())
				}
				switch u := u.(type) {
				case *types.Struct:
					set := map[string]bool{}
					for i, el := range n.Elts {
						if kv, ok := el.(*ast.KeyValueExpr); ok {
							if id, ok := kv.Key.(*ast.Ident); ok {
								set[id.Name] = true
							}
						} else if i < u.NumFields() {
							set[u.Field(i).Name()] = true
						}
					}
					for i := range u.NumFields() {
						field := u.Field(i)
						if !set[field.Name()] {
							ops.Mask |= valMask(field.Type())
						}
					}
				case *types.Array:
					if int64(len(n.Elts)) < u.Len() {
						ops.Mask |= valMask(u.Elem())
					}
				case *types.Slice:
					if maxLen, keyed := sliceLitLen(c.info, n); keyed && int64(len(n.Elts)) < maxLen {
						ops.Mask |= valMask(u.Elem())
					}
				}
			case *ast.CallExpr:
				if tv := c.info.Types[n.Fun]; tv.IsType() && len(n.Args) == 1 {
					to := tv.Type
					from := c.info.TypeOf(n.Args[0])
					if isCopyableExpr(n.Args[0]) {
						ops.Copies |= valMask(from)
					}
					if tp, ok := types.Unalias(to).(*types.TypeParam); ok && from != to {
						ops.Mask |= valMask(tp)
					} else if p, ok := under(to).(*types.Pointer); ok {
						if tp, ok := types.Unalias(p.Elem()).(*types.TypeParam); ok && !c.info.Types[n.Args[0]].IsNil() {
							if pf, ok := under(from).(*types.Pointer); !ok || types.Unalias(pf.Elem()) != tp {
								ops.Mask |= valMask(tp)
							}
						}
					}
					return true
				}
				switch callee := typeutil.Callee(c.info, n).(type) {
				case *types.Builtin:
					switch callee.Name() {
					case "new":
						if len(n.Args) == 1 {
							if c.info.Types[n.Args[0]].IsType() {
								ops.Mask |= valMask(c.info.TypeOf(n.Args[0]))
							} else if isCopyableExpr(n.Args[0]) {
								ops.Copies |= valMask(c.info.TypeOf(n.Args[0]))
							}
						}
					case "panic":
						if len(n.Args) == 1 && isCopyableExpr(n.Args[0]) {
							ops.Copies |= valMask(c.info.TypeOf(n.Args[0]))
						}
					case "make":
						if sl, ok := under(c.info.TypeOf(n)).(*types.Slice); ok {
							capZero := false
							if len(n.Args) == 2 {
								capZero = isConstZero(c.info, n.Args[1])
							} else if len(n.Args) == 3 {
								capZero = isConstZero(c.info, n.Args[2])
							}
							if !capZero {
								ops.Mask |= valMask(sl.Elem())
							}
						}
					case "copy":
						if len(n.Args) >= 1 {
							if sl, ok := under(c.info.TypeOf(n.Args[0])).(*types.Slice); ok {
								m := valMask(sl.Elem())
								if !ss.safeCopyCalls[n] {
									ops.WritesPtr |= m
								}
								ops.Copies |= m
							}
						}
						if len(n.Args) >= 2 {
							if sl, ok := under(c.info.TypeOf(n.Args[1])).(*types.Slice); ok {
								ops.ReadsPtr |= valMask(sl.Elem())
							}
						}
					case "append":
						if len(n.Args) >= 2 {
							if sl, ok := under(c.info.TypeOf(n.Args[0])).(*types.Slice); ok {
								m := valMask(sl.Elem())
								ops.Copies |= m
								if !ss.safeAppendCalls[n] {
									if pi, ok := ss.appendParamOf[n]; ok {
										addAppendParam(&ops.AppendParams, pi, m)
									} else {
										ops.WritesPtr |= m
									}
								}
							}
							if n.Ellipsis.IsValid() {
								if sl, ok := under(c.info.TypeOf(n.Args[1])).(*types.Slice); ok {
									ops.ReadsPtr |= valMask(sl.Elem())
								}
							}
						}
					case "clear":
						if len(n.Args) >= 1 {
							argT := c.info.TypeOf(n.Args[0])
							if sl, ok := under(argT).(*types.Slice); ok {
								m := valMask(sl.Elem())
								ops.Mask |= m
								ops.WritesPtr |= m
							} else if tp, ok := types.Unalias(argT).(*types.TypeParam); ok {
								if it, ok := tp.Constraint().Underlying().(*types.Interface); ok {
									for et := range it.EmbeddedTypes() {
										if un, ok := et.(*types.Union); ok {
											for term := range un.Terms() {
												if sl, ok := under(term.Type()).(*types.Slice); ok {
													m := valMask(sl.Elem())
													ops.Mask |= m
													ops.WritesPtr |= m
												}
											}
										} else if sl, ok := under(et).(*types.Slice); ok {
											m := valMask(sl.Elem())
											ops.Mask |= m
											ops.WritesPtr |= m
										}
									}
								}
							}
						}
					}
				case *types.Func:
					recordCallee(n, calleeFunc(c.info, n), funcIdent(called(c.info, n)))
					for _, a := range n.Args {
						if isCopyableExpr(a) {
							ops.Copies |= valMask(c.info.TypeOf(a))
						}
					}
				default:
					for _, a := range n.Args {
						if isCopyableExpr(a) {
							ops.Copies |= valMask(c.info.TypeOf(a))
						}
					}
				}
			case *ast.IndexExpr:
				if !lhsIndex[n] && !discardExpr[n] {
					if m, ok := under(c.info.TypeOf(n.X)).(*types.Map); ok {
						ops.Mask |= valMask(m.Elem())
					}
				}
				if !lhsIndex[n] && !addrOperand[n] {
					ops.Copies |= valMask(c.info.TypeOf(n))
					if indirect(n) {
						ops.ReadsPtr |= valMask(c.info.TypeOf(n))
					}
				}
				if fn := c.funcRefExpr(n.X); fn != nil {
					recordCallee(nil, fn, funcIdent(n.X))
				}
			case *ast.IndexListExpr:
				if fn := c.funcRefExpr(n.X); fn != nil {
					recordCallee(nil, fn, funcIdent(n.X))
				}
			case *ast.SelectorExpr:
				if s := c.info.Selections[n]; s != nil && s.Kind() == types.FieldVal && !lhsSel[n] && !addrOperand[n] && indirect(n) {
					ops.ReadsPtr |= valMask(c.info.TypeOf(n))
				}
				if s := c.info.Selections[n]; s != nil && (s.Kind() == types.MethodVal || s.Kind() == types.MethodExpr) {
					if fn, ok := s.Obj().(*types.Func); ok {
						recordCallee(nil, fn, n.Sel)
						if s.Kind() == types.MethodVal && fn.Signature().Recv() != nil {
							ptrRecv := isPtr(fn.Signature().Recv().Type())
							if ptrRecv && !isPtr(s.Recv()) {
								ops.Addrs |= valMask(s.Recv())
							} else if !ptrRecv && !types.IsInterface(recvType(fn)) && isPtr(s.Recv()) {
								if p, ok := under(s.Recv()).(*types.Pointer); ok {
									m := valMask(p.Elem())
									ops.ReadsPtr |= m
									ops.Copies |= m
								}
							} else if !ptrRecv && !isPtr(s.Recv()) {
								ops.Copies |= valMask(s.Recv())
							}
						}
					}
				}
			case *ast.UnaryExpr:
				if n.Op == token.AND {
					ops.Addrs |= valMask(c.info.TypeOf(n.X))
				} else if n.Op == token.ARROW && !discardExpr[n] {
					if ch, ok := under(c.info.TypeOf(n.X)).(*types.Chan); ok {
						ops.Mask |= valMask(ch.Elem())
					}
				}
			case *ast.TypeAssertExpr:
				if n.Type != nil && !discardExpr[n] {
					t := c.info.TypeOf(n.Type)
					ops.Asserts |= valMask(t)
					if _, isTup := c.info.TypeOf(n).(*types.Tuple); isTup {
						ops.Mask |= valMask(t)
					}
				}
			case *ast.TypeSwitchStmt:
				for _, stmt := range n.Body.List {
					if cc, ok := stmt.(*ast.CaseClause); ok {
						for _, e := range cc.List {
							ops.Asserts |= valMask(c.info.TypeOf(e))
						}
					}
				}
			}
			return true
		})
		c.zeroTypeParams[fn] = ops
	}

	changed := true
	for changed {
		changed = false
		for _, g := range gens {
			cur := c.zeroTypeParams[g.fn]
			next := cur
			next.AppendParams = slices.Clone(cur.AppendParams)
			var tpValMask func(t types.Type, seen map[*types.Named]bool) uint64
			tpValMask = func(t types.Type, seen map[*types.Named]bool) uint64 {
				if t == nil {
					return 0
				}
				t = types.Unalias(t)
				if tp, ok := t.(*types.TypeParam); ok {
					if bit, ok := g.tpBit[tp]; ok {
						return 1 << bit
					}
					return 0
				}
				if n, ok := t.(*types.Named); ok {
					if seen[n] {
						return 0
					}
					seen[n] = true
				}
				switch u := t.Underlying().(type) {
				case *types.Struct:
					var m uint64
					for field := range u.Fields() {
						m |= tpValMask(field.Type(), seen)
					}
					return m
				case *types.Array:
					if u.Len() > 0 {
						return tpValMask(u.Elem(), seen)
					}
				}
				return 0
			}
			for _, e := range g.edges {
				cm := c.zeroTypeParams[e.callee]
				if cm.isZero() {
					continue
				}
				for i, a := range e.args {
					if i >= 64 {
						break
					}
					bit := uint64(1) << i
					if cm.Mask&bit != 0 {
						next.Mask |= tpValMask(a, map[*types.Named]bool{})
					}
					if cm.ReadsPtr&bit != 0 {
						next.ReadsPtr |= tpValMask(a, map[*types.Named]bool{})
					}
					if cm.WritesPtr&bit != 0 {
						next.WritesPtr |= tpValMask(a, map[*types.Named]bool{})
					}
					if cm.Copies&bit != 0 {
						next.Copies |= tpValMask(a, map[*types.Named]bool{})
					}
					if cm.Addrs&bit != 0 {
						next.Addrs |= tpValMask(a, map[*types.Named]bool{})
					}
					if cm.Asserts&bit != 0 {
						next.Asserts |= tpValMask(a, map[*types.Named]bool{})
					}
					for _, ap := range cm.AppendParams {
						if ap.TpMask&bit == 0 {
							continue
						}
						if e.safeAppendArgs[ap.Param] {
							continue
						}
						if cp, ok := e.argParamOf[ap.Param]; ok {
							addAppendParam(&next.AppendParams, cp, tpValMask(a, map[*types.Named]bool{}))
						} else {
							next.WritesPtr |= tpValMask(a, map[*types.Named]bool{})
						}
					}
				}
			}
			if !zeroOpsEqual(next, cur) {
				c.zeroTypeParams[g.fn] = next
				changed = true
			}
		}
	}

	for _, g := range gens {
		if m := c.zeroTypeParams[g.fn]; !m.isZero() && (g.fn.Exported() || g.fn.Signature().Recv() != nil) {
			fact := m
			c.pass.ExportObjectFact(g.fn, &fact)
		}
	}
}

func calleeFunc(info *types.Info, e *ast.CallExpr) *types.Func {
	if sel, ok := called(info, e).(*ast.SelectorExpr); ok {
		if s := info.Selections[sel]; s != nil {
			if fn, ok := s.Obj().(*types.Func); ok {
				return fn
			}
		}
	}
	fn, _ := typeutil.Callee(info, e).(*types.Func)
	return fn
}

func (c *checker) funcRefExpr(e ast.Expr) *types.Func {
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		fn, _ := c.info.Uses[e].(*types.Func)
		return fn
	case *ast.SelectorExpr:
		if s := c.info.Selections[e]; s != nil {
			fn, _ := s.Obj().(*types.Func)
			return fn
		}
		fn, _ := c.info.Uses[e.Sel].(*types.Func)
		return fn
	}
	return nil
}

func isConstZero(info *types.Info, e ast.Expr) bool {
	tv := info.Types[e]
	if tv.Value == nil {
		return false
	}
	v, ok := constant.Int64Val(constant.ToInt(tv.Value))
	return ok && v == 0
}

func sliceLitLen(info *types.Info, lit *ast.CompositeLit) (maxLen int64, keyed bool) {
	var idx int64
	for _, el := range lit.Elts {
		if kv, ok := el.(*ast.KeyValueExpr); ok {
			keyed = true
			if tv := info.Types[kv.Key]; tv.Value != nil {
				if k, ok := constant.Int64Val(constant.ToInt(tv.Value)); ok {
					idx = k
				}
			}
		}
		idx++
		if idx > maxLen {
			maxLen = idx
		}
	}
	return maxLen, keyed
}

func (c *checker) hasAccess(t types.Type) bool {
	return c.hasAccessKey(typeKey(t))
}

func (c *checker) hasAccessKey(tk string) bool {
	return c.opKey(tk, "read") != nil || c.opKey(tk, "write") != nil
}

// rule parses "[(x T, ...)] A && B gives C" or "A becomes B".
func (c *checker) rule(d directive, last bool) (Rule, error) {
	text := strings.TrimSpace(d.text)
	r := Rule{}
	vars := map[string]symbol{}
	varTypes := map[string]types.Type{}
	if strings.HasPrefix(text, "(") {
		depth := 0
		end := -1
		for i := 0; i < len(text); i++ {
			switch text[i] {
			case '(':
				depth++
			case ')':
				depth--
				if depth == 0 {
					end = i
				}
			}
			if end >= 0 {
				break
			}
		}
		if end > 0 {
			if e, err := parser.ParseExpr("func" + text[:end+1]); err == nil {
				if ft, ok := e.(*ast.FuncType); ok && ft.Params != nil && len(ft.Params.List) > 0 {
					allNamed := true
					for _, field := range ft.Params.List {
						if len(field.Names) == 0 {
							allNamed = false
							break
						}
					}
					if allNamed {
						info := &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{}}
						if err := types.CheckExpr(c.pass.Fset, c.pkg, d.pos, e, info); err != nil && c.reading == "" {
							return r, err
						}
						if sig, ok := info.TypeOf(e).(*types.Signature); ok {
							for v := range sig.Params().Variables() {
								pv := idOpen + "x_" + v.Name() + idClose
								vars[v.Name()] = symbol{t: pv, typ: v.Type()}
								varTypes[pv] = v.Type()
								wantType := ""
								if !types.IsInterface(v.Type()) && v.Type() != types.Typ[types.Invalid] {
									wantType = canonType(v.Type())
								}
								r.Vars = append(r.Vars, [2]string{pv, wantType})
							}
							text = strings.TrimSpace(text[end+1:])
						}
					}
				}
			}
		}
	}
	lhs, rhs, ok := splitKeyword(text, "gives", false)
	if !ok {
		lhs, rhs, ok = splitKeyword(text, "becomes", false)
		r.Becomes = true
	}
	if !ok {
		return r, fmt.Errorf("want \"A gives B\" or \"A becomes B\"")
	}
	k := &compiler{c: c, pos: d.pos, free: true, lookup: func(n string) (symbol, error) {
		if n == "nil" || n == "true" || n == "false" {
			return symbol{}, fmt.Errorf("a constant")
		}
		if s, ok := vars[n]; ok {
			return s, nil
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
	if r.Becomes {
		if len(then) != 1 || then[0].Token == "" {
			return r, fmt.Errorf("the conclusion must be one token")
		}
		r.Then = then[0]
		if len(as) != 1 || as[0].Token == "" {
			return r, fmt.Errorf("only one token can become another")
		}
		if c.kind(as[0].Token) == Fact && c.kind(r.Then.Token) != Fact && !strings.HasPrefix(r.Then.Token, readPrefix) {
			return r, fmt.Errorf("a fact can't become the %s %s, because a fact can be used again and again", c.kind(r.Then.Token), c.show(r.Then))
		}
		return r, nil
	}
	if len(then) != 1 || (then[0].Token == "" && len(then[0].Cmp) != 1) {
		return r, fmt.Errorf("the conclusion must be one token or comparison")
	}
	r.Then = then[0]
	if r.Then.Token != "" {
		if c.kind(r.Then.Token) != Fact && !strings.HasPrefix(r.Then.Token, readPrefix) {
			return r, fmt.Errorf("a rule can't give the permit %s, because it could be used again and again", c.show(r.Then))
		}
	} else if !last {
		owned := false
		cmp := r.Then.Cmp[0]
		for pv, vt := range varTypes {
			if n := namedOf(vt); n != nil && n.Obj().Pkg() == c.pkg {
				if strings.Contains(cmp.A, pv) || strings.Contains(cmp.B, pv) {
					owned = true
					break
				}
			}
		}
		if !owned {
			return r, fmt.Errorf("a comparison rule must conclude about a type declared in this package")
		}
	}
	for _, a := range as {
		if len(a.Or) > 0 || a.Token != "" && c.kind(a.Token) != Fact {
			return r, fmt.Errorf("a rule can only start from facts and comparisons")
		}
	}
	return r, nil
}

// deferMayRecover reports whether body defers a call that may recover from a
// panic. It mirrors fn.mayRecover.
func (c *checker) deferMayRecover(body *ast.BlockStmt) bool {
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.DeferStmt:
			if lit, ok := ast.Unparen(n.Call.Fun).(*ast.FuncLit); ok {
				if recovers(c.info, lit.Body) {
					found = true
				}
				return false
			}
			switch o := typeutil.Callee(c.info, n.Call).(type) {
			case *types.Func:
				if types.IsInterface(recvType(o)) || c.recovers[funcKey(o)] {
					found = true
				}
			case *types.Builtin:
				if o.Name() == "recover" {
					found = true
				}
			default:
				if !c.info.Types[n.Call.Fun].IsType() {
					found = true
				}
			}
		}
		return true
	})
	return found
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
					if (op == "new" || op == "recv") && verb == "provides" {
						c.pass.Reportf(d.pos, "audit: on %s", d.text)
					}
				}
			}
		}
	}
}

func dumpEvents(pass *analysis.Pass, filter string) error {
	var ghosts []lower.GhostHint
	for _, file := range pass.Files {
		var bodies [][2]token.Pos
		for _, d := range file.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && fd.Body != nil {
				bodies = append(bodies, [2]token.Pos{fd.Body.Pos(), fd.Body.End()})
			}
		}
		inBody := func(p token.Pos) bool {
			for _, b := range bodies {
				if b[0] <= p && p <= b[1] {
					return true
				}
			}
			return false
		}
		for _, g := range file.Comments {
			for _, d := range parseDirectives(g) {
				if !inBody(d.pos) {
					continue
				}
				verb := d.verb
				text := d.text
				if d.assume && verb != "assume" {
					text = strings.TrimSpace(verb + " " + text)
					verb = "assume"
				}
				ghosts = append(ghosts, lower.GhostHint{
					Pos:    d.pos,
					Verb:   verb,
					Text:   text,
					IsLoop: verb == "invariant",
				})
			}
		}
	}
	epkg, err := lower.Package(pass.Fset, pass.Pkg, pass.Files, pass.TypesInfo, ghosts)
	if err != nil {
		return err
	}
	names := strings.Split(filter, ",")
	match := func(name string) bool {
		if filter == "*" {
			return true
		}
		for _, n := range names {
			n = strings.TrimSpace(n)
			if n != "" && (n == name || strings.HasSuffix(name, "."+n)) {
				return true
			}
		}
		return false
	}
	for _, f := range epkg.Funcs {
		if len(f.Blocks) == 0 || !match(f.Name) {
			continue
		}
		pos := f.Pos
		if !pos.IsValid() {
			pos = pass.Files[0].Name.Pos()
		}
		pass.Reportf(pos, "events:\n%s", events.FormatFunc(f, pass.Fset))
	}
	return nil
}

// conversions checks that contracts survive conversion to an interface, and
// use as a type argument whose constraint has methods.
func (c *checker) conversions() {
	needMethodRefines := c.hasAnyNewReq || len(c.defs) > 0 || len(c.hiddenStrict) > 0
	needAssertIface := false
	for _, ct := range c.contracts {
		if c.hasSpecObligation(ct) {
			needAssertIface = true
			needMethodRefines = true
		} else if !needMethodRefines && c.matters(ct) {
			needMethodRefines = true
		}
		if needMethodRefines && needAssertIface {
			break
		}
	}
	hasChanOp := false
	for k := range c.ops {
		if strings.HasSuffix(k, "#send") || strings.HasSuffix(k, "#recv") || strings.HasSuffix(k, "#close") {
			hasChanOp = true
			break
		}
	}
	needInstances := needMethodRefines || hasChanOp || len(c.special) > 0 ||
		len(c.elemInvariants) > 0 || len(c.mapInvariants) > 0 ||
		len(c.invariants) > 0 || len(c.structInvariants) > 0 || len(c.consts) > 0

	if needMethodRefines || hasChanOp {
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
	}
	if needInstances && len(c.info.Instances) > 0 {
		directCallIdent := map[*ast.Ident]bool{}
		directCallExpr := map[*ast.Ident]*ast.CallExpr{}
		enclosingDecl := map[*ast.Ident]*ast.FuncDecl{}
		for _, file := range c.pass.Files {
			for _, d := range file.Decls {
				fd, _ := d.(*ast.FuncDecl)
				ast.Inspect(d, func(n ast.Node) bool {
					if call, ok := n.(*ast.CallExpr); ok && !c.info.Types[call.Fun].IsType() {
						if id := funcIdent(called(c.info, call)); id != nil {
							directCallIdent[id] = true
							directCallExpr[id] = call
							if fd != nil {
								enclosingDecl[id] = fd
							}
						}
					}
					return true
				})
			}
		}
		declSliceCache := map[*ast.FuncDecl]sliceSafety{}
		instIDs := slices.SortedFunc(maps.Keys(c.info.Instances), func(a, b *ast.Ident) int {
			return cmp.Compare(a.Pos(), b.Pos())
		})
		for _, id := range instIDs {
			inst := c.info.Instances[id]
			var tps *types.TypeParamList
			instFK := ""
			switch obj := c.info.Uses[id].(type) {
			case *types.Func:
				orig := obj.Origin()
				tps = orig.Signature().TypeParams()
				instFK = funcKey(orig)
				if ops := c.typeParamOps(orig); !ops.isZero() {
					var safeArgs map[int]bool
					if len(ops.AppendParams) > 0 {
						if call := directCallExpr[id]; call != nil {
							if fd := enclosingDecl[id]; fd != nil && fd.Body != nil {
								ss, ok := declSliceCache[fd]
								if !ok {
									if fobj, ok := c.info.Defs[fd.Name].(*types.Func); ok {
										ss = c.analyzeSliceSafety(fd, fd.Body, fobj.Signature(), c.typeParamOps)
									}
									declSliceCache[fd] = ss
								}
								safeArgs = ss.safeAppendArgs[call]
							} else if len(call.Args) != 1 || !isTuple(c.info, call.Args[0]) {
								for i, a := range call.Args {
									if c.isSafeAppendBaseExpr(a, c.typeParamOps) {
										if safeArgs == nil {
											safeArgs = map[int]bool{}
										}
										safeArgs[i] = true
									}
								}
							}
						}
					}
					off := orig.Signature().RecvTypeParams().Len()
					for i := range inst.TypeArgs.Len() {
						if off+i < 64 {
							c.checkTypeParamArg(id.Pos(), orig, inst.TypeArgs.At(i), ops, uint64(1)<<(off+i), safeArgs)
						}
					}
				}
			case *types.TypeName:
				switch t := obj.Type().(type) {
				case *types.Named:
					tps = t.Origin().TypeParams()
				case *types.Alias:
					tps = t.Origin().TypeParams()
				}
			}
			for i := range min(tps.Len(), inst.TypeArgs.Len()) {
				c.convertInst(id.Pos(), inst.TypeArgs.At(i), tps.At(i).Constraint(), instFK, directCallIdent[id])
			}
		}
	}
	if needAssertIface || needMethodRefines {
		for _, file := range c.pass.Files {
			ast.Inspect(file, func(n ast.Node) bool {
				switch n := n.(type) {
				case *ast.TypeAssertExpr:
					if n.Type != nil {
						c.assertInterface(n.Pos(), c.info.TypeOf(n.X), c.info.TypeOf(n.Type))
					}
				case *ast.SelectorExpr:
					if s := c.info.Selections[n]; s != nil && (s.Kind() == types.MethodVal || s.Kind() == types.MethodExpr) {
						if fn, ok := s.Obj().(*types.Func); ok {
							orig := fn.Origin()
							if orig == nil {
								orig = fn
							}
							if orig.Signature().RecvTypeParams().Len() > 0 {
								if ops := c.typeParamOps(orig); ops.Asserts != 0 {
									args := c.instTypeArgs(fn, n.Sel)
									for i, a := range args {
										if i >= 64 {
											break
										}
										if ops.Asserts&(uint64(1)<<i) != 0 {
											if _, isIface := a.Underlying().(*types.Interface); isIface {
												c.assertInterface(n.Sel.Pos(), types.Universe.Lookup("any").Type(), a)
											}
										}
									}
								}
							}
						}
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
}

func (c *checker) visiblePkgs() map[string]*types.Package {
	if c.pkgsCache != nil {
		return c.pkgsCache
	}
	pkgs := map[string]*types.Package{}
	var walkPkgs func(p *types.Package)
	walkPkgs = func(p *types.Package) {
		if p == nil || pkgs[p.Path()] != nil {
			return
		}
		pkgs[p.Path()] = p
		for _, q := range p.Imports() {
			walkPkgs(q)
		}
	}
	walkPkgs(c.pkg)
	c.pkgsCache = pkgs
	return pkgs
}

func (c *checker) getStrictTypes() []types.Type {
	if c.strictTypesDone {
		return c.strictTypes
	}
	c.strictTypesDone = true
	seenNamed := map[*types.Named]bool{}
	var addType func(t types.Type)
	addType = func(t types.Type) {
		if t == nil {
			return
		}
		t = types.Unalias(t)
		if p, ok := t.(*types.Pointer); ok {
			t = types.Unalias(p.Elem())
		}
		n, ok := t.(*types.Named)
		if !ok || seenNamed[n] {
			return
		}
		if _, isIface := n.Underlying().(*types.Interface); isIface {
			return
		}
		seenNamed[n] = true
		for _, cand := range []types.Type{n, types.NewPointer(n)} {
			ms := types.NewMethodSet(cand)
			strict := false
			for sel := range ms.Methods() {
				cm, ok := sel.Obj().(*types.Func)
				if !ok {
					continue
				}
				if c.refines(c.effectiveMethodContract(cm), nil) != "" {
					strict = true
					break
				}
				idx := sel.Index()
				for k := 1; k < len(idx); k++ {
					if field := embedded(cand, idx[:k]); len(c.defsOf(field)) > 0 {
						strict = true
						break
					}
				}
				if strict {
					break
				}
			}
			if strict {
				c.strictTypes = append(c.strictTypes, cand)
			}
		}
	}
	for _, obj := range c.info.Defs {
		if tn, ok := obj.(*types.TypeName); ok {
			addType(tn.Type())
		}
	}
	for _, tv := range c.info.Types {
		addType(tv.Type)
	}
	for _, inst := range c.info.Instances {
		if inst.TypeArgs != nil {
			for i := range inst.TypeArgs.Len() {
				addType(inst.TypeArgs.At(i))
			}
		}
	}
	// Include concrete types from visible imported packages that have method
	// contracts or defs, even if this package never names them directly.
	pkgs := c.visiblePkgs()
	addFromKey := func(k string) {
		i := strings.LastIndex(k, ".")
		if i < 0 || pkgs[k[:i]] != nil {
			return
		}
		j := strings.LastIndex(k[:i], ".")
		if j < 0 {
			return
		}
		if p := pkgs[k[:j]]; p != nil {
			if tn, ok := p.Scope().Lookup(k[j+1 : i]).(*types.TypeName); ok {
				addType(tn.Type())
			}
		}
	}
	for _, k := range slices.Sorted(maps.Keys(c.contracts)) {
		addFromKey(k)
	}
	for _, k := range slices.Sorted(maps.Keys(c.defs)) {
		addFromKey(c.defs[k].Field)
	}
	slices.SortFunc(c.strictTypes, func(a, b types.Type) int {
		return strings.Compare(canonType(a), canonType(b))
	})
	return c.strictTypes
}

func (c *checker) assertInterface(pos token.Pos, from, to types.Type) {
	if from == nil || to == nil {
		return
	}
	it, ok := to.Underlying().(*types.Interface)
	if !ok {
		return
	}
	fromIface, _ := from.Underlying().(*types.Interface)
	for im := range it.Methods() {
		spec := c.contract(im)
		obj, _, _ := types.LookupFieldOrMethod(from, true, im.Pkg(), im.Name())
		if cm, ok := obj.(*types.Func); ok {
			if cm != im {
				if why := c.refines(c.effectiveMethodContract(cm), spec); why != "" {
					c.errorf(pos, "asserting %s to %s can't prove method %s %s", c.str(from), c.str(to), im.Name(), why)
				}
			}
			continue
		}
		if spec != nil {
			if why := c.refines(nil, spec); why != "" {
				c.errorf(pos, "asserting %s to %s can't prove method %s %s", c.str(from), c.str(to), im.Name(), why)
				continue
			}
		}
		if fromIface == nil {
			continue
		}
		reported := false
		for _, ct := range c.getStrictTypes() {
			if !types.Implements(ct, fromIface) || !types.Implements(ct, it) {
				continue
			}
			cobj, idx, _ := types.LookupFieldOrMethod(ct, true, im.Pkg(), im.Name())
			cm, ok := cobj.(*types.Func)
			if !ok {
				continue
			}
			hidden := false
			for k := 1; k < len(idx); k++ {
				if field := embedded(ct, idx[:k]); len(c.defsOf(field)) > 0 {
					c.errorf(pos, "asserting %s to %s could reach %s.%s and hide who uses what its field %s stands for", c.str(from), c.str(to), c.str(ct), im.Name(), field[strings.LastIndex(field, ".")+1:])
					hidden = true
					reported = true
					break
				}
			}
			if hidden {
				break
			}
			if why := c.refines(c.effectiveMethodContract(cm), spec); why != "" {
				c.errorf(pos, "asserting %s to %s could reach %s.%s, which %s", c.str(from), c.str(to), c.str(ct), im.Name(), why)
				reported = true
				break
			}
		}
		if reported || len(c.hiddenStrict) == 0 {
			continue
		}
		imSig := methodSigKey(im.Signature())
		pkgs := c.visiblePkgs()
		for _, hs := range c.hiddenStrict {
			if hs.Method != im.Name() || hs.Sig != imSig {
				continue
			}
			// If this non-generic type is directly resolvable in a visible
			// package scope, getStrictTypes() already checked it accurately
			// with types.Implements.
			if !hs.Generic && hs.PkgPath != "" && hs.TypeName != "" {
				if p := pkgs[hs.PkgPath]; p != nil {
					if tn, ok := p.Scope().Lookup(hs.TypeName).(*types.TypeName); ok {
						if n, ok := types.Unalias(tn.Type()).(*types.Named); ok && n.Origin().TypeParams().Len() == 0 {
							continue
						}
					}
				}
			}
			if hs.HiddenField != "" {
				c.errorf(pos, "asserting %s to %s could reach %s.%s and hide who uses what its field %s stands for", c.str(from), c.str(to), hs.Type, im.Name(), hs.HiddenField)
				break
			}
			why := hs.Why
			if ct := c.contracts[hs.FuncKey]; ct != nil {
				why = c.refines(ct, spec)
			} else if spec != nil {
				why = ""
			}
			if why != "" {
				c.errorf(pos, "asserting %s to %s could reach %s.%s, which %s", c.str(from), c.str(to), hs.Type, im.Name(), why)
				break
			}
		}
	}
}

func constraintHasUnderlying(it *types.Interface, from types.Type, match func(types.Type) bool) bool {
	if it.IsMethodSet() {
		return false
	}
	var walk func(t types.Type) bool
	walk = func(t types.Type) bool {
		switch u := types.Unalias(t).(type) {
		case *types.Union:
			for term := range u.Terms() {
				if walk(term.Type()) {
					return true
				}
			}
		case *types.Interface:
			for e := range u.EmbeddedTypes() {
				if walk(e) {
					return true
				}
			}
		default:
			if match(u.Underlying()) && typeKey(u) != typeKey(from) {
				return true
			}
		}
		return false
	}
	return walk(it)
}

func stdlibSliceInvAllowed(fk string, directCall bool) bool {
	switch fk {
	case "slices.Clone", "slices.Clip", "slices.Grow", "slices.Reverse",
		"slices.Concat", "slices.Repeat",
		"slices.Sort", "slices.SortFunc", "slices.SortStableFunc",
		"slices.BinarySearch", "slices.BinarySearchFunc",
		"slices.Contains", "slices.ContainsFunc",
		"slices.Index", "slices.IndexFunc",
		"slices.Equal", "slices.EqualFunc",
		"slices.Compare", "slices.CompareFunc",
		"slices.Min", "slices.MinFunc", "slices.Max", "slices.MaxFunc",
		"slices.IsSorted", "slices.IsSortedFunc",
		"slices.Values", "slices.All", "slices.Backward", "slices.Chunk":
		return true
	case "slices.Insert", "slices.Replace",
		"slices.Delete", "slices.DeleteFunc", "slices.Compact", "slices.CompactFunc":
		return directCall
	}
	return false
}

func stdlibMapInvAllowed(fk string, directCall bool) bool {
	switch fk {
	case "maps.Clone", "maps.Equal", "maps.EqualFunc",
		"maps.DeleteFunc", "maps.Keys", "maps.Values", "maps.All":
		return true
	case "maps.Copy":
		return directCall
	}
	return false
}

func (c *checker) convert(pos token.Pos, from, to types.Type) {
	c.convertInst(pos, from, to, "", false)
}

func (c *checker) convertInst(pos token.Pos, from, to types.Type, instFK string, directCall bool) {
	it, ok := to.Underlying().(*types.Interface)
	if !ok {
		return
	}
	if _, isChan := from.Underlying().(*types.Chan); isChan && constraintHasUnderlying(it, from, func(u types.Type) bool { _, ok := u.(*types.Chan); return ok }) {
		if c.op(from, "send") != nil || c.op(from, "recv") != nil || c.op(from, "close") != nil {
			c.errorf(pos, "using %s as %s would lose its channel contract", c.str(from), c.str(to))
		}
	}
	if !isPtr(from) && len(c.elemInvariants) > 0 {
		if _, isSlice := from.Underlying().(*types.Slice); isSlice && len(c.elemInvariants[typeKey(from)]) > 0 && !stdlibSliceInvAllowed(instFK, directCall) &&
			constraintHasUnderlying(it, from, func(u types.Type) bool { _, ok := u.(*types.Slice); return ok }) {
			c.errorf(pos, "using %s as %s could break its slice element invariant", c.str(from), c.str(to))
		}
	}
	if !isPtr(from) && len(c.mapInvariants) > 0 {
		if _, isMap := from.Underlying().(*types.Map); isMap && len(c.mapInvariants[typeKey(from)]) > 0 && !stdlibMapInvAllowed(instFK, directCall) &&
			constraintHasUnderlying(it, from, func(u types.Type) bool { _, ok := u.(*types.Map); return ok }) {
			c.errorf(pos, "using %s as %s could break its map invariant", c.str(from), c.str(to))
		}
	}
	if !isPtr(from) {
		if _, isStruct := from.Underlying().(*types.Struct); isStruct && (c.typeHasInvariants(from) || c.hasConst(from) != nil) &&
			constraintHasUnderlying(it, from, func(u types.Type) bool { _, ok := u.(*types.Struct); return ok }) {
			c.errorf(pos, "using %s as %s could break its struct contract", c.str(from), c.str(to))
		}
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
		if why := c.refines(c.effectiveMethodContract(cm), c.contract(im)); why != "" {
			c.errorf(pos, "%s can't be used as %s: method %s %s", c.str(from), c.str(to), im.Name(), why)
		}
	}
}

func (c *checker) effectiveMethodContract(cm *types.Func) *Contract {
	ct := c.effectiveContract(cm)
	if !c.hasAnyNewReq {
		return ct
	}
	mask := c.zeroTypeParamMask(cm)
	if mask == 0 {
		return ct
	}
	args := c.instTypeArgs(cm, nil)
	var extra []Clause
	for i, a := range args {
		if i < 64 && mask&(1<<i) != 0 {
			c.collectNewReqClauses(a, map[*types.Named]bool{}, &extra)
		}
	}
	if len(extra) == 0 {
		return ct
	}
	out := &Contract{}
	if ct != nil {
		out.Fns = ct.Fns
		out.Clauses = append(out.Clauses, ct.Clauses...)
	}
	out.Clauses = append(out.Clauses, extra...)
	return out
}

func (c *checker) collectNewReqClauses(t types.Type, seen map[*types.Named]bool, out *[]Clause) {
	if t == nil {
		return
	}
	if op := c.newReq(t); op != nil {
		for _, cl := range op.Clauses {
			if cl.Verb == "requires" {
				*out = append(*out, cl)
			}
		}
	}
	t = types.Unalias(t)
	if n, ok := t.(*types.Named); ok {
		if seen[n] {
			return
		}
		seen[n] = true
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for fd := range u.Fields() {
			c.collectNewReqClauses(fd.Type(), seen, out)
		}
	case *types.Array:
		if u.Len() > 0 {
			c.collectNewReqClauses(u.Elem(), seen, out)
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
				st, isStruct := v.Type().Underlying().(*types.Struct)
				_, field := c.hasDefs(v.Type())
				hasNew := c.op(v.Type(), "new") != nil || c.hasNewReq(v.Type())
				if field == "" && !hasNew {
					continue
				}
				f := newFn(c, spec, nil, types.NewSignatureType(nil, nil, nil, nil, nil, false), nil, "package initializer")
				f.reporting = true
				f.st = newState()
				if isStruct {
					t := f.fresh(id.Pos(), addrIndex, "&"+v.Name())
					f.learn(ne(t, "nil"))
					f.zeroConstFields(v.Type(), st, t, id.Pos())
					f.made(v.Type(), t, id.Pos())
					f.checkZeroInvariants(v.Type(), id.Pos())
					f.fill(v.Type(), st, t, id.Pos(), true)
					f.fillNested(v.Type(), st, t, id.Pos())
				} else {
					f.madeZero(v.Type(), id.Pos())
				}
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
		for i, e := range spec.Values {
			vals := f.multi(e)
			if len(spec.Values) == len(spec.Names) && i < len(spec.Names) && spec.Names[i].Name != "_" {
				if v, ok := c.info.Defs[spec.Names[i]].(*types.Var); ok && len(vals) > 0 {
					f.coerce(vals[0], e, v.Type())
				}
			}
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
