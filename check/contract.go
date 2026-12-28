package check

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// Kinds of token.
const (
	Fact     = "fact"     // once true, always true; copy freely
	Permit   = "permit"   // unique; may be dropped
	Must     = "must"     // unique; must be given up
	Abstract = "abstract" // stands for something else in each field that defines it
)

const preludePath = "pact/prelude"

// Own is only special as the meaning of the shorthands reads, writes, owned
// and freeze. The prelude declares it.
const Own = preludePath + ".Own"

const readPrefix = "read " // marks the read-only version of a permit

type TokenDecl struct {
	Key    string // pkgpath.Name
	Kind   string
	Params []string // their types
	Loose  []bool   // the parameter has interface type, so accept anything
	Def    []Assert // for a predicate, what it stands for, over ‹p0›, ‹p1›...
}

// An Assert is a token, a comparison, or a choice between asserts. Its terms
// use placeholders: ‹recv›, ‹p0›, ‹r0›, and ‹a0› inside a function parameter's
// own contract.
type Assert struct {
	Token string // "read " + key for the read-only version
	Place string // the field that the first argument is, if known
	Args  []term
	Cmp   []Atom // zero or one
	Or    []Assert
}

// A Clause is one line of a contract. The verb is requires, provides, always,
// borrows, nopanic, noreturn, never or free.
type Clause struct {
	Verb    string
	A       []Assert
	If      []Atom
	Op      string // for never
	Param   int    // for never: a parameter, or -1 for the receiver
	Assumed bool
	From    string // the package that wrote it
}

func (cl Clause) same(o Clause) bool {
	cl.From, o.From, cl.Assumed, o.Assumed = "", "", false, false
	return fmt.Sprint(cl) == fmt.Sprint(o)
}

type Contract struct {
	Clauses []Clause
	Fns     []FnSpec
}

func (c *Contract) has(verb string) bool {
	return c != nil && slices.ContainsFunc(c.Clauses, func(cl Clause) bool { return cl.Verb == verb })
}

// proves reports whether the body must be shown to satisfy verb.
func (c *Contract) proves(verb string) bool {
	return c != nil && slices.ContainsFunc(c.Clauses, func(cl Clause) bool { return cl.Verb == verb && !cl.Assumed })
}

func (c *Contract) never(param int, op string) bool {
	return c != nil && slices.ContainsFunc(c.Clauses, func(cl Clause) bool {
		return cl.Verb == "never" && cl.Op == op && cl.Param == param
	})
}

// merge returns the union of two contracts for the same function. Clauses from
// different packages can't contradict each other, because a package may only
// speak about its own tokens.
func (c *Contract) merge(o *Contract) *Contract {
	if c == nil {
		return o
	}
	if o == nil {
		return c
	}
	out := &Contract{Clauses: slices.Clone(c.Clauses)}
	for _, cl := range o.Clauses {
		if i := slices.IndexFunc(out.Clauses, cl.same); i < 0 {
			out.Clauses = append(out.Clauses, cl)
		} else if out.Clauses[i].Assumed && !cl.Assumed {
			out.Clauses[i] = cl // a contract asks more than an assumption
		}
	}
	slices.SortStableFunc(out.Clauses, func(a, b Clause) int {
		return strings.Compare(a.From+a.Verb+fmt.Sprint(a), b.From+b.Verb+fmt.Sprint(b))
	})
	for _, f := range append(slices.Clone(c.Fns), o.Fns...) {
		if have := out.fn(f.Param); have != nil {
			*have = *have.merge(&f.C[0])
		} else {
			out.Fns = append(out.Fns, FnSpec{f.Param, []Contract{f.C[0]}})
		}
	}
	return out
}

// An FnSpec is the contract demanded of a function-typed parameter.
type FnSpec struct {
	Param int
	C     []Contract // exactly one; a slice so that the type can recurse
}

func (c *Contract) fn(i int) *Contract {
	if c != nil {
		for k := range c.Fns {
			if c.Fns[k].Param == i {
				return &c.Fns[k].C[0]
			}
		}
	}
	return nil
}

func (a Assert) replace(old, new string) Assert {
	b := Assert{Token: a.Token, Place: a.Place}
	for _, x := range a.Args {
		b.Args = append(b.Args, strings.ReplaceAll(x, old, new))
	}
	for _, x := range a.Cmp {
		b.Cmp = append(b.Cmp, x.replace(old, new))
	}
	for _, x := range a.Or {
		b.Or = append(b.Or, x.replace(old, new))
	}
	return b
}

// A binding maps placeholders to terms.
type binding [][2]string

func (b binding) assert(a Assert) Assert {
	for _, p := range b {
		a = a.replace(p[0], p[1])
	}
	return a
}

func (b binding) atoms(as []Atom) []Atom {
	out := slices.Clone(as)
	for _, p := range b {
		for i := range out {
			out[i] = out[i].replace(p[0], p[1])
		}
	}
	return out
}

func ph(s string, i int) string { return idOpen + s + strconv.Itoa(i) + idClose }

const recvPH = idOpen + "recv" + idClose

// A named value that contracts can mention.
type symbol struct {
	t     term
	typ   types.Type
	place string // the field it is, if any
}

// A compiler turns the text of a directive into asserts.
type compiler struct {
	c      *checker
	pos    token.Pos // for resolving package names
	lookup func(name string) (symbol, error)
	addr   func(name string) (symbol, error)
	home   string // if set, only tokens of this package may be mentioned
	free   bool   // unknown names are pattern variables
}

// sigLookup resolves the names a function's contract can use. pre is "p" for a
// declared function and "a" for the contract of a function parameter.
func sigLookup(sig *types.Signature, pre, res string) func(string) (symbol, bool) {
	return func(name string) (symbol, bool) {
		if r := sig.Recv(); r != nil && (name == "recv" || name == r.Name()) {
			return symbol{t: recvPH, typ: r.Type()}, true
		}
		for _, g := range []struct {
			t         *types.Tuple
			pre, auto string
		}{{sig.Params(), pre, "arg"}, {sig.Results(), res, "result"}} {
			for i := range g.t.Len() {
				v := g.t.At(i)
				if v.Name() == name && name != "_" || name == g.auto+strconv.Itoa(i) {
					return symbol{t: ph(g.pre, i), typ: v.Type()}, true
				}
			}
		}
		return symbol{}, false
	}
}

func (k *compiler) constant(name string) (symbol, bool) {
	switch name {
	case "nil", "true", "false":
		return symbol{t: name}, true
	}
	if c, ok := k.c.pkg.Scope().Lookup(name).(*types.Const); ok {
		return symbol{t: constTerm(c.Val()), typ: c.Type()}, true
	}
	return symbol{}, false
}

func constTerm(v constant.Value) term {
	switch v.Kind() {
	case constant.Bool:
		return strconv.FormatBool(constant.BoolVal(v))
	case constant.Int:
		return "c:" + v.ExactString()
	}
	return "c:" + v.Kind().String() + v.ExactString()
}

// term compiles a value expression.
func (k *compiler) term(e ast.Expr) (symbol, error) {
	switch e := e.(type) {
	case *ast.ParenExpr:
		return k.term(e.X)
	case *ast.UnaryExpr:
		if id, ok := ast.Unparen(e.X).(*ast.Ident); ok && e.Op == token.AND && k.addr != nil {
			return k.addr(id.Name)
		}
	case *ast.BasicLit:
		return symbol{t: constTerm(constant.MakeFromLiteral(e.Value, e.Kind, 0))}, nil
	case *ast.Ident:
		if s, err := k.lookup(e.Name); err == nil {
			return s, nil
		} else if s, ok := k.constant(e.Name); ok {
			return s, nil
		} else {
			return symbol{}, err
		}
	case *ast.CallExpr:
		if id, ok := e.Fun.(*ast.Ident); ok && id.Name == "len" && len(e.Args) == 1 {
			s, err := k.term(e.Args[0])
			if err == nil && !fixedLen(s.typ) {
				err = fmt.Errorf("len works on slices, strings and arrays here")
			}
			return symbol{t: "len(" + s.t + ")", typ: types.Typ[types.Int]}, err
		}
	case *ast.SelectorExpr:
		if id, ok := e.X.(*ast.Ident); ok {
			if _, err := k.lookup(id.Name); err != nil {
				if p := k.pkg(id.Name); p != nil {
					if c, ok := p.Scope().Lookup(e.Sel.Name).(*types.Const); ok {
						return symbol{t: constTerm(c.Val()), typ: c.Type()}, nil
					}
				}
			}
		}
		s, err := k.term(e.X)
		if err != nil {
			return s, err
		}
		if s.typ == nil {
			return s, fmt.Errorf("%s has no fields", types.ExprString(e.X))
		}
		obj, idx, _ := types.LookupFieldOrMethod(s.typ, true, k.c.pkg, e.Sel.Name)
		v, ok := obj.(*types.Var)
		if !ok {
			return s, fmt.Errorf("no field %s", types.ExprString(e))
		}
		t, tt, err := k.c.fieldPath(s.t, s.typ, idx)
		if err != nil {
			return s, err
		}
		return symbol{t, tt, k.c.placeOf(s.typ, idx, v)}, nil
	}
	return symbol{}, fmt.Errorf("%q isn't a value a contract can name", types.ExprString(e))
}

// fieldPath follows field indexes from t. Every field read through a pointer
// must be const, or its value could change after the contract mentions it.
func (c *checker) fieldPath(t term, typ types.Type, idx []int) (term, types.Type, error) {
	for _, i := range idx {
		base := typ
		p, ptr := typ.Underlying().(*types.Pointer)
		if ptr {
			base = p.Elem()
		}
		st, ok := base.Underlying().(*types.Struct)
		if !ok {
			return "", nil, fmt.Errorf("not a struct")
		}
		f := st.Field(i)
		if ptr && !c.consts[fieldKey(base, f)] {
			return "", nil, fmt.Errorf("field %s can change; mark it //pact:const to mention it", f.Name())
		}
		t, typ = t+"."+f.Name(), f.Type()
	}
	return t, typ, nil
}

// placeOf returns the key of the field that a path leads to.
func (c *checker) placeOf(typ types.Type, idx []int, v *types.Var) string {
	for n, i := range idx {
		if p, ok := typ.Underlying().(*types.Pointer); ok {
			typ = p.Elem()
		}
		if n == len(idx)-1 {
			return fieldKey(typ, v)
		}
		st, ok := typ.Underlying().(*types.Struct)
		if !ok {
			break
		}
		typ = st.Field(i).Type()
	}
	return ""
}

func namedOf(t types.Type) *types.Named {
	if p, ok := types.Unalias(t).(*types.Pointer); ok {
		t = p.Elem()
	}
	n, _ := types.Unalias(t).(*types.Named)
	return n
}

func typeKey(t types.Type) string {
	n := namedOf(t)
	if n == nil || n.Obj().Pkg() == nil {
		return ""
	}
	return n.Obj().Pkg().Path() + "." + n.Obj().Name()
}

func fieldKey(base types.Type, f *types.Var) string {
	if k := typeKey(base); k != "" {
		return k + "." + f.Name()
	}
	return ""
}

// pkg resolves an imported package by the name used in the current file.
func (k *compiler) pkg(name string) *types.Package {
	if p := k.imported(name); p != nil {
		return p
	}
	return k.c.side[name] // contracts that apply everywhere need no import
}

func (k *compiler) imported(name string) *types.Package {
	for _, f := range k.c.files {
		if f.FileStart > k.pos || k.pos >= f.FileEnd {
			continue
		}
		for _, imp := range f.Imports {
			path, _ := strconv.Unquote(imp.Path.Value)
			for _, p := range k.c.pkg.Imports() {
				if p.Path() != path {
					continue
				}
				if imp.Name != nil && imp.Name.Name == name || (imp.Name == nil || imp.Name.Name == "_") && p.Name() == name {
					return p
				}
			}
		}
	}
	return nil
}

// fixedLen reports whether a value of type t has a length that can't change.
func fixedLen(t types.Type) bool {
	switch t := under(t).(type) {
	case *types.Slice, *types.Array:
		return true
	case *types.Basic:
		return t.Info()&types.IsString != 0
	}
	return false
}

// linear compiles t, t+c or t-c.
func (k *compiler) linear(e ast.Expr) (symbol, int64, error) {
	if b, ok := e.(*ast.BinaryExpr); ok && (b.Op == token.ADD || b.Op == token.SUB) {
		if n, err := k.term(b.Y); err == nil {
			if c, ok := intConst(n.t); ok {
				s, err := k.term(b.X)
				if b.Op == token.SUB {
					c = -c
				}
				return s, c, err
			}
		}
	}
	s, err := k.term(e)
	return s, 0, err
}

func (k *compiler) atom(e ast.Expr) (Atom, error) {
	switch e := e.(type) {
	case *ast.ParenExpr:
		return k.atom(e.X)
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			a, err := k.atom(e.X)
			return a.not(), err
		}
	case *ast.BinaryExpr:
		a, ka, err := k.linear(e.X)
		if err != nil {
			return Atom{}, err
		}
		b, kb, err := k.linear(e.Y)
		if err != nil {
			return Atom{}, err
		}
		d := kb - ka // a op b + d
		if e.Op == token.EQL || e.Op == token.NEQ {
			if d != 0 {
				return Atom{}, fmt.Errorf("== and != don't take + or -")
			}
			if e.Op == token.EQL {
				return eq(a.t, b.t), nil
			}
			return ne(a.t, b.t), nil
		}
		if a.typ != nil && b.typ != nil && !types.Identical(a.typ, b.typ) {
			return Atom{}, fmt.Errorf("can't order different types")
		}
		for _, s := range []symbol{a, b} {
			if s.typ != nil {
				if bt, ok := s.typ.Underlying().(*types.Basic); !ok || bt.Info()&types.IsInteger == 0 {
					return Atom{}, fmt.Errorf("only integers can be ordered")
				}
			}
		}
		switch e.Op {
		case token.LSS:
			return le(a.t, b.t, d-1), nil
		case token.LEQ:
			return le(a.t, b.t, d), nil
		case token.GTR:
			return le(b.t, a.t, -d-1), nil
		case token.GEQ:
			return le(b.t, a.t, -d), nil
		}
	default:
		s, err := k.term(e)
		if err != nil {
			return Atom{}, err
		}
		if b, ok := under(s.typ).(*types.Basic); s.typ != nil && (!ok || b.Info()&types.IsBoolean == 0) {
			return Atom{}, fmt.Errorf("%s isn't a condition", types.ExprString(e))
		}
		return eq(s.t, "true"), nil
	}
	return Atom{}, fmt.Errorf("%q isn't a condition", types.ExprString(e))
}

func under(t types.Type) types.Type {
	if t == nil {
		return nil
	}
	return t.Underlying()
}

// asserts compiles a conjunction.
func (k *compiler) asserts(text string) ([]Assert, error) {
	text = strings.ReplaceAll(text, " or ", " || ")
	e, err := parser.ParseExpr(readWord.ReplaceAllString(text, "ʀ.$1"))
	if err != nil {
		return nil, fmt.Errorf("can't parse %q", text)
	}
	return k.conj(e)
}

// "read Own(x)" isn't Go syntax, so it is parsed as "ʀ.Own(x)".
var readWord = regexp.MustCompile(`\bread\s+([\pL_][\pL\pN_.]*\()`)

func cutRead(fun ast.Expr) (ast.Expr, bool) {
	sel, ok := fun.(*ast.SelectorExpr)
	if !ok {
		return fun, false
	}
	if id, ok := sel.X.(*ast.Ident); ok && id.Name == "ʀ" {
		return sel.Sel, true
	}
	if in, ok := sel.X.(*ast.SelectorExpr); ok {
		if id, ok := in.X.(*ast.Ident); ok && id.Name == "ʀ" {
			return &ast.SelectorExpr{X: in.Sel, Sel: sel.Sel}, true
		}
	}
	return fun, false
}

func (k *compiler) conj(e ast.Expr) ([]Assert, error) {
	e = ast.Unparen(e)
	if b, ok := e.(*ast.BinaryExpr); ok && b.Op == token.LAND {
		x, err := k.conj(b.X)
		if err != nil {
			return nil, err
		}
		y, err := k.conj(b.Y)
		return append(x, y...), err
	}
	a, err := k.assert(e)
	return []Assert{a}, err
}

func (k *compiler) assert(e ast.Expr) (Assert, error) {
	e = ast.Unparen(e)
	if b, ok := e.(*ast.BinaryExpr); ok && b.Op == token.LOR {
		x, err := k.assert(b.X)
		if err != nil {
			return x, err
		}
		y, err := k.assert(b.Y)
		if err != nil {
			return y, err
		}
		out := Assert{}
		for _, a := range []Assert{x, y} {
			if len(a.Or) > 0 {
				out.Or = append(out.Or, a.Or...)
			} else {
				out.Or = append(out.Or, a)
			}
		}
		return out, nil
	}
	if call, ok := e.(*ast.CallExpr); ok {
		if id, ok := call.Fun.(*ast.Ident); !ok || id.Name != "len" {
			return k.token(call)
		}
	}
	a, err := k.atom(e)
	return Assert{Cmp: []Atom{a}}, err
}

func (k *compiler) token(call *ast.CallExpr) (Assert, error) {
	fun, read := cutRead(call.Fun)
	name := types.ExprString(fun)
	d := k.resolve(fun)
	if d == nil {
		if name == "Shared" && len(call.Args) == 1 { // the old name for read Own
			if d = k.c.tokens[Own]; d != nil {
				read = true
			}
		}
		if d == nil {
			return Assert{}, fmt.Errorf("unknown token %s", name)
		}
	}
	if len(call.Args) != len(d.Params) {
		return Assert{}, fmt.Errorf("%s takes %d arguments", name, len(d.Params))
	}
	a := Assert{Token: d.Key}
	if read {
		if d.Kind != Permit && d.Kind != Abstract {
			return a, fmt.Errorf("only a permit has a read version, and %s is a %s", name, d.Kind)
		}
		a.Token = readPrefix + d.Key
	}
	var first types.Type
	for i, x := range call.Args {
		s, err := k.term(x)
		if err != nil {
			return a, err
		}
		if i == 0 {
			first = s.typ
			if d.Kind == Abstract {
				a.Place = s.place
				if s.place != "" && k.c.defs[d.Key+"@"+s.place] == nil {
					return a, fmt.Errorf("%s says nothing about %s (add //pact:where %s(...) = ... to the field)", name, types.ExprString(x), name)
				}
			}
		}
		if err := k.c.fits(s, d, i, k.free); err != nil {
			return a, fmt.Errorf("%s: %v", types.ExprString(x), err)
		}
		a.Args = append(a.Args, s.t)
	}
	if k.home != "" && !strings.HasPrefix(d.Key, k.home+".") {
		// A general token, like Own, may be used for the package's own types.
		n := namedOf(first)
		if !strings.HasPrefix(d.Key, preludePath+".") || n == nil || n.Obj().Pkg() == nil || n.Obj().Pkg().Path() != k.home {
			return a, fmt.Errorf("a contract for another package's function can only use tokens declared here, not %s (or put it in the workspace contracts)", name)
		}
	}
	return a, nil
}

func (k *compiler) resolve(fun ast.Expr) *TokenDecl {
	switch f := fun.(type) {
	case *ast.Ident:
		if d := k.c.tokens[k.c.pkg.Path()+"."+f.Name]; d != nil {
			return d
		}
		return k.c.tokens[preludePath+"."+f.Name]
	case *ast.SelectorExpr:
		if id, ok := f.X.(*ast.Ident); ok {
			if p := k.pkg(id.Name); p != nil {
				return k.c.tokens[p.Path()+"."+f.Sel.Name]
			}
		}
	}
	return nil
}

// fits checks the type of a token argument.
func (c *checker) fits(s symbol, d *TokenDecl, i int, free bool) error {
	if d.Key == Own && s.typ != nil && !free {
		if _, ptr := under(s.typ).(*types.Pointer); !ptr || !c.owned[typeKey(s.typ)] {
			return fmt.Errorf("Own is for a pointer to a type marked //pact:owned")
		}
		return nil
	}
	if d.Loose[i] || s.typ == nil {
		return nil // anything goes, or an untyped constant
	}
	if want, got := d.Params[i], types.TypeString(s.typ, (*types.Package).Path); got != want {
		return fmt.Errorf("has type %s, but the token wants %s", got, want)
	}
	return nil
}

func (c *checker) kind(key string) string {
	if strings.HasPrefix(key, readPrefix) {
		return Permit
	}
	if d := c.tokens[key]; d != nil {
		if d.Kind == Abstract {
			return Permit
		}
		return d.Kind
	}
	return Fact
}

func (c *checker) abstract(key string) bool {
	d := c.tokens[strings.TrimPrefix(key, readPrefix)]
	return d != nil && d.Kind == Abstract
}

// hasMust reports whether losing a would lose an obligation.
func (c *checker) hasMust(a Assert) bool {
	return a.Token != "" && c.kind(a.Token) == Must || slices.ContainsFunc(a.Or, c.hasMust)
}

// clause parses "verb asserts [if cond]" into ct.
func (k *compiler) clause(ct *Contract, verb, text string, assume bool, sig *types.Signature) error {
	from := k.c.pkg.Path()
	switch verb {
	case "nopanic", "free", "noreturn":
		if text != "" {
			return fmt.Errorf("%s takes no arguments", verb)
		}
		if verb == "noreturn" && !assume {
			return fmt.Errorf("noreturn can't be proven: use //pact:assume noreturn")
		}
		ct.Clauses = append(ct.Clauses, Clause{Verb: verb, Assumed: assume, From: from})
		return nil
	case "noescape", "never":
		if verb == "noescape" {
			for name := range strings.SplitSeq(text, ",") {
				p := strings.TrimSpace(name)
				if err := k.clause(ct, "never", "store("+p+"), return("+p+"), go("+p+")", assume, sig); err != nil {
					return err
				}
			}
			return nil
		}
		for item := range strings.SplitSeq(text, ",") {
			op, name, ok := strings.Cut(strings.TrimSuffix(strings.TrimSpace(item), ")"), "(")
			if !ok || !slices.Contains(neverOps, op) {
				return fmt.Errorf("want never op(param), where op is one of %s", strings.Join(neverOps, ", "))
			}
			i := noParam
			if r := sig.Recv(); r != nil && (name == "recv" || name == r.Name()) {
				i = -1
			}
			for n := range sig.Params().Len() {
				if sig.Params().At(n).Name() == name || "arg"+strconv.Itoa(n) == name {
					i = n
				}
			}
			if i == noParam {
				return fmt.Errorf("no parameter named %q", name)
			}
			ct.Clauses = append(ct.Clauses, Clause{Verb: "never", Op: op, Param: i, Assumed: assume, From: from})
		}
		return nil
	case "fn":
		name, rest, _ := strings.Cut(text, " ")
		inner, rest, _ := strings.Cut(strings.TrimSpace(rest), " ")
		for i := range sig.Params().Len() {
			p := sig.Params().At(i)
			if p.Name() != name && "arg"+strconv.Itoa(i) != name {
				continue
			}
			fs, ok := p.Type().Underlying().(*types.Signature)
			if !ok {
				return fmt.Errorf("%s isn't a function", name)
			}
			spec := ct.fn(i)
			if spec == nil {
				ct.Fns = append(ct.Fns, FnSpec{i, []Contract{{}}})
				spec = ct.fn(i)
			}
			in := sigLookup(fs, "a", "b")
			k2 := &compiler{c: k.c, pos: k.pos, home: k.home, lookup: func(n string) (symbol, error) {
				if s, ok := in(n); ok {
					return s, nil
				}
				return k.lookup(n)
			}}
			if inner == "fn" {
				return fmt.Errorf("function parameters can't nest")
			}
			return k2.clause(spec, inner, strings.TrimSpace(rest), false, fs)
		}
		return fmt.Errorf("no parameter named %q", name)
	case "requires", "provides", "always", "borrows", "reads", "writes":
	default:
		return fmt.Errorf("unknown directive %q", verb)
	}
	if text == "" {
		return fmt.Errorf("%s needs something after it", verb)
	}
	cl := Clause{Verb: verb, Assumed: assume, From: from}
	if verb == "reads" || verb == "writes" {
		for name := range strings.SplitSeq(text, ",") {
			read := ""
			if verb == "reads" {
				read = "read "
			}
			a, err := k.asserts(read + "Own(" + strings.TrimSpace(name) + ")")
			if err != nil {
				return err
			}
			cl.A = append(cl.A, a...)
		}
		cl.Verb = "borrows"
		ct.Clauses = append(ct.Clauses, cl)
		return nil
	}
	if i := strings.LastIndex(text, " if "); i >= 0 {
		if verb != "provides" {
			return fmt.Errorf("only provides can have a condition")
		}
		as, err := k.asserts(text[i+4:])
		if err != nil {
			return err
		}
		for _, a := range as {
			if len(a.Cmp) != 1 {
				return fmt.Errorf("conditions are comparisons joined by &&")
			}
			cl.If = append(cl.If, a.Cmp[0])
		}
		text = text[:i]
	}
	as, err := k.asserts(text)
	if err != nil {
		return err
	}
	for _, a := range as {
		if len(a.Or) > 0 && verb != "requires" {
			return fmt.Errorf("only requires can offer a choice")
		}
		if len(a.Or) > 2 {
			return fmt.Errorf("a choice can have only two sides")
		}
	}
	cl.A = as
	if verb == "always" && mentionsResult(as) {
		return fmt.Errorf("always can't mention a result, because a panic returns none")
	}
	if verb != "provides" && strings.Contains(fmt.Sprint(as), idOpen+"r") && mentionsResult(as) {
		return fmt.Errorf("%s can't mention a result", verb)
	}
	ct.Clauses = append(ct.Clauses, cl)
	return nil
}

var neverOps = []string{"store", "return", "go", "addr", "copy", "write"}

const noParam = -2

func mentionsResult(as []Assert) bool {
	s := fmt.Sprint(as)
	for i := range 10 {
		if strings.Contains(s, ph("r", i)) {
			return true
		}
	}
	return false
}

// refines reports why impl can't stand in where spec is promised, or "".
// Both must use the same placeholders.
func (c *checker) refines(impl, spec *Contract) string {
	if impl == nil {
		impl = &Contract{}
	}
	if spec == nil {
		spec = &Contract{}
	}
	// What an interface only assumes is believed of every implementation.
	if spec.proves("nopanic") && !impl.has("nopanic") {
		return "isn't known to be nopanic"
	}
	for _, cl := range spec.Clauses {
		if cl.Verb == "never" && !cl.Assumed && !impl.never(cl.Param, cl.Op) {
			return "doesn't promise " + showNever(cl)
		}
	}
	type item struct{ verb, s string }
	believed := map[item]bool{}
	set := func(ct *Contract) map[item]Assert {
		m := map[item]Assert{}
		for _, cl := range ct.Clauses {
			if slices.ContainsFunc(cl.A, func(a Assert) bool { return c.abstract(a.Token) }) {
				continue // says nothing unless a field defines it
			}
			for _, a := range cl.A {
				a.Place = ""
				m[item{cl.Verb, fmt.Sprint(a, cl.If)}] = a
				if ct == spec && cl.Assumed {
					believed[item{cl.Verb, fmt.Sprint(a, cl.If)}] = true
				}
			}
		}
		return m
	}
	im, sp := set(impl), set(spec)
	for _, k := range sortedKeys(im, func(k item) string { return k.verb + k.s }) {
		a := im[k]
		if _, ok := sp[k]; ok {
			continue
		}
		switch k.verb {
		case "provides", "always":
			if c.hasMust(a) {
				return "provides " + c.show(a) + ", which nobody would know to give up"
			}
		default:
			if _, ok := sp[item{k.verb, strings.Replace(k.s, readPrefix, "", 1)}]; ok && strings.HasPrefix(a.Token, readPrefix) {
				continue // the full permit is more than enough
			}
			return k.verb + " " + c.show(a) + ", which isn't promised here"
		}
	}
	for _, k := range sortedKeys(sp, func(k item) string { return k.verb + k.s }) {
		a := sp[k]
		if _, ok := im[k]; ok || believed[k] {
			continue
		}
		if k.verb == "provides" || k.verb == "always" {
			if _, ok := im[item{"always", k.s}]; ok {
				continue
			}
			return "doesn't provide " + c.show(a)
		}
		if k.verb == "requires" && c.hasMust(a) {
			return "doesn't take " + c.show(a) + ", which must be given up"
		}
	}
	for _, f := range impl.Fns {
		s := spec.fn(f.Param)
		if s == nil || c.refines(s, &f.C[0]) != "" {
			return "demands more of its function argument than is promised here"
		}
	}
	return ""
}

func sortedKeys[K comparable, V any](m map[K]V, str func(K) string) []K {
	ks := make([]K, 0, len(m))
	for k := range m {
		ks = append(ks, k)
	}
	slices.SortFunc(ks, func(a, b K) int { return strings.Compare(str(a), str(b)) })
	return ks
}

// show renders a for people, with placeholders spelled out.
func (c *checker) show(a Assert) string {
	if len(a.Or) > 0 {
		var s []string
		for _, x := range a.Or {
			s = append(s, c.show(x))
		}
		return strings.Join(s, " or ")
	}
	if len(a.Cmp) > 0 {
		return showAtom(a.Cmp[0], plainTerm)
	}
	var s []string
	for _, x := range a.Args {
		s = append(s, plainTerm(x))
	}
	return c.short(a.Token) + "(" + strings.Join(s, ", ") + ")"
}

func showNever(cl Clause) string {
	p := "recv"
	if cl.Param >= 0 {
		p = "arg" + strconv.Itoa(cl.Param)
	}
	return "never " + cl.Op + "(" + p + ")"
}

func (c *checker) short(key string) string {
	read := ""
	if k, ok := strings.CutPrefix(key, readPrefix); ok {
		key, read = k, readPrefix
	}
	key = strings.TrimPrefix(strings.TrimPrefix(key, c.pkg.Path()+"."), preludePath+".")
	return read + key[strings.LastIndex(key, "/")+1:]
}

func plainTerm(t term) string {
	r := strings.NewReplacer(idOpen+"p", "arg", idOpen+"r", "result", idOpen+"a", "arg", idOpen+"b", "result", idClose, "", "c:", "", "String", "")
	return r.Replace(strings.ReplaceAll(t, recvPH, "recv"))
}

func showAtom(a Atom, name func(term) string) string {
	if a.Op != "le" {
		if isConst(a.A) {
			a.A, a.B = a.B, a.A
		}
		return name(a.A) + " " + a.Op + " " + name(a.B)
	}
	switch {
	case a.K == 0:
		return name(a.A) + " <= " + name(a.B)
	case a.K == -1:
		return name(a.A) + " < " + name(a.B)
	case a.K < 0:
		return fmt.Sprintf("%s <= %s - %d", name(a.A), name(a.B), -a.K)
	}
	return fmt.Sprintf("%s <= %s + %d", name(a.A), name(a.B), a.K)
}
