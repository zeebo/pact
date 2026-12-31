package check

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/scanner"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"
)

// Kinds of token.
const (
	Fact     = "fact"     // once true, always true; copy freely
	Permit   = "affine"   // unique; may be dropped
	Must     = "linear"   // unique; must be given up
	Abstract = "abstract" // stands for something else in each field that defines it
)

const preludePath = "pact/prelude"

// Own is only special as the meaning of the shorthands reads, writes, and
// owned. The prelude declares it.
const Own = preludePath + ".Own"

const readPrefix = "read " // marks the read-only version of a permit

const (
	maskNil uint8 = 1 << iota
	maskInt
	maskFloat
	maskComplex
	maskString
	maskBool
)

func typeMask(t types.Type) uint8 {
	if t == nil {
		return 0
	}
	switch u := t.Underlying().(type) {
	case *types.Pointer, *types.Slice, *types.Map, *types.Chan, *types.Signature, *types.Interface:
		return maskNil
	case *types.Basic:
		var m uint8
		if u.Info()&types.IsInteger != 0 {
			m |= maskInt
		}
		if u.Info()&types.IsFloat != 0 {
			m |= maskFloat
		}
		if u.Info()&types.IsComplex != 0 {
			m |= maskComplex
		}
		if u.Info()&types.IsString != 0 {
			m |= maskString
		}
		if u.Info()&types.IsBoolean != 0 {
			m |= maskBool
		}
		if u.Kind() == types.UntypedNil {
			m |= maskNil
		}
		return m
	}
	return 0
}

func canonType(t types.Type) string {
	return types.TypeString(types.Unalias(t), (*types.Package).Path)
}

type GuardedAssert struct {
	A  Assert
	If []Atom
}

type TokenDecl struct {
	Key    string // pkgpath.Name
	Kind   string
	Params []string // their types
	Loose  []bool   // the parameter has interface type, so accept anything
	Masks  []uint8
	Def    []Assert        // for a predicate, what it stands for, over ‹p0›, ‹p1›...
	If     []Assert        // unconditional facts and comparisons checked on creation and given whenever held, over ‹p0›, ‹p1›...
	When   []GuardedAssert // guarded facts and comparisons (A if C) checked under C on creation and given guarded by C when held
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
// borrows, clears, nopanic, exits, never, confined, fn, or pure.
type Clause struct {
	Verb    string
	A       []Assert
	If      []Atom
	Op      string // for never
	Param   int    // for never: a parameter, or -1 for the receiver
	Assumed bool
	From    string // the package that wrote it
}

func assertEqual(a, b Assert) bool {
	return a.Token == b.Token && a.Place == b.Place &&
		slices.Equal(a.Args, b.Args) &&
		slices.Equal(a.Cmp, b.Cmp) &&
		slices.EqualFunc(a.Or, b.Or, assertEqual)
}

func writeAssertKey(b *strings.Builder, a Assert) {
	b.WriteString("A(")
	b.WriteString(strconv.Quote(a.Token))
	b.WriteByte(',')
	b.WriteString(strconv.Quote(a.Place))
	b.WriteString(",[")
	for i, arg := range a.Args {
		if i > 0 {
			b.WriteByte(',')
		}
		b.WriteString(strconv.Quote(arg))
	}
	b.WriteString("],[")
	for i, c := range a.Cmp {
		if i > 0 {
			b.WriteByte(',')
		}
		writeAtomKey(b, c)
	}
	b.WriteString("],[")
	for i, o := range a.Or {
		if i > 0 {
			b.WriteByte(',')
		}
		writeAssertKey(b, o)
	}
	b.WriteString("])")
}

func writeAtomKey(b *strings.Builder, a Atom) {
	b.WriteString(a.Op)
	b.WriteByte('(')
	b.WriteString(strconv.Quote(a.A))
	b.WriteByte(',')
	b.WriteString(strconv.Quote(a.B))
	b.WriteByte(',')
	b.WriteString(strconv.FormatInt(a.K, 10))
	b.WriteByte(')')
}

func assertCondKey(a Assert, cond []Atom) string {
	var b strings.Builder
	writeAssertKey(&b, a)
	b.WriteString("|[")
	for i, c := range cond {
		if i > 0 {
			b.WriteByte(',')
		}
		writeAtomKey(&b, c)
	}
	b.WriteByte(']')
	return b.String()
}

func clauseKey(cl Clause) string {
	var b strings.Builder
	b.WriteString(strconv.Quote(cl.From))
	b.WriteByte('|')
	b.WriteString(cl.Verb)
	b.WriteByte('|')
	b.WriteString(cl.Op)
	b.WriteByte('|')
	b.WriteString(strconv.Itoa(cl.Param))
	b.WriteString("|[")
	for i, a := range cl.A {
		if i > 0 {
			b.WriteByte(',')
		}
		writeAssertKey(&b, a)
	}
	b.WriteString("]|[")
	for i, c := range cl.If {
		if i > 0 {
			b.WriteByte(',')
		}
		writeAtomKey(&b, c)
	}
	b.WriteByte(']')
	if cl.Assumed {
		b.WriteString("|1")
	}
	return b.String()
}

func (cl Clause) same(o Clause) bool {
	return cl.Verb == o.Verb && cl.Op == o.Op && cl.Param == o.Param &&
		slices.EqualFunc(cl.A, o.A, assertEqual) &&
		slices.Equal(cl.If, o.If)
}

func clauseEqual(a, b Clause) bool {
	return a.same(b) && a.Assumed == b.Assumed && a.From == b.From
}

func guardedAssertEqual(a, b GuardedAssert) bool {
	return assertEqual(a.A, b.A) && slices.Equal(a.If, b.If)
}

func tokenDeclEqual(a, b TokenDecl) bool {
	return a.Key == b.Key && a.Kind == b.Kind &&
		slices.Equal(a.Params, b.Params) &&
		slices.Equal(a.Loose, b.Loose) &&
		slices.Equal(a.Masks, b.Masks) &&
		slices.EqualFunc(a.Def, b.Def, assertEqual) &&
		slices.EqualFunc(a.If, b.If, assertEqual) &&
		slices.EqualFunc(a.When, b.When, guardedAssertEqual)
}

func defEqual(a, b Def) bool {
	return a.Token == b.Token && a.Field == b.Field && slices.EqualFunc(a.A, b.A, assertEqual)
}

func typeOpEqual(a, b TypeOp) bool {
	return a.Never == b.Never && slices.EqualFunc(a.Clauses, b.Clauses, clauseEqual)
}

func ruleEqual(a, b Rule) bool {
	return a.Becomes == b.Becomes && slices.Equal(a.Vars, b.Vars) && assertEqual(a.Then, b.Then) && slices.EqualFunc(a.If, b.If, assertEqual)
}

func ruleKey(r Rule) string {
	var b strings.Builder
	if r.Becomes {
		b.WriteString("B|")
	} else {
		b.WriteString("G|")
	}
	for _, v := range r.Vars {
		b.WriteString(v[0])
		b.WriteByte(':')
		b.WriteString(v[1])
		b.WriteByte(',')
	}
	b.WriteString("|[")
	for i, a := range r.If {
		if i > 0 {
			b.WriteByte(',')
		}
		writeAssertKey(&b, a)
	}
	b.WriteString("]|")
	writeAssertKey(&b, r.Then)
	return b.String()
}

func invariantEqual(a, b Invariant) bool {
	return a.Field == b.Field && slices.EqualFunc(a.A, b.A, assertEqual) && slices.Equal(a.If, b.If)
}

func invariantKey(inv Invariant) string {
	var b strings.Builder
	b.WriteString(inv.Field)
	b.WriteString("|[")
	for i, a := range inv.A {
		if i > 0 {
			b.WriteByte(',')
		}
		writeAssertKey(&b, a)
	}
	b.WriteString("]|[")
	for i, c := range inv.If {
		if i > 0 {
			b.WriteByte(',')
		}
		writeAtomKey(&b, c)
	}
	b.WriteByte(']')
	return b.String()
}

func isPureParamType(t types.Type) bool {
	if t == nil {
		return false
	}
	switch u := under(t).(type) {
	case *types.Pointer, *types.Slice, *types.Map, *types.Chan, *types.Signature, *types.Interface:
		return false
	case *types.Basic:
		return u.Kind() != types.UnsafePointer
	}
	return !isUnsafeType(t)
}

func validatePureSig(sig *types.Signature) error {
	if sig == nil {
		return fmt.Errorf("pure requires a function or method")
	}
	kind := "functions"
	if recv := sig.Recv(); recv != nil {
		kind = "methods"
		if isPtr(recv.Type()) {
			return fmt.Errorf("pure requires a value receiver, not a pointer")
		}
		if types.IsInterface(recv.Type()) {
			return fmt.Errorf("pure can't be used on an interface method")
		}
	}
	if sig.TypeParams().Len() > 0 {
		return fmt.Errorf("pure %s can't have type parameters", kind)
	}
	if sig.Variadic() {
		return fmt.Errorf("pure %s can't be variadic", kind)
	}
	for i := range sig.Params().Len() {
		p := sig.Params().At(i)
		if !isPureParamType(p.Type()) {
			name := p.Name()
			if name == "" {
				name = fmt.Sprintf("arg%d", i)
			}
			return fmt.Errorf("pure parameter %s must be a value type, not %s", name, p.Type())
		}
	}
	if sig.Results().Len() != 1 {
		return fmt.Errorf("pure %s must return exactly one value", kind)
	}
	return nil
}

func clauseMentions(cl Clause, s string) bool {
	for _, a := range cl.A {
		if assertMentions(a, s) {
			return true
		}
	}
	for _, c := range cl.If {
		if c.mentions(s) {
			return true
		}
	}
	return false
}

func assertMentions(a Assert, s string) bool {
	for _, arg := range a.Args {
		if !isConst(arg) && strings.Contains(arg, s) {
			return true
		}
	}
	for _, c := range a.Cmp {
		if c.mentions(s) {
			return true
		}
	}
	for _, o := range a.Or {
		if assertMentions(o, s) {
			return true
		}
	}
	return false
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

func (c *Contract) exitsProcess() bool {
	return c != nil && slices.ContainsFunc(c.Clauses, func(cl Clause) bool { return cl.Verb == "exits" && cl.Op == "process" })
}

func (c *Contract) exitsGoroutine() bool {
	return c != nil && slices.ContainsFunc(c.Clauses, func(cl Clause) bool { return cl.Verb == "exits" && cl.Op == "goroutine" })
}

func (c *Contract) provesExitsGoroutine() bool {
	return c != nil && slices.ContainsFunc(c.Clauses, func(cl Clause) bool { return cl.Verb == "exits" && cl.Op == "goroutine" && !cl.Assumed })
}

func (c *Contract) never(param int, op string) bool {
	return c != nil && slices.ContainsFunc(c.Clauses, func(cl Clause) bool {
		return cl.Verb == "never" && cl.Op == op && cl.Param == param
	})
}

func (c *Contract) noescape(param int) bool {
	return c.never(param, "store") && c.never(param, "go") && c.never(param, "return")
}

// merge returns the union of two contracts for the same function. Clauses from
// different packages can't contradict each other, because a package may only
// speak about its own tokens.
func (c *Contract) merge(o *Contract) *Contract {
	if c == nil && o == nil {
		return nil
	}
	out := &Contract{}
	add := func(src *Contract) {
		if src == nil {
			return
		}
		for _, cl := range src.Clauses {
			if i := slices.IndexFunc(out.Clauses, cl.same); i < 0 {
				out.Clauses = append(out.Clauses, cl)
			} else if out.Clauses[i].Assumed && !cl.Assumed {
				out.Clauses[i] = cl // a contract asks more than an assumption
			}
		}
		for _, f := range src.Fns {
			if have := out.fn(f.Param); have != nil {
				*have = *have.merge(&f.C[0])
			} else {
				m := (&Contract{}).merge(&f.C[0])
				out.Fns = append(out.Fns, FnSpec{f.Param, []Contract{*m}})
			}
		}
	}
	add(c)
	add(o)
	slices.SortStableFunc(out.Clauses, func(a, b Clause) int {
		return strings.Compare(clauseKey(a), clauseKey(b))
	})
	slices.SortStableFunc(out.Fns, func(a, b FnSpec) int {
		return cmp.Compare(a.Param, b.Param)
	})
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
		b.Args = append(b.Args, replaceInTerm(x, old, new))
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

func (b binding) replacer() *strings.Replacer {
	if len(b) == 0 {
		return nil
	}
	pairs := make([]string, 0, len(b)*2)
	for _, p := range b {
		pairs = append(pairs, p[0], p[1])
	}
	return strings.NewReplacer(pairs...)
}

func (b binding) term(t term, r *strings.Replacer) term {
	if r == nil || isConst(t) {
		return t
	}
	return r.Replace(t)
}

func (b binding) applyAtom(a Atom, r *strings.Replacer) Atom {
	if r == nil {
		return a
	}
	a.A, a.B = b.term(a.A, r), b.term(a.B, r)
	if a.symmetric() && a.B < a.A {
		a.A, a.B = a.B, a.A
	}
	return a
}

func (b binding) applyAssert(a Assert, r *strings.Replacer) Assert {
	if r == nil {
		return a
	}
	out := Assert{Token: a.Token, Place: a.Place}
	for _, x := range a.Args {
		out.Args = append(out.Args, b.term(x, r))
	}
	for _, x := range a.Cmp {
		out.Cmp = append(out.Cmp, b.applyAtom(x, r))
	}
	for _, x := range a.Or {
		out.Or = append(out.Or, b.applyAssert(x, r))
	}
	return out
}

func (b binding) assert(a Assert) Assert {
	return b.applyAssert(a, b.replacer())
}

func (b binding) atoms(as []Atom) []Atom {
	r := b.replacer()
	out := slices.Clone(as)
	for i := range out {
		out[i] = b.applyAtom(out[i], r)
	}
	return out
}

func ph(s string, i int) string { return idOpen + s + strconv.Itoa(i) + idClose }

const recvPH = idOpen + "recv" + idClose

// A named value that contracts can mention.
type symbol struct {
	t         term
	typ       types.Type
	place     string // the field it is, if any
	typeKey   string // synthetic type key for anonymous inline structs, or typeKey(typ)
	behindPtr bool   // reached through a pointer (fixed address for inline structs)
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

type ambiguousError string

func (e ambiguousError) Error() string { return string(e) }

type sigMatch struct {
	sym      symbol
	param    int    // -1 for receiver, >= 0 for parameter index, noParam for result
	explicit bool   // matched by declared Go name rather than a default/positional name
	desc     string // human description for ambiguity errors
}

var errorType = types.Universe.Lookup("error").Type()

func hasName(v *types.Var) bool {
	return v.Name() != "" && v.Name() != "_"
}

func isErrorType(t types.Type) bool {
	return types.Identical(t, errorType)
}

func isBoolType(t types.Type) bool {
	return types.Identical(t, types.Typ[types.Bool])
}

func isContextType(t types.Type) bool {
	n, ok := types.Unalias(t).(*types.Named)
	return ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "context" && n.Obj().Name() == "Context"
}

// sigLookup resolves the names a function's contract can use. pre is "p" for a
// declared function and "a" for the contract of a function parameter. If res is
// empty, results are not included.
//
// Named slots must be referenced by their declared name. Unnamed slots get
// positional names (recv, argN, resultN) plus type-based defaults: ctx for a
// unique unnamed context.Context first parameter, and err/ok for a unique
// unnamed error/bool last result. Any collision between distinct slots is
// reported as an ambiguity error.
func sigLookup(sig *types.Signature, pre, res string) func(string) (sigMatch, bool, error) {
	params := sig.Params()
	ctxParam := params.Len() > 0 && !hasName(params.At(0)) && isContextType(params.At(0).Type())
	if ctxParam {
		for i := 1; i < params.Len(); i++ {
			if isContextType(params.At(i).Type()) {
				ctxParam = false
				break
			}
		}
	}

	results := sig.Results()
	var errResult, okResult bool
	if res != "" && results.Len() > 0 {
		last := results.At(results.Len() - 1)
		if !hasName(last) {
			if isErrorType(last.Type()) {
				errResult = true
				for i := range results.Len() - 1 {
					if isErrorType(results.At(i).Type()) {
						errResult = false
						break
					}
				}
			} else if isBoolType(last.Type()) {
				okResult = true
				for i := range results.Len() - 1 {
					if isBoolType(results.At(i).Type()) {
						okResult = false
						break
					}
				}
			}
		}
	}

	return func(name string) (sigMatch, bool, error) {
		if name == "" || name == "_" {
			return sigMatch{}, false, nil
		}
		var matches []sigMatch
		if r := sig.Recv(); r != nil {
			if hasName(r) {
				if name == r.Name() {
					matches = append(matches, sigMatch{sym: symbol{t: recvPH, typ: r.Type()}, param: -1, explicit: true, desc: "receiver " + r.Name()})
				}
			} else if name == "recv" {
				matches = append(matches, sigMatch{sym: symbol{t: recvPH, typ: r.Type()}, param: -1, desc: "receiver"})
			}
		}
		for i := range params.Len() {
			v := params.At(i)
			if hasName(v) {
				if name == v.Name() {
					matches = append(matches, sigMatch{sym: symbol{t: ph(pre, i), typ: v.Type()}, param: i, explicit: true, desc: "parameter " + v.Name()})
				}
			} else if name == "arg"+strconv.Itoa(i) || i == 0 && ctxParam && name == "ctx" {
				matches = append(matches, sigMatch{sym: symbol{t: ph(pre, i), typ: v.Type()}, param: i, desc: fmt.Sprintf("parameter %d", i)})
			}
		}
		if res != "" {
			last := results.Len() - 1
			for i := range results.Len() {
				v := results.At(i)
				if hasName(v) {
					if name == v.Name() {
						matches = append(matches, sigMatch{sym: symbol{t: ph(res, i), typ: v.Type()}, param: noParam, explicit: true, desc: "result " + v.Name()})
					}
				} else if name == "result"+strconv.Itoa(i) || i == last && (errResult && name == "err" || okResult && name == "ok") {
					matches = append(matches, sigMatch{sym: symbol{t: ph(res, i), typ: v.Type()}, param: noParam, desc: fmt.Sprintf("result %d", i)})
				}
			}
		}
		switch len(matches) {
		case 0:
			return sigMatch{}, false, nil
		case 1:
			return matches[0], true, nil
		default:
			var descs []string
			for _, m := range matches {
				descs = append(descs, m.desc)
			}
			return sigMatch{}, false, ambiguousError(fmt.Sprintf("%s is ambiguous: matches %s", name, strings.Join(descs, " and ")))
		}
	}
}

func (k *compiler) constant(name string) (symbol, bool) {
	switch name {
	case "nil":
		return symbol{t: name, typ: types.Typ[types.UntypedNil]}, true
	case "true", "false":
		return symbol{t: name, typ: types.Typ[types.UntypedBool]}, true
	}
	if c, ok := k.c.pkg.Scope().Lookup(name).(*types.Const); ok {
		return symbol{t: constTerm(c.Val()), typ: c.Type()}, true
	}
	for _, p := range k.dotImports() {
		if c, ok := p.Scope().Lookup(name).(*types.Const); ok {
			return symbol{t: constTerm(c.Val()), typ: c.Type()}, true
		}
	}
	return symbol{}, false
}

func litType(kind token.Token) types.Type {
	switch kind {
	case token.INT:
		return types.Typ[types.UntypedInt]
	case token.FLOAT:
		return types.Typ[types.UntypedFloat]
	case token.IMAG:
		return types.Typ[types.UntypedComplex]
	case token.CHAR:
		return types.Typ[types.UntypedRune]
	case token.STRING:
		return types.Typ[types.UntypedString]
	}
	return nil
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
		if e.Op == token.SUB || e.Op == token.ADD {
			if lit, ok := ast.Unparen(e.X).(*ast.BasicLit); ok && (lit.Kind == token.INT || lit.Kind == token.FLOAT) {
				v := constant.MakeFromLiteral(lit.Value, lit.Kind, 0)
				if e.Op == token.SUB {
					v = constant.UnaryOp(token.SUB, v, 0)
				}
				return symbol{t: constTerm(v), typ: litType(lit.Kind)}, nil
			}
			if s, err := k.term(e.X); err == nil {
				if c, ok := intConst(s.t); ok {
					if e.Op == token.SUB {
						c = -c
					}
					return symbol{t: constTerm(constant.MakeInt64(c)), typ: s.typ}, nil
				}
			}
		}
	case *ast.BasicLit:
		return symbol{t: constTerm(constant.MakeFromLiteral(e.Value, e.Kind, 0)), typ: litType(e.Kind)}, nil
	case *ast.Ident:
		if s, err := k.lookup(e.Name); err == nil {
			return s, nil
		} else if _, ambig := err.(ambiguousError); ambig {
			return symbol{}, err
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
		if fn, found := k.resolveFuncExpr(e.Fun); found {
			if !k.c.isPure(fn) {
				return symbol{}, fmt.Errorf("%s isn't marked //pact:pure", types.ExprString(e))
			}
			argTerms, err := k.compileCallArgs(e, fn.Signature())
			if err != nil {
				return symbol{}, err
			}
			return symbol{t: "fn:" + funcKey(fn) + "(" + strings.Join(argTerms, ",") + ")", typ: fn.Signature().Results().At(0).Type()}, nil
		}
		if sel, ok := e.Fun.(*ast.SelectorExpr); ok {
			s, err := k.term(sel.X)
			if err != nil {
				return symbol{}, err
			}
			if s.typ == nil {
				return symbol{}, fmt.Errorf("%s has no methods", types.ExprString(sel.X))
			}
			if isPtr(s.typ) {
				return symbol{}, fmt.Errorf("can't call %s through a pointer; only value receivers can be pure", types.ExprString(e))
			}
			obj, idx, _ := types.LookupFieldOrMethod(s.typ, false, k.c.pkg, sel.Sel.Name)
			fn, ok := obj.(*types.Func)
			if !ok {
				return symbol{}, fmt.Errorf("no value method %s", types.ExprString(e))
			}
			if !k.c.isPure(fn) {
				return symbol{}, fmt.Errorf("%s isn't marked //pact:pure", types.ExprString(e))
			}
			t := s.t
			if len(idx) > 1 {
				var embTyp types.Type
				t, embTyp, err = k.c.fieldPath(s.t, s.typ, idx[:len(idx)-1], false)
				if err != nil {
					return symbol{}, err
				}
				if isPtr(embTyp) {
					return symbol{}, fmt.Errorf("can't call %s through a pointer; only value receivers can be pure", types.ExprString(e))
				}
			}
			argTerms, err := k.compileCallArgs(e, fn.Signature())
			if err != nil {
				return symbol{}, err
			}
			return symbol{t: t + "." + fn.Name() + "(" + strings.Join(argTerms, ",") + ")", typ: fn.Signature().Results().At(0).Type()}, nil
		}
	case *ast.SelectorExpr:
		if id, ok := e.X.(*ast.Ident); ok {
			if _, err := k.lookup(id.Name); err != nil {
				if _, ambig := err.(ambiguousError); ambig {
					return symbol{}, err
				}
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
		t, tt, tk, behindPtr, err := k.c.fieldPathWithKey(s.t, s.typ, s.typeKey, s.behindPtr, idx, false)
		if err != nil {
			return s, err
		}
		return symbol{
			t:         t,
			typ:       tt,
			place:     k.c.placeOfWithKey(s.typ, s.typeKey, idx, v),
			typeKey:   tk,
			behindPtr: behindPtr,
		}, nil
	}
	return symbol{}, fmt.Errorf("%q isn't a value a contract can name", types.ExprString(e))
}

func (k *compiler) resolveFuncExpr(fun ast.Expr) (*types.Func, bool) {
	switch f := fun.(type) {
	case *ast.Ident:
		if _, err := k.lookup(f.Name); err == nil {
			return nil, false
		} else if _, ambig := err.(ambiguousError); ambig {
			return nil, false
		}
		if fn, ok := k.c.pkg.Scope().Lookup(f.Name).(*types.Func); ok {
			return fn, true
		}
		for _, p := range k.dotImports() {
			if fn, ok := p.Scope().Lookup(f.Name).(*types.Func); ok {
				return fn, true
			}
		}
	case *ast.SelectorExpr:
		if pid, ok := f.X.(*ast.Ident); ok {
			if _, err := k.lookup(pid.Name); err != nil {
				if _, ambig := err.(ambiguousError); ambig {
					return nil, false
				}
				if p := k.pkg(pid.Name); p != nil {
					if fn, ok := p.Scope().Lookup(f.Sel.Name).(*types.Func); ok {
						return fn, true
					}
				}
			}
		}
	}
	return nil, false
}

func (k *compiler) compileCallArgs(e *ast.CallExpr, sig *types.Signature) ([]term, error) {
	params := sig.Params()
	if len(e.Args) != params.Len() {
		return nil, fmt.Errorf("%s takes %d arguments", types.ExprString(e.Fun), params.Len())
	}
	var out []term
	for i, arg := range e.Args {
		s, err := k.term(arg)
		if err != nil {
			return nil, err
		}
		pt := params.At(i).Type()
		if s.typ != nil && pt != nil && !types.AssignableTo(s.typ, pt) {
			return nil, fmt.Errorf("%s: wrong type %s, want %s", types.ExprString(arg), k.c.str(s.typ), k.c.str(pt))
		}
		out = append(out, s.t)
	}
	return out, nil
}

// fieldPath follows field indexes from t. Every field read through a pointer
// must be const, or its value could change after the contract mentions it.
// Stepping through an inline by-value struct field inside a pointer only takes
// a fixed offset; when addr is true (e.g. taking the address of an embedded
// struct for a pointer-receiver method), the leaf inline struct also needs no
// const mark.
func (c *checker) fieldPath(t term, typ types.Type, idx []int, addr bool) (term, types.Type, error) {
	nt, ntyp, _, _, err := c.fieldPathWithKey(t, typ, "", false, idx, addr)
	return nt, ntyp, err
}

func (c *checker) fieldPathWithKey(t term, typ types.Type, curKey string, behindPtr bool, idx []int, addr bool) (term, types.Type, string, bool, error) {
	if curKey == "" {
		curKey = typeKey(typ)
	}
	for n, i := range idx {
		base := typ
		p, ptr := typ.Underlying().(*types.Pointer)
		if ptr {
			behindPtr = true
			base = p.Elem()
			if curKey == "" {
				curKey = typeKey(base)
			}
		}
		st, ok := base.Underlying().(*types.Struct)
		if !ok {
			return "", nil, "", false, fmt.Errorf("not a struct")
		}
		f := st.Field(i)
		_, isInlineStruct := f.Type().Underlying().(*types.Struct)
		nextKey := fieldTypeKey(curKey, f)
		inlineStep := isInlineStruct && (addr || n < len(idx)-1 || c.owned[nextKey])
		if behindPtr && !inlineStep && !c.consts[fieldKeyOf(curKey, f)] {
			return "", nil, "", false, fmt.Errorf("field %s can change; mark it //pact:const to mention it", f.Name())
		}
		t, typ, curKey = t+"."+f.Name(), f.Type(), nextKey
	}
	return t, typ, curKey, behindPtr, nil
}

// placeOf returns the key of the field that a path leads to.
func (c *checker) placeOf(typ types.Type, idx []int, v *types.Var) string {
	return c.placeOfWithKey(typ, "", idx, v)
}

func (c *checker) placeOfWithKey(typ types.Type, curKey string, idx []int, v *types.Var) string {
	if curKey == "" {
		curKey = typeKey(typ)
	}
	for n, i := range idx {
		if p, ok := typ.Underlying().(*types.Pointer); ok {
			typ = p.Elem()
			if curKey == "" {
				curKey = typeKey(typ)
			}
		}
		if n == len(idx)-1 {
			return fieldKeyOf(curKey, v)
		}
		st, ok := typ.Underlying().(*types.Struct)
		if !ok {
			break
		}
		fd := st.Field(i)
		curKey = fieldTypeKey(curKey, fd)
		typ = fd.Type()
	}
	return ""
}

func namedOf(t types.Type) *types.Named {
	u := types.Unalias(t)
	if p, ok := u.(*types.Pointer); ok {
		u = types.Unalias(p.Elem())
	} else if tp, ok := u.(*types.TypeParam); ok {
		if p, ok := coreOf(tp).(*types.Pointer); ok {
			u = types.Unalias(p.Elem())
		}
	}
	n, _ := u.(*types.Named)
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
	return fieldKeyOf(typeKey(base), f)
}

func fieldKeyOf(baseKey string, f *types.Var) string {
	if baseKey != "" {
		return baseKey + "." + f.Name()
	}
	return ""
}

// fieldTypeKey returns the type key for field f of a struct whose key is
// parentKey: the named type key if f has a named type, or parentKey+"$"+f.Name()
// if f is an anonymous inline struct.
func fieldTypeKey(parentKey string, f *types.Var) string {
	if k := typeKey(f.Type()); k != "" {
		return k
	}
	if parentKey != "" {
		if _, ok := types.Unalias(f.Type()).(*types.Struct); ok {
			return parentKey + "$" + f.Name()
		}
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

func (k *compiler) dotImports() []*types.Package {
	var out []*types.Package
	for _, f := range k.c.files {
		if f.FileStart > k.pos || k.pos >= f.FileEnd {
			continue
		}
		for _, imp := range f.Imports {
			if imp.Name == nil || imp.Name.Name != "." {
				continue
			}
			path, _ := strconv.Unquote(imp.Path.Value)
			for _, p := range k.c.pkg.Imports() {
				if p.Path() == path {
					out = append(out, p)
				}
			}
		}
	}
	return out
}

func (k *compiler) imported(name string) *types.Package {
	if name == "_" || name == "." {
		return nil
	}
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
			if err := comparableTypes(a.typ, b.typ); err != nil {
				return Atom{}, err
			}
			if e.Op == token.EQL {
				return eq(a.t, b.t), nil
			}
			return ne(a.t, b.t), nil
		}
		if a.typ != nil && b.typ != nil {
			aUntyped := isUntyped(a.typ)
			bUntyped := isUntyped(b.typ)
			if !aUntyped && !bUntyped && !types.Identical(a.typ, b.typ) {
				return Atom{}, fmt.Errorf("can't order different types")
			}
			if aUntyped && !bUntyped && !types.AssignableTo(a.typ, b.typ) {
				return Atom{}, fmt.Errorf("can't order different types")
			}
			if bUntyped && !aUntyped && !types.AssignableTo(b.typ, a.typ) {
				return Atom{}, fmt.Errorf("can't order different types")
			}
		}
		isStr := false
		for _, s := range []symbol{a, b} {
			if s.typ != nil {
				bt, ok := s.typ.Underlying().(*types.Basic)
				if !ok || (bt.Info()&types.IsInteger == 0 && bt.Info()&types.IsString == 0) {
					return Atom{}, fmt.Errorf("only integers and strings can be ordered")
				}
				if bt.Info()&types.IsString != 0 {
					isStr = true
				}
			}
		}
		if isStr {
			if d != 0 {
				return Atom{}, fmt.Errorf("only integers can be offset in comparisons")
			}
			switch e.Op {
			case token.LSS:
				return sle(a.t, b.t, -1), nil
			case token.LEQ:
				return sle(a.t, b.t, 0), nil
			case token.GTR:
				return sle(b.t, a.t, -1), nil
			case token.GEQ:
				return sle(b.t, a.t, 0), nil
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
	if tp, ok := types.Unalias(t).(*types.TypeParam); ok {
		if core := coreOf(tp); core != nil {
			return core
		}
	}
	return t.Underlying()
}

// coreOf returns the underlying type shared by every type in tp's type set,
// or nil if the constraint names no types or names types that differ.
func coreOf(tp *types.TypeParam) types.Type {
	iface, _ := tp.Constraint().Underlying().(*types.Interface)
	if iface == nil {
		return nil
	}
	var core types.Type
	ok := true
	var walk func(it *types.Interface, seen map[*types.Interface]bool)
	add := func(t types.Type) {
		u := t.Underlying()
		if _, isTP := types.Unalias(t).(*types.TypeParam); isTP {
			ok = false
			return
		}
		if core == nil {
			core = u
		} else if !types.Identical(core, u) {
			ok = false
		}
	}
	walk = func(it *types.Interface, seen map[*types.Interface]bool) {
		if seen[it] {
			return
		}
		seen[it] = true
		for et := range it.EmbeddedTypes() {
			switch e := types.Unalias(et).(type) {
			case *types.Union:
				for term := range e.Terms() {
					if in, isIface := term.Type().Underlying().(*types.Interface); isIface {
						walk(in, seen)
					} else {
						add(term.Type())
					}
				}
			default:
				if in, isIface := et.Underlying().(*types.Interface); isIface {
					walk(in, seen)
				} else {
					add(et)
				}
			}
		}
	}
	walk(iface, map[*types.Interface]bool{})
	if !ok {
		return nil
	}
	return core
}

func isUntyped(t types.Type) bool {
	b, ok := t.(*types.Basic)
	return ok && b.Info()&types.IsUntyped != 0
}

func comparableTypes(a, b types.Type) error {
	if a == nil || b == nil {
		return nil
	}
	if a == types.Typ[types.UntypedNil] {
		if b == types.Typ[types.UntypedNil] || typeMask(b)&maskNil != 0 {
			return nil
		}
		return fmt.Errorf("can't compare %s to nil", b)
	}
	if b == types.Typ[types.UntypedNil] {
		if typeMask(a)&maskNil != 0 {
			return nil
		}
		return fmt.Errorf("can't compare %s to nil", a)
	}
	if types.AssignableTo(a, b) || types.AssignableTo(b, a) {
		return nil
	}
	return fmt.Errorf("can't compare %s and %s", a, b)
}

type lexTok struct {
	off int
	end int
	tok token.Token
	lit string
}

func lexDirective(src string) []lexTok {
	fset := token.NewFileSet()
	file := fset.AddFile("", fset.Base(), len(src))
	var s scanner.Scanner
	s.Init(file, []byte(src), func(token.Position, string) {}, scanner.ScanComments)
	var toks []lexTok
	for {
		pos, tok, lit := s.Scan()
		if tok == token.EOF {
			break
		}
		off := file.Offset(pos)
		end := off + len(lit)
		if lit == "" {
			end = off + len(tok.String())
		}
		if end > len(src) {
			end = len(src)
		}
		toks = append(toks, lexTok{off: off, end: end, tok: tok, lit: lit})
	}
	return toks
}

func stripLineComment(s string) string {
	for _, t := range lexDirective(s) {
		if t.tok == token.COMMENT && strings.HasPrefix(t.lit, "//") {
			return s[:t.off]
		}
	}
	return s
}

func cutWord(s string) (string, string) {
	s = strings.TrimSpace(s)
	i := strings.IndexAny(s, " \t")
	if i < 0 {
		return s, ""
	}
	return s[:i], strings.TrimSpace(s[i:])
}

func splitKeyword(s, kw string, last bool) (string, string, bool) {
	toks := lexDirective(s)
	depth := 0
	found := -1
	for i, t := range toks {
		switch t.tok {
		case token.LPAREN, token.LBRACK, token.LBRACE:
			depth++
		case token.RPAREN, token.RBRACK, token.RBRACE:
			if depth > 0 {
				depth--
			}
		case token.IDENT, token.IF:
			if depth == 0 && (t.lit == kw || (t.tok == token.IF && kw == "if")) {
				found = i
				if !last {
					return strings.TrimSpace(s[:t.off]), strings.TrimSpace(s[t.end:]), true
				}
			}
		}
	}
	if found >= 0 {
		t := toks[found]
		return strings.TrimSpace(s[:t.off]), strings.TrimSpace(s[t.end:]), true
	}
	return s, "", false
}

func splitTopAnd(s string) []string {
	toks := lexDirective(s)
	depth := 0
	var out []string
	start := 0
	for _, t := range toks {
		switch t.tok {
		case token.LPAREN, token.LBRACK, token.LBRACE:
			depth++
		case token.RPAREN, token.RBRACK, token.RBRACE:
			if depth > 0 {
				depth--
			}
		case token.LAND:
			if depth == 0 {
				out = append(out, strings.TrimSpace(s[start:t.off]))
				start = t.end
			}
		}
	}
	out = append(out, strings.TrimSpace(s[start:]))
	return out
}

func stripOuterParens(s string) string {
	for {
		s = strings.TrimSpace(s)
		if len(s) < 2 || s[0] != '(' || s[len(s)-1] != ')' {
			return s
		}
		toks := lexDirective(s)
		for len(toks) > 0 && toks[len(toks)-1].tok == token.SEMICOLON {
			toks = toks[:len(toks)-1]
		}
		if len(toks) < 2 || toks[0].tok != token.LPAREN || toks[len(toks)-1].tok != token.RPAREN {
			return s
		}
		depth := 0
		wraps := true
		for i, t := range toks {
			switch t.tok {
			case token.LPAREN, token.LBRACK, token.LBRACE:
				depth++
			case token.RPAREN, token.RBRACK, token.RBRACE:
				depth--
				if depth == 0 && i < len(toks)-1 {
					wraps = false
				}
			}
			if !wraps {
				break
			}
		}
		if !wraps || depth != 0 {
			return s
		}
		s = s[1 : len(s)-1]
	}
}

func splitTopCommas(s string) []string {
	toks := lexDirective(s)
	depth := 0
	var out []string
	start := 0
	for _, t := range toks {
		switch t.tok {
		case token.LPAREN, token.LBRACK, token.LBRACE:
			depth++
		case token.RPAREN, token.RBRACK, token.RBRACE:
			if depth > 0 {
				depth--
			}
		case token.COMMA:
			if depth == 0 {
				out = append(out, strings.TrimSpace(s[start:t.off]))
				start = t.end
			}
		}
	}
	out = append(out, strings.TrimSpace(s[start:]))
	return out
}

func rewriteDirectiveExpr(s string) string {
	toks := lexDirective(s)
	var b strings.Builder
	cur := 0
	for i := 0; i < len(toks); i++ {
		t := toks[i]
		if t.tok == token.IDENT && t.lit == "or" {
			b.WriteString(s[cur:t.off])
			b.WriteString("||")
			cur = t.end
			continue
		}
		if t.tok == token.IDENT && t.lit == "read" && i+1 < len(toks) && toks[i+1].tok == token.IDENT {
			j := i + 1
			for j+2 < len(toks) && toks[j+1].tok == token.PERIOD && toks[j+2].tok == token.IDENT {
				j += 2
			}
			if j+1 < len(toks) && toks[j+1].tok == token.LPAREN {
				b.WriteString(s[cur:t.off])
				b.WriteString("ʀ.")
				cur = toks[i+1].off
			}
		}
	}
	b.WriteString(s[cur:])
	return b.String()
}

// asserts compiles a conjunction.
func (k *compiler) asserts(text string) ([]Assert, error) {
	e, err := parser.ParseExpr(rewriteDirectiveExpr(text))
	if err != nil {
		return nil, fmt.Errorf("can't parse %q", text)
	}
	return k.conj(e)
}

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
			fun, read := cutRead(call.Fun)
			if !read && k.resolve(fun) == nil {
				if fn, found := k.resolveFuncExpr(fun); found && k.c.isPure(fn) {
					a, err := k.atom(e)
					return Assert{Cmp: []Atom{a}}, err
				}
				if sel, ok := fun.(*ast.SelectorExpr); ok {
					isPkg := false
					if pid, ok := sel.X.(*ast.Ident); ok {
						if _, err := k.lookup(pid.Name); err != nil && k.pkg(pid.Name) != nil {
							isPkg = true
						}
					}
					if !isPkg {
						a, err := k.atom(e)
						return Assert{Cmp: []Atom{a}}, err
					}
				}
			}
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
			return a, fmt.Errorf("only an affine token has a read version, and %s is a %s", name, kindLabel(d.Kind))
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
		for _, p := range k.dotImports() {
			if d := k.c.tokens[p.Path()+"."+f.Name]; d != nil {
				return d
			}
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
		if _, ptr := under(s.typ).(*types.Pointer); ptr {
			tk := s.typeKey
			if tk == "" {
				tk = typeKey(s.typ)
			}
			if c.owned[tk] {
				return nil
			}
		}
		if s.behindPtr {
			if _, isSt := under(s.typ).(*types.Struct); isSt {
				tk := s.typeKey
				if tk == "" {
					tk = typeKey(s.typ)
				}
				if c.owned[tk] {
					return nil
				}
			}
		}
		return fmt.Errorf("Own is for a pointer to a type marked //pact:owned or a guarded struct field")
	}
	if d.Loose[i] || s.typ == nil {
		return nil // anything goes, or a pattern variable
	}
	if b, ok := s.typ.(*types.Basic); ok && b.Info()&types.IsUntyped != 0 {
		if i < len(d.Masks) {
			m := d.Masks[i]
			var okMask bool
			switch b.Kind() {
			case types.UntypedNil:
				okMask = m&maskNil != 0
			case types.UntypedBool:
				okMask = m&maskBool != 0
			case types.UntypedInt, types.UntypedRune:
				okMask = m&(maskInt|maskFloat|maskComplex) != 0
			case types.UntypedFloat:
				okMask = m&(maskFloat|maskComplex) != 0
			case types.UntypedComplex:
				okMask = m&maskComplex != 0
			case types.UntypedString:
				okMask = m&maskString != 0
			}
			if !okMask {
				return fmt.Errorf("has type %s, but the token wants %s", b.Name(), d.Params[i])
			}
		}
		return nil
	}
	if want, got := d.Params[i], canonType(s.typ); got != want {
		return fmt.Errorf("has type %s, but the token wants %s", got, want)
	}
	return nil
}

func kindLabel(k string) string {
	switch k {
	case Fact:
		return "fact"
	case Permit:
		return "affine token"
	case Must:
		return "linear token"
	case Abstract:
		return "abstract token"
	default:
		return k
	}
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
func isConfineableType(t types.Type) bool {
	if t == nil {
		return false
	}
	switch t.Underlying().(type) {
	case *types.Map, *types.Slice, *types.Pointer:
		return true
	}
	return false
}

func typeContainsConfineable(t types.Type) bool {
	return typeContainsConfineableSeen(t, nil)
}

func typeContainsConfineableSeen(t types.Type, seen map[types.Type]bool) bool {
	if t == nil {
		return false
	}
	switch u := t.Underlying().(type) {
	case *types.Map, *types.Slice, *types.Pointer, *types.Interface:
		return true
	case *types.Struct:
		if seen == nil {
			seen = map[types.Type]bool{}
		}
		if seen[t] {
			return false
		}
		seen[t] = true
		for fd := range u.Fields() {
			if typeContainsConfineableSeen(fd.Type(), seen) {
				return true
			}
		}
	case *types.Array:
		return typeContainsConfineableSeen(u.Elem(), seen)
	}
	if _, ok := types.Unalias(t).(*types.TypeParam); ok {
		return true
	}
	return false
}

func (k *compiler) clause(ct *Contract, verb, text string, assume bool, sig *types.Signature) error {
	from := k.c.pkg.Path()
	switch verb {
	case "nopanic", "pure":
		if text != "" {
			return fmt.Errorf("%s takes no arguments", verb)
		}
		if verb == "pure" {
			if err := validatePureSig(sig); err != nil {
				return err
			}
		}
		ct.Clauses = append(ct.Clauses, Clause{Verb: verb, Assumed: assume, From: from})
		return nil
	case "exits":
		switch strings.TrimSpace(text) {
		case "process":
			if !assume {
				return fmt.Errorf("exits process can't be proven: use //pact:assume exits process")
			}
			ct.Clauses = append(ct.Clauses, Clause{Verb: "exits", Op: "process", Assumed: assume, From: from})
			return nil
		case "goroutine":
			ct.Clauses = append(ct.Clauses, Clause{Verb: "exits", Op: "goroutine", Assumed: assume, From: from})
			return nil
		default:
			return fmt.Errorf("want exits process or exits goroutine")
		}
	case "noescape", "never":
		if strings.TrimSpace(text) == "" {
			return fmt.Errorf("%s needs something after it", verb)
		}
		if verb == "noescape" {
			for _, name := range splitTopCommas(text) {
				if name == "" || name == "_" {
					return fmt.Errorf("no parameter named %q", name)
				}
				if err := k.clause(ct, "never", "store("+name+"), return("+name+"), go("+name+")", assume, sig); err != nil {
					return err
				}
			}
			return nil
		}
		in := sigLookup(sig, "p", "r")
		for _, item := range splitTopCommas(text) {
			if !strings.HasSuffix(item, ")") {
				return fmt.Errorf("want never op(param), where op is one of %s", strings.Join(neverOps, ", "))
			}
			op, name, ok := strings.Cut(strings.TrimSuffix(item, ")"), "(")
			op, name = strings.TrimSpace(op), strings.TrimSpace(name)
			if !ok || !slices.Contains(neverOps, op) {
				return fmt.Errorf("want never op(param), where op is one of %s", strings.Join(neverOps, ", "))
			}
			m, found, err := in(name)
			if err != nil {
				return err
			}
			if !found || m.param == noParam {
				return fmt.Errorf("no parameter named %q", name)
			}
			ct.Clauses = append(ct.Clauses, Clause{Verb: "never", Op: op, Param: m.param, Assumed: assume, From: from})
		}
		return nil
	case "fn":
		name, rest := cutWord(text)
		inner, rest := cutWord(rest)
		in := sigLookup(sig, "p", "r")
		m, found, err := in(name)
		if err != nil {
			return err
		}
		if !found || m.param < 0 {
			return fmt.Errorf("no parameter named %q", name)
		}
		i := m.param
		p := sig.Params().At(i)
		fs, ok := p.Type().Underlying().(*types.Signature)
		if !ok {
			return fmt.Errorf("%s isn't a function", name)
		}
		spec := ct.fn(i)
		if spec == nil {
			ct.Fns = append(ct.Fns, FnSpec{i, []Contract{{}}})
			spec = ct.fn(i)
		}
		in2 := sigLookup(fs, "a", "b")
		k2 := &compiler{c: k.c, pos: k.pos, home: k.home, lookup: func(n string) (symbol, error) {
			m2, ok, err := in2(n)
			if err != nil {
				return symbol{}, err
			}
			outerSym, outerErr := k.lookup(n)
			if ok {
				if outerErr == nil {
					return symbol{}, ambiguousError(fmt.Sprintf("%s is ambiguous: matches both %s and %s's %s", n, n, name, m2.desc))
				}
				if _, ambig := outerErr.(ambiguousError); ambig {
					return symbol{}, outerErr
				}
				return m2.sym, nil
			}
			return outerSym, outerErr
		}}
		if inner == "fn" {
			return fmt.Errorf("function parameters can't nest")
		}
		if err := k2.clause(spec, inner, rest, false, fs); err != nil {
			return err
		}
		return nil
	case "confined":
		// Syntax: confined [read] <result> to <Token(args)>
		op := ""
		word, rest := cutWord(text)
		if word == "read" {
			op = "read"
			word, rest = cutWord(rest)
		}
		kw, tokText := cutWord(rest)
		if word == "" || kw != "to" || strings.TrimSpace(tokText) == "" {
			return fmt.Errorf("want confined [read] <result> to <Token(args)>")
		}
		in := sigLookup(sig, "p", "r")
		m, found, err := in(word)
		if err != nil {
			return err
		}
		if !found || !strings.HasPrefix(m.sym.t, idOpen+"r") {
			return fmt.Errorf("no result named %q", word)
		}
		idxStr := strings.TrimSuffix(strings.TrimPrefix(m.sym.t, idOpen+"r"), idClose)
		resIdx, err := strconv.Atoi(idxStr)
		if err != nil || resIdx < 0 || resIdx >= sig.Results().Len() {
			return fmt.Errorf("no result named %q", word)
		}
		if !typeContainsConfineable(sig.Results().At(resIdx).Type()) {
			return fmt.Errorf("confined result %s must be or contain a map, slice, or pointer", word)
		}
		as, err := k.asserts(tokText)
		if err != nil {
			return err
		}
		if len(as) != 1 || as[0].Token == "" || len(as[0].Or) > 0 || len(as[0].Cmp) > 0 {
			return fmt.Errorf("confined target must be a single token")
		}
		if mentionsResult(as) {
			return fmt.Errorf("confined target can't mention a result")
		}
		ct.Clauses = append(ct.Clauses, Clause{Verb: "confined", Op: op, Param: resIdx, A: as, Assumed: assume, From: from})
		return nil
	case "requires", "provides", "borrows", "clears", "reads", "writes":
	case "cont":
		return fmt.Errorf("//pact:cont must immediately follow another //pact: directive")
	default:
		return fmt.Errorf("unknown directive %q", verb)
	}
	if text == "" {
		return fmt.Errorf("%s needs something after it", verb)
	}
	cl := Clause{Verb: verb, Assumed: assume, From: from}
	if verb == "reads" || verb == "writes" {
		for _, name := range splitTopCommas(text) {
			read := ""
			if verb == "reads" {
				read = "read "
			}
			a, err := k.asserts(read + "Own(" + name + ")")
			if err != nil {
				return err
			}
			cl.A = append(cl.A, a...)
		}
		cl.Verb = "borrows"
		ct.Clauses = append(ct.Clauses, cl)
		return nil
	}
	if body, cond, ok := splitKeyword(text, "if", true); ok {
		if verb != "provides" && verb != "requires" {
			return fmt.Errorf("only provides and requires can have a condition")
		}
		as, err := k.asserts(cond)
		if err != nil {
			return err
		}
		for _, a := range as {
			if len(a.Cmp) != 1 {
				return fmt.Errorf("conditions are comparisons joined by &&")
			}
			cl.If = append(cl.If, a.Cmp[0])
		}
		slices.SortFunc(cl.If, cmpAtom)
		text = body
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
		if verb == "requires" && len(cl.If) > 0 {
			if len(a.Or) > 0 {
				return fmt.Errorf("a conditional requires can't offer a choice")
			}
			if a.Token != "" && k.c.kind(a.Token) != Fact {
				return fmt.Errorf("a conditional requires can only require facts and comparisons, not the %s %s", kindLabel(k.c.kind(a.Token)), k.c.show(a))
			}
		}
		if verb == "clears" {
			if a.Token == "" {
				return fmt.Errorf("clears only applies to affine tokens, not comparisons")
			}
			if strings.HasPrefix(a.Token, readPrefix) {
				return fmt.Errorf("clears applies to an affine token, not a read token")
			}
			if k.c.kind(a.Token) != Permit {
				return fmt.Errorf("clears only applies to affine tokens, not the %s %s", kindLabel(k.c.kind(a.Token)), k.c.show(a))
			}
		}
	}
	cl.A = as
	if verb != "provides" {
		if mentionsResult(as) {
			return fmt.Errorf("%s can't mention a result", verb)
		}
		for _, c := range cl.If {
			if termMentionsResult(c.A) || termMentionsResult(c.B) {
				return fmt.Errorf("%s can't mention a result", verb)
			}
		}
	}
	ct.Clauses = append(ct.Clauses, cl)
	return nil
}

var neverOps = []string{"store", "return", "go", "addr", "copy", "write"}

const noParam = -2

func isResultPlaceholder(id string) bool {
	if !strings.HasPrefix(id, idOpen) || !strings.HasSuffix(id, idClose) {
		return false
	}
	inner := id[len(idOpen) : len(id)-len(idClose)]
	if len(inner) < 2 || inner[0] != 'r' && inner[0] != 'b' {
		return false
	}
	for i := 1; i < len(inner); i++ {
		if inner[i] < '0' || inner[i] > '9' {
			return false
		}
	}
	return true
}

func termMentionsResult(t term) bool {
	for _, id := range ids(t) {
		if isResultPlaceholder(id) {
			return true
		}
	}
	return false
}

func assertMentionsResult(a Assert) bool {
	for _, arg := range a.Args {
		if termMentionsResult(arg) {
			return true
		}
	}
	for _, c := range a.Cmp {
		if termMentionsResult(c.A) || termMentionsResult(c.B) {
			return true
		}
	}
	for _, o := range a.Or {
		if assertMentionsResult(o) {
			return true
		}
	}
	return false
}

func mentionsResult(as []Assert) bool {
	return slices.ContainsFunc(as, assertMentionsResult)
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
	if spec.provesExitsGoroutine() && !impl.exitsGoroutine() && !impl.exitsProcess() {
		return "isn't known to exit the goroutine"
	}
	for _, cl := range spec.Clauses {
		if cl.Verb == "never" && !cl.Assumed && !impl.never(cl.Param, cl.Op) {
			return "doesn't promise " + showNever(cl)
		}
	}
	for _, cl := range impl.Clauses {
		if cl.Verb != "confined" {
			continue
		}
		matched := false
		for _, scl := range spec.Clauses {
			if scl.Verb != "confined" || scl.Param != cl.Param {
				continue
			}
			if cl.Op == "read" && scl.Op != "read" {
				continue
			}
			if len(cl.A) == 1 && len(scl.A) == 1 && assertEqual(cl.A[0], scl.A[0]) {
				matched = true
				break
			}
		}
		if !matched {
			return "returns a confined result that isn't declared here"
		}
	}
	type item struct{ verb, s string }
	type entry struct {
		a    Assert
		cond []Atom
	}
	believed := map[item]bool{}
	set := func(ct *Contract) map[item]entry {
		m := map[item]entry{}
		for _, cl := range ct.Clauses {
			if cl.Verb == "confined" {
				continue
			}
			if slices.ContainsFunc(cl.A, func(a Assert) bool { return c.abstract(a.Token) }) {
				continue // says nothing unless a field defines it
			}
			for _, a := range cl.A {
				a.Place = ""
				k := item{cl.Verb, assertCondKey(a, cl.If)}
				m[k] = entry{a, cl.If}
				if ct == spec && cl.Assumed {
					believed[k] = true
				}
			}
		}
		return m
	}
	im, sp := set(impl), set(spec)
	stateWith := func(init []Atom, clauses []Clause, verbs ...string) *state {
		st := newState()
		for _, a := range init {
			st.learn(a)
		}
		if st.dead() {
			return st
		}
		var addImplied func(st *state, a Assert, depth int) bool
		addImplied = func(st *state, a Assert, depth int) bool {
			changed := false
			if len(a.Cmp) == 1 {
				if !st.entails(a.Cmp[0]) {
					st.learn(a.Cmp[0])
					changed = true
				}
				return changed
			}
			if a.Token == "" || c.abstract(a.Token) {
				return false
			}
			if c.kind(a.Token) == Fact {
				t := mkTok(a.Token, a.Args)
				if _, have := st.find(t); !have {
					st.toks[t] = hold{}
					changed = true
				}
			}
			if depth >= 4 {
				return changed
			}
			td := c.tokens[strings.TrimPrefix(a.Token, readPrefix)]
			if td != nil && (len(td.If) > 0 || len(td.When) > 0) {
				var b binding
				for i, arg := range a.Args {
					b = append(b, [2]string{ph("p", i), arg})
				}
				for _, x := range td.If {
					if addImplied(st, b.assert(x), depth+1) {
						changed = true
					}
				}
				for _, w := range td.When {
					if st.all(b.atoms(w.If)) {
						if addImplied(st, b.assert(w.A), depth+1) {
							changed = true
						}
					}
				}
			}
			for _, r := range *c.rules {
				if r.Becomes || len(r.If) != 1 || r.If[0].Token == "" || !ruleTokMatches(r.If[0].Token, a.Token) {
					continue
				}
				if len(r.Then.Cmp) != 1 && (r.Then.Token == "" || c.kind(r.Then.Token) != Fact) {
					continue
				}
				if len(r.If[0].Args) != len(a.Args) {
					continue
				}
				var sub binding
				matched := true
				varPos := map[string]int{}
				for i, p := range r.If[0].Args {
					if strings.HasPrefix(p, patVar) {
						if prevIdx, seen := varPos[p]; seen {
							if a.Args[prevIdx] != a.Args[i] {
								matched = false
								break
							}
						} else {
							sub = append(sub, [2]string{p, a.Args[i]})
							varPos[p] = i
						}
					} else if p != a.Args[i] {
						matched = false
						break
					}
				}
				if !matched {
					continue
				}
				for _, vt := range r.Vars {
					if vt[1] == "" {
						continue
					}
					idx, ok := varPos[vt[0]]
					if !ok || td == nil || idx >= len(td.Params) || td.Loose[idx] || td.Params[idx] != vt[1] {
						matched = false
						break
					}
				}
				if !matched {
					continue
				}
				then := sub.assert(r.Then)
				if len(then.Cmp) == 1 && !strings.Contains(then.Cmp[0].A+then.Cmp[0].B, patVar) {
					if addImplied(st, then, depth+1) {
						changed = true
					}
				} else if then.Token != "" && !strings.Contains(strings.Join(then.Args, ""), patVar) {
					if addImplied(st, then, depth+1) {
						changed = true
					}
				}
			}
			return changed
		}
		for {
			changed := false
			for _, cl := range clauses {
				if !slices.Contains(verbs, cl.Verb) {
					continue
				}
				ok := true
				for _, cond := range cl.If {
					if !st.entails(cond) {
						ok = false
						break
					}
				}
				if !ok {
					continue
				}
				for _, a := range cl.A {
					if addImplied(st, a, 0) {
						changed = true
					}
				}
			}
			if !changed || st.dead() {
				break
			}
		}
		return st
	}
	entailsAssert := func(st *state, a Assert) bool {
		if st.dead() {
			return true
		}
		if len(a.Or) > 0 {
			for _, o := range a.Or {
				if len(o.Cmp) == 1 && st.entails(o.Cmp[0]) {
					return true
				}
				if o.Token != "" && c.kind(o.Token) == Fact {
					if u, ok := st.find(mkTok(o.Token, o.Args)); ok && st.toks[u].certain() {
						return true
					}
				}
			}
			return false
		}
		if len(a.Cmp) == 1 {
			return st.entails(a.Cmp[0])
		}
		if a.Token != "" && c.kind(a.Token) == Fact {
			u, ok := st.find(mkTok(a.Token, a.Args))
			return ok && st.toks[u].certain()
		}
		return false
	}
	for _, k := range sortedKeys(im, func(k item) string { return k.verb + k.s }) {
		e := im[k]
		a := e.a
		if _, ok := sp[k]; ok {
			continue
		}
		switch k.verb {
		case "provides":
			if c.hasMust(a) {
				return "provides " + c.show(a) + ", which nobody would know to give up"
			}
		case "requires", "borrows":
			if len(a.Cmp) == 1 || (a.Token != "" && c.kind(a.Token) == Fact) || len(a.Or) > 0 {
				st := stateWith(e.cond, spec.Clauses, "requires", "borrows")
				if entailsAssert(st, a) {
					continue
				}
			}
			if full, ok := strings.CutPrefix(a.Token, readPrefix); ok {
				aFull := a
				aFull.Token = full
				if _, ok := sp[item{k.verb, assertCondKey(aFull, e.cond)}]; ok {
					continue // the full permit is more than enough
				}
			}
			return k.verb + " " + c.show(a) + ", which isn't promised here"
		default:
			if full, ok := strings.CutPrefix(a.Token, readPrefix); ok {
				aFull := a
				aFull.Token = full
				if _, ok := sp[item{k.verb, assertCondKey(aFull, e.cond)}]; ok {
					continue // the full permit is more than enough
				}
			}
			return k.verb + " " + c.show(a) + ", which isn't promised here"
		}
	}
	for _, k := range sortedKeys(sp, func(k item) string { return k.verb + k.s }) {
		e := sp[k]
		a := e.a
		if _, ok := im[k]; ok || believed[k] {
			continue
		}
		if k.verb == "provides" {
			if len(a.Cmp) == 1 || (a.Token != "" && c.kind(a.Token) == Fact) || len(a.Or) > 0 {
				var combined []Clause
				for _, cl := range spec.Clauses {
					if cl.Verb == "requires" || cl.Verb == "borrows" {
						combined = append(combined, cl)
					}
				}
				for _, cl := range impl.Clauses {
					if cl.Verb == "provides" {
						combined = append(combined, cl)
					}
				}
				st := stateWith(e.cond, combined, "provides", "requires", "borrows")
				if entailsAssert(st, a) {
					continue
				}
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
	if s, ok := strings.CutPrefix(t, "c:"); ok {
		for _, p := range []string{"String", "Float", "Complex"} {
			if r, ok := strings.CutPrefix(s, p); ok {
				return r
			}
		}
		return s
	}
	if head, args, ok := parseCallTerm(t); ok {
		pargs := make([]string, len(args))
		for i, a := range args {
			pargs[i] = plainTerm(a)
		}
		if fk, isFn := strings.CutPrefix(head, "fn:"); isFn {
			if dot := strings.LastIndex(fk, "."); dot >= 0 {
				fk = fk[dot+1:]
			}
			return fk + "(" + strings.Join(pargs, ", ") + ")"
		}
		if head == "len" {
			return "len(" + strings.Join(pargs, ", ") + ")"
		}
		if recv, meth, ok2 := splitTopField(head); ok2 {
			return plainTerm(recv) + "." + meth + "(" + strings.Join(pargs, ", ") + ")"
		}
	}
	if base, field, ok := splitTopField(t); ok {
		return plainTerm(base) + "." + field
	}
	r := strings.NewReplacer(idOpen+"p", "arg", idOpen+"r", "result", idOpen+"a", "arg", idOpen+"b", "result", idClose, "")
	return r.Replace(strings.ReplaceAll(t, recvPH, "recv"))
}

func showAtom(a Atom, name func(term) string) string {
	if a.symmetric() {
		if isConst(a.A) {
			a.A, a.B = a.B, a.A
		}
		return name(a.A) + " " + a.Op + " " + name(a.B)
	}
	if a.Op == "sle" {
		if a.K < 0 {
			return name(a.A) + " < " + name(a.B)
		}
		return name(a.A) + " <= " + name(a.B)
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
