package check

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"go/version"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/cfg"
	"golang.org/x/tools/go/types/typeutil"
)

// fn analyzes one function, together with the function literals that run in
// place: those it calls directly or defers.
type fn struct {
	*checker
	node     ast.Node
	name     string
	sig      *types.Signature
	contract *Contract // never nil
	bind     binding   // placeholders to entry values
	captured map[*types.Var]bool

	assigned map[*types.Var]bool
	dirty    map[*types.Var]string
	inlined  map[*ast.FuncLit]bool
	noAddr   map[*types.Var]bool

	st        *state
	frames    []*frame
	graphs     map[*ast.BlockStmt]*graph
	resVars    map[*ast.FuncLit][]*types.Var
	rangeVars  map[*ast.RangeStmt]*types.Var
	switchVars map[*ast.SwitchStmt]*types.Var
	selectVars map[ast.Stmt][2]*types.Var
	intKinds   map[term]types.BasicKind
	names      map[string]string // ids to source text
	reporting bool
	tooBig    bool
	quiet     bool // evaluating something whose value is unreachable
}

// A graph is a control-flow graph and what the analysis needs to know of it.
type graph struct {
	*cfg.CFG
	reach       [][]bool          // reach[b][s]: s can run after b
	site        map[string]int    // the block that creates each id
	conds       map[ast.Expr]bool // nodes that branch on their value
	switchTag   map[ast.Expr]*ast.SwitchStmt
	switchCase  map[ast.Expr]*ast.SwitchStmt
	selectComm  map[ast.Stmt]*ast.CommClause
	rangeFunc   map[*ast.RangeStmt]bool
	inRangeFunc map[*ast.ReturnStmt]*ast.RangeStmt
	skip        map[ast.Node]bool // nodes handled elsewhere
	marks       map[ast.Node]directive
}

// A frame is the outermost function or an inlined literal being run.
type frame struct {
	g     *graph
	block int
	lit   *ast.FuncLit // nil for the outermost
	sig   *types.Signature
	exits []*state
}

func newFn(c *checker, node ast.Node, body *ast.BlockStmt, sig *types.Signature, ct *Contract, name string) *fn {
	if ct == nil {
		ct = new(Contract)
	}
	f := &fn{
		checker: c, node: node, name: name, sig: sig, contract: ct,
		captured: map[*types.Var]bool{}, assigned: map[*types.Var]bool{}, dirty: map[*types.Var]string{}, noAddr: map[*types.Var]bool{},
		inlined: map[*ast.FuncLit]bool{}, graphs: map[*ast.BlockStmt]*graph{}, resVars: map[*ast.FuncLit][]*types.Var{},
		rangeVars: map[*ast.RangeStmt]*types.Var{}, switchVars: map[*ast.SwitchStmt]*types.Var{},
		selectVars: map[ast.Stmt][2]*types.Var{}, intKinds: map[term]types.BasicKind{}, names: map[string]string{},
	}
	var root ast.Node = node
	if body != nil {
		root = body
	}
	f.scan(root)
	return f
}

// scan finds the variables whose value could change behind the analysis.
func (f *fn) scan(root ast.Node) {
	spawned := map[*ast.CallExpr]bool{}
	ast.Inspect(root, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.GoStmt:
			spawned[n.Call] = true
		case *ast.CallExpr:
			if lit, ok := ast.Unparen(n.Fun).(*ast.FuncLit); ok && !spawned[n] {
				f.inlined[lit] = true
			}
		}
		return true
	})
	captured := map[*types.Var]bool{}
	oldLoops := false
	for _, file := range f.files {
		if file.FileStart <= root.Pos() && root.Pos() < file.FileEnd {
			v := f.info.FileVersions[file]
			oldLoops = v != "" && version.Compare(v, "go1.22") < 0
		}
	}
	var walk func(n ast.Node, lits []*ast.FuncLit)
	walk = func(root ast.Node, lits []*ast.FuncLit) {
		ast.Inspect(root, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.FuncLit:
				if n != root {
					for _, list := range []*ast.FieldList{n.Type.Params, n.Type.Results} {
						if list != nil {
							for _, field := range list.List {
								for _, id := range field.Names {
									f.loopVar(id)
								}
							}
						}
					}
					walk(n, append(slices.Clone(lits), n))
					return false
				}
			case *ast.ForStmt:
				if init, ok := n.Init.(*ast.AssignStmt); ok && init.Tok == token.DEFINE {
					for _, l := range init.Lhs {
						f.loopVar(l)
					}
				}
			case *ast.TypeSwitchStmt:
				for _, cc := range n.Body.List {
					if v, ok := f.info.Implicits[cc].(*types.Var); ok {
						f.noAddr[v] = true
					}
				}
			case *ast.Ident:
				if v, ok := f.info.Uses[n].(*types.Var); ok && !v.IsField() {
					for _, l := range lits {
						if !f.inlined[l] && (v.Pos() < l.Pos() || v.Pos() >= l.End()) {
							captured[v] = true
						}
					}
				}
			case *ast.UnaryExpr:
				if n.Op == token.AND {
					if v := f.root(n.X); v != nil {
						f.dirty[v] = "has its address taken"
					}
				}
			case *ast.SliceExpr:
				if _, ok := under(f.info.TypeOf(n.X)).(*types.Array); ok {
					if v := f.root(n.X); v != nil {
						f.dirty[v] = "has its address taken"
					}
				}
			case *ast.CallExpr:
				// Calling a pointer method on a variable takes its address.
				if sel, ok := called(f.info, n).(*ast.SelectorExpr); ok {
					f.implicitAddr(sel)
				}
			case *ast.AssignStmt:
				for _, l := range n.Lhs {
					f.markAssigned(l, n.Tok == token.DEFINE)
				}
			case *ast.IncDecStmt:
				f.markAssigned(n.X, false)
			case *ast.RangeStmt:
				for _, e := range []ast.Expr{n.Key, n.Value} {
					if e != nil {
						f.markAssigned(e, n.Tok == token.DEFINE && !oldLoops)
						if n.Tok == token.DEFINE {
							f.loopVar(e)
						}
					}
				}
			}
			return true
		})
	}
	walk(root, nil)
	for v := range f.sig.Results().Variables() {
		f.assigned[v] = true
	}
	for v := range captured {
		if f.assigned[v] && f.dirty[v] == "" {
			f.dirty[v] = "is captured by a closure and reassigned"
		}
	}
}

func (f *fn) implicitAddr(sel *ast.SelectorExpr) {
	s := f.info.Selections[sel]
	if s == nil || s.Kind() != types.MethodVal {
		return
	}
	recv := s.Obj().(*types.Func).Signature().Recv()
	if _, ptr := types.Unalias(recv.Type()).(*types.Pointer); !ptr {
		return
	}
	if _, ptr := s.Recv().Underlying().(*types.Pointer); ptr {
		return
	}
	if v := f.root(sel.X); v != nil {
		f.dirty[v] = "has its address taken"
	}
}

func (f *fn) markAssigned(e ast.Expr, define bool) {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if ok && define && f.info.Defs[id] != nil {
		return
	}
	if v := f.root(e); v != nil {
		f.assigned[v] = true
	}
}

// root returns the variable whose own memory e is part of, or nil.
func (f *fn) root(e ast.Expr) *types.Var {
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.Ident:
			v, _ := f.info.ObjectOf(x).(*types.Var)
			return v
		case *ast.SelectorExpr:
			s := f.info.Selections[x]
			if s == nil {
				return nil // pkg.Var
			}
			if s.Indirect() {
				return nil
			}
			e = x.X
		case *ast.IndexExpr:
			if _, ok := under(f.info.TypeOf(x.X)).(*types.Array); !ok {
				return nil
			}
			e = x.X
		default:
			return nil
		}
	}
}

// clean reports whether v changes only through this function's own statements.
func (f *fn) clean(v *types.Var) bool {
	if v == nil || f.dirty[v] != "" {
		return false
	}
	return f.captured[v] || v.Pos() >= f.node.Pos() && v.Pos() < f.node.End()
}

func (f *fn) loopVar(e ast.Expr) {
	if id, ok := ast.Unparen(e).(*ast.Ident); ok {
		if v, ok := f.info.Defs[id].(*types.Var); ok {
			f.noAddr[v] = true
		}
	}
}

const addrIndex = 600

func (f *fn) addrOf(v *types.Var) term {
	if v == nil || v.IsField() || f.noAddr[v] || v.Pkg() != f.pass.Pkg || !v.Pos().IsValid() {
		return ""
	}
	pv := f.addrs[v]
	if pv == nil {
		pv = types.NewVar(v.Pos(), v.Pkg(), "&"+v.Name(), types.NewPointer(v.Type()))
		f.addrs[v] = pv
	}
	if t, ok := f.st.env[pv]; ok {
		return t
	}
	id := fmt.Sprintf("%s%d.%d%s", idOpen, v.Pos(), addrIndex, idClose)
	f.names[id] = pv.Name()
	return id
}

func (f *fn) addr(e ast.Expr) term {
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		v, _ := f.info.ObjectOf(x).(*types.Var)
		return f.addrOf(v)
	case *ast.SelectorExpr:
		s := f.info.Selections[x]
		if s == nil || s.Kind() != types.FieldVal || len(s.Index()) != 1 {
			return ""
		}
		var base term
		if !isPtr(s.Recv()) {
			base = f.addr(x.X)
		} else if id, ok := ast.Unparen(x.X).(*ast.Ident); ok {
			if v, ok := f.info.ObjectOf(id).(*types.Var); ok {
				base = f.variable(v)
			}
		}
		if base != "" {
			return base + "." + x.Sel.Name
		}
	}
	return ""
}

func (f *fn) recordKind(t term, typ types.Type) {
	if t == "" || isConst(t) || typ == nil {
		return
	}
	if b, ok := under(typ).(*types.Basic); ok && b.Info()&types.IsInteger != 0 {
		f.intKinds[t] = b.Kind()
	}
}

func (f *fn) termKind(t term) types.BasicKind {
	if strings.HasPrefix(t, "len(") {
		return types.Int
	}
	return f.intKinds[t]
}

func (f *fn) declare(e ast.Expr) {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok {
		return
	}
	v, ok := f.info.Defs[id].(*types.Var)
	if !ok || f.dirty[v] == "" || f.addrOf(v) == "" {
		return
	}
	t := f.fresh(v.Pos(), addrIndex, "&"+v.Name())
	f.st.env[f.addrs[v]] = t
	f.learn(ne(t, "nil"))
	if st, ok := v.Type().Underlying().(*types.Struct); ok {
		f.zeroConstFields(v.Type(), st, t, id.Pos())
		f.made(v.Type(), t, id.Pos())
		f.fill(v.Type(), st, t, id.Pos(), true)
		f.fillNested(v.Type(), st, t, id.Pos())
	}
}

func (f *fn) report(pos token.Pos, format string, args ...any) {
	if f.reporting && !f.st.dead() {
		f.errorf(pos, format, args...)
	}
}

// ---- naming ----

// fresh returns a new id for the value made at pos.
func (f *fn) fresh(pos token.Pos, i int, text string) term {
	id := fmt.Sprintf("%s%d.%d%s", idOpen, pos, i, idClose)
	if f.st.mentions(id) { // made again: what we knew was about the old value
		old := "‹old" + strings.TrimPrefix(id, idOpen)
		for v, t := range f.st.env {
			if strings.Contains(t, old) {
				delete(f.st.env, v)
			}
		}
		for a := range f.st.atoms {
			if a.mentions(old) {
				delete(f.st.atoms, a)
			}
		}
		for t := range f.st.toks {
			if strings.Contains(t.args, old) && f.kind(t.name) != Must {
				delete(f.st.toks, t)
			}
		}
		f.st.rename(id, old)
	}
	for _, fr := range f.frames {
		fr.g.site[id] = fr.block
	}
	if text != "" {
		f.names[id] = text
	}
	return id
}

// describe renders a term using the variables that hold it now.
func (f *fn) describe(t term) string {
	if t == "" {
		return "?"
	}
	if isConst(t) { // not the variable that happens to hold it
		return plainTerm(t)
	}
	for _, v := range slices.SortedFunc(maps.Keys(f.st.env), byPos) {
		if f.st.env[v] == t && v.Name() != "" && v.Name() != "_" && !strings.HasPrefix(v.Name(), "‹") {
			return v.Name()
		}
	}
	if s, ok := strings.CutPrefix(t, "len("); ok {
		return "len(" + f.describe(strings.TrimSuffix(s, ")")) + ")"
	}
	if i := strings.LastIndex(t, "."); i > strings.LastIndex(t, idClose) && !isConst(t) {
		return f.describe(t[:i]) + t[i:]
	}
	if s := f.names[t]; s != "" {
		return s
	}
	for _, b := range f.bind {
		if b[1] == t {
			return plainTerm(b[0])
		}
	}
	return "…"
}

// declared renders a term of the function's own contract with the names in its
// signature.
func (f *fn) declared(t term) string {
	for i, v := range slices.Collect(f.sig.Params().Variables()) {
		if v.Name() != "" {
			t = strings.ReplaceAll(t, ph("p", i), v.Name())
		}
	}
	for i, v := range slices.Collect(f.sig.Results().Variables()) {
		if v.Name() != "" {
			t = strings.ReplaceAll(t, ph("r", i), v.Name())
		}
	}
	if r := f.sig.Recv(); r != nil && r.Name() != "" {
		t = strings.ReplaceAll(t, recvPH, r.Name())
	}
	return plainTerm(t)
}

func (f *fn) tokStr(t tok) string {
	var s []string
	for _, x := range t.terms() {
		s = append(s, f.describe(x))
	}
	return f.short(t.name) + "(" + strings.Join(s, ", ") + ")"
}

func (f *fn) str(a Assert) string {
	switch {
	case len(a.Or) > 0:
		return f.str(a.Or[0]) + " or " + f.str(a.Or[1])
	case len(a.Cmp) > 0:
		return showAtom(a.Cmp[0], f.describe)
	}
	return f.tokStr(mkTok(a.Token, a.Args))
}

// ---- tokens ----

// add gives the function a token.
func (f *fn) add(t tok, h hold, pos token.Pos) {
	if f.kind(t.name) != Fact {
		if u, ok := f.st.find(t); ok {
			f.report(pos, "%s is already held, and there can only be one", f.tokStr(u))
			delete(f.st.toks, u)
		}
		// Nobody can have the full permit while someone has a share of it.
		other := t
		if full, read := strings.CutPrefix(t.name, readPrefix); read {
			other.name = full
		} else {
			other.name = readPrefix + t.name
		}
		if u, ok := f.st.find(other); ok {
			f.report(pos, "%s is already held, so there can be no %s", f.tokStr(u), f.tokStr(t))
			delete(f.st.toks, u)
		}
	} else if u, ok := f.st.find(t); ok && f.st.toks[u].certain() {
		return
	}
	f.st.toks[t] = h
}

const implied = "‹if›" // a pseudo token: a comparison that holds if its guard does

func (f *fn) give(a Assert, cond []Atom, pos token.Pos) {
	var open []Atom
	for _, c := range cond {
		if f.st.entails(c.not()) {
			return
		}
		if !f.st.entails(c) {
			open = append(open, c)
		}
	}
	h := whenAll(open)
	if len(a.Cmp) > 0 {
		if h.certain() {
			f.learn(a.Cmp[0])
		} else if !h.unknown {
			x := a.Cmp[0]
			f.st.toks[mkTok(implied, []term{x.A, x.B, fmt.Sprintf("c:%s:%d", x.Op, x.K)})] = h
		}
		return
	}
	if h.unknown && f.kind(a.Token) != Must {
		return
	}
	f.add(mkTok(a.Token, a.Args), h, pos)
}

// learn records a fact about values, and anything it implies.
func (f *fn) learn(a Atom) {
	if f.quiet {
		return
	}
	f.st.learn(a)
	for {
		again := false
		for t, h := range f.st.toks {
			if t.name == implied && h.certain() {
				delete(f.st.toks, t)
				x := t.terms()
				var b Atom
				b.A, b.B = x[0], x[1]
				p := strings.Split(x[2], ":")
				b.Op = p[1]
				fmt.Sscan(p[2], &b.K)
				f.st.learn(b)
				again = true
				break
			}
		}
		if !again {
			return
		}
	}
}

// meaning binds asserts of the function's own contract to its entry values,
// and replaces abstract tokens by what they stand for.
func (f *fn) meaning(as []Assert) (out []Assert) {
	for _, a := range as {
		out = append(out, f.stands(f.bind.assert(a))...)
	}
	return out
}

// stands returns what a stands for, or a itself if it isn't defined here.
func (f *fn) stands(a Assert) []Assert {
	if out, ok := f.expand(a); ok {
		return out
	}
	return []Assert{a}
}

// expand replaces an abstract token by its definition for the field that its
// argument is. It fails if there is none.
func (f *fn) expand(a Assert) ([]Assert, bool) {
	if a.Token == "" || !f.abstract(a.Token) {
		return []Assert{a}, true
	}
	key := strings.TrimPrefix(a.Token, readPrefix)
	d := f.defs[key+"@"+a.Place]
	if d == nil {
		return nil, false
	}
	base, ok := strings.CutSuffix(a.Args[0], d.Field[strings.LastIndex(d.Field, "."):])
	if !ok {
		return nil, false
	}
	var out []Assert
	for _, x := range d.A {
		x = x.replace(recvPH, base)
		if key != a.Token && !strings.HasPrefix(x.Token, readPrefix) {
			x.Token = readPrefix + x.Token
		}
		out = append(out, x)
	}
	return out, true
}

// check finds a held token, or explains why it isn't available. Facts may also
// follow from rules.
func (f *fn) check(a Assert) (tok, string) {
	t := mkTok(a.Token, a.Args)
	u, ok := f.st.find(t)
	if !ok || !f.st.toks[u].certain() {
		if f.kind(a.Token) == Fact && f.derive(a, 0) {
			return t, ""
		}
	}
	if !ok {
		return t, "isn't established here"
	}
	h := f.st.toks[u]
	if h.unknown {
		return u, "is held on only some of the paths here"
	}
	if strings.Contains(h.guard[0].A+h.guard[0].B, ".path"+idClose) {
		return u, "is held on only some of the paths here"
	}
	if !h.certain() {
		return u, "holds only if " + h.show(f.describe)
	}
	return u, ""
}

// lendable is like check, but a read permit may also come from the full permit
// or from a rule, since the borrower gives it back.
func (f *fn) lendable(a Assert) (tok, string) {
	t, why := f.check(a)
	full, read := strings.CutPrefix(a.Token, readPrefix)
	if why == "" || !read {
		return t, why
	}
	if _, w := f.check(Assert{Token: full, Args: a.Args}); w == "" {
		return tok{}, ""
	}
	if f.derive(a, 0) {
		return tok{}, ""
	}
	return t, why
}

const patVar = idOpen + "x_"

// derive tries to prove a from rules.
func (f *fn) derive(a Assert, depth int) bool {
	if depth > 3 {
		return false
	}
	for _, r := range *f.rules {
		if r.Becomes || r.Then.Token != a.Token {
			continue
		}
		if sub, ok := f.unify(r.Then.Args, a.Args, nil); ok && f.hyps(r.If, sub, depth) {
			return true
		}
	}
	return false
}

// unify matches pattern terms against real ones.
func (f *fn) unify(pat, args []term, sub binding) (binding, bool) {
	sub = slices.Clone(sub)
	for i, p := range pat {
		for _, s := range sub {
			p = strings.ReplaceAll(p, s[0], s[1])
		}
		if strings.HasPrefix(p, patVar) && atomicID(p) {
			sub = append(sub, [2]string{p, args[i]})
		} else if strings.Contains(p, patVar) || !f.st.entails(eq(p, args[i])) {
			return nil, false
		}
	}
	return sub, true
}

// hyps proves the premises of a rule, tokens before comparisons, trying each
// held fact for variables that aren't settled yet.
func (f *fn) hyps(as []Assert, sub binding, depth int) bool {
	for i, a := range as {
		if a.Token == "" {
			continue
		}
		rest := append(slices.Clone(as[:i]), as[i+1:]...)
		b := sub.assert(a)
		if !strings.Contains(strings.Join(b.Args, ""), patVar) {
			u, ok := f.st.find(mkTok(b.Token, b.Args))
			return (ok && f.st.toks[u].certain() || f.derive(b, depth+1)) && f.hyps(rest, sub, depth)
		}
		for _, t := range sortedKeys(f.st.toks, func(t tok) string { return t.name + t.args }) {
			if t.name != a.Token || !f.st.toks[t].certain() {
				continue
			}
			if s2, ok := f.unify(b.Args, t.terms(), sub); ok && f.hyps(rest, s2, depth) {
				return true
			}
		}
		return false
	}
	for _, a := range as {
		x := sub.assert(a).Cmp[0]
		if strings.Contains(x.A+x.B, patVar) || !f.st.entails(x) {
			return false
		}
	}
	return true
}

// become applies a declared conversion.
func (f *fn) become(from, to Assert, pos token.Pos) {
	for _, r := range *f.rules {
		if !r.Becomes || r.If[0].Token != from.Token || r.Then.Token != to.Token {
			continue
		}
		if sub, ok := f.unify(r.If[0].Args, from.Args, nil); ok {
			if _, ok := f.unify(r.Then.Args, to.Args, sub); ok {
				if _, ok := f.take(from, pos, "this needs"); ok {
					f.give(to, nil, pos)
				}
				return
			}
		}
	}
	f.report(pos, "no rule says that %s becomes %s", f.str(from), f.str(to))
}

// take checks a and uses it up if it is a permit. It returns the token taken.
func (f *fn) take(a Assert, pos token.Pos, who string) (tok, bool) {
	switch {
	case len(a.Or) > 0:
		return tok{}, f.takeEither(a, pos, who)
	case len(a.Cmp) > 0:
		if !f.st.entails(a.Cmp[0]) {
			f.report(pos, "%s %s, which isn't proven here", who, f.str(a))
			return tok{}, false
		}
		return tok{}, true
	}
	t, why := f.check(a)
	if why != "" {
		f.report(pos, "%s %s, which %s", who, f.str(a), why)
		if f.kind(a.Token) == Must {
			delete(f.st.toks, t) // reported once is enough
		}
		return t, false
	}
	if f.kind(t.name) != Fact {
		delete(f.st.toks, t)
	}
	return t, true
}

func (f *fn) takeEither(a Assert, pos token.Pos, who string) bool {
	ok := func(x Assert) (certain bool, guard Atom, t tok) {
		if len(x.Cmp) > 0 {
			return f.st.entails(x.Cmp[0]), Atom{}, tok{}
		}
		u, held := f.st.find(mkTok(x.Token, x.Args))
		if !held || f.st.toks[u].unknown || f.st.toks[u].and[0] != (Atom{}) {
			return false, Atom{}, u
		}
		return f.st.toks[u].certain(), f.st.toks[u].guard[0], u
	}
	c0, g0, t0 := ok(a.Or[0])
	c1, g1, t1 := ok(a.Or[1])
	use := func(t tok) {
		if t.name != "" && f.kind(t.name) != Fact {
			delete(f.st.toks, t)
		}
	}
	switch {
	case c0:
		use(t0)
	case c1:
		use(t1)
	case g0 != Atom{} && g1 != Atom{} && g0.not() == g1:
		use(t0)
		use(t1)
	default:
		f.report(pos, "%s %s, and neither is established here", who, f.str(a))
		return false
	}
	return true
}

// leaks reports must tokens that nobody will give up.
func (f *fn) leaks(pos token.Pos, when string) {
	if f.st.dead() {
		return
	}
	for _, t := range sortedKeys(f.st.toks, func(t tok) string { return t.name + t.args }) {
		if f.kind(t.name) == Must {
			some := ""
			if h := f.st.toks[t]; h.unknown || strings.Contains(h.guard[0].A+h.guard[0].B, ".path"+idClose) {
				some = " on some paths"
			} else if !h.certain() {
				some = " when " + h.show(f.describe)
			}
			f.report(pos, "%s is still held%s %s", f.tokStr(t), some, when)
		}
	}
}

// ---- running a function ----

func (c *checker) function(node ast.Node, body *ast.BlockStmt, sig *types.Signature, ct *Contract, name string) {
	c.nevers(node, body, sig, ct)
	if ct == nil && !c.relevant(body) {
		return
	}
	f := newFn(c, node, body, sig, ct, name)
	f.st = newState()
	f.start(body, nil, nil)
}

// start runs the whole function from f.st. Asserts in given are held at entry.
func (f *fn) start(body *ast.BlockStmt, given []Assert, args []term) {
	f.reporting = true
	g := f.graph(body)
	f.frames = []*frame{{g: g, sig: f.sig}}
	param := func(v *types.Var, place string) term {
		if v == nil {
			return ""
		}
		id := f.fresh(f.node.Pos(), 1000+len(f.bind), v.Name())
		f.recordKind(id, v.Type())
		f.bind = append(f.bind, [2]string{place, id})
		if f.clean(v) {
			f.st.env[v] = id
		}
		if g := f.graphs[body]; g != nil {
			delete(g.site, id) // exists before the body starts
		}
		return id
	}
	param(f.sig.Recv(), recvPH)
	for i := range f.sig.Params().Len() {
		id := param(f.sig.Params().At(i), ph("p", i))
		if id != "" && i < len(args) && args[i] != "" {
			f.learn(eq(id, args[i]))
		}
	}
	for v := range f.sig.Results().Variables() {
		if v.Name() != "" && f.clean(v) {
			f.st.env[v] = f.zeroValue(v)
		}
	}
	for _, a := range given {
		f.give(a, nil, f.node.Pos())
	}
	alts := 0
	for _, cl := range f.contract.Clauses {
		if cl.Verb == "provides" || cl.Verb == "always" {
			continue
		}
		for _, a := range f.meaning(cl.A) {
			if len(a.Or) == 0 {
				f.give(a, nil, f.node.Pos())
				continue
			}
			alts++
			alt := f.fresh(f.node.Pos(), 5000+alts, "the first choice")
			delete(g.site, alt)
			if a.Or[0].Token != "" {
				f.st.toks[mkTok(a.Or[0].Token, a.Or[0].Args)] = when(eq(alt, "true"))
			}
			if a.Or[1].Token != "" {
				f.st.toks[mkTok(a.Or[1].Token, a.Or[1].Args)] = when(eq(alt, "false"))
			}
		}
	}
	f.run(g, f.st)
}

func (f *fn) zeroValue(v *types.Var) term {
	switch t := v.Type().Underlying().(type) {
	case *types.Basic:
		switch {
		case t.Info()&types.IsInteger != 0:
			return zero
		case t.Info()&types.IsBoolean != 0:
			return "false"
		}
	case *types.Pointer, *types.Slice, *types.Map, *types.Chan, *types.Signature:
		return "nil"
	case *types.Interface:
		if _, tp := types.Unalias(v.Type()).(*types.TypeParam); !tp {
			return "nil"
		}
	}
	return f.fresh(v.Pos(), 0, v.Name())
}

// graph builds the control-flow graph of body, with the directives in it
// turned into statements.
func (f *fn) graph(body *ast.BlockStmt) *graph {
	if g := f.graphs[body]; g != nil {
		return g
	}
	g := &graph{
		site: map[string]int{}, conds: map[ast.Expr]bool{},
		switchTag: map[ast.Expr]*ast.SwitchStmt{}, switchCase: map[ast.Expr]*ast.SwitchStmt{},
		selectComm: map[ast.Stmt]*ast.CommClause{}, rangeFunc: map[*ast.RangeStmt]bool{}, inRangeFunc: map[*ast.ReturnStmt]*ast.RangeStmt{},
		skip: map[ast.Node]bool{}, marks: map[ast.Node]directive{},
	}
	var undo []func()
	var ds []directive
	for _, d := range f.body {
		if d.pos > body.Lbrace && d.pos < body.Rbrace {
			ds = append(ds, d)
		}
	}
	slices.SortFunc(ds, func(a, b directive) int { return int(a.pos - b.pos) })
	insert := func(list *[]ast.Stmt, from, to token.Pos) {
		var out []ast.Stmt
		old := *list
		i := 0
		put := func(limit token.Pos) {
			for ; i < len(ds) && ds[i].pos < limit; i++ {
				if ds[i].pos > from {
					m := &ast.EmptyStmt{Semicolon: ds[i].pos}
					g.marks[m] = ds[i]
					f.used[ds[i].pos] = true
					out = append(out, m)
				}
			}
		}
		for _, s := range old {
			put(s.Pos())
			for i < len(ds) && ds[i].pos < s.End() {
				i++ // belongs to a nested block
			}
			out = append(out, s)
		}
		put(to)
		if len(out) != len(old) {
			*list = out
			undo = append(undo, func() { *list = old })
		}
	}
	clauses := func(b *ast.BlockStmt) {
		for i, s := range b.List {
			end := b.Rbrace
			if i+1 < len(b.List) {
				end = b.List[i+1].Pos()
			}
			switch s := s.(type) {
			case *ast.CaseClause:
				insert(&s.Body, s.Colon, end)
			case *ast.CommClause:
				insert(&s.Body, s.Colon, end)
			}
		}
	}
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.SwitchStmt:
			clauses(n.Body)
			if n.Tag == nil {
				for _, cc := range n.Body.List {
					for _, e := range cc.(*ast.CaseClause).List {
						g.conds[e] = true
					}
				}
			} else {
				g.switchTag[n.Tag] = n
				for _, cc := range n.Body.List {
					for _, e := range cc.(*ast.CaseClause).List {
						g.switchCase[e] = n
					}
				}
			}
		case *ast.TypeSwitchStmt:
			clauses(n.Body)
		case *ast.SelectStmt:
			clauses(n.Body)
			for _, cc := range n.Body.List {
				clause := cc.(*ast.CommClause)
				if clause.Comm == nil {
					continue
				}
				g.selectComm[clause.Comm] = clause
				if as, ok := clause.Comm.(*ast.AssignStmt); ok {
					g.skip[as.Lhs[0]] = true
				}
			}
		case *ast.BlockStmt:
			isClauses := len(n.List) > 0
			for _, s := range n.List {
				switch s.(type) {
				case *ast.CaseClause, *ast.CommClause:
				default:
					isClauses = false
				}
			}
			if !isClauses {
				insert(&n.List, n.Lbrace, n.Rbrace)
			}
		case *ast.IfStmt:
			g.conds[n.Cond] = true
		case *ast.ForStmt:
			if n.Cond != nil {
				g.conds[n.Cond] = true
			}
		case *ast.RangeStmt:
			g.skip[n.X] = true
			if n.Key != nil {
				g.skip[n.Key] = true
			}
			if n.Value != nil {
				g.skip[n.Value] = true
			}
			if typ := f.info.TypeOf(n.X); typ != nil {
				switch typ.Underlying().(type) {
				case *types.Signature, *types.Interface:
					g.rangeFunc[n] = true
					ast.Inspect(n.Body, func(m ast.Node) bool {
						if _, ok := m.(*ast.FuncLit); ok {
							return false
						}
						if ret, ok := m.(*ast.ReturnStmt); ok {
							g.inRangeFunc[ret] = n
						}
						return true
					})
				}
			}
		}
		return true
	})
	// Evaluate a range operand through its statement's own mark.
	g.CFG = cfg.New(body, func(call *ast.CallExpr) bool { return !f.neverReturns(call) })
	for _, u := range undo {
		u()
	}
	n := len(g.Blocks)
	g.reach = make([][]bool, n)
	for i := range g.reach {
		g.reach[i] = make([]bool, n)
		work := slices.Clone(g.Blocks[i].Succs)
		for len(work) > 0 {
			b := work[len(work)-1]
			work = work[:len(work)-1]
			if !g.reach[i][b.Index] {
				g.reach[i][b.Index] = true
				work = append(work, b.Succs...)
			}
		}
	}
	f.graphs[body] = g
	return g
}

// neverReturns recognizes panic, and functions that say they never return. A
// panic is checked as an exit when it is evaluated. Process death isn't one.
func (f *fn) neverReturns(call *ast.CallExpr) bool {
	switch obj := typeutil.Callee(f.info, call).(type) {
	case *types.Builtin:
		return obj.Name() == "panic"
	case *types.Func:
		return f.checker.contract(obj).has("noreturn")
	}
	return false
}

func (f *fn) frame() *frame { return f.frames[len(f.frames)-1] }

// run executes g from entry until nothing changes, then once more to report.
func (f *fn) run(g *graph, entry *state) {
	type edge struct{ from, i int }
	outs := map[edge]*state{}
	preds := make([][]edge, len(g.Blocks))
	for _, b := range g.Blocks {
		for i, s := range b.Succs {
			preds[s.Index] = append(preds[s.Index], edge{int(b.Index), i})
		}
	}
	in := func(b int, report bool) *state {
		var ss []*state
		if b == 0 {
			ss = append(ss, entry)
		}
		for _, e := range preds[b] {
			if s := outs[e]; s != nil {
				ss = append(ss, s)
			}
		}
		if len(ss) == 0 {
			return nil
		}
		if len(ss) == 1 && !g.reach[b][b] {
			return ss[0].clone()
		}
		j := joiner{c: f.checker, at: fmt.Sprintf("%d_%d", g.Blocks[0].Stmt.Pos(), b)}
		j.kill = func(id string) bool {
			s, ok := g.site[id]
			return ok && g.reach[b][s]
		}
		j.lost = func(s *state, t tok) {
			if report {
				f.st = s
				pos := f.node.Pos()
				if s := g.Blocks[b].Stmt; s != nil {
					pos = s.Pos()
				}
				f.report(pos, "%s is still held when its value goes out of reach here", f.tokStr(t))
			}
		}
		out := j.join(ss)
		for v, t := range out.env {
			f.recordKind(t, v.Type())
		}
		for _, id := range out.allIDs() {
			if strings.HasPrefix(id, idOpen+"φ"+j.at+".") {
				g.site[id] = b
			}
		}
		return out
	}

	reporting := f.reporting
	f.reporting = false
	seen := make([]string, len(g.Blocks))
	visits := make([]int, len(g.Blocks))
	budget := 500 + 20*len(g.Blocks)
	work := []int{0}
	queued := map[int]bool{0: true}
	for len(work) > 0 {
		slices.Sort(work)
		b := work[0]
		work = work[1:]
		queued[b] = false
		s := in(b, false)
		if s == nil {
			continue
		}
		k := s.key() + "."
		if seen[b] == k {
			continue
		}
		seen[b] = k
		if visits[b]++; visits[b] > 60 || budget == 0 {
			f.tooBig = true
			break
		}
		budget--
		f.st = s
		for i, o := range f.block(g, g.Blocks[b]) {
			outs[edge{b, i}] = o
			if t := int(g.Blocks[b].Succs[i].Index); !queued[t] {
				queued[t] = true
				work = append(work, t)
			}
		}
	}
	f.reporting = reporting
	if f.tooBig {
		f.st = entry
		f.report(f.node.Pos(), "%s is too complicated for the analysis to settle", f.name)
		return
	}
	f.frame().exits = nil
	for _, b := range g.Blocks {
		if s := in(int(b.Index), true); s != nil {
			f.st = s
			f.block(g, b)
		}
	}
}

func (f *fn) block(g *graph, b *cfg.Block) []*state {
	f.frame().block = int(b.Index)
	if b.Kind == cfg.KindRangeDone {
		if r, ok := b.Stmt.(*ast.RangeStmt); ok && g.rangeFunc[r] {
			f.mayPanic(r.X.Pos(), "ranging over a function")
			if f.holdsAny() {
				f.report(r.Pos(), "ranging over a function isn't supported while permits are held")
			}
		}
	}
	if cc, ok := b.Stmt.(*ast.CommClause); ok && b.Kind == cfg.KindSelectCaseBody && cc.Comm != nil {
		f.selectCase(cc.Comm)
	}
	if cc, ok := b.Stmt.(*ast.CaseClause); ok && b.Kind == cfg.KindSwitchCaseBody {
		if v, ok := f.info.Implicits[cc].(*types.Var); ok && !isPtr(v.Type()) {
			if op := f.op(v.Type(), "copy"); op != nil && op.Never {
				f.report(cc.Pos(), "a %s must never be copied", f.checker.str(v.Type()))
			}
			f.copiedDefs(cc.Pos(), v.Type())
		}
	}
	for i, n := range b.Nodes {
		if d, ok := g.marks[n]; ok {
			f.directive(d)
			continue
		}
		if g.skip[n] {
			if e, ok := n.(ast.Expr); ok {
				f.rangeOperand(e, b)
			}
			continue
		}
		if st, ok := n.(ast.Stmt); ok && g.selectComm[st] != nil {
			f.selectPrep(st)
			continue
		}
		if e, ok := n.(ast.Expr); ok {
			if i == len(b.Nodes)-1 && g.conds[e] && len(b.Succs) == 2 {
				t, e := f.cond(e)
				return []*state{t, e}
			}
			if sw := g.switchCase[e]; sw != nil && i == len(b.Nodes)-1 && len(b.Succs) == 2 {
				v := f.expr(e)
				f.comparePanics(sw.Tag, e)
				tag := f.st.env[f.switchVars[sw]]
				if tag != "" && v != "" && f.simple(sw.Tag, e) {
					t, fl := f.split(eq(tag, v))
					return []*state{t, fl}
				}
				return []*state{f.st.clone(), f.st.clone()}
			}
			if sw := g.switchTag[e]; sw != nil {
				t := f.named(f.expr(e), e, 0)
				v := f.switchVars[sw]
				if v == nil {
					v = types.NewVar(sw.Pos(), f.pkg, "‹switch›", f.info.TypeOf(e))
					f.switchVars[sw] = v
				}
				f.st.env[v] = t
				continue
			}
			f.expr(e)
			f.comparePanics(e, nil)
			continue
		}
		f.stmt(n)
	}
	out := make([]*state, len(b.Succs))
	for i := range out {
		out[i] = f.st
	}
	if b.Kind == cfg.KindRangeLoop && len(out) == 2 {
		done := f.st.clone()
		f.rangeStep(b.Stmt.(*ast.RangeStmt))
		out[0], out[1] = f.st, done
	}
	return out
}

// rangeOperand evaluates X of a range statement and remembers its value.
func (f *fn) rangeOperand(e ast.Expr, b *cfg.Block) {
	for _, s := range b.Succs {
		r, ok := s.Stmt.(*ast.RangeStmt)
		if !ok || s.Kind != cfg.KindRangeLoop || r.X != e {
			continue
		}
		t := f.named(f.expr(e), e, 0)
		v := f.rangeVars[r]
		if v == nil {
			v = types.NewVar(r.Pos(), f.pkg, "‹range›", types.Typ[types.Int])
			f.rangeVars[r] = v
		}
		f.st.env[v] = t
	}
}

func (f *fn) rangeStep(s *ast.RangeStmt) {
	x := f.st.env[f.rangeVars[s]]
	typ := f.info.TypeOf(s.X)
	var key, value term
	bound := func(n term) {
		key = f.fresh(s.Pos(), 1, "")
		f.learn(le(zero, key, 0))
		if n != "" {
			f.learn(le(key, n, -1))
		}
	}
	switch t := typ.Underlying().(type) {
	case *types.Slice, *types.Array:
		if x != "" {
			bound("len(" + x + ")")
		}
	case *types.Basic:
		if t.Info()&types.IsInteger != 0 {
			bound(x)
		} else if x != "" {
			bound("len(" + x + ")")
		}
	case *types.Pointer:
		if s.Value != nil {
			f.mayPanic(s.X.Pos(), "ranging over an array pointer that may be nil")
		}
	case *types.Chan:
		key = f.fresh(s.Pos(), 1, "")
		f.receive(typ, x, key, "true", s.Pos())
	case *types.Signature, *types.Interface:
		f.mayPanic(s.X.Pos(), "ranging over a function")
		if f.holdsAny() {
			f.report(s.Pos(), "ranging over a function isn't supported while permits are held")
		}
	}
	if s.Key != nil {
		f.assign(s.Key, key, nil, s.Key.Pos())
	}
	if s.Value != nil {
		if op := f.op(f.info.TypeOf(s.Value), "copy"); op != nil && op.Never && !isPtr(f.info.TypeOf(s.Value)) {
			f.report(s.Value.Pos(), "a %s must never be copied", f.checker.str(f.info.TypeOf(s.Value)))
		}
		f.assign(s.Value, value, nil, s.Value.Pos())
	}
}

func (f *fn) holdsAny() bool {
	for t := range f.st.toks {
		if f.kind(t.name) != Fact {
			return true
		}
	}
	return false
}

func (f *fn) stmt(n ast.Node) {
	switch n := n.(type) {
	case *ast.ExprStmt:
		if ta, ok := ast.Unparen(n.X).(*ast.TypeAssertExpr); ok && ta.Type == nil {
			f.expr(ta.X)
			return
		}
		f.multi(n.X)

	case *ast.AssignStmt:
		if len(n.Rhs) == 1 {
			if ta, ok := ast.Unparen(n.Rhs[0]).(*ast.TypeAssertExpr); ok && ta.Type == nil {
				f.expr(ta.X)
				return
			}
		}
		if n.Tok != token.ASSIGN && n.Tok != token.DEFINE {
			op := token.Token(int(n.Tok) + int(token.ADD) - int(token.ADD_ASSIGN))
			f.compoundAssign(n.Lhs[0], op, n.Rhs[0], n.Pos(), n.TokPos)
			return
		}
		f.assignAll(n.Lhs, n.Rhs, n.Pos())
		if n.Tok == token.DEFINE {
			for _, l := range n.Lhs {
				f.declare(l)
			}
		}

	case *ast.ValueSpec:
		lhs := make([]ast.Expr, len(n.Names))
		for i, id := range n.Names {
			lhs[i] = id
		}
		if len(n.Values) == 0 {
			for _, id := range n.Names {
				if v, ok := f.info.Defs[id].(*types.Var); ok && f.clean(v) {
					delete(f.st.env, v)
					f.st.env[v] = f.zeroValue(v)
				}
			}
		} else {
			f.assignAll(lhs, n.Values, n.Pos())
		}
		for _, id := range n.Names {
			f.declare(id)
		}

	case *ast.IncDecStmt:
		op := token.ADD
		if n.Tok == token.DEC {
			op = token.SUB
		}
		f.compoundAssign(n.X, op, nil, n.Pos(), n.TokPos)

	case *ast.SendStmt:
		ch := f.expr(n.Chan)
		ct := f.info.TypeOf(n.Chan)
		v := f.named(f.coerce(f.expr(n.Value), n.Value, elemOf(ct)), n.Value, 0)
		if op := f.op(ct, "send"); op != nil {
			b := binding{{valuePH, v}, {chanPH, f.named(ch, n.Chan, 1)}}
			for _, cl := range op.Clauses {
				for _, a := range cl.A {
					f.take(b.assert(a), n.Pos(), "sending on "+src(n.Chan)+" requires")
				}
			}
		}
		f.mayPanic(n.Pos(), "sending on a channel that may be closed")

	case *ast.DeferStmt:
		f.deferCall(n.Call)
	case *ast.GoStmt:
		f.goCall(n.Call)
	case *ast.TypeSwitchStmt:
	case *ast.ReturnStmt:
		if r := f.frame().g.inRangeFunc[n]; r != nil {
			f.mayPanic(r.X.Pos(), "ranging over a function")
			if f.holdsAny() {
				f.report(r.Pos(), "ranging over a function isn't supported while permits are held")
			}
		}
		f.ret(n)
	case *ast.EmptyStmt:
	default:
		f.report(n.Pos(), "unsupported statement %T", n)
	}
}

func elemOf(t types.Type) types.Type {
	if c, ok := under(t).(*types.Chan); ok {
		return c.Elem()
	}
	return nil
}

func src(e ast.Expr) string {
	s := types.ExprString(e)
	if len(s) > 40 {
		s = s[:37] + "..."
	}
	return s
}

func isBlank(e ast.Expr) bool {
	id, ok := ast.Unparen(e).(*ast.Ident)
	return ok && id.Name == "_"
}

func (f *fn) selectVar(st ast.Stmt) [2]*types.Var {
	vs := f.selectVars[st]
	if vs[0] == nil {
		vs[0] = types.NewVar(st.Pos(), f.pkg, "‹selch›", types.Typ[types.Int])
		vs[1] = types.NewVar(st.Pos()+1, f.pkg, "‹selval›", types.Typ[types.Int])
		f.selectVars[st] = vs
	}
	return vs
}

func (f *fn) selectPrep(st ast.Stmt) {
	vs := f.selectVar(st)
	switch s := st.(type) {
	case *ast.SendStmt:
		ch := f.named(f.expr(s.Chan), s.Chan, 1)
		ct := f.info.TypeOf(s.Chan)
		v := f.named(f.coerce(f.expr(s.Value), s.Value, elemOf(ct)), s.Value, 0)
		f.st.env[vs[0]] = ch
		f.st.env[vs[1]] = v
	case *ast.AssignStmt:
		if len(s.Rhs) == 1 {
			if u, ok := ast.Unparen(s.Rhs[0]).(*ast.UnaryExpr); ok && u.Op == token.ARROW {
				ch := f.named(f.expr(u.X), u.X, 1)
				f.st.env[vs[0]] = ch
			}
		}
	case *ast.ExprStmt:
		if u, ok := ast.Unparen(s.X).(*ast.UnaryExpr); ok && u.Op == token.ARROW {
			ch := f.named(f.expr(u.X), u.X, 1)
			f.st.env[vs[0]] = ch
		}
	}
}

func (f *fn) selectCase(st ast.Stmt) {
	vs := f.selectVar(st)
	switch s := st.(type) {
	case *ast.SendStmt:
		ch := f.st.env[vs[0]]
		v := f.st.env[vs[1]]
		ct := f.info.TypeOf(s.Chan)
		if op := f.op(ct, "send"); op != nil {
			b := binding{{valuePH, v}, {chanPH, ch}}
			for _, cl := range op.Clauses {
				for _, a := range cl.A {
					f.take(b.assert(a), s.Pos(), "sending on "+src(s.Chan)+" requires")
				}
			}
		}
		f.mayPanic(s.Pos(), "sending on a channel that may be closed")
	case *ast.AssignStmt:
		if len(s.Rhs) == 1 {
			if u, ok := ast.Unparen(s.Rhs[0]).(*ast.UnaryExpr); ok && u.Op == token.ARROW {
				ch := f.st.env[vs[0]]
				ct := f.info.TypeOf(u.X)
				if len(s.Lhs) == 2 {
					v, okTerm := f.fresh(u.Pos(), 0, src(u)), f.fresh(u.Pos(), 1, "ok")
					f.receive(ct, ch, v, okTerm, u.Pos())
					vals := []term{v, okTerm}
					if !isBlank(s.Lhs[0]) {
						vals[0] = f.coerceType(vals[0], u.Pos(), elemOf(ct), f.info.TypeOf(s.Lhs[0]), nil)
					}
					if !isBlank(s.Lhs[1]) {
						vals[1] = f.coerceType(vals[1], u.Pos(), types.Typ[types.Bool], f.info.TypeOf(s.Lhs[1]), nil)
					}
					for i, l := range s.Lhs {
						f.assign(l, vals[i], nil, s.Pos())
					}
				} else {
					v := f.recvUnary(u, ch)
					if !isBlank(s.Lhs[0]) {
						v = f.coerceType(v, u.Pos(), elemOf(ct), f.info.TypeOf(s.Lhs[0]), nil)
					}
					f.assign(s.Lhs[0], v, nil, s.Pos())
				}
				if s.Tok == token.DEFINE {
					for _, l := range s.Lhs {
						f.declare(l)
					}
				}
				return
			}
		}
		f.stmt(s)
	case *ast.ExprStmt:
		if u, ok := ast.Unparen(s.X).(*ast.UnaryExpr); ok && u.Op == token.ARROW {
			f.recvUnary(u, f.st.env[vs[0]])
			return
		}
		f.stmt(s)
	default:
		f.stmt(st)
	}
}

func (f *fn) assignAll(lhs, rhs []ast.Expr, pos token.Pos) {
	var vals []term
	var from []ast.Expr
	if len(rhs) == 1 && len(lhs) > 1 {
		vals = f.tuple(rhs[0], len(lhs))
		from = make([]ast.Expr, len(lhs))
		if tup, ok := f.info.TypeOf(rhs[0]).(*types.Tuple); ok {
			for i := range min(len(lhs), tup.Len()) {
				if !isBlank(lhs[i]) {
					vals[i] = f.coerceType(vals[i], rhs[0].Pos(), tup.At(i).Type(), f.info.TypeOf(lhs[i]), nil)
				}
			}
		}
	} else {
		for i, r := range rhs {
			t := f.expr(r)
			if isBlank(lhs[i]) {
				f.copied(r, f.info.TypeOf(r))
				f.copiedDefs(r.Pos(), f.info.TypeOf(r))
			} else {
				t = f.coerce(t, r, f.info.TypeOf(lhs[i]))
			}
			vals = append(vals, t)
		}
		from = rhs
	}
	for i, l := range lhs {
		f.assign(l, vals[i], from[i], pos)
	}
}

func (f *fn) compoundAssign(l ast.Expr, op token.Token, rhs ast.Expr, pos, opPos token.Pos) {
	l = ast.Unparen(l)
	evalRHS := func() term {
		if rhs == nil {
			return "c:1"
		}
		ty := f.expr(rhs)
		f.arithPanics(op, l, rhs)
		return ty
	}
	if _, ok := l.(*ast.Ident); ok {
		tx := f.expr(l)
		ty := evalRHS()
		f.assign(l, f.arithTerms(op, l, tx, ty, opPos), nil, pos)
		return
	}
	switch l := l.(type) {
	case *ast.SelectorExpr:
		if s := f.info.Selections[l]; s != nil {
			base := f.expr(l.X)
			tx := f.path(l, s, base, false)
			ty := evalRHS()
			f.arithTerms(op, l, tx, ty, opPos)
			f.path(l, s, base, true)
		} else {
			tx := f.expr(l)
			ty := evalRHS()
			f.arithTerms(op, l, tx, ty, opPos)
		}
	case *ast.IndexExpr:
		x, i := f.expr(l.X), f.expr(l.Index)
		f.indexPanics(l, x, i, true)
		ty := evalRHS()
		f.arithTerms(op, l, "", ty, opPos)
	case *ast.StarExpr:
		x := f.expr(l.X)
		f.deref(l.X, x)
		f.access(l.X, x, f.info.TypeOf(l.X), l.Pos(), false)
		ty := evalRHS()
		f.arithTerms(op, l, "", ty, opPos)
		f.access(l.X, x, f.info.TypeOf(l.X), l.Pos(), true)
	default:
		tx := f.expr(l)
		ty := evalRHS()
		f.arithTerms(op, l, tx, ty, opPos)
	}
	if v := f.root(l); f.clean(v) {
		delete(f.st.env, v)
		f.st.env[v] = f.fresh(l.Pos(), 0, v.Name())
		return
	}
	f.overwrite(l, pos)
}

// assign stores the value named t, which may be "" for unknown.
func (f *fn) assign(l ast.Expr, t term, from ast.Expr, pos token.Pos) {
	if isBlank(l) {
		return
	}
	l = ast.Unparen(l)
	if id, ok := l.(*ast.Ident); ok {
		v, _ := f.info.ObjectOf(id).(*types.Var)
		if !f.clean(v) {
			f.overwrite(l, pos)
			return
		}
		if t == "" {
			delete(f.st.env, v)
			t = f.fresh(id.Pos(), 0, id.Name)
		}
		f.recordKind(t, v.Type())
		f.st.env[v] = t
		return
	}
	switch l := l.(type) {
	case *ast.SelectorExpr:
		if s := f.info.Selections[l]; s != nil {
			f.path(l, s, f.expr(l.X), true)
		}
	case *ast.IndexExpr:
		x, i := f.expr(l.X), f.expr(l.Index)
		f.indexPanics(l, x, i, true)
	case *ast.StarExpr:
		x := f.expr(l.X)
		f.deref(l.X, x)
		f.access(l.X, x, f.info.TypeOf(l.X), l.Pos(), true)
	}
	if v := f.root(l); f.clean(v) { // part of a local variable
		delete(f.st.env, v)
		f.st.env[v] = f.fresh(l.Pos(), 0, v.Name())
		return
	}
	f.overwrite(l, pos)
}

func (c *checker) hasConst(t types.Type) types.Type {
	if t == nil {
		return nil
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		prefix := typeKey(t) + "."
		if prefix != "." {
			for k := range c.consts {
				if strings.HasPrefix(k, prefix) {
					return t
				}
			}
		}
		for fd := range u.Fields() {
			if found := c.hasConst(fd.Type()); found != nil {
				return found
			}
		}
	case *types.Array:
		return c.hasConst(u.Elem())
	}
	return nil
}

func (c *checker) hasDefs(t types.Type) (types.Type, string) {
	if t == nil || len(c.defs) == 0 {
		return nil, ""
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		if k := typeKey(t); k != "" {
			for _, d := range c.defs {
				if strings.HasPrefix(d.Field, k+".") {
					return t, d.Field[len(k)+1:]
				}
			}
		}
		for fd := range u.Fields() {
			if st, field := c.hasDefs(fd.Type()); st != nil {
				return st, field
			}
		}
	case *types.Array:
		return c.hasDefs(u.Elem())
	}
	return nil, ""
}

// overwrite rejects replacing a whole struct in shared memory if some of its
// fields are supposed to be const.
func (f *fn) overwrite(l ast.Expr, pos token.Pos) {
	t := f.info.TypeOf(l)
	if t == nil {
		return
	}
	if ix, ok := l.(*ast.IndexExpr); ok {
		if _, ok := under(f.info.TypeOf(ix.X)).(*types.Map); ok {
			return
		}
	}
	if ct := f.hasConst(t); ct != nil {
		f.report(pos, "overwriting a whole %s would change its const fields", f.checker.str(ct))
	}
}

func (f *fn) ret(n *ast.ReturnStmt) {
	fr := f.frame()
	res := fr.sig.Results()
	var vals []term
	switch {
	case len(n.Results) == 0:
		for v := range res.Variables() {
			t := ""
			if f.clean(v) {
				t = f.variable(v)
			}
			vals = append(vals, t)
		}
	case len(n.Results) == 1 && res.Len() > 1:
		vals = f.tuple(n.Results[0], res.Len())
		if tup, ok := f.info.TypeOf(n.Results[0]).(*types.Tuple); ok {
			for i := range min(res.Len(), tup.Len()) {
				vals[i] = f.coerceType(vals[i], n.Results[0].Pos(), tup.At(i).Type(), res.At(i).Type(), nil)
			}
		}
	default:
		for i, r := range n.Results {
			vals = append(vals, f.coerce(f.expr(r), r, res.At(i).Type()))
		}
	}
	for i := range vals {
		if vals[i] == "" {
			vals[i] = f.fresh(n.Pos(), i, "")
		}
		// Deferred literals can see and change named results.
		if v := res.At(i); v.Name() != "" && v.Name() != "_" && f.clean(v) {
			f.st.env[v] = vals[i]
		}
	}
	f.runDefers(len(f.frames) - 1)
	f.finish(vals, n.Pos())
}

// finish ends the current frame normally, after its deferred calls have run.
func (f *fn) finish(vals []term, pos token.Pos) {
	fr := f.frame()
	res := fr.sig.Results()
	for i := range vals {
		if v := res.At(i); v.Name() != "" && v.Name() != "_" {
			vals[i] = ""
			if f.clean(v) {
				vals[i] = f.variable(v)
			}
		}
		if vals[i] == "" {
			vals[i] = f.fresh(pos, 100+i, "")
		}
	}
	if fr.lit != nil {
		for i, v := range f.results(fr.lit, fr.sig) {
			f.st.env[v] = vals[i]
		}
		fr.exits = append(fr.exits, f.st)
		return
	}
	b := slices.Clone(f.bind)
	for i, t := range vals {
		b = append(b, [2]string{ph("r", i), t})
		if t != "nil" && f.names[t] == "" {
			if v := res.At(i); v.Name() != "" {
				f.names[t] = v.Name()
			}
		}
	}
	f.returnBorrows(pos, "at this return")
	var todo []Clause
	for _, cl := range f.contract.Clauses {
		if cl.Verb == "provides" || cl.Verb == "always" {
			todo = append(todo, cl)
		}
	}
	splits := 256
	f.settle(todo, b, pos, &splits)
}

// settle checks what the function provides, splitting into cases where a
// condition isn't decided yet.
func (f *fn) settle(todo []Clause, b binding, pos token.Pos, splits *int) {
	if f.st.dead() {
		return
	}
	if len(todo) == 0 {
		f.leaks(pos, "at this return")
		return
	}
	cl := todo[0]
	conds := b.atoms(cl.If)
	for _, c := range conds {
		if f.st.entails(c.not()) {
			f.settle(todo[1:], b, pos, splits)
			return
		}
	}
	st := f.st
	yes := st.clone()
	f.st = yes
	for _, c := range conds {
		if !f.st.entails(c) {
			if *splits <= 0 {
				f.tooBig = true
				return
			}
			*splits--
			no := f.st.clone()
			f.st = no
			f.learn(c.not())
			f.settle(todo[1:], b, pos, splits)
			f.st = yes
			f.learn(c)
			if f.st.dead() {
				return
			}
		}
	}
	if f.st.dead() {
		return
	}
	var as []Assert
	for _, a := range cl.A {
		as = append(as, f.stands(b.assert(a))...)
	}
	for _, a := range as {
		if cl.Assumed {
			if a.Token != "" && f.kind(a.Token) != Fact {
				if t, ok := f.st.find(mkTok(a.Token, a.Args)); ok {
					delete(f.st.toks, t)
				}
			}
			continue
		}
		who := f.name + " provides"
		if len(cl.If) > 0 {
			var parts []string
			for _, c := range cl.If {
				parts = append(parts, showAtom(c, f.declared))
			}
			who = "when " + strings.Join(parts, " && ") + ", " + who
		}
		f.take(a, pos, who)
	}
	f.settle(todo[1:], b, pos, splits)
}

// returnBorrows checks that what was lent to the function is still there.
func (f *fn) returnBorrows(pos token.Pos, when string) {
	for _, cl := range f.contract.Clauses {
		if cl.Verb != "borrows" {
			continue
		}
		for _, a := range f.meaning(cl.A) {
			if cl.Assumed {
				if t, ok := f.st.find(mkTok(a.Token, a.Args)); ok && a.Token != "" && f.kind(a.Token) != Fact {
					delete(f.st.toks, t)
				}
				continue
			}
			if a.Token == "" {
				continue // comparisons can't stop being true
			}
			if strings.HasPrefix(a.Token, readPrefix) {
				if t, why := f.lendable(a); why != "" {
					f.report(pos, "%s was only borrowed and %s %s", f.str(a), strings.Replace(why, "isn't established here", "isn't held any more", 1), when)
					delete(f.st.toks, t)
				} else if t.name != "" {
					delete(f.st.toks, t)
				}
				continue
			}
			if t, why := f.check(a); why != "" {
				f.report(pos, "%s was only borrowed and %s %s", f.str(a), strings.Replace(why, "isn't established here", "isn't held any more", 1), when)
				delete(f.st.toks, t)
			} else if f.kind(t.name) != Fact {
				delete(f.st.toks, t)
			}
		}
	}
}

// ---- deferred calls and panics ----

func (f *fn) deferCall(e *ast.CallExpr) {
	c := f.prepare(e)
	d := deferred{call: e, args: strings.Join(c, "\x00")}
	lvl := len(f.frames) - 1
	f.st.defers[lvl] = append(f.st.defers[lvl], d)
}

func (f *fn) runDefers(lvl int) {
	for len(f.st.defers[lvl]) > 0 {
		ds := f.st.defers[lvl]
		d := ds[len(ds)-1]
		f.st.defers[lvl] = ds[: len(ds)-1 : len(ds)-1]
		if d.when != (Atom{}) {
			if f.st.entails(d.when.not()) {
				continue
			}
			if f.st.entails(d.when) {
				d.when = Atom{}
			}
		}
		before := f.st.clone()
		if d.when != (Atom{}) {
			f.learn(d.when)
		}
		args := strings.Split(d.args, "\x00")
		f.perform(d.call, args, "defer")
		if d.multi {
			once := f.st.clone()
			f.perform(d.call, args, "defer")
			j := joiner{c: f.checker, at: fmt.Sprintf("d%d", d.call.Pos()), kill: func(string) bool { return false }, lost: func(s *state, t tok) {
				old := f.st
				f.st = s
				f.report(d.call.Pos(), "%s is still held when its value goes out of reach here", f.tokStr(t))
				f.st = old
			}}
			f.st = j.join([]*state{before, once, f.st})
			continue
		}
		if d.when != (Atom{}) {
			after := f.st
			f.st = before
			f.learn(d.when.not())
			before, f.st = f.st, after
		}
		if d.may || d.when != (Atom{}) {
			j := joiner{c: f.checker, at: fmt.Sprintf("d%d", d.call.Pos()), kill: func(string) bool { return false }, lost: func(s *state, t tok) {
				old := f.st
				f.st = s
				f.report(d.call.Pos(), "%s is still held when its value goes out of reach here", f.tokStr(t))
				f.st = old
			}}
			f.st = j.join([]*state{before, f.st})
		}
	}
}

func (f *fn) mayRecover(call *ast.CallExpr) bool {
	if lit, ok := ast.Unparen(call.Fun).(*ast.FuncLit); ok {
		return recovers(f.info, lit.Body)
	}
	switch o := typeutil.Callee(f.info, call).(type) {
	case *types.Func:
		if types.IsInterface(recvType(o)) {
			return true
		}
		return f.recovers[funcKey(o)]
	case *types.Builtin:
		return o.Name() == "recover"
	default:
		if !f.info.Types[call.Fun].IsType() {
			return true
		}
	}
	return false
}

func (f *fn) mustRecover(d deferred) bool {
	if d.may || d.multi || d.when != (Atom{}) {
		return false
	}
	if b, ok := typeutil.Callee(f.info, d.call).(*types.Builtin); ok && b.Name() == "recover" {
		return true
	}
	lit, ok := ast.Unparen(d.call.Fun).(*ast.FuncLit)
	if !ok {
		return false
	}
	return alwaysRecovers(f.info, lit.Body)
}

func alwaysRecovers(info *types.Info, body *ast.BlockStmt) bool {
	for _, st := range body.List {
		switch s := st.(type) {
		case *ast.ExprStmt:
			if call, ok := ast.Unparen(s.X).(*ast.CallExpr); ok {
				if b, ok := typeutil.Callee(info, call).(*types.Builtin); ok && b.Name() == "recover" {
					return true
				}
			}
		case *ast.AssignStmt:
			for _, r := range s.Rhs {
				if call, ok := ast.Unparen(r).(*ast.CallExpr); ok {
					if b, ok := typeutil.Callee(info, call).(*types.Builtin); ok && b.Name() == "recover" {
						return true
					}
				}
			}
		case *ast.ReturnStmt:
			return false
		}
	}
	return false
}

// mayPanic checks the path on which the operation at pos panics.
func (f *fn) mayPanic(pos token.Pos, why string) {
	f.mayPanicKind(pos, why, true)
}

func (f *fn) mayPanicKind(pos token.Pos, why string, recoverable bool) {
	if f.st.dead() {
		return
	}
	if f.contract.proves("nopanic") {
		f.report(pos, "%s is nopanic, but %s may panic", f.name, why)
	}
	st, frames := f.st, f.frames
	defer func() { f.st, f.frames = st, frames }()
	f.st = st.clone()
	for lvl := len(f.frames) - 1; lvl >= 0; lvl-- {
		f.frames = frames[:lvl+1]
		mayRec := recoverable && slices.ContainsFunc(f.st.defers[lvl], func(d deferred) bool {
			if d.when != (Atom{}) && f.st.entails(d.when.not()) {
				return false
			}
			return f.mayRecover(d.call)
		})
		mustRec := recoverable && slices.ContainsFunc(f.st.defers[lvl], f.mustRecover)
		f.runDefers(lvl)
		if mayRec {
			saved := f.st.clone()
			fr := f.frame()
			f.finish(make([]term, fr.sig.Results().Len()), pos)
			if mustRec {
				return
			}
			f.st = saved
		}
		if lvl > 0 {
			f.st.defers = f.st.defers[:lvl]
		}
	}
	f.returnBorrows(pos, "if "+why+" panics")
	for _, cl := range f.contract.Clauses {
		if cl.Verb == "always" && !cl.Assumed {
			for _, a := range f.meaning(cl.A) {
				f.take(a, pos, "if "+why+" panics, "+f.name+" still provides")
			}
		}
	}
	f.leaks(pos, "if "+why+" panics")
}

// inline runs a literal in place.
func (f *fn) inline(lit *ast.FuncLit, args []term) []term {
	sig := f.info.TypeOf(lit).(*types.Signature)
	g := f.graph(lit.Body)
	for i := range sig.Params().Len() {
		if v := sig.Params().At(i); f.clean(v) {
			t := ""
			if i < len(args) && !sig.Variadic() {
				t = args[i]
			}
			if t == "" {
				t = f.fresh(v.Pos(), 0, v.Name())
			}
			f.st.env[v] = t
		}
	}
	for v := range sig.Results().Variables() {
		if v.Name() != "" && f.clean(v) {
			f.st.env[v] = f.zeroValue(v)
		}
	}
	entry := f.st.clone()
	entry.defers = append(entry.defers, nil)
	fr := &frame{g: g, lit: lit, sig: sig}
	outer := f.frames
	f.frames = append(slices.Clone(outer), fr)
	f.run(g, entry)
	f.frames = outer
	depth := len(outer)
	var exits []*state
	for _, s := range fr.exits {
		s = s.clone()
		s.defers = s.defers[:depth]
		exits = append(exits, s)
	}
	if len(exits) == 0 { // never returns
		f.st = entry
		f.st.defers = f.st.defers[:depth]
		f.st.atoms = map[Atom]bool{eq("true", "false"): true}
		f.st.th = nil
		return make([]term, sig.Results().Len())
	}
	at := fmt.Sprintf("x%d", lit.Pos())
	j := joiner{c: f.checker, at: at, kill: func(string) bool { return false }, lost: func(s *state, t tok) {
		old := f.st
		f.st = s
		f.report(lit.Pos(), "%s is still held when its value goes out of reach here", f.tokStr(t))
		f.st = old
	}}
	if len(exits) == 1 {
		f.st = exits[0]
	} else {
		f.st = j.join(exits)
	}
	for _, id := range f.st.allIDs() {
		if strings.HasPrefix(id, idOpen+"φ"+at+".") {
			for _, o := range outer {
				o.g.site[id] = o.block
			}
		}
	}
	var out []term
	for _, v := range f.results(lit, sig) {
		out = append(out, f.st.env[v])
	}
	return out
}

// results returns pseudo variables that carry a literal's results.
func (f *fn) results(lit *ast.FuncLit, sig *types.Signature) []*types.Var {
	if vs, ok := f.resVars[lit]; ok {
		return vs
	}
	var vs []*types.Var
	for i := range sig.Results().Len() {
		vs = append(vs, types.NewVar(lit.Pos()+token.Pos(i), f.pkg, "‹result›", sig.Results().At(i).Type()))
	}
	f.resVars[lit] = vs
	return vs
}

// closure checks a literal that will run at some other time. It knows the
// facts true now, and holds only the asserts in given.
func (f *fn) closure(lit *ast.FuncLit, ct *Contract, given []Assert, args []term, name string) {
	if !f.reporting {
		return
	}
	f.checker.nevers(lit, lit.Body, f.info.TypeOf(lit).(*types.Signature), ct)
	in := newFn(f.checker, lit, lit.Body, f.info.TypeOf(lit).(*types.Signature), ct, name)
	in.st = newState()
	for v, t := range f.st.env {
		if f.clean(v) && !f.assigned[v] {
			in.captured[v] = true
			in.st.env[v] = t
		}
	}
	for a := range f.st.atoms {
		in.st.atoms[a] = true
	}
	for t, h := range f.st.toks {
		if f.kind(t.name) == Fact && t.name != implied {
			in.st.toks[t] = h
		}
	}
	maps.Copy(in.names, f.names)
	maps.Copy(in.intKinds, f.intKinds)
	in.start(lit.Body, given, args)
}

// relevant reports whether anything in root could involve a contract. If not,
// there is nothing to track and nothing to report.
func (c *checker) relevant(root ast.Node) bool {
	for pos := range c.body {
		if pos >= root.Pos() && pos < root.End() {
			return true
		}
	}
	found := false
	ast.Inspect(root, func(n ast.Node) bool {
		if found {
			return false
		}
		switch n := n.(type) {
		case *ast.Ident:
			if fn, ok := c.info.Uses[n].(*types.Func); ok && c.matters(c.contract(fn)) {
				found = true
			}
		}
		if e, ok := n.(ast.Expr); ok {
			if t := c.info.TypeOf(e); t != nil && c.special[typeKey(t)] {
				found = true
			}
		}
		return !found
	})
	return found
}
