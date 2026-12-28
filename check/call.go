package check

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/types/typeutil"
)

// call evaluates a call and returns its results.
func (f *fn) call(e *ast.CallExpr) []term {
	return f.perform(e, f.prepare(e), "")
}

func called(info *types.Info, e *ast.CallExpr) ast.Expr {
	fun := ast.Unparen(e.Fun)
	switch x := fun.(type) {
	case *ast.IndexExpr:
		if info.Types[x.Index].IsType() {
			return ast.Unparen(x.X)
		}
	case *ast.IndexListExpr:
		return ast.Unparen(x.X)
	}
	return fun
}

func isTuple(info *types.Info, e ast.Expr) bool {
	_, ok := info.TypeOf(e).(*types.Tuple)
	return ok
}

// prepare evaluates the receiver and arguments of e. The first term is the
// receiver's, and the rest are the arguments'.
func (f *fn) prepare(e *ast.CallExpr) []term {
	if tv := f.info.Types[e.Fun]; tv.IsType() {
		return []term{"", f.expr(e.Args[0])}
	}
	callee := typeutil.Callee(f.info, e)
	if b, ok := callee.(*types.Builtin); ok {
		out := []term{""}
		for _, a := range e.Args {
			if b.Name() == "len" || b.Name() == "cap" || !f.info.Types[a].IsType() {
				out = append(out, f.expr(a))
			} else {
				out = append(out, "")
			}
		}
		return out
	}
	recv := ""
	fun, _ := callee.(*types.Func)
	ct := f.checker.contract(fun)
	need := ct != nil
	switch x := called(f.info, e).(type) {
	case *ast.SelectorExpr:
		s := f.info.Selections[x]
		switch {
		case s == nil:
		case s.Kind() == types.MethodVal:
			recv = f.expr(x.X)
			f.method(x, s, recv)
			valToPtr := false
			methodPtr := isPtr(s.Obj().(*types.Func).Signature().Recv().Type())
			if len(s.Index()) > 1 { // promoted: find the embedded value
				if t, embTyp, err := f.fieldPath(recv, s.Recv(), s.Index()[:len(s.Index())-1]); err == nil && recv != "" {
					recv = t
					valToPtr = methodPtr && !isPtr(embTyp)
				} else {
					recv = ""
				}
			} else if methodPtr && !isPtr(s.Recv()) {
				valToPtr = true
				if recv == "" {
					recv = f.addr(x.X)
				}
			}
			if need {
				recv = f.named(recv, x.X, 0)
			}
			if valToPtr && recv != "" {
				f.learn(ne(recv, "nil"))
			}
		case s.Kind() == types.FieldVal:
			f.expr(x)
		}
	case *ast.FuncLit:
	default:
		if fun == nil {
			f.expr(e.Fun)
			need = true
		}
	}
	out := []term{recv}
	sig, _ := under(f.info.TypeOf(e.Fun)).(*types.Signature)
	if sig == nil {
		return out
	}
	if len(e.Args) == 1 && isTuple(f.info, e.Args[0]) {
		tup, _ := f.info.TypeOf(e.Args[0]).(*types.Tuple)
		for i, t := range f.multi(e.Args[0]) {
			if tup != nil && i < tup.Len() {
				var to types.Type
				if n := sig.Params().Len(); sig.Variadic() && i >= n-1 {
					if s, ok := under(sig.Params().At(n - 1).Type()).(*types.Slice); ok && !e.Ellipsis.IsValid() {
						to = s.Elem()
					}
				} else if i < n {
					to = sig.Params().At(i).Type()
				}
				t = f.coerceType(t, e.Args[0].Pos(), tup.At(i).Type(), to, nil)
			}
			if t == "" {
				t = f.fresh(e.Args[0].Pos(), 500+i, "")
			}
			out = append(out, t)
		}
		return out
	}
	shift := 0
	var methodSel *types.Selection
	if s, ok := called(f.info, e).(*ast.SelectorExpr); ok {
		if sel := f.info.Selections[s]; sel != nil && sel.Kind() == types.MethodExpr {
			shift = 1
			methodSel = sel
		}
	}
	for i, a := range e.Args {
		if ct.fn(i-shift) != nil {
			out = append(out, "") // proven against its contract by perform
			continue
		}
		var to types.Type
		if n := sig.Params().Len(); sig.Variadic() && i >= n-1 {
			if s, ok := under(sig.Params().At(n - 1).Type()).(*types.Slice); ok && !e.Ellipsis.IsValid() {
				to = s.Elem()
			}
		} else if i < n {
			to = sig.Params().At(i).Type()
		}
		t := f.coerce(f.expr(a), a, to)
		if need || t == "" && mayName(f.info.TypeOf(a)) && ast.Unparen(e.Fun) != nil && isLit(e.Fun) {
			t = f.named(t, a, i)
		}
		out = append(out, t)
	}
	if shift == 1 && len(out) > 1 {
		if methodSel != nil && len(e.Args) > 0 {
			f.methodExprRecv(e.Args[0], methodSel, out[1])
		}
		out = append([]term{out[1]}, out[2:]...)
	}
	return out
}

func (f *fn) methodExprRecv(arg ast.Expr, s *types.Selection, x term) {
	fn, ok := s.Obj().(*types.Func)
	if !ok {
		return
	}
	recv := fn.Signature().Recv()
	if recv == nil || types.IsInterface(recv.Type()) {
		return
	}
	_, ptrRecv := types.Unalias(recv.Type()).(*types.Pointer)
	cur := f.info.TypeOf(arg)
	if cur == nil {
		return
	}
	curTerm := x
	idx := s.Index()
	for i, k := range idx[:len(idx)-1] {
		base := cur
		p, ptr := cur.Underlying().(*types.Pointer)
		if ptr {
			base = p.Elem()
			if i == 0 {
				f.deref(arg, curTerm)
			} else if curTerm == "" || !f.st.entails(ne(curTerm, "nil")) {
				f.mayPanic(arg.Pos(), src(arg)+" going through a nil pointer")
			}
		}
		st, ok := base.Underlying().(*types.Struct)
		if !ok {
			return
		}
		fd := st.Field(k)
		isConst := f.consts[fieldKey(base, fd)]
		if ptr && !isConst && f.hasAccess(base) {
			f.access(arg, curTerm, cur, arg.Pos(), ptrRecv)
		}
		if curTerm != "" && (isConst || !ptr) {
			curTerm += "." + fd.Name()
		} else {
			curTerm = ""
		}
		cur = fd.Type()
	}
	p, ptr := cur.Underlying().(*types.Pointer)
	if ptr && !ptrRecv {
		if len(idx) == 1 {
			f.deref(arg, curTerm)
		} else if curTerm == "" || !f.st.entails(ne(curTerm, "nil")) {
			f.mayPanic(arg.Pos(), src(arg)+" going through a nil pointer")
		}
		if op := f.op(p.Elem(), "copy"); op != nil && op.Never {
			f.report(arg.Pos(), "a %s must never be copied, and %s has a value receiver", f.checker.str(p.Elem()), fn.Name())
		}
		f.copiedDefs(arg.Pos(), p.Elem())
		f.access(arg, curTerm, cur, arg.Pos(), false)
	} else if !ptr && !ptrRecv {
		if op := f.op(cur, "copy"); op != nil && op.Never {
			f.report(arg.Pos(), "a %s must never be copied, and %s has a value receiver", f.checker.str(cur), fn.Name())
		}
		f.copiedDefs(arg.Pos(), cur)
	} else if !ptr && ptrRecv {
		if op := f.op(cur, "addr"); op != nil && op.Never {
			f.report(arg.Pos(), "a %s must never have its address taken", f.checker.str(cur))
		}
	}
}

func isLit(e ast.Expr) bool { _, ok := ast.Unparen(e).(*ast.FuncLit); return ok }

func mayName(t types.Type) bool { return t != nil }

// perform applies the effect of e, whose operands are already evaluated.
func (f *fn) perform(e *ast.CallExpr, ops []term, mode string) []term {
	if tv := f.info.Types[e.Fun]; tv.IsType() {
		return []term{f.conversion(e, tv.Type, ops[1])}
	}
	callee := typeutil.Callee(f.info, e)
	if b, ok := callee.(*types.Builtin); ok {
		return []term{f.builtin(e, b.Name(), ops[1:])}
	}
	if lit, ok := ast.Unparen(e.Fun).(*ast.FuncLit); ok {
		f.head(lit)
		return f.inline(lit, ops[1:])
	}

	fun, _ := callee.(*types.Func)
	sig, _ := under(f.info.TypeOf(e.Fun)).(*types.Signature)
	if sig == nil { // a type parameter whose types are all functions
		f.mayPanic(e.Pos(), src(e.Fun))
		if t, ok := f.info.TypeOf(e).(*types.Tuple); ok {
			return make([]term, t.Len())
		}
		return make([]term, 1)
	}
	ct := f.checker.contract(fun)
	name := src(e.Fun)
	b := binding{{recvPH, ops[0]}}
	pre, res := "p", "r"
	if fun == nil { // perhaps one of our own parameters
		if id, ok := ast.Unparen(e.Fun).(*ast.Ident); ok {
			if v, ok := f.info.Uses[id].(*types.Var); ok {
				if i := f.paramIndex(v); i >= 0 && f.contract.fn(i) != nil {
					ct = f.contract.fn(i)
					pre, res = "a", "b"
					b = append(b, f.bind...)
				}
			}
		}
	}
	for i, t := range ops[1:] {
		b = append(b, [2]string{ph(pre, i), t})
	}
	safe := f.neverReturns(e)
	places := f.places(e, pre)
	var lent []tok
	if ct != nil {
		safe = safe || ct.has("nopanic")
		if fun != nil && types.IsInterface(recvType(fun)) {
			safe = safe && ops[0] != "" && f.st.entails(ne(ops[0], "nil"))
		} else if fun != nil && isPtr(recvType(fun)) && slices.ContainsFunc(ct.Clauses, func(cl Clause) bool {
			return cl.Verb == "nopanic" && cl.From == preludePath
		}) {
			safe = safe && ops[0] != "" && f.st.entails(ne(ops[0], "nil"))
		}
		f.functionArgs(e, ct, b, name)
		lent = f.demand(e, ct, b, places, name)
	}
	give := func() {
		for _, t := range lent {
			f.st.toks[t] = hold{}
		}
	}
	if !safe {
		st := f.st
		f.st = st.clone()
		give()
		if ct != nil {
			for _, cl := range ct.Clauses {
				if cl.Verb == "always" {
					for _, a := range f.line(e, cl, b, places) {
						f.give(a, nil, e.Pos())
					}
				}
			}
		}
		recoverable := fun == nil || fun.FullName() != "runtime.Goexit"
		f.mayPanicKind(e.Pos(), name, recoverable)
		f.st = st
	}
	give()

	out := make([]term, sig.Results().Len())
	if ct == nil {
		return out
	}
	for i := range out {
		if out[i] == "" {
			text := name
			if v := sig.Results().At(i); v.Name() != "" {
				text = v.Name()
			}
			out[i] = f.fresh(e.Pos(), i, text)
		}
		b = append(b, [2]string{ph(res, i), out[i]})
	}
	for _, cl := range ct.Clauses {
		if cl.Verb == "provides" || cl.Verb == "always" {
			for _, a := range f.line(e, cl, b, places) {
				f.give(a, b.atoms(cl.If), e.Pos())
			}
		}
	}
	return out
}

func recvType(fn *types.Func) types.Type {
	if r := fn.Signature().Recv(); r != nil {
		return r.Type()
	}
	return types.Typ[types.Int]
}

// places finds which arguments, and receivers, are fields that something
// abstract is defined for.
func (f *fn) places(e *ast.CallExpr, pre string) map[string]string {
	out := map[string]string{}
	if len(f.defs) == 0 {
		return out
	}
	field := func(x ast.Expr) string {
		x = ast.Unparen(x)
		if u, ok := x.(*ast.UnaryExpr); ok && u.Op == token.AND {
			x = ast.Unparen(u.X)
		}
		if sel, ok := x.(*ast.SelectorExpr); ok {
			if s := f.info.Selections[sel]; s != nil && s.Kind() == types.FieldVal {
				key, _ := f.lastField(s)
				return key
			}
		}
		return ""
	}
	if sel, ok := called(f.info, e).(*ast.SelectorExpr); ok {
		if s := f.info.Selections[sel]; s != nil && s.Kind() == types.MethodVal {
			out[recvPH] = field(sel.X)
			if idx := s.Index(); len(idx) > 1 { // promoted from an embedded field
				out[recvPH] = embedded(s.Recv(), idx[:len(idx)-1])
			}
		}
	}
	for i, a := range e.Args {
		out[ph(pre, i)] = field(a)
	}
	return out
}

func embedded(t types.Type, idx []int) string {
	for n, i := range idx {
		if p, ok := t.Underlying().(*types.Pointer); ok {
			t = p.Elem()
		}
		st, ok := t.Underlying().(*types.Struct)
		if !ok {
			return ""
		}
		if n == len(idx)-1 {
			return fieldKey(t, st.Field(i))
		}
		t = st.Field(i).Type()
	}
	return ""
}

// line binds one line of a contract to a call. A line that mentions an
// abstract token says nothing where that token isn't defined.
func (f *fn) line(e *ast.CallExpr, cl Clause, b binding, places map[string]string) (out []Assert) {
	for _, a := range cl.A {
		if a.Place == "" && f.abstract(a.Token) {
			a.Place = places[a.Args[0]]
		}
		defined := a.Token != "" && f.defs[strings.TrimPrefix(a.Token, readPrefix)+"@"+a.Place] != nil
		as, ok := f.expand(b.assert(a))
		if !ok {
			if defined {
				f.report(e.Pos(), "can't tell which %s this is; put what it belongs to in a local variable first", a.Place[strings.LastIndex(a.Place, ".")+1:])
			}
			return nil
		}
		out = append(out, as...)
	}
	return out
}

// paramIndex returns the index of v if it is a parameter that is never
// reassigned, or -1.
func (f *fn) paramIndex(v *types.Var) int {
	for i := range f.sig.Params().Len() {
		if f.sig.Params().At(i) == v && !f.assigned[v] && f.dirty[v] == "" {
			return i
		}
	}
	return -1
}

// demand checks what a contract requires, and returns the permits it borrows.
func (f *fn) demand(e *ast.CallExpr, ct *Contract, b binding, places map[string]string, name string) (lent []tok) {
	pos := e.Pos()
	var reads []Assert
	for _, cl := range ct.Clauses {
		if cl.Verb != "borrows" {
			continue
		}
		for _, a := range f.line(e, cl, b, places) {
			if strings.HasPrefix(a.Token, readPrefix) {
				reads = append(reads, a)
			} else if t, ok := f.take(a, pos, name+" borrows"); ok && t.name != "" && f.kind(t.name) != Fact {
				lent = append(lent, t)
			}
		}
	}
	for _, cl := range ct.Clauses {
		if cl.Verb == "requires" {
			for _, a := range f.line(e, cl, b, places) {
				f.take(a, pos, name+" requires")
			}
		}
	}
	for _, a := range reads {
		if _, why := f.lendable(a); why != "" {
			f.report(pos, "%s borrows %s, which %s", name, f.str(a), why)
		}
	}
	return lent
}

func rebindFnArgs(base binding, sig *types.Signature) binding {
	out := append(binding{}, base...)
	np, nr := 10, 10
	if sig != nil {
		np = max(np, sig.Params().Len())
		nr = max(nr, sig.Results().Len())
	}
	for i := range np {
		out = append(out, [2]string{ph("a", i), ph("p", i)})
	}
	for i := range nr {
		out = append(out, [2]string{ph("b", i), ph("r", i)})
	}
	return out
}

// functionArgs proves the contracts demanded of function arguments.
func (f *fn) functionArgs(e *ast.CallExpr, ct *Contract, b binding, name string) {
	for _, spec := range ct.Fns {
		if spec.Param >= len(e.Args) {
			continue
		}
		arg := ast.Unparen(e.Args[spec.Param])
		argSig, _ := under(f.info.TypeOf(arg)).(*types.Signature)
		want := Contract{}
		toOwn := rebindFnArgs(b, argSig)
		for _, cl := range spec.C[0].Clauses {
			c2 := cl
			c2.A, c2.If = nil, toOwn.atoms(cl.If)
			for _, a := range cl.A {
				c2.A = append(c2.A, toOwn.assert(a))
			}
			want.Clauses = append(want.Clauses, c2)
		}
		if lit, ok := arg.(*ast.FuncLit); ok {
			f.closure(lit, &want, nil, nil, "the function passed to "+name)
			continue
		}
		if fn := f.funcRef(arg); fn != nil {
			if fn.Signature().Recv() != nil {
				f.expr(arg)
				f.report(arg.Pos(), "%s is a method value, which can't be checked here yet: pass a function literal", src(arg))
				continue
			}
			if why := f.refines(f.checker.contract(fn), &want); why != "" {
				f.report(arg.Pos(), "%s can't be passed to %s: it %s", src(arg), name, why)
			}
			continue
		}
		if id, ok := arg.(*ast.Ident); ok {
			if v, ok := f.info.Uses[id].(*types.Var); ok {
				if i := f.paramIndex(v); i >= 0 {
					have := Contract{}
					if own := f.contract.fn(i); own != nil {
						mine := rebindFnArgs(f.bind, argSig)
						for _, cl := range own.Clauses {
							c2 := cl
							c2.A, c2.If = nil, mine.atoms(cl.If)
							for _, a := range cl.A {
								c2.A = append(c2.A, mine.assert(a))
							}
							have.Clauses = append(have.Clauses, c2)
						}
					}
					if why := f.refines(&have, &want); why != "" {
						f.report(arg.Pos(), "%s can't be passed to %s: it %s (say so with //pact:fn %s ...)", v.Name(), name, why, v.Name())
					}
					continue
				}
			}
		}
		f.expr(arg)
		f.report(arg.Pos(), "%s is an unknown function, so what %s needs of it can't be proven", src(arg), name)
	}
}

func (f *fn) conversion(e *ast.CallExpr, to types.Type, t term) term {
	from := f.info.TypeOf(e.Args[0])
	f.channelType(e.Pos(), from, to)
	_, tp1 := types.Unalias(to).(*types.TypeParam)
	_, tp2 := types.Unalias(from).(*types.TypeParam)
	if tp1 || tp2 {
		switch {
		case !tp2 && isPtr(from):
			return t
		case !tp1 && types.IsInterface(to):
			return ""
		}
		f.mayPanic(e.Pos(), "converting to a type parameter")
		return ""
	}
	if _, ok := from.Underlying().(*types.Slice); ok {
		switch to.Underlying().(type) {
		case *types.Array, *types.Pointer:
			f.mayPanic(e.Pos(), "converting a slice to an array")
			return ""
		}
	}
	if types.IsInterface(to) && !types.IsInterface(from) {
		return f.coerce(t, e.Args[0], to)
	}
	if types.Identical(from.Underlying(), to.Underlying()) {
		return t
	}
	return ""
}

func (f *fn) builtin(e *ast.CallExpr, name string, ops []term) term {
	switch name {
	case "len":
		if ops[0] != "" && fixedLen(f.info.TypeOf(e.Args[0])) {
			return "len(" + ops[0] + ")"
		}
	case "append":
		for _, a := range e.Args[1:] {
			if e.Ellipsis.IsValid() {
				if sl, ok := under(f.info.TypeOf(a)).(*types.Slice); ok {
					if op := f.op(sl.Elem(), "copy"); op != nil && op.Never && !isPtr(sl.Elem()) {
						f.report(a.Pos(), "a %s must never be copied", f.checker.str(sl.Elem()))
					}
					f.copiedDefs(a.Pos(), sl.Elem())
				}
				continue
			}
			t := f.info.TypeOf(a)
			f.copied(a, t)
			f.copiedExprDefs(a, t)
		}
	case "copy":
		if len(e.Args) >= 2 {
			if sl, ok := under(f.info.TypeOf(e.Args[0])).(*types.Slice); ok {
				if ct := f.hasConst(sl.Elem()); ct != nil {
					f.report(e.Pos(), "overwriting a whole %s would change its const fields", f.checker.str(ct))
				}
				if op := f.op(sl.Elem(), "copy"); op != nil && op.Never && !isPtr(sl.Elem()) {
					f.report(e.Pos(), "a %s must never be copied", f.checker.str(sl.Elem()))
				}
				f.copiedDefs(e.Pos(), sl.Elem())
			}
		}
	case "clear":
		if len(e.Args) >= 1 {
			if sl, ok := under(f.info.TypeOf(e.Args[0])).(*types.Slice); ok {
				if ct := f.hasConst(sl.Elem()); ct != nil {
					f.report(e.Pos(), "overwriting a whole %s would change its const fields", f.checker.str(ct))
				}
			}
		}
	case "cap", "print", "println", "recover", "min", "max", "real", "imag", "complex",
		"Sizeof", "Offsetof", "Alignof", "Add", "StringData", "SliceData":
	case "new":
		id := f.fresh(e.Pos(), 0, src(e))
		f.learn(ne(id, "nil"))
		if t := f.info.TypeOf(e.Args[0]); f.info.Types[e.Args[0]].IsType() {
			if st, ok := t.Underlying().(*types.Struct); ok {
				f.zeroConstFields(t, st, id, e.Pos())
			}
			f.made(t, id, e.Pos())
			if st, ok := t.Underlying().(*types.Struct); ok {
				f.fill(t, st, id, e.Pos(), true)
				f.fillNested(t, st, id, e.Pos())
			}
		} else {
			f.copied(e.Args[0], t)
			f.copiedExprDefs(e.Args[0], t)
		}
		return id
	case "make":
		for i, a := range e.Args[1:] {
			v := f.info.Types[a].Value
			n, small := int64(0), false
			if v != nil {
				n, small = constant.Int64Val(constant.ToInt(v))
			}
			_ = i
			if !small || n > 1<<20 {
				f.mayPanic(e.Pos(), "make with a variable size")
				break
			}
		}
		id := f.fresh(e.Pos(), 0, src(e))
		f.learn(ne(id, "nil"))
		if _, ok := under(f.info.TypeOf(e)).(*types.Slice); ok && ops[1] != "" {
			f.learn(le("len("+id+")", ops[1], 0))
			f.learn(le(ops[1], "len("+id+")", 0))
		}
		return id
	case "delete":
		if m, ok := under(f.info.TypeOf(e.Args[0])).(*types.Map); !ok || !hashable(m.Key()) {
			f.mayPanic(e.Pos(), "hashing an interface key")
		}
	case "panic":
		f.mayPanic(e.Pos(), "this call to panic")
	default:
		f.mayPanic(e.Pos(), name)
	}
	return ""
}

// head compiles the contract written at the top of a literal's body.
func (f *fn) head(lit *ast.FuncLit) (*Contract, []directive) {
	first := lit.Body.Rbrace
	if len(lit.Body.List) > 0 {
		first = lit.Body.List[0].Pos()
	}
	sig := f.info.TypeOf(lit).(*types.Signature)
	in := sigLookup(sig, "p", "r")
	var ct *Contract
	var ds []directive
	for _, d := range f.body {
		if d.pos <= lit.Body.Lbrace || d.pos >= first {
			continue
		}
		switch d.verb {
		case "requires", "nopanic":
			ds = append(ds, d)
			if ct == nil {
				ct = new(Contract)
			}
			outer := f.compiler(d.pos)
			k := &compiler{c: f.checker, pos: d.pos, lookup: func(name string) (symbol, error) {
				if s, ok := in(name); ok {
					return s, nil
				}
				return outer.lookup(name)
			}, addr: outer.addr}
			if err := k.clause(ct, d.verb, d.text, d.assume, sig); err != nil {
				f.report(d.pos, "%v", err)
			}
		}
	}
	return ct, ds
}

// compiler resolves names to the values variables hold now.
func (f *fn) compiler(pos token.Pos) *compiler {
	return &compiler{c: f.checker, pos: pos, lookup: func(name string) (symbol, error) {
		scope := f.pass.Pkg.Scope().Innermost(pos)
		if scope == nil {
			return symbol{}, errUnknown(name)
		}
		_, obj := scope.LookupParent(name, pos)
		switch v := obj.(type) {
		case *types.Var:
			t := f.variable(v)
			if t == "" {
				why := f.dirty[v]
				if why == "" {
					why = "isn't a variable of this function"
				}
				return symbol{}, errText(name + " " + why + ", so it can't be named here")
			}
			return symbol{t: t, typ: v.Type()}, nil
		}
		return symbol{}, errUnknown(name)
	}, addr: func(name string) (symbol, error) {
		scope := f.pass.Pkg.Scope().Innermost(pos)
		if scope == nil {
			return symbol{}, errUnknown(name)
		}
		_, obj := scope.LookupParent(name, pos)
		v, ok := obj.(*types.Var)
		if !ok {
			return symbol{}, errUnknown(name)
		}
		t := f.addrOf(v)
		if t == "" {
			return symbol{}, errText(name + " is a new variable each time around, so its address can't be named here")
		}
		return symbol{t: t, typ: types.NewPointer(v.Type())}, nil
	}}
}

type errText string

func (e errText) Error() string { return string(e) }

func errUnknown(name string) error { return errText("unknown name " + name) }

func (f *fn) goCall(e *ast.CallExpr) {
	if lit, ok := ast.Unparen(e.Fun).(*ast.FuncLit); ok {
		ops := []term{""}
		sig, _ := under(f.info.TypeOf(lit)).(*types.Signature)
		for i, a := range e.Args {
			var to types.Type
			if sig != nil {
				if n := sig.Params().Len(); sig.Variadic() && i >= n-1 {
					if s, ok := under(sig.Params().At(n - 1).Type()).(*types.Slice); ok && !e.Ellipsis.IsValid() {
						to = s.Elem()
					}
				} else if i < n {
					to = sig.Params().At(i).Type()
				}
			}
			ops = append(ops, f.named(f.coerce(f.expr(a), a, to), a, i))
		}
		ct, _ := f.head(lit)
		var given []Assert
		if ct != nil {
			b := binding{}
			for i, t := range ops[1:] {
				b = append(b, [2]string{ph("p", i), t})
			}
			for _, cl := range ct.Clauses {
				var as []Assert
				for _, a := range cl.A {
					as = append(as, f.stands(b.assert(a))...)
				}
				for _, a := range as {
					if len(a.Or) > 0 {
						f.report(e.Pos(), "a goroutine can't be offered a choice")
						continue
					}
					if _, ok := f.take(a, e.Pos(), "this goroutine requires"); ok {
						given = append(given, a)
					}
				}
			}
			rest := &Contract{}
			for _, cl := range ct.Clauses {
				if cl.Verb == "nopanic" {
					rest.Clauses = append(rest.Clauses, cl)
				}
			}
			ct = rest
		}
		f.closure(lit, ct, given, ops[1:], "this goroutine")
		return
	}
	ops := f.prepare(e)
	fun, _ := typeutil.Callee(f.info, e).(*types.Func)
	ct := f.checker.contract(fun)
	b := binding{{recvPH, ops[0]}}
	pre := "p"
	if fun == nil {
		nonNil := false
		if id, ok := ast.Unparen(e.Fun).(*ast.Ident); ok {
			if v, ok := f.info.Uses[id].(*types.Var); ok {
				if t := f.variable(v); t != "" && f.st.entails(ne(t, "nil")) {
					nonNil = true
				}
				if i := f.paramIndex(v); i >= 0 && f.contract.fn(i) != nil {
					ct = f.contract.fn(i)
					pre = "a"
					b = append(b, f.bind...)
				}
			}
		}
		if !nonNil {
			f.mayPanic(e.Pos(), "calling "+src(e.Fun)+" which may be nil")
		}
	} else if types.IsInterface(recvType(fun)) {
		if ops[0] == "" || !f.st.entails(ne(ops[0], "nil")) {
			f.mayPanic(e.Pos(), "calling "+src(e.Fun)+" on a nil interface")
		}
	}
	if ct == nil {
		return
	}
	for i, t := range ops[1:] {
		b = append(b, [2]string{ph(pre, i), t})
	}
	name := src(e.Fun)
	f.functionArgs(e, ct, b, name)
	places := f.places(e, pre)
	for _, cl := range ct.Clauses {
		for _, a := range f.line(e, cl, b, places) {
			switch cl.Verb {
			case "requires":
				f.take(a, e.Pos(), name+" requires")
			case "borrows":
				if a.Token == "" || f.kind(a.Token) == Fact {
					f.take(a, e.Pos(), name+" requires")
				} else if !strings.HasPrefix(a.Token, readPrefix) || !f.derive(a, 0) {
					f.report(e.Pos(), "%s borrows %s, but a goroutine never gives anything back; use requires", name, f.str(a))
				}
			case "provides", "always":
				if f.hasMust(a) {
					f.report(e.Pos(), "%s provides %s, which a goroutine would lose", name, f.checker.show(a))
				}
			}
		}
	}
}

// directive runs a //pact: comment inside a function body.
func (f *fn) directive(d directive) {
	k := f.compiler(d.pos)
	fail := func(err error) { f.report(d.pos, "%s: %v", d.verb, err) }
	switch d.verb {
	case "assume", "assert", "use":
		as, err := k.asserts(d.text)
		if err != nil {
			fail(err)
			return
		}
		var all []Assert
		for _, a := range as {
			all = append(all, f.stands(a)...)
		}
		for _, a := range all {
			switch d.verb {
			case "assume":
				if len(a.Or) > 0 {
					f.report(d.pos, "assume can't offer a choice")
					continue
				}
				f.give(a, nil, d.pos)
			case "assert":
				if len(a.Cmp) > 0 {
					f.take(a, d.pos, "assert")
				} else if len(a.Or) > 0 {
					f.report(d.pos, "assert can't offer a choice")
				} else if _, why := f.lendable(a); why != "" {
					f.report(d.pos, "assert %s, which %s", f.str(a), why)
				}
			case "use":
				f.take(a, d.pos, "use")
			}
		}
	case "freeze", "turn":
		text := d.text
		if d.verb == "freeze" {
			text = "Own(" + text + ") into Frozen(" + text + ")"
		}
		lhs, rhs, ok := strings.Cut(text, " into ")
		if !ok {
			f.report(d.pos, "want //pact:turn A into B")
			return
		}
		from, err := k.asserts(lhs)
		if err != nil {
			fail(err)
			return
		}
		to, err := k.asserts(rhs)
		if err != nil {
			fail(err)
			return
		}
		if len(from) != 1 || len(to) != 1 || from[0].Token == "" || to[0].Token == "" {
			f.report(d.pos, "turn works on one token at a time")
			return
		}
		f.become(from[0], to[0], d.pos)
	case "fold", "unfold":
		as, err := k.asserts(d.text)
		if err != nil {
			fail(err)
			return
		}
		for _, a := range as {
			td := f.tokens[a.Token]
			if td == nil || len(td.Def) == 0 {
				f.report(d.pos, "%s has no definition to %s", f.str(a), d.verb)
				continue
			}
			var b binding
			for i, t := range a.Args {
				b = append(b, [2]string{ph("p", i), t})
			}
			if d.verb == "fold" {
				for _, x := range td.Def {
					f.take(b.assert(x), d.pos, "folding "+f.str(a)+" needs")
				}
				f.give(a, nil, d.pos)
			} else if _, ok := f.take(a, d.pos, "unfold"); ok {
				for _, x := range td.Def {
					f.give(b.assert(x), nil, d.pos)
				}
			}
		}
	case "requires", "nopanic": // handled where the literal is used
	default:
		f.report(d.pos, "unknown directive //pact:%s in a function body", d.verb)
	}
}

// funcValue is a function used as a value, where its contract is forgotten.
func (f *fn) funcValue(fn *types.Func, pos token.Pos) {
	if why := f.refines(f.checker.contract(fn), nil); why != "" {
		f.report(pos, "%s can't be used as a plain function value: it %s", fn.Name(), why)
	}
}
