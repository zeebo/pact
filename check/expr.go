package check

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"
)

// variable returns the term a variable holds, or "" if it can't be tracked.
func (f *fn) variable(v *types.Var) term {
	if !f.clean(v) {
		return ""
	}
	t, ok := f.st.env[v]
	if !ok {
		t = f.fresh(v.Pos(), 0, v.Name())
		f.st.env[v] = t
	}
	if len(f.varInvariants[v]) > 0 {
		f.giveVarInvariants(v, t, v.Pos())
	}
	f.giveStructInvariants(v.Type(), t, v.Pos())
	return t
}

// exprPos returns a token position unique to e among all AST expressions,
// avoiding collisions between left-recursive expressions (like f() == nil or
// f()[1:]) that share e.Pos() with their left operand.
func exprPos(e ast.Expr) token.Pos {
	for {
		if p, ok := e.(*ast.ParenExpr); ok {
			e = p.X
			continue
		}
		break
	}
	if e == nil {
		return token.NoPos
	}
	switch e := e.(type) {
	case *ast.BinaryExpr:
		return e.OpPos
	case *ast.CallExpr:
		return e.Lparen
	case *ast.SelectorExpr:
		return e.Sel.Pos()
	case *ast.IndexExpr:
		return e.Lbrack
	case *ast.IndexListExpr:
		return e.Lbrack
	case *ast.SliceExpr:
		return e.Lbrack
	case *ast.TypeAssertExpr:
		return e.Lparen
	case *ast.CompositeLit:
		return e.Lbrace
	case *ast.UnaryExpr:
		return e.OpPos
	case *ast.StarExpr:
		return e.Star
	case *ast.FuncLit:
		return e.Type.Func
	}
	return e.Pos()
}

// named gives an unknown value a name, so that contracts can talk about it.
func (f *fn) named(t term, e ast.Expr, i int) term {
	if t == "" {
		t = f.fresh(exprPos(e), 200+i, src(e))
	}
	return t
}

// coerce converts t implicitly from the type of e to type to.
func (f *fn) coerce(t term, e ast.Expr, to types.Type) term {
	from := f.info.TypeOf(e)
	if to == nil || from == nil {
		return t
	}
	if f.info.Types[e].IsNil() {
		return t
	}
	return f.coerceType(t, e.Pos(), 0, from, to, e)
}

func (f *fn) coerceType(t term, pos token.Pos, idx int, from, to types.Type, e ast.Expr) term {
	if to == nil || from == nil {
		return t
	}
	f.channelType(pos, from, to)
	f.sliceType(pos, from, to)
	f.mapType(pos, from, to)
	f.structPtrType(pos, from, to, t)
	if f.newReq(to) != nil && typeKey(from) != typeKey(to) {
		f.madeReqTop(to, t, pos)
	}
	if typeKey(from) != typeKey(to) && f.typeHasInvariants(to) {
		f.checkConvertedInvariants(to, t, pos)
	}
	if e != nil {
		f.copied(e, from)
		f.copiedExprDefs(e, from)
		f.copiedExprConfined(e, from)
	}
	if _, tp := types.Unalias(to).(*types.TypeParam); tp || !types.IsInterface(to) || types.IsInterface(from) {
		return t
	}
	label := ""
	fpos := pos
	if e != nil {
		label = src(e)
		fpos = exprPos(e)
	}
	id := f.fresh(fpos, 300+idx, label)
	f.learn(ne(id, "nil")) // even a nil pointer makes a non-nil interface
	f.propagateTethers(id, t)
	f.propagateFresh(id, t)
	return id
}

func (f *fn) implicitNew(e ast.Expr, to types.Type, t term) {
	if to == nil || e == nil || f.info.Types[e].IsNil() {
		return
	}
	from := f.info.TypeOf(e)
	if from != nil && typeKey(from) != typeKey(to) {
		f.channelType(e.Pos(), from, to)
		f.sliceType(e.Pos(), from, to)
		f.mapType(e.Pos(), from, to)
		if f.newReq(to) != nil {
			f.madeReqTop(to, t, e.Pos())
		}
		if f.typeHasInvariants(to) {
			f.checkConvertedInvariants(to, t, e.Pos())
		}
	}
}

func isPtr(t types.Type) bool { _, ok := under(t).(*types.Pointer); return ok }

// copied reports copying an existing value of a type that forbids it.
func (f *fn) copied(e ast.Expr, t types.Type) {
	nc := f.hasNoCopy(t)
	if nc == nil {
		return
	}
	switch ast.Unparen(e).(type) {
	case *ast.Ident, *ast.SelectorExpr, *ast.IndexExpr, *ast.StarExpr:
		f.report(e.Pos(), "a %s must never be copied", f.checker.str(nc))
	}
}

func (f *fn) copiedDefs(pos token.Pos, t types.Type) {
	if isPtr(t) {
		return
	}
	if st, field := f.hasDefs(t); st != nil {
		f.report(pos, "copying a %s would copy its field %s, and what that stands for", f.checker.str(st), field)
	}
}

func (f *fn) copiedExprDefs(e ast.Expr, t types.Type) {
	if isPtr(t) {
		return
	}
	switch ast.Unparen(e).(type) {
	case *ast.Ident, *ast.SelectorExpr, *ast.IndexExpr:
		f.copiedDefs(e.Pos(), t)
	}
}

// channelType reports a channel losing or gaining its contract.
func (f *fn) channelType(pos token.Pos, from, to types.Type) {
	if _, ok := from.Underlying().(*types.Chan); !ok || typeKey(from) == typeKey(to) {
		return
	}
	for _, t := range []types.Type{from, to} {
		if f.op(t, "send") != nil || f.op(t, "recv") != nil {
			f.report(pos, "converting %s to %s would lose track of what the channel carries", f.checker.str(from), f.checker.str(to))
			return
		}
	}
	if f.op(to, "close") != nil {
		f.report(pos, "converting %s to %s would lose its close restriction", f.checker.str(from), f.checker.str(to))
		return
	}
	if f.op(from, "close") != nil {
		if ch, ok := to.Underlying().(*types.Chan); ok && ch.Dir() == types.RecvOnly {
			return // receive-only channels cannot be closed
		}
		f.report(pos, "converting %s to %s would lose its close restriction", f.checker.str(from), f.checker.str(to))
	}
}

// sliceType reports a slice losing or bypassing its element invariant.
func (f *fn) sliceType(pos token.Pos, from, to types.Type) {
	if len(f.elemInvariants) == 0 || from == nil || to == nil || from == types.Typ[types.UntypedNil] {
		return
	}
	if pFrom, ok1 := under(from).(*types.Pointer); ok1 {
		if pTo, ok2 := under(to).(*types.Pointer); ok2 {
			if typeKey(pFrom.Elem()) != typeKey(pTo.Elem()) && (f.hasElemInvariants(pFrom.Elem()) || f.hasElemInvariants(pTo.Elem())) {
				f.report(pos, "converting %s to %s would lose track of the slice element invariant", f.checker.str(from), f.checker.str(to))
			}
			return
		}
	}
	if f.hasElemInvariants(from) {
		if pTo, ok := under(to).(*types.Pointer); ok {
			if _, isArr := under(pTo.Elem()).(*types.Array); isArr {
				f.report(pos, "converting %s to %s would expose a pointer that could break its element invariant", f.checker.str(from), f.checker.str(to))
				return
			}
		}
	}
	if typeKey(from) == typeKey(to) {
		return
	}
	if f.hasElemInvariants(to) {
		f.report(pos, "converting %s to %s would bypass the element invariant on %s", f.checker.str(from), f.checker.str(to), f.checker.str(to))
		return
	}
	_, fromSlice := under(from).(*types.Slice)
	_, toSlice := under(to).(*types.Slice)
	if fromSlice && toSlice && f.hasElemInvariants(from) {
		f.report(pos, "converting %s to %s would lose track of the slice element invariant", f.checker.str(from), f.checker.str(to))
	}
}

// mapType reports a map losing or bypassing its map invariant.
func (f *fn) mapType(pos token.Pos, from, to types.Type) {
	if len(f.mapInvariants) == 0 || from == nil || to == nil || from == types.Typ[types.UntypedNil] {
		return
	}
	if pFrom, ok1 := under(from).(*types.Pointer); ok1 {
		if pTo, ok2 := under(to).(*types.Pointer); ok2 {
			if typeKey(pFrom.Elem()) != typeKey(pTo.Elem()) && (f.hasMapInvariants(pFrom.Elem()) || f.hasMapInvariants(pTo.Elem())) {
				f.report(pos, "converting %s to %s would lose track of the map invariant", f.checker.str(from), f.checker.str(to))
			}
			return
		}
	}
	if typeKey(from) == typeKey(to) {
		return
	}
	if f.hasMapInvariants(to) {
		f.report(pos, "converting %s to %s would bypass the map invariant on %s", f.checker.str(from), f.checker.str(to), f.checker.str(to))
		return
	}
	_, fromMap := under(from).(*types.Map)
	_, toMap := under(to).(*types.Map)
	if fromMap && toMap && f.hasMapInvariants(from) {
		f.report(pos, "converting %s to %s would lose track of the map invariant", f.checker.str(from), f.checker.str(to))
	}
}

// structPtrType reports pointer-to-struct conversions that would bypass struct
// invariants, const fields, or field defs through an alias of a different type.
func (f *fn) structPtrType(pos token.Pos, from, to types.Type, t term) {
	if from == nil || to == nil || from == types.Typ[types.UntypedNil] {
		return
	}
	if t != "" && f.st.entails(eq(t, "nil")) {
		return
	}
	pFrom, ok1 := under(from).(*types.Pointer)
	pTo, ok2 := under(to).(*types.Pointer)
	if !ok1 || !ok2 {
		return
	}
	if typeKey(pFrom.Elem()) == typeKey(pTo.Elem()) {
		return
	}
	if f.typeHasInvariants(pFrom.Elem()) {
		f.report(pos, "converting %s to %s would lose track of the invariant on %s", f.checker.str(from), f.checker.str(to), f.checker.str(pFrom.Elem()))
	} else if ct := f.hasConst(pFrom.Elem()); ct != nil {
		f.report(pos, "converting %s to %s would lose track of const fields on %s", f.checker.str(from), f.checker.str(to), f.checker.str(ct))
	} else if dt, _ := f.hasDefs(pFrom.Elem()); dt != nil {
		f.report(pos, "converting %s to %s would lose track of what %s stands for", f.checker.str(from), f.checker.str(to), f.checker.str(dt))
	} else if ct, _ := f.hasConfined(pFrom.Elem()); ct != nil {
		f.report(pos, "converting %s to %s would lose track of confined fields on %s", f.checker.str(from), f.checker.str(to), f.checker.str(ct))
	} else if at := f.hasAccessType(pFrom.Elem()); at != nil {
		f.report(pos, "converting %s to %s would lose track of access rules on %s", f.checker.str(from), f.checker.str(to), f.checker.str(at))
	} else if nc := f.hasNoCopy(pFrom.Elem()); nc != nil {
		f.report(pos, "converting %s to %s would lose track of the copy restriction on %s", f.checker.str(from), f.checker.str(to), f.checker.str(nc))
	} else if na := f.hasNoAddr(pFrom.Elem()); na != nil {
		f.report(pos, "converting %s to %s would lose track of the address restriction on %s", f.checker.str(from), f.checker.str(to), f.checker.str(na))
	}
	if f.typeHasInvariants(pTo.Elem()) {
		f.checkConvertedInvariants(pTo.Elem(), "", pos)
	}
}

func (f *fn) multi(e ast.Expr) []term {
	if call, ok := ast.Unparen(e).(*ast.CallExpr); ok {
		return f.call(call)
	}
	return []term{f.expr(e)}
}

// tuple evaluates e in a context that wants n values.
func (f *fn) tuple(e ast.Expr, n int, discardFirst bool) []term {
	e = ast.Unparen(e)
	var out []term
	switch x := e.(type) {
	case *ast.CallExpr:
		out = f.call(x)
	case *ast.UnaryExpr: // v, ok := <-ch
		ch := f.expr(x.X)
		ct := f.info.TypeOf(x.X)
		if !discardFirst && !f.chanNeverClosed(x.X) {
			f.madeZero(elemOf(ct), e.Pos())
		}
		v, ok := f.fresh(e.Pos(), 0, src(e)), f.fresh(e.Pos(), 1, "ok")
		f.learnContextDone(ch)
		f.receive(ct, ch, v, ok, e.Pos())
		out = []term{v, ok}
	case *ast.TypeAssertExpr:
		tx := f.expr(x.X)
		if t := f.info.TypeOf(x.Type); t != nil {
			if !discardFirst {
				f.madeZero(t, x.Pos())
			}
			if !isPtr(t) {
				if nc := f.hasNoCopy(t); nc != nil {
					f.report(x.Pos(), "a %s must never be copied", f.checker.str(nc))
				}
				f.copiedDefs(x.Pos(), t)
				f.copiedConfined(x.Pos(), t)
			}
		}
		if len(f.st.tethersOf(tx)) > 0 {
			v, okTerm := f.fresh(x.Pos(), 0, src(x)), f.fresh(x.Pos(), 1, "ok")
			f.propagateTethers(v, tx)
			out = []term{v, okTerm}
		}
	case *ast.IndexExpr:
		x0, i0 := f.expr(x.X), f.expr(x.Index)
		f.checkTetherAccess(x.X, x0, x.Pos(), false)
		f.indexPanics(x, x0, i0, false)
		xt := f.info.TypeOf(x.X)
		if m, ok := under(xt).(*types.Map); ok {
			f.implicitNew(x.Index, m.Key(), i0)
			if !discardFirst {
				f.madeZero(m.Elem(), x.Pos())
			}
			if f.hasMapInvariants(xt) || len(f.structInvariants[typeKey(m.Elem())]) > 0 {
				v, okTerm := f.fresh(x.Lbrack, 0, src(x)), f.fresh(x.Lbrack, 1, "ok")
				f.recordKind(v, m.Elem())
				f.learnTypeBounds(v, m.Elem())
				f.learnPureDefs(m.Elem(), v, x.Pos())
				f.giveStructInvariants(m.Elem(), v, x.Pos())
				f.giveMapInvariants(typeKey(xt), i0, v, []Atom{eq(okTerm, "true")}, x.Pos())
				out = []term{v, okTerm}
			}
		}
		if tup, ok := f.info.TypeOf(x).(*types.Tuple); ok && tup.Len() > 0 {
			f.copied(x, tup.At(0).Type())
			f.copiedDefs(x.Pos(), tup.At(0).Type())
			f.copiedConfined(x.Pos(), tup.At(0).Type())
		}
	default:
		f.expr(e)
	}
	for len(out) < n {
		out = append(out, "")
	}
	return out
}

// receive gives what a receive operation provides. ok is the term that says
// whether a value arrived.
func (f *fn) receive(t types.Type, ch, v, ok term, pos token.Pos) {
	op := f.op(t, "recv")
	if op == nil {
		return
	}
	if ch == "" {
		ch = f.fresh(pos, 7, "the channel")
	}
	b := binding{{valuePH, v}, {chanPH, ch}, {okPH, ok}}
	for _, cl := range op.Clauses {
		for _, a := range cl.A {
			f.give(b.assert(a), b.atoms(cl.If), pos)
		}
	}
}

// expr evaluates e and returns the term for its value, or "".
func (f *fn) expr(e ast.Expr) term {
	t := f.exprVal(e)
	if t != "" {
		f.recordKind(t, f.info.TypeOf(e))
		f.learnTypeBounds(t, f.info.TypeOf(e))
	}
	return t
}

func (f *fn) exprVal(e ast.Expr) term {
	if f.panicked {
		return ""
	}
	tv := f.info.Types[e]
	if tv.IsType() {
		return ""
	}
	if tv.Value != nil {
		return constTerm(tv.Value)
	}
	if tv.IsNil() {
		return "nil"
	}
	switch e := e.(type) {
	case *ast.ParenExpr:
		return f.expr(e.X)

	case *ast.Ident:
		switch obj := f.info.ObjectOf(e).(type) {
		case *types.Var:
			if lc := f.localFnContract(obj); lc != nil {
				if why := f.refines(lc, nil); why != "" {
					f.report(e.Pos(), "%s can't be used as a plain function value: it %s", obj.Name(), why)
				}
			}
			t := f.variable(obj)
			if t == "" && (len(f.varInvariants[obj]) > 0 || len(f.structInvariants[typeKey(obj.Type())]) > 0) {
				t = f.fresh(e.Pos(), 0, obj.Name())
				f.recordKind(t, obj.Type())
				f.learnTypeBounds(t, obj.Type())
				f.learnPureDefs(obj.Type(), t, e.Pos())
				f.giveVarInvariants(obj, t, e.Pos())
				f.giveStructInvariants(obj.Type(), t, e.Pos())
			}
			return t
		case *types.Func:
			f.funcValue(obj, e.Pos())
			f.checkZeroTypeParams(obj, e, e.Pos(), nil)
			id := f.fresh(e.Pos(), 0, src(e))
			f.learn(ne(id, "nil"))
			if !f.recovers[funcKey(obj)] {
				f.st.toks[mkTok(noRecoverTok, []term{id})] = hold{}
			}
			return id
		}
		return ""

	case *ast.SelectorExpr:
		s := f.info.Selections[e]
		if s == nil {
			if fn, ok := f.info.Uses[e.Sel].(*types.Func); ok {
				f.funcValue(fn, e.Pos())
				f.checkZeroTypeParams(fn, e.Sel, e.Pos(), nil)
				id := f.fresh(e.Sel.Pos(), 0, src(e))
				f.learn(ne(id, "nil"))
				if !f.recovers[funcKey(fn)] {
					f.st.toks[mkTok(noRecoverTok, []term{id})] = hold{}
				}
				return id
			}
			return ""
		}
		if s.Kind() == types.MethodExpr {
			fn := s.Obj().(*types.Func)
			f.funcValue(fn, e.Pos())
			f.checkZeroTypeParams(fn, e.Sel, e.Pos(), nil)
			id := f.fresh(e.Sel.Pos(), 0, src(e))
			f.learn(ne(id, "nil"))
			if !types.IsInterface(recvType(fn)) && !f.recovers[funcKey(fn)] {
				f.st.toks[mkTok(noRecoverTok, []term{id})] = hold{}
			}
			return id
		}
		if s.Kind() == types.MethodVal {
			fn := s.Obj().(*types.Func)
			methodPtr := isPtr(fn.Signature().Recv().Type())
			var x term
			if methodPtr && !isPtr(s.Recv()) {
				x = f.evalWriteBase(e.X, true)
			} else {
				x = f.expr(e.X)
			}
			if f.exprHasDefs(e.X, s) {
				ct := f.checker.contract(fn)
				if !(f.checker.funcNoEscape(fn, ct, -1) && f.checker.funcNever(fn, ct, -1, "write")) {
					f.report(e.Pos(), "taking method value %s would let its rules be used through another name", src(e))
				}
			}
			f.method(e, s, x)
			f.methodValIface(e, s, x)
			f.checkTetherEscape("method value "+src(e), x, e.Pos())
			f.funcValue(fn, e.Pos())
			f.checkZeroTypeParams(fn, e.Sel, e.Pos(), nil)
			id := f.fresh(e.Sel.Pos(), 0, src(e))
			f.learn(ne(id, "nil"))
			if !types.IsInterface(recvType(fn)) && !f.recovers[funcKey(fn)] {
				f.st.toks[mkTok(noRecoverTok, []term{id})] = hold{}
			}
			return id
		}
		return f.path(e, s, false, false)

	case *ast.IndexExpr:
		if fn := f.funcRef(e.X); fn != nil && f.info.Instances[funcIdent(e.X)].TypeArgs != nil {
			f.funcValue(fn, e.Pos())
			f.checkZeroTypeParams(fn, funcIdent(e.X), e.Pos(), nil)
			return ""
		}
		x := f.expr(e.X)
		m := f.midExprMut
		i := f.expr(e.Index)
		if f.midExprMut != m {
			x = ""
		}
		f.checkTetherAccess(e.X, x, e.Pos(), false)
		f.indexPanics(e, x, i, false)
		if m, ok := under(f.info.TypeOf(e.X)).(*types.Map); ok {
			f.implicitNew(e.Index, m.Key(), i)
			f.madeZero(m.Elem(), e.Pos())
		}
		if tv := f.info.Types[e.X]; tv.Value != nil && tv.Value.Kind() == constant.String {
			if s := constant.StringVal(tv.Value); len(s) > 0 && len(s) <= 4096 {
				lo, hi := s[0], s[0]
				for k := 1; k < len(s); k++ {
					if s[k] < lo {
						lo = s[k]
					}
					if s[k] > hi {
						hi = s[k]
					}
				}
				id := f.fresh(e.Lbrack, 0, src(e))
				f.recordKind(id, types.Typ[types.Byte])
				f.learn(le(constTerm(constant.MakeInt64(int64(lo))), id, 0))
				f.learn(le(id, constTerm(constant.MakeInt64(int64(hi))), 0))
				return id
			}
		}
		if sl, ok := under(f.info.TypeOf(e.X)).(*types.Slice); ok && (f.hasElemInvariants(f.info.TypeOf(e.X)) || len(f.structInvariants[typeKey(sl.Elem())]) > 0) {
			id := f.fresh(e.Lbrack, 0, src(e))
			f.recordKind(id, sl.Elem())
			f.learnTypeBounds(id, sl.Elem())
			f.learnPureDefs(sl.Elem(), id, e.Pos())
			f.giveElemInvariants(typeKey(f.info.TypeOf(e.X)), id, e.Pos())
			f.giveStructInvariants(sl.Elem(), id, e.Pos())
			return id
		}
		if arr, ok := under(f.info.TypeOf(e.X)).(*types.Array); ok {
			hasTeth := len(f.st.tethersOf(x)) > 0 && typeContainsConfineable(arr.Elem())
			if hasTeth || len(f.structInvariants[typeKey(arr.Elem())]) > 0 {
				id := f.fresh(e.Lbrack, 0, src(e))
				f.recordKind(id, arr.Elem())
				f.learnTypeBounds(id, arr.Elem())
				f.learnPureDefs(arr.Elem(), id, e.Pos())
				f.giveStructInvariants(arr.Elem(), id, e.Pos())
				if hasTeth {
					f.propagateTethers(id, x)
				}
				return id
			}
		}
		return ""

	case *ast.IndexListExpr:
		if fn := f.funcRef(e.X); fn != nil {
			f.funcValue(fn, e.Pos())
			f.checkZeroTypeParams(fn, funcIdent(e.X), e.Pos(), nil)
		}
		return ""

	case *ast.SliceExpr:
		return f.slice(e)

	case *ast.StarExpr:
		x := f.expr(e.X)
		f.deref(e.X, x)
		f.checkTetherAccess(e.X, x, e.Pos(), false)
		f.access(e.X, x, f.info.TypeOf(e.X), e.Pos(), false)
		f.copiedDefs(e.Pos(), tv.Type)
		f.copiedConfined(e.Pos(), tv.Type)
		if len(f.structInvariants[typeKey(tv.Type)]) > 0 {
			id := f.fresh(e.Pos(), 0, src(e))
			f.recordKind(id, tv.Type)
			f.learnPureDefs(tv.Type, id, e.Pos())
			f.giveStructInvariants(tv.Type, id, e.Pos())
			return id
		}
		return ""

	case *ast.UnaryExpr:
		return f.unary(e)

	case *ast.BinaryExpr:
		return f.binary(e)

	case *ast.CallExpr:
		if out := f.call(e); len(out) > 0 {
			return out[0]
		}
		return ""

	case *ast.FuncLit:
		f.checkClosureCaptureConfined(e, false)
		ct := f.litContract(e, false)
		v := f.litVar[e]
		hasContract := ct != nil && (len(ct.Clauses) > 0 || len(ct.Fns) > 0)
		var checkCT *Contract
		closureName := "this closure"
		if hasContract {
			switch {
			case v == nil:
				f.report(e.Pos(), "a contract on a function literal is only understood on a variable declaration or in a go statement")
			case !f.clean(v) || f.assigned[v]:
				f.report(e.Pos(), "%s has a contract, so it can't be reassigned or have its address taken", v.Name())
			default:
				checkCT = ct
				closureName = v.Name()
				stored := ct
				if f.probe && ct.has("nopanic") && !f.probeLitNoPanic(e, ct) {
					stored = stripNoPanic(ct)
				}
				f.localFns[v] = stored
			}
		}
		if !f.probe {
			f.closure(e, checkCT, nil, nil, closureName)
		}
		id := f.fresh(e.Pos(), 0, "the closure")
		f.learn(ne(id, "nil"))
		if !recovers(f.info, e.Body) {
			f.st.toks[mkTok(noRecoverTok, []term{id})] = hold{}
		}
		return id

	case *ast.CompositeLit:
		return f.composite(e, false)

	case *ast.TypeAssertExpr:
		tx := f.expr(e.X)
		if t := f.info.TypeOf(e.Type); t != nil && !isPtr(t) {
			if nc := f.hasNoCopy(t); nc != nil {
				f.report(e.Pos(), "a %s must never be copied", f.checker.str(nc))
			}
			f.copiedDefs(e.Pos(), t)
			f.copiedConfined(e.Pos(), t)
		}
		f.mayPanic(e.Pos(), "a type assertion")
		if len(f.st.tethersOf(tx)) > 0 {
			id := f.fresh(e.Pos(), 0, src(e))
			f.propagateTethers(id, tx)
			return id
		}
		return ""
	}
	f.report(e.Pos(), "unsupported expression %T", e)
	return ""
}

func funcIdent(e ast.Expr) *ast.Ident {
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		return e
	case *ast.SelectorExpr:
		return e.Sel
	}
	return nil
}

func (f *fn) unary(e *ast.UnaryExpr) term {
	switch e.Op {
	case token.ARROW:
		return f.recvUnary(e, f.expr(e.X), false)
	case token.AND:
		if lit, ok := ast.Unparen(e.X).(*ast.CompositeLit); ok {
			return f.composite(lit, true)
		}
		ths := f.lvalueAddr(e.X, false)
		id := f.addr(e.X)
		if id == "" {
			id = f.fresh(e.Pos(), 0, src(e))
		}
		f.learn(ne(id, "nil"))
		f.addTethers(id, ths)
		return id
	case token.NOT:
		x := f.expr(e.X)
		if x == "" {
			return ""
		}
		if f.st.entails(eq(x, "true")) {
			return "false"
		}
		if f.st.entails(eq(x, "false")) {
			return "true"
		}
		id := f.fresh(e.Pos(), 0, src(e))
		f.give(Assert{Cmp: []Atom{eq(x, "false")}}, []Atom{eq(id, "true")}, e.Pos())
		f.give(Assert{Cmp: []Atom{eq(x, "true")}}, []Atom{eq(id, "false")}, e.Pos())
		f.give(Assert{Cmp: []Atom{eq(id, "false")}}, []Atom{eq(x, "true")}, e.Pos())
		f.give(Assert{Cmp: []Atom{eq(id, "true")}}, []Atom{eq(x, "false")}, e.Pos())
		return id
	}
	f.expr(e.X)
	return ""
}

func (f *fn) recvUnary(e *ast.UnaryExpr, ch term, discard bool) term {
	ct := f.info.TypeOf(e.X)
	if !discard && !f.chanNeverClosed(e.X) {
		f.madeZero(elemOf(ct), e.Pos())
	}
	f.learnContextDone(ch)
	op := f.op(ct, "recv")
	if op == nil {
		return ""
	}
	v := f.fresh(e.Pos(), 0, src(e))
	if !slices.ContainsFunc(op.Clauses, func(cl Clause) bool { return clauseMentions(cl, okPH) }) {
		f.receive(ct, ch, v, "true", e.Pos())
	} else if isPtr(f.info.TypeOf(e)) { // nil if the channel is closed
		ok := f.fresh(e.Pos(), 1, src(e)+" != nil")
		st := f.st
		f.receive(ct, ch, v, ok, e.Pos())
		f.st = st
		for t, h := range f.st.toks {
			if h.guard[0] == eq(ok, "true") {
				f.st.toks[t] = when(ne(v, "nil"))
			} else if h.and[0] != (Atom{}) {
				changed := false
				for i := range h.and {
					if h.and[i] == eq(ok, "true") {
						h.and[i] = ne(v, "nil")
						changed = true
					}
				}
				if changed {
					f.st.toks[t] = h
				}
			}
		}
	} else {
		f.report(e.Pos(), "use v, ok := <-%s, so that a closed channel can be told apart", src(e.X))
	}
	return v
}

// lvalueAddr evaluates &x (or array slicing x[:]), rejects pointers into
// protected memory, and returns any tethers that must follow the resulting
// pointer/slice.
func (f *fn) lvalueAddr(x ast.Expr, forSlice bool) []tether {
	return f.lvalueAddrWalk(x, forSlice, true)
}

func (f *fn) lvalueAddrWalk(x ast.Expr, forSlice, top bool) []tether {
	x = ast.Unparen(x)
	if t := f.info.TypeOf(x); t != nil && !isPtr(t) {
		if op := f.op(t, "addr"); op != nil && op.Never {
			f.report(x.Pos(), "a %s must never have its address taken", f.checker.str(t))
		}
	}
	if top {
		if o, ok := f.invariantOnPath(x); ok {
			if forSlice {
				f.report(x.Pos(), "slicing %s takes its address and could break the %s on %s", src(x), o.kind, o.name)
			} else {
				f.report(x.Pos(), "a pointer to %s could break the %s on %s", src(x), o.kind, o.name)
			}
		}
	}
	switch x := x.(type) {
	case *ast.Ident:
		if f.owned[typeKey(f.info.TypeOf(x))] {
			if _, ptr := f.info.TypeOf(x).Underlying().(*types.Pointer); !ptr {
				f.report(x.Pos(), "%s is owned, so allocate it with &%s{} to track it", src(x), f.checker.str(f.info.TypeOf(x)))
			}
		}
		if v, ok := f.info.Uses[x].(*types.Var); ok && f.clean(v) {
			if t := f.st.env[v]; t != "" {
				f.escapeFresh(t)
				return f.st.tethersOf(t)
			}
		}
		return nil
	case *ast.StarExpr:
		tx := f.expr(x.X)
		f.deref(x.X, tx)
		return f.st.tethersOf(tx)
	case *ast.IndexExpr:
		xt := f.info.TypeOf(x.X)
		var tx term
		var ths []tether
		if _, isArr := xt.Underlying().(*types.Array); isArr {
			ths = f.lvalueAddrWalk(x.X, false, false)
		} else {
			tx = f.expr(x.X)
			f.escapeFresh(tx)
			ths = f.st.tethersOf(tx)
		}
		m := f.midExprMut
		i := f.expr(x.Index)
		if f.midExprMut != m {
			tx = ""
		}
		f.indexPanics(x, tx, i, false)
		return ths
	case *ast.SelectorExpr:
		s := f.info.Selections[x]
		if s == nil {
			return nil
		}
		baseExpr, recv, idx := f.flattenSelector(x, s)
		t := recv
		curKey := typeKey(recv)
		lastPtrStep := -1
		type fieldStep struct {
			key, baseKey string
			base         types.Type
			fdKey        string
			fdTyp        types.Type
		}
		steps := make([]fieldStep, 0, len(idx))
		for i, k := range idx {
			if p, ok := t.Underlying().(*types.Pointer); ok {
				lastPtrStep = i
				t = p.Elem()
				curKey = typeKey(t)
			}
			st, ok := t.Underlying().(*types.Struct)
			if !ok {
				break
			}
			fd := st.Field(k)
			nextKey := fieldTypeKey(curKey, fd)
			steps = append(steps, fieldStep{
				key:     fieldKeyOf(curKey, fd),
				baseKey: curKey,
				base:    t,
				fdKey:   nextKey,
				fdTyp:   fd.Type(),
			})
			curKey = nextKey
			t = fd.Type()
		}
		var ths []tether
		if lastPtrStep < 0 {
			var bt term
			if id, ok := ast.Unparen(baseExpr).(*ast.Ident); ok {
				if v, ok := f.info.Uses[id].(*types.Var); ok && f.clean(v) {
					bt = f.st.env[v]
					if bt != "" && typeContainsConfineable(f.info.TypeOf(x)) {
						f.escapeFresh(bt)
						ths = f.st.tethersOf(bt)
					}
				}
			} else {
				ths = f.lvalueAddrWalk(baseExpr, false, false)
			}
			_, _, pathThs := f.pathStepsFull(x, baseExpr, recv, idx, bt, false, true)
			ths = append(ths, pathThs...)
		} else {
			_, _, ths = f.pathFull(x, s, false, true)
		}
		start := max(lastPtrStep, 0)
		for i := len(steps) - 1; i >= start; i-- {
			st := steps[i]
			switch {
			case len(f.defsOf(st.key)) > 0:
				f.report(x.Pos(), "a pointer to %s would hide who uses what it stands for", src(x))
				return ths
			case st.fdKey != "" && st.fdKey != typeKey(st.fdTyp) && f.special[st.fdKey]:
				f.report(x.Pos(), "a pointer to %s would escape its access rules", src(x))
				return ths
			case f.consts[st.key]:
				f.report(x.Pos(), "a pointer to the const field %s could change it", src(x))
				return ths
			case f.owned[st.baseKey]:
				f.report(x.Pos(), "a pointer into the owned %s would escape its owner", f.checker.str(st.base))
				return ths
			case f.hasAccessKey(st.baseKey):
				f.report(x.Pos(), "a pointer to %s would escape its access rules", src(x))
				return ths
			}
		}
		return ths
	default:
		f.expr(x)
		return nil
	}
}

// defsOf lists the abstract tokens defined for a field.
func (c *checker) defsOf(field string) (out []*Def) {
	for _, k := range sortedKeys(c.defs, func(s string) string { return s }) {
		if c.defs[k].Field == field {
			out = append(out, c.defs[k])
		}
	}
	return out
}

func (f *fn) lastFieldExpr(e *ast.SelectorExpr, s *types.Selection) (key, baseKey string, base types.Type, fdKey string, fdTyp types.Type) {
	_, recv, idx := f.flattenSelector(e, s)
	t := recv
	curKey := typeKey(recv)
	for i, k := range idx {
		if p, ok := t.Underlying().(*types.Pointer); ok {
			t = p.Elem()
			curKey = typeKey(t)
		}
		st, ok := t.Underlying().(*types.Struct)
		if !ok {
			return "", "", nil, "", nil
		}
		fd := st.Field(k)
		nextKey := fieldTypeKey(curKey, fd)
		if i == len(idx)-1 {
			return fieldKeyOf(curKey, fd), curKey, t, nextKey, fd.Type()
		}
		curKey = nextKey
		t = fd.Type()
	}
	return "", "", nil, "", nil
}

func (f *fn) exprTypeKey(e ast.Expr) string {
	x := ast.Unparen(e)
	if u, ok := x.(*ast.UnaryExpr); ok && u.Op == token.AND {
		x = ast.Unparen(u.X)
	}
	if sel, ok := x.(*ast.SelectorExpr); ok {
		if s := f.info.Selections[sel]; s != nil && s.Kind() == types.FieldVal {
			if _, _, _, fdKey, _ := f.lastFieldExpr(sel, s); fdKey != "" {
				return fdKey
			}
		}
	}
	return typeKey(f.info.TypeOf(x))
}

func (f *fn) exprBehindPtr(e ast.Expr) bool {
	x := ast.Unparen(e)
	if sel, ok := x.(*ast.SelectorExpr); ok {
		if s := f.info.Selections[sel]; s != nil && s.Kind() == types.FieldVal {
			_, recv, idx := f.flattenSelector(sel, s)
			t := recv
			for _, k := range idx {
				if _, ok := t.Underlying().(*types.Pointer); ok {
					return true
				}
				st, ok := t.Underlying().(*types.Struct)
				if !ok {
					break
				}
				t = st.Field(k).Type()
			}
			return false
		}
	}
	return isPtr(f.info.TypeOf(x))
}

func (f *fn) binary(e *ast.BinaryExpr) term {
	switch e.Op {
	case token.LAND, token.LOR:
		t, fl := f.cond(e)
		if t.dead() {
			f.st = fl
			return "false"
		}
		if fl.dead() {
			f.st = t
			return "true"
		}
		merged := f.merge(e, t, fl)
		f.st = merged
		id := f.fresh(e.OpPos, 0, src(e))
		addBranch := func(branch, other *state, val term) {
			n := 0
			for _, a := range slices.SortedFunc(maps.Keys(branch.atoms), cmpAtom) {
				if n >= 8 {
					break
				}
				if atomicBool(a) && !merged.entails(a) && !other.entails(a) {
					merged.toks[mkTok(implied, []term{a.A, a.B, fmt.Sprintf("c:%s:%d", a.Op, a.K)})] = when(eq(id, val))
					n++
				}
			}
		}
		addBranch(t, fl, "true")
		addBranch(fl, t, "false")
		return id
	case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
		var x, y term
		if (e.Op == token.EQL || e.Op == token.NEQ) && f.info.Types[e.Y].IsNil() {
			x = f.exprAllowDefPtr(e.X)
		} else {
			x = f.expr(e.X)
		}
		m := f.midExprMut
		if (e.Op == token.EQL || e.Op == token.NEQ) && f.info.Types[e.X].IsNil() {
			y = f.exprAllowDefPtr(e.Y)
		} else {
			y = f.expr(e.Y)
		}
		if f.midExprMut != m {
			x = ""
		}
		if e.Op == token.EQL || e.Op == token.NEQ {
			f.comparePanics(e.X, e.Y)
		}
		if x == "" || y == "" || !f.simple(e.X, e.Y) {
			return ""
		}
		var a Atom
		switch e.Op {
		case token.EQL:
			a = eq(x, y)
		case token.NEQ:
			a = ne(x, y)
		case token.LSS:
			a = le(x, y, -1)
		case token.LEQ:
			a = le(x, y, 0)
		case token.GTR:
			a = le(y, x, -1)
		case token.GEQ:
			a = le(y, x, 0)
		}
		if a.Op == "le" {
			if b, ok := under(f.info.TypeOf(e.X)).(*types.Basic); !ok || b.Info()&types.IsInteger == 0 {
				return ""
			}
		}
		if f.st.entails(a) {
			return "true"
		}
		if f.st.entails(a.not()) {
			return "false"
		}
		id := f.fresh(e.OpPos, 0, src(e))
		f.give(Assert{Cmp: []Atom{a}}, []Atom{eq(id, "true")}, e.Pos())
		f.give(Assert{Cmp: []Atom{a.not()}}, []Atom{eq(id, "false")}, e.Pos())
		f.give(Assert{Cmp: []Atom{eq(id, "true")}}, []Atom{a}, e.Pos())
		f.give(Assert{Cmp: []Atom{eq(id, "false")}}, []Atom{a.not()}, e.Pos())
		return id
	}
	return f.arith(e.Op, e.X, e.Y, e.OpPos)
}

func (f *fn) merge(e ast.Expr, states ...*state) *state {
	at := "c" + strings.TrimSuffix(strings.TrimPrefix(f.siteName(e), idOpen), idClose)
	j := joiner{c: f.checker, at: at, kill: func(string) bool { return false }, derive: f.deriveInState, lost: func(s *state, t tok) {
		old := f.st
		f.st = s
		f.report(e.Pos(), "%s is still held when its value goes out of reach here", f.tokStr(t))
		f.st = old
	}}
	s := j.join(states)
	for v, t := range s.env {
		f.recordKind(t, v.Type())
		addTypeBounds(s, t, v.Type())
	}
	for _, id := range s.allIDs() {
		if strings.HasPrefix(id, idOpen+"φ"+at+".") {
			for _, fr := range f.frames {
				fr.g.site[id] = fr.block
			}
		}
	}
	return s
}

func (f *fn) siteName(e ast.Expr) string {
	return idOpen + constant.MakeInt64(int64(e.Pos())).ExactString() + "e" + constant.MakeInt64(int64(e.End())).ExactString() + idClose
}

func intMin(k types.BasicKind) (int64, bool) {
	switch k {
	case types.Int8:
		return -1 << 7, true
	case types.Int16:
		return -1 << 15, true
	case types.Int32, types.Int:
		return -1 << 31, true
	case types.Int64:
		return -(1<<62 - 1), true
	case types.Uint8, types.Uint16, types.Uint32, types.Uint, types.Uintptr, types.Uint64:
		return 0, true
	}
	return 0, false
}

func intMax(k types.BasicKind) (int64, bool) {
	switch k {
	case types.Int8:
		return 1<<7 - 1, true
	case types.Int16:
		return 1<<15 - 1, true
	case types.Int32, types.Int:
		return 1<<31 - 1, true
	case types.Int64:
		return 1<<62 - 1, true
	case types.Uint8:
		return 1<<8 - 1, true
	case types.Uint16:
		return 1<<16 - 1, true
	case types.Uint32, types.Uint, types.Uintptr:
		return 1<<32 - 1, true
	case types.Uint64:
		return 1<<62 - 1, true
	}
	return 0, false
}

// arith evaluates x op y, with y nil meaning 1. The result has a name only if
// it can't have overflowed.
func (f *fn) arith(op token.Token, x, y ast.Expr, pos token.Pos) term {
	tx := f.expr(x)
	ty := "c:1"
	if y != nil {
		m := f.midExprMut
		ty = f.expr(y)
		if f.midExprMut != m {
			tx = ""
		}
		f.arithPanics(op, x, y, ty)
	}
	return f.arithTerms(op, x, tx, ty, pos)
}

func (f *fn) arithTerms(op token.Token, x ast.Expr, tx, ty term, pos token.Pos) term {
	b, isBasic := under(f.info.TypeOf(x)).(*types.Basic)
	if !isBasic || b.Info()&types.IsInteger == 0 {
		return ""
	}
	if op == token.AND {
		k, ok := intConst(ty)
		if !ok {
			k, ok = intConst(tx)
		}
		if ok && k >= 0 {
			id := f.fresh(pos, 0, "")
			f.intKinds[id] = b.Kind()
			f.learn(le(zero, id, 0))
			if maxV, okMax := intMax(b.Kind()); okMax && k <= maxV {
				f.learn(le(id, constTerm(constant.MakeInt64(k)), 0))
			}
			return id
		}
		return ""
	}
	if op == token.SHR {
		if k, ok := intConst(ty); ok && k > 0 {
			if b.Info()&types.IsUnsigned != 0 {
				if _, maxBits, _, okBits := intRange(b.Kind()); okBits {
					var hi uint64
					if uint(k) < uint(maxBits) {
						if maxBits == 64 {
							hi = ^uint64(0) >> uint(k)
						} else {
							hi = ((uint64(1) << maxBits) - 1) >> uint(k)
						}
					}
					id := f.fresh(pos, 0, "")
					f.intKinds[id] = b.Kind()
					f.learn(le(zero, id, 0))
					if hi < 1<<40 {
						f.learn(le(id, constTerm(constant.MakeInt64(int64(hi))), 0))
					}
					if tx != "" {
						if f.st.entails(le(zero, tx, -1)) {
							f.learn(le(id, tx, -1))
						} else {
							f.learn(le(id, tx, 0))
						}
					}
					if maxV, okMax := intMax(b.Kind()); okMax {
						s := min(uint(k), 62)
						f.intHeadroom[id] = maxV - (maxV >> s)
					}
					return id
				}
			} else if tx != "" && f.st.entails(le(zero, tx, 0)) {
				id := f.fresh(pos, 0, "")
				f.intKinds[id] = b.Kind()
				f.learn(le(zero, id, 0))
				if f.st.entails(le(zero, tx, -1)) {
					f.learn(le(id, tx, -1))
				} else {
					f.learn(le(id, tx, 0))
				}
				if maxV, okMax := intMax(b.Kind()); okMax {
					s := min(uint(k), 62)
					f.intHeadroom[id] = maxV - (maxV >> s)
				}
				return id
			}
		}
		return ""
	}
	if op == token.REM {
		nonNegX := b.Info()&types.IsUnsigned != 0 || (tx != "" && f.st.entails(le(zero, tx, 0)))
		if !nonNegX || ty == "" {
			return ""
		}
		if k, ok := intConst(ty); ok && k > 0 {
			if k == 1 {
				return zero
			}
			id := f.fresh(pos, 0, "")
			f.intKinds[id] = b.Kind()
			f.learn(le(zero, id, 0))
			if k-1 < 1<<40 {
				f.learn(le(id, intTerm(k-1), 0))
			}
			if tx != "" {
				f.learn(le(id, tx, 0))
			}
			return id
		}
		if f.st.entails(le(zero, ty, -1)) {
			id := f.fresh(pos, 0, "")
			f.intKinds[id] = b.Kind()
			f.learn(le(zero, id, 0))
			f.learn(le(id, ty, -1))
			if tx != "" {
				f.learn(le(id, tx, 0))
			}
			return id
		}
		return ""
	}
	if op == token.MUL {
		v, k, ok := term(""), int64(0), false
		if c, cok := intConst(ty); cok && tx != "" {
			v, k, ok = tx, c, true
		} else if c, cok := intConst(tx); cok && ty != "" {
			v, k, ok = ty, c, true
		}
		if !ok || k < 0 {
			return ""
		}
		if k == 0 {
			return zero
		}
		if k == 1 {
			return v
		}
		if !f.st.entails(le(zero, v, 0)) {
			return ""
		}
		maxV, okMax := intMax(b.Kind())
		if !okMax {
			return ""
		}
		th := f.st.theory()
		d, okDist := th.dist(th.norm(v), zero)
		if !okDist || d < 0 || d > maxV/k {
			return ""
		}
		id := f.fresh(pos, 0, "")
		f.intKinds[id] = b.Kind()
		f.learn(le(zero, id, 0))
		f.learn(le(id, constTerm(constant.MakeInt64(d*k)), 0))
		return id
	}
	if op == token.QUO {
		if k, ok := intConst(ty); ok && k > 0 {
			if k == 1 {
				return tx
			}
			if tx == "" {
				return ""
			}
			th := f.st.theory()
			ntx := th.norm(tx)
			dLo, okLo := th.dist(zero, ntx)
			okLo = okLo && -dLo > -1<<40 && -dLo < 1<<40
			dHi, okHi := th.dist(ntx, zero)
			okHi = okHi && dHi > -1<<40 && dHi < 1<<40
			maxV, okMax := intMax(b.Kind())
			if !okLo && !okHi && !okMax {
				return ""
			}
			id := f.fresh(pos, 0, "")
			f.intKinds[id] = b.Kind()
			if okLo {
				f.learn(le(intTerm((-dLo)/k), id, 0))
				if -dLo >= 1 {
					f.learn(le(id, tx, -1))
				} else if -dLo >= 0 {
					f.learn(le(id, tx, 0))
				}
			}
			if okHi {
				f.learn(le(id, intTerm(dHi/k), 0))
			}
			if okMax {
				f.intHeadroom[id] = maxV - maxV/k
			}
			return id
		}
		if tx != "" && ty != "" && f.st.entails(le(zero, tx, 0)) && f.st.entails(le(zero, ty, -1)) {
			id := f.fresh(pos, 0, "")
			f.intKinds[id] = b.Kind()
			f.learn(le(zero, id, 0))
			if f.st.entails(le(intTerm(2), ty, 0)) {
				if f.st.entails(le(zero, tx, -1)) {
					f.learn(le(id, tx, -1))
				} else {
					f.learn(le(id, tx, 0))
				}
				if maxV, okMax := intMax(b.Kind()); okMax {
					f.intHeadroom[id] = maxV - maxV/2
				}
			} else {
				f.learn(le(id, tx, 0))
			}
			return id
		}
		return ""
	}
	if op != token.ADD && op != token.SUB {
		return ""
	}
	if op == token.ADD {
		if _, okY := intConst(ty); !okY {
			if _, okX := intConst(tx); okX {
				tx, ty = ty, tx
			}
		}
	}
	if k, ok := intConst(ty); ok && tx != "" && k >= 0 {
		th := f.st.theory()
		safe := false
		var headroom int64
		if f.intKinds[tx] == b.Kind() {
			headroom = f.intHeadroom[tx]
		}
		if ntx := th.norm(tx); f.intKinds[ntx] == b.Kind() && f.intHeadroom[ntx] > headroom {
			headroom = f.intHeadroom[ntx]
		}
		if op == token.SUB {
			d, ok := th.dist(zero, th.norm(tx))
			if b.Info()&types.IsUnsigned != 0 {
				safe = ok && k <= 1<<62 && d <= -k
			} else if maxV, okMax := intMax(b.Kind()); okMax {
				safe = ok && k <= maxV && d <= maxV-k
			}
		} else {
			if maxV, okMax := intMax(b.Kind()); okMax {
				d, ok := th.dist(th.norm(tx), zero)
				safe = ok && k <= maxV && d <= maxV-k
			}
			if headroom > 0 && k <= headroom {
				safe = true
			}
			for _, a := range th.le { // x+k <= some other value of the same type
				if !isConst(a.B) && f.termKind(a.B) == b.Kind() {
					if d, ok := th.dist(th.norm(tx), a.B); ok && d <= -k {
						safe = true
					}
				}
			}
		}
		if safe {
			if op == token.SUB {
				k = -k
			}
			id := f.fresh(pos, 0, "")
			f.intKinds[id] = b.Kind()
			if op == token.ADD && headroom > k {
				f.intHeadroom[id] = headroom - k
			} else if op == token.SUB && headroom > 0 {
				f.intHeadroom[id] = headroom
			}
			f.learn(le(id, tx, k))
			f.learn(le(tx, id, -k))
			return id
		}
	}
	if tx == "" || ty == "" {
		return ""
	}
	minV, okMin := intMin(b.Kind())
	maxV, okMax := intMax(b.Kind())
	if !okMin || !okMax {
		return ""
	}
	th := f.st.theory()
	ntx, nty := th.norm(tx), th.norm(ty)
	dLo1, okLo1 := th.dist(zero, ntx)
	dHi1, okHi1 := th.dist(ntx, zero)
	dLo2, okLo2 := th.dist(zero, nty)
	dHi2, okHi2 := th.dist(nty, zero)
	const lim = int64(1) << 38
	if okLo1 && okHi1 && okLo2 && okHi2 {
		lo1, hi1, lo2, hi2 := -dLo1, dHi1, -dLo2, dHi2
		if lo1 > -lim && hi1 < lim && lo2 > -lim && hi2 < lim {
			var resLo, resHi int64
			if op == token.ADD {
				resLo, resHi = lo1+lo2, hi1+hi2
			} else {
				resLo, resHi = lo1-hi2, hi1-lo2
			}
			if resLo >= minV && resHi <= maxV {
				id := f.fresh(pos, 0, "")
				f.intKinds[id] = b.Kind()
				f.learn(le(intTerm(resLo), id, 0))
				f.learn(le(id, intTerm(resHi), 0))
				return id
			}
		}
	}
	if op == token.SUB && f.st.entails(le(zero, ty, 0)) && f.st.entails(le(ty, tx, 0)) {
		id := f.fresh(pos, 0, "")
		f.intKinds[id] = b.Kind()
		if f.st.entails(le(ty, tx, -1)) {
			f.learn(le(zero, id, -1))
		} else {
			f.learn(le(zero, id, 0))
		}
		if f.st.entails(le(zero, ty, -1)) {
			f.learn(le(id, tx, -1))
		} else {
			f.learn(le(id, tx, 0))
		}
		return id
	}
	return ""
}

func isDisjCond(e ast.Expr) bool {
	switch e := ast.Unparen(e).(type) {
	case *ast.BinaryExpr:
		return e.Op == token.LOR
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			if b, ok := ast.Unparen(e.X).(*ast.BinaryExpr); ok && b.Op == token.LAND {
				return true
			}
		}
	}
	return false
}

// condDisj evaluates a condition while keeping disjunctive true-branches
// separate instead of merging them.
func (f *fn) condDisj(e ast.Expr) (yes []*state, no *state) {
	switch e := ast.Unparen(e).(type) {
	case *ast.BinaryExpr:
		if e.Op == token.LOR {
			y1, f1 := f.condDisj(e.X)
			f.st = f1
			y2, f2 := f.condDisj(e.Y)
			return append(y1, y2...), f2
		}
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			if b, ok := ast.Unparen(e.X).(*ast.BinaryExpr); ok && b.Op == token.LAND {
				t1, f1 := f.cond(b.X)
				f.st = t1
				t2, f2 := f.cond(b.Y)
				return []*state{f1, f2}, t2
			}
		}
	}
	t, fl := f.cond(e)
	return []*state{t}, fl
}

// cond evaluates a condition and returns the states where it holds and not.
func (f *fn) cond(e ast.Expr) (yes, no *state) {
	switch e := ast.Unparen(e).(type) {
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			yes, no = f.cond(e.X)
			return no, yes
		}
	case *ast.BinaryExpr:
		switch e.Op {
		case token.LAND:
			t1, f1 := f.cond(e.X)
			f.st = t1
			t2, f2 := f.cond(e.Y)
			return t2, f.merge(e, f1, f2)
		case token.LOR:
			t1, f1 := f.cond(e.X)
			f.st = f1
			t2, f2 := f.cond(e.Y)
			return f.merge(e, t1, t2), f2
		case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
			var x, y term
			if (e.Op == token.EQL || e.Op == token.NEQ) && f.info.Types[e.Y].IsNil() {
				x = f.exprAllowDefPtr(e.X)
			} else {
				x = f.expr(e.X)
			}
			m := f.midExprMut
			if (e.Op == token.EQL || e.Op == token.NEQ) && f.info.Types[e.X].IsNil() {
				y = f.exprAllowDefPtr(e.Y)
			} else {
				y = f.expr(e.Y)
			}
			if f.midExprMut != m {
				x = ""
			}
			if e.Op == token.EQL || e.Op == token.NEQ {
				f.comparePanics(e.X, e.Y)
			}
			if x == "" || y == "" || !f.simple(e.X, e.Y) {
				break
			}
			var a Atom
			switch e.Op {
			case token.EQL:
				a = eq(x, y)
			case token.NEQ:
				a = ne(x, y)
			case token.LSS:
				a = le(x, y, -1)
			case token.LEQ:
				a = le(x, y, 0)
			case token.GTR:
				a = le(y, x, -1)
			case token.GEQ:
				a = le(y, x, 0)
			}
			if a.Op == "le" {
				if b, ok := under(f.info.TypeOf(e.X)).(*types.Basic); !ok || b.Info()&types.IsInteger == 0 {
					break
				}
			}
			return f.split(a)
		}
		if e.Op != token.LAND && e.Op != token.LOR {
			if e.Op == token.EQL || e.Op == token.NEQ || e.Op == token.LSS || e.Op == token.LEQ || e.Op == token.GTR || e.Op == token.GEQ {
				return f.st.clone(), f.st.clone()
			}
		}
	}
	t := f.expr(e)
	if t == "" {
		return f.st.clone(), f.st.clone()
	}
	return f.split(eq(t, "true"))
}

func (f *fn) split(a Atom) (yes, no *state) {
	st := f.st
	yes, no = st.clone(), st.clone()
	f.st = no
	f.learn(a.not())
	f.st = yes
	f.learn(a)
	f.st = st
	return yes, no
}

// simple reports whether == on x and y is ordinary equality of values, which
// it isn't for floats (NaN), interfaces, or structs with blank fields.
func (f *fn) simple(x, y ast.Expr) bool {
	if f.info.Types[x].IsNil() || f.info.Types[y].IsNil() {
		return true
	}
	return simpleType(f.info.TypeOf(x)) && simpleType(f.info.TypeOf(y))
}

func simpleType(t types.Type) bool {
	if t == nil {
		return false
	}
	switch t := under(t).(type) {
	case *types.Basic:
		return t.Info()&(types.IsInteger|types.IsString|types.IsBoolean) != 0
	case *types.Pointer, *types.Chan:
		return true
	case *types.Array:
		return simpleType(t.Elem())
	case *types.Struct:
		for fd := range t.Fields() {
			if fd.Name() == "_" || !simpleType(fd.Type()) {
				return false
			}
		}
		return true
	}
	return false
}

func (f *fn) composite(e *ast.CompositeLit, addr bool) term {
	return f.compositeWithKey(e, addr, "")
}

func (f *fn) compositeWithKey(e *ast.CompositeLit, addr bool, tk string) term {
	typ := f.info.TypeOf(e)
	t := typ.Underlying()
	if p, ok := t.(*types.Pointer); ok { // elided & in a nested literal
		typ, t, addr = p.Elem(), p.Elem().Underlying(), true
	}
	if tk == "" {
		tk = typeKey(typ)
	}
	st, isStruct := t.(*types.Struct)
	fields := map[string]term{}
	fieldPos := map[string]token.Pos{}
	fieldExpr := map[string]ast.Expr{}
	anonLitInits := map[string]bool{}
	keyed := false
	for i, el := range e.Elts {
		m := f.midExprMut
		var to types.Type
		var fd *types.Var
		name := ""
		var kvk term
		var kvKeyExpr ast.Expr
		if kv, ok := el.(*ast.KeyValueExpr); ok {
			keyed = true
			if isStruct {
				name = kv.Key.(*ast.Ident).Name
				for sf := range st.Fields() {
					if sf.Name() == name {
						to = sf.Type()
						fd = sf
					}
				}
			} else {
				kvKeyExpr = kv.Key
				kvk = f.expr(kv.Key)
				if m, ok := t.(*types.Map); ok {
					f.implicitNew(kv.Key, m.Key(), kvk)
				}
			}
			el = kv.Value
		} else if isStruct {
			fd = st.Field(i)
			name, to = fd.Name(), fd.Type()
		}
		switch t := t.(type) {
		case *types.Slice:
			to = t.Elem()
		case *types.Array:
			to = t.Elem()
		case *types.Map:
			to = t.Elem()
		}
		if inner, ok := el.(*ast.CompositeLit); ok && !isStruct && len(f.st.tied) == 0 && len(f.st.fresh) == 0 && !f.hasElemInvariants(typ) && !f.hasMapInvariants(typ) && !f.isSpecialType(f.info.TypeOf(inner)) && !f.typeContainsNewReq(f.info.TypeOf(inner)) && !f.typeContainsNewReq(to) {
			// Nothing can refer to this element again, so learn nothing about it.
			was := f.quiet
			f.quiet = true
			f.expr(el)
			f.quiet = was
			continue
		}
		mVal := f.midExprMut
		var v term
		if isStruct && fd != nil {
			if fk := fieldTypeKey(tk, fd); fk != "" && fk != typeKey(fd.Type()) && f.special[fk] {
				if innerLit, ok := ast.Unparen(el).(*ast.CompositeLit); ok {
					v = f.compositeWithKey(innerLit, true, fk)
					anonLitInits[name] = true
				} else {
					v = f.coerce(f.expr(el), el, to)
					f.report(el.Pos(), "can't initialize annotated anonymous struct field %s from a value; use a struct literal", fd.Name())
				}
			} else {
				v = f.coerce(f.expr(el), el, to)
			}
		} else {
			v = f.coerce(f.expr(el), el, to)
		}
		if f.midExprMut != mVal {
			kvk = ""
		}
		if f.midExprMut != m {
			for k := range fields {
				fields[k] = ""
			}
		}
		if f.hasElemInvariants(typ) {
			f.checkElemInvariants(typeKey(typ), v, el.Pos(), f.checker.str(typ))
		}
		if f.hasMapInvariants(typ) {
			f.checkMapInvariants(typeKey(typ), kvk, v, el.Pos(), f.checker.str(typ))
		}
		if isStruct {
			fields[name] = f.named(v, el, 0)
			fieldPos[name] = el.Pos()
			fieldExpr[name] = el
		} else {
			if kvKeyExpr != nil {
				f.checkTetherEscape("storing "+src(kvKeyExpr)+" in "+src(e), kvk, kvKeyExpr.Pos())
			}
			f.checkTetherEscape("storing "+src(el)+" in "+src(e), v, el.Pos())
		}
	}
	if m, ok := t.(*types.Map); ok && !hashable(m.Key()) {
		f.mayPanic(e.Pos(), "hashing an interface key")
	}
	id := f.fresh(e.Lbrace, 0, litName(e))
	switch u := t.(type) {
	case *types.Struct:
		if addr {
			f.learn(ne(id, "nil"))
		}
		for i := range st.NumFields() {
			fd := st.Field(i)
			key := fieldKeyOf(tk, fd)
			v, set := fields[fd.Name()]
			fpos := e.Pos()
			defPtrFresh := false
			if set {
				fpos = fieldPos[fd.Name()]
				if f.confined[key] {
					f.checkConfinedStore(f.checker.str(typ)+"."+fd.Name(), key, tk, id, v, fieldExpr[fd.Name()], fpos)
				} else if (isPtr(fd.Type()) || types.IsInterface(fd.Type())) && len(f.defsOf(key)) > 0 {
					defPtrFresh = f.checkDefPtrStore(f.checker.str(typ)+"."+fd.Name(), key, v, fieldExpr[fd.Name()], fpos)
				} else if !anonLitInits[fd.Name()] {
					f.checkTetherEscape("storing "+src(fieldExpr[fd.Name()])+" in "+fd.Name(), v, fpos)
				}
			} else {
				v = f.zeroField(e, i, fd)
				f.learnZeroFacts(fd.Type(), v, e.Pos())
				if fst, ok := fd.Type().Underlying().(*types.Struct); ok {
					fk := fieldTypeKey(tk, fd)
					f.zeroConstFieldsKey(fk, fst, id+"."+fd.Name(), e.Pos())
					f.madeKey(fk, fd.Type(), id+"."+fd.Name(), e.Pos())
					f.checkZeroInvariantsKey(fk, fd.Type(), e.Pos())
					f.fillKey(fk, fst, id+"."+fd.Name(), e.Pos(), true)
					f.fillNestedKey(fk, fst, id+"."+fd.Name(), e.Pos())
				} else if arr, ok := fd.Type().Underlying().(*types.Array); ok && arr.Len() > 0 {
					f.madeZero(arr.Elem(), e.Pos())
				}
			}
			if anonLitInits[fd.Name()] {
				f.learn(eq(id+"."+fd.Name(), v))
			} else if defPtrFresh {
				f.checkFieldInvariants(key, v, fpos, f.checker.str(typ)+"."+fd.Name())
				f.learn(ne(id+"."+fd.Name(), "nil"))
			} else if f.checkFieldInvariants(key, v, fpos, f.checker.str(typ)+"."+fd.Name()) && (f.consts[key] || !addr) {
				f.learn(eq(id+"."+fd.Name(), v))
			}
		}
		if !addr {
			f.learnPureDefs(typ, id, e.Pos())
		}
		if !f.checkStructInvariants(tk, id, e.Pos(), f.checker.str(typ)) {
			id = f.fresh(e.Lbrace, 1, litName(e))
			if addr {
				f.learn(ne(id, "nil"))
			}
		}
		if addr {
			f.madeKey(tk, typ, id, e.Pos())
			if tk == typeKey(typ) {
				f.markFresh(id)
			}
		} else {
			f.madeReqTop(typ, id, e.Pos())
		}
		for i := range st.NumFields() {
			if !addr && len(f.defsOf(fieldKeyOf(tk, st.Field(i)))) > 0 {
				f.report(e.Pos(), "%s has a field that stands for permits, so build it with &", f.checker.str(typ))
			}
		}
		f.fillKey(tk, st, id, e.Pos(), true)
	default:
		f.learn(ne(id, "nil"))
		switch u := u.(type) {
		case *types.Slice:
			f.markFresh(id)
			if !keyed {
				n := constTerm(constant.MakeInt64(int64(len(e.Elts))))
				f.learn(le("len("+id+")", n, 0))
				f.learn(le(n, "len("+id+")", 0))
			} else if maxLen, _ := sliceLitLen(f.info, e); int64(len(e.Elts)) < maxLen {
				f.madeZero(u.Elem(), e.Pos())
				f.checkZeroElemInvariants(typ, e.Pos())
			}
		case *types.Map:
			f.markFresh(id)
		case *types.Array:
			if int64(len(e.Elts)) < u.Len() {
				f.madeZero(u.Elem(), e.Pos())
			}
		}
	}
	return id
}

func (f *fn) zeroConstFields(typ types.Type, st *types.Struct, id term, pos token.Pos) {
	f.zeroConstFieldsKey(typeKey(typ), st, id, pos)
}

func (f *fn) zeroConstFieldsKey(tk string, st *types.Struct, id term, pos token.Pos) {
	for i := range st.NumFields() {
		fd := st.Field(i)
		key := fieldKeyOf(tk, fd)
		if f.consts[key] {
			f.learn(eq(id+"."+fd.Name(), f.zeroFieldPos(pos, i, fd)))
		}
		if fst, ok := fd.Type().Underlying().(*types.Struct); ok {
			f.zeroConstFieldsKey(fieldTypeKey(tk, fd), fst, id+"."+fd.Name(), pos)
		}
	}
}

func (f *fn) fill(typ types.Type, st *types.Struct, id term, pos token.Pos, need bool) {
	f.fillKey(typeKey(typ), st, id, pos, need)
}

func (f *fn) fillKey(tk string, st *types.Struct, id term, pos token.Pos, need bool) {
	// What a field stands for starts out inside it, so it must be given up.
	for i := range st.NumFields() {
		fd := st.Field(i)
		for _, d := range f.defsOf(fieldKeyOf(tk, fd)) {
			for _, a := range d.A {
				a = a.replace(recvPH, id)
				if len(a.Args) > 0 && f.st.entails(eq(a.Args[0], "nil")) {
					continue
				}
				if _, why := f.check(a); why != "" && !need {
					continue
				}
				f.takeNoExpire(a, pos, "building this puts something inside "+fd.Name()+", which needs")
			}
		}
	}
}

func (f *fn) fillNested(typ types.Type, st *types.Struct, id term, pos token.Pos) {
	f.fillNestedKey(typeKey(typ), st, id, pos)
}

func (f *fn) fillNestedKey(tk string, st *types.Struct, id term, pos token.Pos) {
	for i := range st.NumFields() {
		fd := st.Field(i)
		if fst, ok := fd.Type().Underlying().(*types.Struct); ok {
			fk := fieldTypeKey(tk, fd)
			sub := id + "." + fd.Name()
			f.madeKey(fk, fd.Type(), sub, pos)
			f.checkZeroInvariantsKey(fk, fd.Type(), pos)
			f.fillKey(fk, fst, sub, pos, true)
			f.fillNestedKey(fk, fst, sub, pos)
		} else if arr, ok := fd.Type().Underlying().(*types.Array); ok && arr.Len() > 0 {
			f.madeZero(arr.Elem(), pos)
		}
	}
}

func (f *fn) fillNestedProvides(typ types.Type, st *types.Struct, id term, pos token.Pos) {
	f.fillNestedProvidesKey(typeKey(typ), st, id, pos)
}

func (f *fn) fillNestedProvidesKey(tk string, st *types.Struct, id term, pos token.Pos) {
	for i := range st.NumFields() {
		fd := st.Field(i)
		if fst, ok := fd.Type().Underlying().(*types.Struct); ok {
			fk := fieldTypeKey(tk, fd)
			sub := id + "." + fd.Name()
			f.madeProvidesKey(fk, sub, pos)
			f.fillKey(fk, fst, sub, pos, true)
			f.fillNestedProvidesKey(fk, fst, sub, pos)
		}
	}
}

// made applies the rule for new values of a type.
func (f *fn) made(t types.Type, id term, pos token.Pos) {
	f.madeKey(typeKey(t), t, id, pos)
}

func (f *fn) madeKey(tk string, t types.Type, id term, pos token.Pos) {
	op := f.opKey(tk, "new")
	if op == nil {
		return
	}
	b := binding{{valuePH, id}}
	for _, cl := range op.Clauses {
		for _, a := range cl.A {
			if a = b.assert(a); cl.Verb == "requires" {
				f.take(a, pos, "making a "+f.checker.str(t)+" requires")
			}
		}
	}
	for _, cl := range op.Clauses {
		for _, a := range cl.A {
			if a = b.assert(a); cl.Verb == "provides" {
				f.give(a, b.atoms(cl.If), pos)
			}
		}
	}
}

func (f *fn) madeProvides(t types.Type, id term, pos token.Pos) {
	f.madeProvidesKey(typeKey(t), id, pos)
}

func (f *fn) madeProvidesKey(tk string, id term, pos token.Pos) {
	op := f.opKey(tk, "new")
	if op == nil {
		return
	}
	b := binding{{valuePH, id}}
	for _, cl := range op.Clauses {
		for _, a := range cl.A {
			if a = b.assert(a); cl.Verb == "provides" {
				f.give(a, b.atoms(cl.If), pos)
			}
		}
	}
}

// madeReqTop checks only the requires clauses of //pact:on new for t itself.
func (f *fn) madeReqTop(t types.Type, id term, pos token.Pos) {
	op := f.newReq(t)
	if op == nil {
		return
	}
	if id == "" {
		id = f.fresh(pos, 650, f.checker.str(t))
	}
	b := binding{{valuePH, id}}
	for _, cl := range op.Clauses {
		for _, a := range cl.A {
			if a = b.assert(a); cl.Verb == "requires" {
				f.take(a, pos, "making a "+f.checker.str(t)+" requires")
			}
		}
	}
}

// madeZero checks //pact:on new requires recursively for constructing a zero
// value of t (including struct fields and non-empty array elements).
func (f *fn) madeZero(t types.Type, pos token.Pos) {
	if !f.hasAnyNewReq || t == nil {
		return
	}
	f.madeZeroWalk(t, pos, map[*types.Named]bool{})
}

func (f *fn) madeZeroWalk(t types.Type, pos token.Pos, seen map[*types.Named]bool) {
	if t == nil {
		return
	}
	f.madeReqTop(t, "", pos)
	if !isPtr(t) && f.zeroUnsafeInv[typeKey(t)] {
		f.checkZeroInvariants(t, pos)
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
			f.madeZeroWalk(fd.Type(), pos, seen)
		}
	case *types.Array:
		if u.Len() > 0 {
			f.madeZeroWalk(u.Elem(), pos, seen)
		}
	}
}

func (f *fn) exprAllowDefPtr(e ast.Expr) term {
	prev := f.allowDefPtr
	f.allowDefPtr = ast.Unparen(e)
	defer func() { f.allowDefPtr = prev }()
	return f.expr(e)
}

func (f *fn) exprHasDefs(recv ast.Expr, s *types.Selection) bool {
	if len(f.defs) == 0 {
		return false
	}
	if s != nil && len(s.Index()) > 1 {
		hops := s.Index()[:len(s.Index())-1]
		recvKey := f.exprTypeKey(recv)
		for k := len(hops); k >= 1; k-- {
			if key := embeddedWithKey(s.Recv(), recvKey, hops[:k]); key != "" && len(f.defsOf(key)) > 0 {
				return true
			}
		}
	}
	x := ast.Unparen(recv)
	if u, ok := x.(*ast.UnaryExpr); ok && u.Op == token.AND {
		x = ast.Unparen(u.X)
	}
	if sel, ok := x.(*ast.SelectorExpr); ok {
		if fs := f.info.Selections[sel]; fs != nil && fs.Kind() == types.FieldVal {
			key, _, _, _, _ := f.lastFieldExpr(sel, fs)
			if len(f.defsOf(key)) > 0 {
				return true
			}
		}
	}
	return false
}

func (f *fn) checkZeroTypeParams(fn *types.Func, instIdent *ast.Ident, pos token.Pos, call *ast.CallExpr) {
	if fn == nil || f.probe || f.quiet {
		return
	}
	ops := f.checker.typeParamOps(fn)
	if ops.isZero() {
		return
	}
	args := f.checker.instTypeArgs(fn, instIdent)
	orig := fn.Origin()
	if orig == nil {
		orig = fn
	}
	var safeAppendArgs map[int]bool
	if call != nil && len(ops.AppendParams) > 0 {
		safeAppendArgs = f.getSliceSafety().safeAppendArgs[call.Lparen]
	}
	argPos := pos
	if instIdent != nil {
		argPos = instIdent.Pos()
	}
	for i, a := range args {
		if i >= 64 {
			break
		}
		bit := uint64(1) << i
		if f.hasAnyNewReq && ops.Mask&bit != 0 {
			f.madeZero(a, pos)
		}
		f.checker.checkTypeParamArg(argPos, orig, a, ops, bit, safeAppendArgs)
	}
}

func (f *fn) zeroField(e ast.Expr, i int, v *types.Var) term {
	return f.zeroFieldPos(e.Pos(), i, v)
}

func (f *fn) zeroFieldPos(pos token.Pos, i int, v *types.Var) term {
	switch t := v.Type().Underlying().(type) {
	case *types.Basic:
		if t.Info()&types.IsInteger != 0 {
			return zero
		}
		if t.Info()&types.IsBoolean != 0 {
			return "false"
		}
	case *types.Pointer, *types.Slice, *types.Map, *types.Chan, *types.Signature, *types.Interface:
		return "nil"
	}
	return f.fresh(pos, 400+i, v.Name())
}

// ---- memory ----

// flattenSelector collapses chained field selections through inline by-value
// structs (e.g. shard.keyedMutexHeader.refs) into a single base expression and
// selection index list, matching promoted field selections (shard.refs).
func (f *fn) flattenSelector(e *ast.SelectorExpr, s *types.Selection) (base ast.Expr, recv types.Type, idx []int) {
	base, recv = e.X, s.Recv()
	idx = slices.Clone(s.Index())
	for !isPtr(recv) {
		inner, ok := ast.Unparen(base).(*ast.SelectorExpr)
		if !ok {
			break
		}
		is := f.info.Selections[inner]
		if is == nil || is.Kind() != types.FieldVal {
			break
		}
		idx = append(slices.Clone(is.Index()), idx...)
		base, recv = inner.X, is.Recv()
	}
	return base, recv, idx
}

// path follows a field selection from e, checking every pointer on the way.
func (f *fn) path(e *ast.SelectorExpr, s *types.Selection, write, addrOnly bool) term {
	v, _, _ := f.pathFull(e, s, write, addrOnly)
	return v
}

// evalWriteBase evaluates an addressable base expression for an in-place
// write (array element write, field write on a value base, or pointer-receiver
// method call on a value receiver). When addrOnly is true, const lock fields
// and inline guarded structs are not treated as whole-field overwrites or value
// copies, while enclosing guarded/owned structs still require write access.
func (f *fn) evalWriteBase(e ast.Expr, addrOnly bool) term {
	x := ast.Unparen(e)
	switch x := x.(type) {
	case *ast.SelectorExpr:
		if s := f.info.Selections[x]; s != nil && s.Kind() == types.FieldVal {
			return f.path(x, s, true, addrOnly)
		}
	case *ast.IndexExpr:
		xt := f.info.TypeOf(x.X)
		var tx term
		if xt != nil {
			if _, isArr := under(xt).(*types.Array); isArr {
				tx = f.evalWriteBase(x.X, false)
			} else {
				tx = f.expr(x.X)
			}
		} else {
			tx = f.expr(x.X)
		}
		m := f.midExprMut
		i := f.expr(x.Index)
		if f.midExprMut != m {
			tx = ""
		}
		f.checkTetherAccess(x.X, tx, x.Pos(), true)
		f.indexPanics(x, tx, i, false)
		return ""
	case *ast.StarExpr:
		tx := f.expr(x.X)
		f.deref(x.X, tx)
		f.checkTetherAccess(x.X, tx, x.Pos(), true)
		f.access(x.X, tx, f.info.TypeOf(x.X), x.Pos(), true)
		return ""
	}
	return f.expr(e)
}

func (f *fn) pathFull(e *ast.SelectorExpr, s *types.Selection, write, addrOnly bool) (val, owner term, addrTeth []tether) {
	baseExpr, recv, idx := f.flattenSelector(e, s)
	var x term
	if write && !isPtr(recv) {
		x = f.evalWriteBase(baseExpr, false)
	} else {
		x = f.expr(baseExpr)
	}
	return f.pathStepsFull(e, baseExpr, recv, idx, x, write, addrOnly)
}

func (f *fn) pathSteps(e *ast.SelectorExpr, baseExpr ast.Expr, typ types.Type, idx []int, x term, write, addrOnly bool) term {
	v, _, _ := f.pathStepsFull(e, baseExpr, typ, idx, x, write, addrOnly)
	return v
}

func hasPointerStep(typ types.Type, idx []int) bool {
	for _, k := range idx {
		if _, ok := typ.Underlying().(*types.Pointer); ok {
			return true
		}
		st, ok := typ.Underlying().(*types.Struct)
		if !ok {
			return false
		}
		typ = st.Field(k).Type()
	}
	return false
}

func (f *fn) pathStepsFull(e *ast.SelectorExpr, baseExpr ast.Expr, typ types.Type, idx []int, x term, write, addrOnly bool) (val, owner term, addrTeth []tether) {
	if write && !isPtr(typ) {
		if o, ok := f.invariantOnPath(baseExpr); ok {
			f.report(e.Pos(), "can't modify a field of %s directly because %s has an %s; assign %s as a whole", src(e), o.name, o.kind, o.whole)
		}
	}
	t := x
	snap := term("")
	private := f.isPrivate(baseExpr)
	behindPtr := false
	if !isPtr(typ) && t == "" {
		if a := f.addr(baseExpr); a != "" {
			t = a
			behindPtr = true
		}
	}
	curKey := typeKey(typ)
	var pendingConfined []tether
	for i, k := range idx {
		base := typ
		p, ptr := typ.Underlying().(*types.Pointer)
		if ptr {
			behindPtr = true
			snap = ""
			base = p.Elem()
			curKey = typeKey(base)
			if i == 0 {
				f.deref(baseExpr, t)
			} else if t == "" || !f.st.entails(ne(t, "nil")) {
				f.mayPanic(e.Pos(), src(e)+" going through a nil pointer")
			}
			ths := f.st.tethersOf(t)
			if addrOnly {
				if len(pendingConfined) > 0 {
					addrTeth = pendingConfined
				} else if len(ths) > 0 {
					addrTeth = ths
				} else {
					addrTeth = nil
				}
			} else if len(ths) > 0 {
				laterPtr := hasPointerStep(base, idx[i:])
				f.checkTetherAccess(e, t, e.Pos(), write && !laterPtr)
			}
			pendingConfined = nil
		}
		st, ok := base.Underlying().(*types.Struct)
		if !ok {
			f.mayPanic(e.Pos(), src(e))
			return "", "", nil
		}
		fd := st.Field(k)
		key := fieldKeyOf(curKey, fd)
		isConst := f.consts[key]
		last := i == len(idx)-1
		if last {
			owner = t
		}
		if isConst && last && write && !addrOnly && (behindPtr || !private || len(f.structInvariants[curKey]) > 0) {
			f.report(e.Pos(), "%s is const, so it can only be set when the struct is built", src(e))
		}
		if !write && !addrOnly && len(f.structInvariants[curKey]) > 0 {
			baseTerm := t
			if baseTerm == "" {
				if snap == "" {
					snap = f.fresh(e.Sel.Pos(), 40+i, f.checker.str(base))
					f.recordKind(snap, base)
					f.learnPureDefs(base, snap, e.Pos())
				}
				baseTerm = snap
			}
			f.giveInvariants(f.structInvariants[curKey], baseTerm, e.Pos())
		}
		if !isConst && f.hasAccessKey(curKey) {
			if behindPtr {
				f.accessKey(e, t, curKey, e.Pos(), write)
			} else if !private {
				f.report(e.Pos(), "%s is part of an owned %s held by value; use a pointer so its owner can be tracked", src(e), f.checker.str(base))
			}
		}
		if ptr {
			private = false
		}
		_, isInlineStruct := fd.Type().Underlying().(*types.Struct)
		nextKey := fieldTypeKey(curKey, fd)
		if !last && write && isInlineStruct && len(f.invariants[key]) > 0 {
			f.report(e.Pos(), "can't modify a field of %s directly because %s has an invariant; assign %s as a whole", src(e), fd.Name(), fd.Name())
		}
		if last && !write && !addrOnly && (isPtr(fd.Type()) || types.IsInterface(fd.Type())) && len(f.defsOf(key)) > 0 && e != f.allowDefPtr {
			f.report(e.Pos(), "reading %s would let its rules be used through another name", src(e))
		}
		if last && !addrOnly && isInlineStruct {
			if behindPtr && f.hasAccessKey(nextKey) {
				sub := ""
				if t != "" {
					sub = t + "." + fd.Name()
				}
				f.accessKey(e, sub, nextKey, e.Pos(), write)
			}
			if !write && nextKey != "" && nextKey != typeKey(fd.Type()) && f.special[nextKey] {
				f.report(e.Pos(), "can't copy annotated anonymous struct %s by value", src(e))
			}
		}
		stepOwner := t
		if t != "" && (isConst || !behindPtr || (isInlineStruct && (!last || addrOnly))) {
			t += "." + fd.Name()
		} else {
			t = ""
		}
		if snap != "" {
			snap += "." + fd.Name()
		}
		if f.confined[key] {
			if !write && !addrOnly && last {
				if t == "" {
					t = f.fresh(e.Sel.Pos(), 0, src(e))
					f.recordKind(t, fd.Type())
				}
				f.addTethers(t, f.fieldTethers(curKey, key, stepOwner))
			} else if addrOnly && !last {
				pendingConfined = f.fieldTethers(curKey, key, stepOwner)
			}
		} else if !ptr && len(f.st.tethersOf(stepOwner)) > 0 && typeContainsConfineable(fd.Type()) {
			if addrOnly {
				addrTeth = f.st.tethersOf(stepOwner)
			} else if !write {
				if t == "" {
					t = f.fresh(e.Sel.Pos(), 0, src(e))
					f.recordKind(t, fd.Type())
				}
				f.propagateTethers(t, stepOwner)
			}
		}
		if !write && !addrOnly && len(f.invariants[key]) > 0 {
			if last {
				if t == "" {
					if snap != "" {
						t = snap
					} else {
						t = f.fresh(e.Sel.Pos(), 0, src(e))
						f.recordKind(t, fd.Type())
					}
				}
				f.giveFieldInvariants(key, t, e.Pos())
			} else if t != "" && (isConst || !behindPtr) {
				f.giveFieldInvariants(key, t, e.Pos())
			} else if isInlineStruct {
				if snap == "" {
					snap = f.fresh(e.Sel.Pos(), 50+i, fd.Name())
					f.recordKind(snap, fd.Type())
					f.learnPureDefs(fd.Type(), snap, e.Pos())
				}
				f.giveFieldInvariants(key, snap, e.Pos())
			}
		}
		if !write && !addrOnly && last && len(f.structInvariants[nextKey]) > 0 {
			if t == "" {
				if snap != "" {
					t = snap
				} else {
					t = f.fresh(e.Sel.Pos(), 0, src(e))
					f.recordKind(t, fd.Type())
					f.learnPureDefs(fd.Type(), t, e.Pos())
				}
			}
			f.giveStructInvariants(fd.Type(), t, e.Pos())
		}
		curKey = nextKey
		typ = fd.Type()
	}
	if t == "" && snap != "" {
		return snap, owner, addrTeth
	}
	return t, owner, addrTeth
}

// isPrivate reports whether e is a value no one else can reach: part of a
// clean local variable, or a temporary.
func (f *fn) isPrivate(e ast.Expr) bool {
	switch x := ast.Unparen(e).(type) {
	case *ast.CallExpr, *ast.CompositeLit, *ast.UnaryExpr, *ast.StarExpr, *ast.TypeAssertExpr:
		return true // reading through * was checked on the way
	default:
		return f.clean(f.root(x))
	}
}

// access checks that the function may touch *p, if its type has rules.
func (f *fn) access(e ast.Expr, p term, typ types.Type, pos token.Pos, write bool) {
	f.accessKey(e, p, typeKey(typ), pos, write)
}

func (f *fn) accessKey(e ast.Expr, p term, tk string, pos token.Pos, write bool) {
	name, what := "read", "reading"
	if write {
		name, what = "write", "writing"
	}
	op := f.opKey(tk, name)
	if op == nil {
		return
	}
	owner := f.describe(p)
	if p == "" {
		if sel, ok := ast.Unparen(e).(*ast.SelectorExpr); ok {
			owner = src(sel.X)
		} else {
			owner = src(e)
		}
		f.names["‹?›"] = owner
	}
	b := binding{{valuePH, p}}
	if p == "" {
		b[0][1] = "‹?›"
	}
	for _, cl := range op.Clauses {
		for _, a := range cl.A {
			a = b.assert(a)
			if p != "" {
				if _, why := f.lendable(a); why == "" {
					continue
				}
			}
			f.report(pos, "%s %s needs %s", what, src(e), f.str(a))
			if p != "" && a.Token != "" { // say it once
				t := mkTok(strings.TrimPrefix(a.Token, readPrefix), a.Args)
				f.st.toks[t] = hold{}
			}
		}
	}
}

func (f *fn) deref(e ast.Expr, x term) {
	if x == "" || !f.st.entails(ne(x, "nil")) {
		f.mayPanic(e.Pos(), src(e)+" being nil")
	}
	if x != "" {
		f.learn(ne(x, "nil")) // execution continues only if it wasn't nil
	}
}

func (f *fn) methodValIface(e *ast.SelectorExpr, s *types.Selection, x term) {
	recv := s.Obj().(*types.Func).Signature().Recv()
	if recv == nil || !types.IsInterface(recv.Type()) {
		return
	}
	cur := s.Recv()
	curKey := f.exprTypeKey(e.X)
	curTerm := x
	behindPtr := f.exprBehindPtr(e.X)
	idx := s.Index()
	for i, k := range idx[:len(idx)-1] {
		base := cur
		p, ptr := cur.Underlying().(*types.Pointer)
		if ptr {
			behindPtr = true
			base = p.Elem()
			curKey = typeKey(base)
			if i == 0 {
				f.deref(e.X, curTerm)
			} else if curTerm == "" || !f.st.entails(ne(curTerm, "nil")) {
				f.mayPanic(e.Pos(), src(e)+" going through a nil pointer")
			}
		}
		st, ok := base.Underlying().(*types.Struct)
		if !ok {
			f.mayPanic(e.Pos(), "evaluating method value "+src(e))
			return
		}
		fd := st.Field(k)
		isConst := f.consts[fieldKeyOf(curKey, fd)]
		if behindPtr && !isConst && f.hasAccessKey(curKey) {
			f.accessKey(e, curTerm, curKey, e.Pos(), false)
		}
		_, isInlineStruct := fd.Type().Underlying().(*types.Struct)
		if curTerm != "" && (isConst || !behindPtr || isInlineStruct) {
			curTerm += "." + fd.Name()
		} else {
			curTerm = ""
		}
		curKey = fieldTypeKey(curKey, fd)
		cur = fd.Type()
	}
	if curTerm == "" || !f.st.entails(ne(curTerm, "nil")) {
		f.mayPanic(e.Pos(), "evaluating method value "+src(e)+" on a nil interface")
	}
	if _, tp := types.Unalias(cur).(*types.TypeParam); curTerm != "" && !tp {
		f.learn(ne(curTerm, "nil"))
	}
}

func (f *fn) method(e *ast.SelectorExpr, s *types.Selection, x term) {
	fn := s.Obj().(*types.Func)
	recv := fn.Signature().Recv()
	if types.IsInterface(recv.Type()) {
		return
	}
	_, ptrRecv := types.Unalias(recv.Type()).(*types.Pointer)
	ct := f.checker.contract(fn)
	writeRecv := ptrRecv && !(f.checker.funcNever(fn, ct, -1, "write") && f.checker.funcNoEscape(fn, ct, -1))
	cur := s.Recv()
	curKey := f.exprTypeKey(e.X)
	curTerm := x
	behindPtr := f.exprBehindPtr(e.X)
	if !isPtr(cur) && curTerm == "" {
		if a := f.addr(e.X); a != "" {
			curTerm = a
			behindPtr = true
		}
	}
	idx := s.Index()
	for i, k := range idx[:len(idx)-1] {
		base := cur
		p, ptr := cur.Underlying().(*types.Pointer)
		if ptr {
			behindPtr = true
			base = p.Elem()
			curKey = typeKey(base)
			if i == 0 {
				f.deref(e.X, curTerm)
			} else if curTerm == "" || !f.st.entails(ne(curTerm, "nil")) {
				f.mayPanic(e.Pos(), src(e)+" going through a nil pointer")
			}
			if len(f.st.tethersOf(curTerm)) > 0 {
				laterPtr := hasPointerStep(base, idx[i:len(idx)-1])
				f.checkTetherAccess(e.X, curTerm, e.Pos(), writeRecv && !laterPtr)
			}
		}
		st, ok := base.Underlying().(*types.Struct)
		if !ok {
			return
		}
		fd := st.Field(k)
		isConst := f.consts[fieldKeyOf(curKey, fd)]
		if behindPtr && !isConst && f.hasAccessKey(curKey) {
			f.accessKey(e, curTerm, curKey, e.Pos(), writeRecv)
		}
		_, isInlineStruct := fd.Type().Underlying().(*types.Struct)
		if curTerm != "" && (isConst || !behindPtr || isInlineStruct) {
			curTerm += "." + fd.Name()
		} else {
			curTerm = ""
		}
		curKey = fieldTypeKey(curKey, fd)
		cur = fd.Type()
	}
	p, ptr := cur.Underlying().(*types.Pointer)
	if ptr && !ptrRecv {
		if len(idx) == 1 {
			f.deref(e.X, curTerm)
		} else if curTerm == "" || !f.st.entails(ne(curTerm, "nil")) {
			f.mayPanic(e.Pos(), src(e)+" going through a nil pointer")
		}
		if nc := f.hasNoCopy(p.Elem()); nc != nil {
			f.report(e.Pos(), "a %s must never be copied, and %s has a value receiver", f.checker.str(nc), e.Sel.Name)
		}
		f.copiedDefs(e.Pos(), p.Elem())
		f.copiedConfined(e.Pos(), p.Elem())
		f.checkTetherAccess(e.X, curTerm, e.Pos(), false)
		f.access(e.X, curTerm, cur, e.Pos(), false)
	} else if !ptr && !ptrRecv {
		if nc := f.hasNoCopy(cur); nc != nil {
			f.report(e.Pos(), "a %s must never be copied, and %s has a value receiver", f.checker.str(nc), e.Sel.Name)
		}
		f.copiedDefs(e.Pos(), cur)
		f.copiedConfined(e.Pos(), cur)
	} else if !ptr && ptrRecv {
		if op := f.op(cur, "addr"); op != nil && op.Never {
			f.report(e.Pos(), "a %s must never have its address taken", f.checker.str(cur))
		}
		if o, ok := f.invariantOnPath(e.X); ok {
			f.report(e.Pos(), "calling %s on %s takes its address and could break the %s on %s", e.Sel.Name, src(e.X), o.kind, o.name)
		} else if len(idx) > 1 {
			c2 := s.Recv()
			for _, k := range idx[:len(idx)-1] {
				if p, ok := c2.Underlying().(*types.Pointer); ok {
					c2 = p.Elem()
				}
				st, ok := c2.Underlying().(*types.Struct)
				if !ok {
					break
				}
				fd := st.Field(k)
				if len(f.invariants[fieldKey(c2, fd)]) > 0 {
					f.report(e.Pos(), "calling %s on %s takes its address and could break the invariant on %s", e.Sel.Name, src(e.X), fd.Name())
					break
				}
				c2 = fd.Type()
			}
		}
	}
}

func (f *fn) inBounds(x, i term, max int64) bool {
	return x != "" && i != "" && f.st.entails(le(zero, i, 0)) && f.st.entails(le(i, "len("+x+")", max))
}

func (f *fn) indexPanics(e *ast.IndexExpr, x, i term, store bool) {
	switch t := under(f.info.TypeOf(e.X)).(type) {
	case *types.Map:
		if store && (x == "" || !f.st.entails(ne(x, "nil"))) {
			f.mayPanic(e.Pos(), "writing to "+src(e.X)+" as a nil map")
		}
		if !hashable(t.Key()) {
			f.mayPanic(e.Pos(), "hashing an interface key")
		}
		return
	case *types.Array:
		n := constTerm(constant.MakeInt64(t.Len()))
		if i != "" && f.st.entails(le(zero, i, 0)) && f.st.entails(le(i, n, -1)) {
			return
		}
	case *types.Pointer:
		if arr, ok := under(t.Elem()).(*types.Array); ok {
			n := constTerm(constant.MakeInt64(arr.Len()))
			if x != "" && f.st.entails(ne(x, "nil")) && i != "" && f.st.entails(le(zero, i, 0)) && f.st.entails(le(i, n, -1)) {
				return
			}
		}
	case *types.Slice, *types.Basic:
		if tv := f.info.Types[e.X]; tv.Value != nil && tv.Value.Kind() == constant.String {
			n := constTerm(constant.MakeInt64(int64(len(constant.StringVal(tv.Value)))))
			if i != "" && f.st.entails(le(zero, i, 0)) && f.st.entails(le(i, n, -1)) {
				return
			}
		} else if f.inBounds(x, i, -1) {
			return
		} else if f.discoverMinLen && x != "" && i != "" && f.st.entails(le(zero, i, 0)) {
			if d, okD := f.st.theory().dist(f.st.theory().norm(i), zero); okD && d >= 0 && d < maxInferredMinLen {
				if slot, minVal, ok := f.resolveNeedLen(x, d+1); ok {
					f.recordNeedMinLen(slot, minVal)
					return
				}
			}
		}
	}
	f.mayPanic(e.Pos(), "indexing "+src(e))
}

func (f *fn) slice(e *ast.SliceExpr) term {
	xt := f.info.TypeOf(e.X)
	var x term
	var arrTeth []tether
	if xt != nil {
		if _, isArr := xt.Underlying().(*types.Array); isArr {
			arrTeth = f.lvalueAddr(e.X, true)
		} else {
			x = f.expr(e.X)
		}
	} else {
		x = f.expr(e.X)
	}
	origX := x
	var arrLen term
	ptr := false
	isString := false
	if tv := f.info.Types[e.X]; tv.Value != nil && tv.Value.Kind() == constant.String {
		isString = true
		arrLen = constTerm(constant.MakeInt64(int64(len(constant.StringVal(tv.Value)))))
	} else if xt != nil {
		switch u := under(xt).(type) {
		case *types.Basic:
			if u.Info()&types.IsString != 0 {
				isString = true
			}
		case *types.Array:
			arrLen = constTerm(constant.MakeInt64(u.Len()))
		case *types.Pointer:
			ptr = true
			if arr, ok := under(u.Elem()).(*types.Array); ok {
				arrLen = constTerm(constant.MakeInt64(arr.Len()))
			}
		}
	}
	lo, hi, mx := zero, "", ""
	if e.Low != nil {
		m := f.midExprMut
		lo = f.expr(e.Low)
		if f.midExprMut != m {
			x = ""
		}
	}
	if e.High != nil {
		m := f.midExprMut
		hi = f.expr(e.High)
		if f.midExprMut != m {
			x, lo = "", ""
		}
	} else if arrLen != "" {
		hi = arrLen
	} else if x != "" {
		hi = "len(" + x + ")"
	}
	if e.Max != nil {
		m := f.midExprMut
		mx = f.expr(e.Max)
		if f.midExprMut != m {
			x, lo, hi = "", "", ""
		}
	}
	finishSlice := func(id term) term {
		if !isString && id != "" {
			f.addTethers(id, arrTeth)
			f.propagateTethers(id, origX)
			f.propagateFresh(id, origX)
		}
		return id
	}
	hasConfinedInfo := !isString && (len(arrTeth) > 0 || len(f.st.tethersOf(origX)) > 0)
	if !isString && !hasConfinedInfo {
		_, hasConfinedInfo = f.st.freshOf(origX)
	}
	if ptr && (x == "" || !f.st.entails(ne(x, "nil"))) {
		f.mayPanic(e.Pos(), "slicing "+src(e.X))
		if hasConfinedInfo {
			return finishSlice(f.fresh(e.Lbrack, 0, src(e)))
		}
		return ""
	}
	if e.High != nil && xt != nil && !isPtr(xt) {
		if hi == "" || x == "" || !f.st.entails(le(hi, "len("+x+")", 0)) {
			if f.zeroUnsafeElem[typeKey(xt)] {
				f.report(e.Pos(), "slicing %s past its length could expose zero elements, breaking the element invariant on %s", src(e.X), f.checker.str(xt))
			}
			if sl, ok := under(xt).(*types.Slice); ok {
				f.madeZero(sl.Elem(), e.Pos())
			}
		}
	}
	if arrLen != "" {
		ok := lo != "" && hi != "" && f.st.entails(le(zero, lo, 0)) && f.st.entails(le(lo, hi, 0))
		if e.Max != nil {
			ok = ok && mx != "" && f.st.entails(le(hi, mx, 0)) && f.st.entails(le(mx, arrLen, 0))
		} else {
			ok = ok && f.st.entails(le(hi, arrLen, 0))
		}
		if !ok {
			f.mayPanic(e.Pos(), "slicing "+src(e.X))
		}
	} else {
		all := e.Low == nil && e.High == nil && e.Max == nil && !ptr
		ok := !ptr && lo != "" && hi != "" && x != "" && f.st.entails(le(zero, lo, 0)) && f.st.entails(le(lo, hi, 0))
		if e.Max != nil {
			ok = ok && mx != "" && f.st.entails(le(hi, mx, 0)) && f.st.entails(le(mx, "len("+x+")", 0))
		} else {
			ok = ok && f.st.entails(le(hi, "len("+x+")", 0))
		}
		if !ok && !all {
			explained := false
			if f.discoverMinLen && !ptr && lo != "" && hi != "" && x != "" && f.st.entails(le(zero, lo, 0)) {
				if f.st.entails(le(lo, hi, 0)) {
					top := hi
					topOK := true
					if e.Max != nil {
						top = mx
						topOK = mx != "" && f.st.entails(le(hi, mx, 0))
					}
					if topOK {
						if d, okD := f.st.theory().dist(f.st.theory().norm(top), zero); okD && d >= 1 && d <= maxInferredMinLen {
							if slot, minVal, okNeed := f.resolveNeedLen(x, d); okNeed {
								f.recordNeedMinLen(slot, minVal)
								explained = true
							}
						}
					}
				} else if e.High == nil && e.Max == nil {
					if d, okD := f.st.theory().dist(f.st.theory().norm(lo), zero); okD && d >= 1 && d <= maxInferredMinLen {
						if slot, minVal, okNeed := f.resolveNeedLen(x, d); okNeed {
							f.recordNeedMinLen(slot, minVal)
							explained = true
						}
					}
				}
			}
			if !explained {
				f.mayPanic(e.Pos(), "slicing "+src(e.X))
			}
		}
	}
	if lo == "" || hi == "" {
		if hasConfinedInfo {
			return finishSlice(f.fresh(e.Lbrack, 0, src(e)))
		}
		return ""
	}
	id := f.fresh(e.Lbrack, 0, src(e))
	ln := "len(" + id + ")"
	if loVal, okLo := intConst(lo); okLo && loVal >= 0 {
		if hiVal, okHi := intConst(hi); okHi {
			if hiVal >= loVal {
				n := constTerm(constant.MakeInt64(hiVal - loVal))
				f.learn(le(ln, n, 0))
				f.learn(le(n, ln, 0))
			}
		} else {
			f.learn(le(ln, hi, -loVal))
			f.learn(le(hi, ln, loVal))
		}
	} else {
		th := f.st.theory()
		nlo, nhi := th.norm(lo), th.norm(hi)
		if d, ok := th.dist(nhi, nlo); ok && d >= 0 {
			f.learn(le(ln, constTerm(constant.MakeInt64(d)), 0))
		}
		if d, ok := th.dist(nlo, nhi); ok && -d >= 0 {
			f.learn(le(constTerm(constant.MakeInt64(-d)), ln, 0))
		}
		f.learn(le(ln, hi, 0))
	}
	return finishSlice(id)
}

func (f *fn) arithPanics(op token.Token, x, y ast.Expr, ty term) {
	tv := f.info.Types[y]
	switch op {
	case token.QUO, token.REM:
		if b, ok := under(f.info.TypeOf(x)).(*types.Basic); ok && b.Info()&types.IsInteger == 0 {
			return
		}
		if tv.Value != nil && constant.Sign(tv.Value) != 0 {
			return
		}
		if ty != "" && f.st.entails(ne(ty, zero)) {
			return
		}
		f.mayPanic(y.Pos(), "dividing by "+src(y))
	case token.SHL, token.SHR:
		if b, ok := under(tv.Type).(*types.Basic); tv.Value == nil && !(ok && b.Info()&types.IsUnsigned != 0) &&
			!(ty != "" && f.st.entails(le(zero, ty, 0))) {
			f.mayPanic(y.Pos(), "shifting by "+src(y))
		}
	}
}

func (f *fn) comparePanics(x, y ast.Expr) {
	if f.info.Types[x].IsNil() || y != nil && f.info.Types[y].IsNil() {
		return
	}
	tx := f.info.TypeOf(x)
	if tx == nil || f.info.Types[x].IsType() || hashable(tx) || y != nil && hashable(f.info.TypeOf(y)) {
		return
	}
	f.mayPanic(x.Pos(), "comparing interface values")
}

func hashable(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Interface:
		return false
	case *types.Array:
		return hashable(u.Elem())
	case *types.Struct:
		for v := range u.Fields() {
			if !hashable(v.Type()) {
				return false
			}
		}
	}
	return true
}

func litName(e *ast.CompositeLit) string {
	if e.Type == nil {
		return "a composite literal"
	}
	return "the new " + src(e.Type)
}
