package check

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/types/typeutil"
)

// call evaluates a call and returns its results.
func (f *fn) call(e *ast.CallExpr) []term {
	ops, fnTerm := f.prepareWithFun(e)
	return f.performCall(e, ops, fnTerm, false, "")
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
	ops, _ := f.prepareWithFun(e)
	return ops
}

func (f *fn) prepareWithFun(e *ast.CallExpr) ([]term, term) {
	if tv := f.info.Types[e.Fun]; tv.IsType() {
		return []term{"", f.expr(e.Args[0])}, ""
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
		return out, ""
	}
	recv := ""
	fnTerm := ""
	fun, _ := callee.(*types.Func)
	ct := f.checker.contract(fun)
	if fun == nil {
		if id, ok := ast.Unparen(e.Fun).(*ast.Ident); ok {
			if v, ok := f.info.Uses[id].(*types.Var); ok {
				if i := f.paramIndex(v); i >= 0 && f.contract.fn(i) != nil {
					ct = f.contract.fn(i)
				} else if lc := f.localFnContract(v); lc != nil {
					ct = lc
				}
			}
		}
	}
	noPanicInfo, _ := f.checker.inferredNoPanicInfo(fun)
	need := ct != nil || noPanicInfo.NonNil != 0 || noPanicInfo.FnNoPanic != 0 || len(noPanicInfo.MinLen) != 0
	switch x := called(f.info, e).(type) {
	case *ast.SelectorExpr:
		s := f.info.Selections[x]
		switch {
		case s == nil:
		case s.Kind() == types.MethodVal:
			valToPtr := false
			recvTyp := s.Obj().(*types.Func).Signature().Recv().Type()
			methodPtr := isPtr(recvTyp)
			ifaceMethod := types.IsInterface(recvTyp)
			readOnlyPtr := methodPtr && f.checker.funcNever(fun, ct, -1, "write") && f.checker.funcNoEscape(fun, ct, -1)
			if methodPtr && !isPtr(s.Recv()) {
				if readOnlyPtr {
					if sel, ok := ast.Unparen(x.X).(*ast.SelectorExpr); ok {
						if fs := f.info.Selections[sel]; fs != nil && fs.Kind() == types.FieldVal {
							recv = f.path(sel, fs, false, true)
						} else {
							recv = f.exprAllowDefPtr(x.X)
						}
					} else {
						recv = f.exprAllowDefPtr(x.X)
					}
				} else {
					recv = f.evalWriteBase(x.X, true)
				}
			} else {
				recv = f.exprAllowDefPtr(x.X)
			}
			f.method(x, s, recv)
			if len(s.Index()) > 1 { // promoted: find the embedded value
				origRecv := recv
				if !isPtr(s.Recv()) && (recv == "" || (methodPtr && f.root(x.X) != nil)) {
					recv = f.addr(x.X)
				}
				if t, embTyp, _, _, err := f.fieldPathWithKey(recv, s.Recv(), f.exprTypeKey(x.X), f.exprBehindPtr(x.X), s.Index()[:len(s.Index())-1], methodPtr); err == nil && recv != "" {
					if !methodPtr && !ifaceMethod && isPtr(embTyp) {
						recv = ""
					} else {
						recv = t
						if methodPtr && origRecv != "" && recv != origRecv {
							f.propagateTethers(recv, origRecv)
						}
					}
					valToPtr = methodPtr && !isPtr(embTyp)
				} else {
					recv = ""
					if embTyp := embeddedFieldType(s.Recv(), s.Index()[:len(s.Index())-1]); embTyp != nil {
						valToPtr = methodPtr && !isPtr(embTyp)
					}
				}
			} else if methodPtr && !isPtr(s.Recv()) {
				valToPtr = true
				origRecv := recv
				if f.root(x.X) != nil || recv == "" {
					recv = f.addr(x.X)
				}
				if origRecv != "" && recv != "" && recv != origRecv {
					f.propagateTethers(recv, origRecv)
				}
			} else if !methodPtr && !ifaceMethod && isPtr(s.Recv()) {
				// Calling a value method on a pointer copies *p at this point.
				recv = ""
			}
			if need {
				recv = f.named(recv, x.X, 0)
			}
			if len(s.Index()) > 1 && !methodPtr {
				if fk := embeddedWithKey(s.Recv(), f.exprTypeKey(x.X), s.Index()[:len(s.Index())-1]); fk != "" && len(f.invariants[fk]) > 0 {
					recv = f.named(recv, x.X, 0)
					f.giveFieldInvariants(fk, recv, x.Pos())
				}
			}
			if valToPtr && recv != "" {
				f.learn(ne(recv, "nil"))
			}
		case s.Kind() == types.FieldVal:
			fnTerm = f.expr(x)
		}
	case *ast.FuncLit:
	default:
		if fun == nil {
			if id, ok := ast.Unparen(e.Fun).(*ast.Ident); ok {
				if v, ok := f.info.Uses[id].(*types.Var); ok && f.localFnContract(v) != nil {
					fnTerm = f.variable(v)
					need = true
					break
				}
			}
			fnTerm = f.expr(e.Fun)
			need = true
		}
	}
	out := []term{recv}
	sig, _ := under(f.info.TypeOf(e.Fun)).(*types.Signature)
	if sig == nil {
		return out, fnTerm
	}
	shift := 0
	var methodSel *types.Selection
	if s, ok := called(f.info, e).(*ast.SelectorExpr); ok {
		if sel := f.info.Selections[s]; sel != nil && sel.Kind() == types.MethodExpr {
			shift = 1
			methodSel = sel
		}
	}
	if len(e.Args) == 1 && isTuple(f.info, e.Args[0]) {
		tup, _ := f.info.TypeOf(e.Args[0]).(*types.Tuple)
		for i, t := range f.multi(e.Args[0]) {
			if tup != nil && i < tup.Len() {
				var to types.Type
				if n := sig.Params().Len(); sig.Variadic() && i >= n-1 {
					if e.Ellipsis.IsValid() {
						to = sig.Params().At(n - 1).Type()
					} else if s, ok := under(sig.Params().At(n - 1).Type()).(*types.Slice); ok {
						to = s.Elem()
					}
				} else if i < n {
					to = sig.Params().At(i).Type()
				}
				t = f.coerceType(t, e.Args[0].Pos(), i, tup.At(i).Type(), to, nil)
			}
			if t == "" {
				t = f.fresh(exprPos(e.Args[0]), 500+i, "")
			}
			out = append(out, t)
		}
	} else {
		for i, a := range e.Args {
			if ct.fn(i-shift) != nil {
				out = append(out, "") // proven against its contract by perform
				continue
			}
			var to types.Type
			if n := sig.Params().Len(); sig.Variadic() && i >= n-1 {
				if e.Ellipsis.IsValid() {
					to = sig.Params().At(n - 1).Type()
				} else if s, ok := under(sig.Params().At(n - 1).Type()).(*types.Slice); ok {
					to = s.Elem()
				}
			} else if i < n {
				to = sig.Params().At(i).Type()
			}
			m := f.midExprMut
			var raw term
			if shift == 1 && i == 0 && !types.IsInterface(methodSel.Recv()) {
				raw = f.exprAllowDefPtr(a)
			} else {
				raw = f.expr(a)
			}
			t := f.coerce(raw, a, to)
			if f.midExprMut != m {
				for j := range out {
					if out[j] != "" {
						if need {
							out[j] = f.fresh(e.Lparen, 550+j, "")
						} else {
							out[j] = ""
						}
					}
				}
			}
			if need || t == "" && mayName(f.info.TypeOf(a)) && ast.Unparen(e.Fun) != nil && isLit(e.Fun) {
				t = f.named(t, a, i)
			}
			out = append(out, t)
		}
	}
	if shift == 1 && len(out) > 1 {
		if methodSel != nil && len(e.Args) > 0 {
			out[1] = f.methodExprRecv(e.Args[0], methodSel, out[1], need)
		}
		out = append([]term{out[1]}, out[2:]...)
	}
	return out, fnTerm
}

func (f *fn) methodExprRecv(arg ast.Expr, s *types.Selection, x term, need bool) term {
	fn, ok := s.Obj().(*types.Func)
	if !ok {
		return x
	}
	recv := fn.Signature().Recv()
	if recv == nil {
		return x
	}
	isIface := types.IsInterface(recv.Type())
	_, ptrRecv := types.Unalias(recv.Type()).(*types.Pointer)
	cur := s.Recv()
	if cur == nil {
		cur = f.info.TypeOf(arg)
	}
	if cur == nil {
		return x
	}
	curKey := typeKey(cur)
	if !isTuple(f.info, arg) {
		curKey = f.exprTypeKey(arg)
	}
	curTerm := x
	behindPtr := false
	idx := s.Index()
	for i, k := range idx[:len(idx)-1] {
		base := cur
		p, ptr := cur.Underlying().(*types.Pointer)
		if ptr {
			behindPtr = true
			base = p.Elem()
			curKey = typeKey(base)
			if i == 0 {
				f.deref(arg, curTerm)
			} else if curTerm == "" || !f.st.entails(ne(curTerm, "nil")) {
				f.mayPanic(arg.Pos(), src(arg)+" going through a nil pointer")
			}
		}
		st, ok := base.Underlying().(*types.Struct)
		if !ok {
			return ""
		}
		fd := st.Field(k)
		isConst := f.consts[fieldKeyOf(curKey, fd)]
		if behindPtr && !isConst && f.hasAccessKey(curKey) {
			f.accessKey(arg, curTerm, curKey, arg.Pos(), ptrRecv)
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
	if !isIface {
		p, ptr := cur.Underlying().(*types.Pointer)
		if ptr && !ptrRecv {
			if len(idx) == 1 {
				f.deref(arg, curTerm)
			} else if curTerm == "" || !f.st.entails(ne(curTerm, "nil")) {
				f.mayPanic(arg.Pos(), src(arg)+" going through a nil pointer")
			}
			if nc := f.hasNoCopy(p.Elem()); nc != nil {
				f.report(arg.Pos(), "a %s must never be copied, and %s has a value receiver", f.checker.str(nc), fn.Name())
			}
			f.copiedDefs(arg.Pos(), p.Elem())
			f.copiedConfined(arg.Pos(), p.Elem())
			f.checkTetherAccess(arg, curTerm, arg.Pos(), false)
			f.access(arg, curTerm, cur, arg.Pos(), false)
			curTerm = ""
		} else if !ptr && !ptrRecv {
			if nc := f.hasNoCopy(cur); nc != nil {
				f.report(arg.Pos(), "a %s must never be copied, and %s has a value receiver", f.checker.str(nc), fn.Name())
			}
			f.copiedDefs(arg.Pos(), cur)
			f.copiedConfined(arg.Pos(), cur)
		} else if !ptr && ptrRecv {
			if op := f.op(cur, "addr"); op != nil && op.Never {
				f.report(arg.Pos(), "a %s must never have its address taken", f.checker.str(cur))
			}
			if curTerm != "" {
				f.learn(ne(curTerm, "nil"))
			}
		}
	}
	if need && curTerm == "" {
		curTerm = f.named("", arg, 0)
	}
	if len(idx) > 1 && !ptrRecv {
		recvKey := typeKey(s.Recv())
		if !isTuple(f.info, arg) {
			recvKey = f.exprTypeKey(arg)
		}
		if fk := embeddedWithKey(s.Recv(), recvKey, idx[:len(idx)-1]); fk != "" && len(f.invariants[fk]) > 0 {
			curTerm = f.named(curTerm, arg, 0)
			f.giveFieldInvariants(fk, curTerm, arg.Pos())
		}
	}
	return curTerm
}

func isLit(e ast.Expr) bool { _, ok := ast.Unparen(e).(*ast.FuncLit); return ok }

func mayName(t types.Type) bool { return t != nil }

// perform applies the effect of e, whose operands are already evaluated.
func (f *fn) perform(e *ast.CallExpr, ops []term, mode string) []term {
	return f.performCall(e, ops, "", false, mode)
}

// variadicOps returns ops as the callee's parameters see them: the arguments
// that go to a variadic parameter become one slice term of known length.
func (f *fn) variadicOps(e *ast.CallExpr, sig *types.Signature, ops []term) []term {
	if sig == nil || !sig.Variadic() || e.Ellipsis.IsValid() {
		return ops
	}
	shift := 0
	if s, ok := called(f.info, e).(*ast.SelectorExpr); ok {
		if sel := f.info.Selections[s]; sel != nil && sel.Kind() == types.MethodExpr {
			shift = 1
		}
	}
	vIdx := sig.Params().Len() - 1 - shift
	if vIdx < 0 || vIdx > len(ops)-1 {
		return ops
	}
	nVar := len(ops) - 1 - vIdx
	vs := f.fresh(e.Lparen, 600, "variadic")
	if nVar == 0 {
		f.learn(eq(vs, "nil"))
	} else {
		f.learn(ne(vs, "nil"))
	}
	f.learn(eq("len("+vs+")", constTerm(constant.MakeInt64(int64(nVar)))))
	paramOps := make([]term, 1+vIdx+1)
	copy(paramOps, ops[:1+vIdx])
	paramOps[1+vIdx] = vs
	return paramOps
}

func (f *fn) performCall(e *ast.CallExpr, ops []term, fnTerm term, fnNonNil bool, mode string) []term {
	if tv := f.info.Types[e.Fun]; tv.IsType() {
		return []term{f.conversion(e, tv.Type, ops[1])}
	}
	callee := typeutil.Callee(f.info, e)
	if b, ok := callee.(*types.Builtin); ok {
		return []term{f.builtin(e, b.Name(), ops[1:])}
	}
	if lit, ok := ast.Unparen(e.Fun).(*ast.FuncLit); ok {
		if len(f.litDirs[lit]) > 0 {
			f.report(lit.Pos(), "a contract on a function literal is only understood on a variable declaration or in a go statement")
		}
		return f.inline(lit, ops[1:])
	}

	fun, _ := callee.(*types.Func)
	f.checkZeroTypeParams(calleeFunc(f.info, e), funcIdent(called(f.info, e)), e.Pos(), e)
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
	safe := false
	isContractedFnParam := false
	if fun == nil { // perhaps one of our own parameters or a contracted local closure
		if id, ok := ast.Unparen(e.Fun).(*ast.Ident); ok {
			if v, ok := f.info.Uses[id].(*types.Var); ok {
				if i := f.paramIndex(v); i >= 0 && f.contract.fn(i) != nil {
					ct = f.contract.fn(i)
					pre, res = "a", "b"
					b = append(b, f.bind...)
					isContractedFnParam = true
				} else if lc := f.localFnContract(v); lc != nil {
					ct = lc
				}
				if f.probe {
					if slot, ok := f.paramSlotIfEntry(v); ok && slot < 64 && f.probeFnNoPanic&(1<<slot) != 0 {
						safe = true
						isContractedFnParam = true
					}
				}
			}
		}
	}
	shift := 0
	if s, ok := called(f.info, e).(*ast.SelectorExpr); ok {
		if sel := f.info.Selections[s]; sel != nil && sel.Kind() == types.MethodExpr {
			shift = 1
		}
	}
	paramOps := f.variadicOps(e, sig, ops)
	isGoExit := ct.has("goexit")
	if ct.has("noreturn") {
		safe = true
	}
	for i, t := range paramOps[1:] {
		b = append(b, [2]string{ph(pre, i), t})
	}
	var retBounds []retBound
	var retNonNil uint64
	if !isGoExit {
		if info, ok := f.checker.inferredNoPanicInfo(fun); ok {
			nonNilOK := true
			if info.NonNil&1 != 0 {
				nonNilOK = paramOps[0] != "" && f.st.entails(ne(paramOps[0], "nil"))
			}
			for i := 0; nonNilOK && info.NonNil>>(i+1) != 0; i++ {
				if info.NonNil&(1<<(i+1)) != 0 {
					argIdx := i + 1
					nonNilOK = argIdx < len(paramOps) && paramOps[argIdx] != "" && f.st.entails(ne(paramOps[argIdx], "nil"))
				}
			}
			if nonNilOK && info.FnNoPanic != 0 {
				tupleArg := len(e.Args) == 1 && isTuple(f.info, e.Args[0])
				for slot := 0; nonNilOK && info.FnNoPanic>>slot != 0; slot++ {
					if info.FnNoPanic&(1<<slot) == 0 {
						continue
					}
					var arg ast.Expr
					if slot == 0 {
						if shift == 1 && !tupleArg && len(e.Args) > 0 {
							arg = e.Args[0]
						} else if s, ok := called(f.info, e).(*ast.SelectorExpr); ok {
							if sel := f.info.Selections[s]; sel != nil && sel.Kind() == types.MethodVal {
								arg = s.X
							}
						}
					} else {
						idx := slot - 1 + shift
						if !tupleArg && idx < len(e.Args) {
							arg = e.Args[idx]
						}
					}
					if arg == nil || !f.argIsNoPanic(ast.Unparen(arg)) {
						nonNilOK = false
					}
				}
			}
			if nonNilOK {
				minLenOK := true
				var need []minLenReq
				for _, req := range info.MinLen {
					if req.Slot >= len(paramOps) || paramOps[req.Slot] == "" {
						minLenOK = false
						break
					}
					n := constTerm(constant.MakeInt64(req.Min))
					if !f.st.entails(le(n, "len("+paramOps[req.Slot]+")", 0)) {
						if f.discoverMinLen {
							if slot, minVal, okNeed := f.resolveNeedLen(paramOps[req.Slot], req.Min); okNeed {
								need = append(need, minLenReq{Slot: slot, Min: minVal})
								continue
							}
						}
						minLenOK = false
						break
					}
				}
				if minLenOK {
					for _, r := range need {
						f.recordNeedMinLen(r.Slot, r.Min)
					}
					safe = true
					if len(need) == 0 {
						retBounds = info.Bounds
						retNonNil = info.RetNonNil
					}
				}
			}
		}
	}
	places := f.places(e, pre)
	f.checkConfinedCall(e, fun, ct, sig, ops, name)
	nilDispatch := false
	if fun != nil && types.IsInterface(recvType(fun)) {
		nilDispatch = ops[0] == "" || !f.st.entails(ne(ops[0], "nil"))
	} else if fun == nil && !isLit(e.Fun) && !isContractedFnParam && !fnNonNil {
		nilDispatch = fnTerm == "" || !f.st.entails(ne(fnTerm, "nil"))
	}
	if nilDispatch {
		f.mayPanicKind(e.Pos(), name, true, false)
	}
	var lent []tok
	if ct != nil {
		if !isGoExit {
			safe = safe || ct.has("nopanic")
			if fun != nil && types.IsInterface(recvType(fun)) {
				safe = safe && ops[0] != "" && f.st.entails(ne(ops[0], "nil"))
			} else if fun != nil && isPtr(recvType(fun)) && slices.ContainsFunc(ct.Clauses, func(cl Clause) bool {
				return cl.Verb == "nopanic" && cl.From == preludePath
			}) {
				safe = safe && ops[0] != "" && f.st.entails(ne(ops[0], "nil"))
			}
		}
		f.functionArgs(e, ct, b, name)
		lent = f.demand(e, ct, b, places, name)
	}
	give := func() {
		for _, t := range lent {
			f.st.toks[t] = hold{}
		}
	}
	clearToks := func() {
		if ct == nil {
			return
		}
		for _, cl := range ct.Clauses {
			if cl.Verb == "clears" {
				for _, a := range f.line(e, cl, b, places) {
					f.clearTok(a)
				}
			}
		}
	}
	resetMutated := func() {
		for i, m := range f.callMutates[e] {
			if m.readOnly || !f.clean(m.v) {
				continue
			}
			f.midExprMut++
			oldTerm := f.st.env[m.v]
			delete(f.st.env, m.v)
			nt := f.fresh(e.Lparen, 500+i, m.v.Name())
			f.recordKind(nt, m.v.Type())
			f.st.env[m.v] = nt
			f.propagateTethers(nt, oldTerm)
			f.learnPureDefs(m.v.Type(), nt, e.Pos())
		}
	}
	if fun != nil {
		f.stdlibCallPre(e, fun, ops, places, &safe)
	}
	if !safe {
		st := f.st
		f.st = st.clone()
		give()
		clearToks()
		resetMutated()
		if ct != nil {
			for _, cl := range ct.Clauses {
				if cl.Verb == "always" {
					for _, a := range f.line(e, cl, b, places) {
						f.give(a, nil, e.Pos())
					}
				}
			}
		}
		recoverable := !isGoExit && (fun == nil || fun.FullName() != "runtime.Goexit")
		f.mayPanicKind(e.Pos(), name, recoverable, isGoExit)
		f.st = st
	}
	give()
	clearToks()
	resetMutated()
	if fun != nil && types.IsInterface(recvType(fun)) {
		recvIsTypeParam := false
		if sel, ok := called(f.info, e).(*ast.SelectorExpr); ok {
			if s := f.info.Selections[sel]; s != nil && (s.Kind() == types.MethodVal || s.Kind() == types.MethodExpr) {
				_, recvIsTypeParam = types.Unalias(s.Recv()).(*types.TypeParam)
			}
		}
		if ops[0] != "" && !recvIsTypeParam {
			f.learn(ne(ops[0], "nil"))
		}
	} else if fun == nil && !isLit(e.Fun) && fnTerm != "" {
		f.learn(ne(fnTerm, "nil"))
	}

	out := make([]term, sig.Results().Len())
	if fun != nil && len(out) == 1 && ops[0] != "" && f.checker.isPure(fun) {
		out[0] = ops[0] + "." + fun.Name() + "()"
		f.recordKind(out[0], sig.Results().At(0).Type())
	}
	if ct != nil {
		for i := range out {
			if out[i] == "" {
				text := name
				if v := sig.Results().At(i); v.Name() != "" {
					text = v.Name()
				}
				out[i] = f.fresh(e.Lparen, i, text)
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
	}
	for i := range out {
		if out[i] != "" {
			rt := sig.Results().At(i).Type()
			f.recordKind(out[i], rt)
			f.learnPureDefs(rt, out[i], e.Pos())
			f.giveStructInvariants(rt, out[i], e.Pos())
		}
	}
	if fun != nil {
		f.stdlibCallPost(e, fun, ops, out)
	}
	f.applyConfinedCallPost(e, fun, ct, b, places, ops, out, name)
	if fun != nil && ops[0] != "" && len(out) == 1 && out[0] != "" {
		switch funcKey(fun) {
		case "context.Context.Done":
			f.doneOf[out[0]] = ops[0]
		case "context.Context.Err":
			if u, ok := f.st.find(mkTok(ctxDoneTok, []term{ops[0]})); ok && f.st.toks[u].certain() {
				f.learn(ne(out[0], "nil"))
			}
		}
	}
	if fun != nil && len(out) == 2 {
		switch funcKey(fun) {
		case "context.WithCancel", "context.WithCancelCause",
			"context.WithTimeout", "context.WithTimeoutCause",
			"context.WithDeadline", "context.WithDeadlineCause":
			if out[1] == "" {
				out[1] = f.fresh(e.Lparen, 1, "cancel")
			}
			f.st.toks[mkTok(noRecoverTok, []term{out[1]})] = hold{}
		}
	}
	for _, rb := range retBounds {
		if rb.Result < 0 || rb.Result >= len(out) {
			continue
		}
		if out[rb.Result] == "" {
			text := name
			if v := sig.Results().At(rb.Result); v.Name() != "" {
				text = v.Name()
			}
			out[rb.Result] = f.fresh(e.Lparen, rb.Result, text)
		}
		f.recordKind(out[rb.Result], sig.Results().At(rb.Result).Type())
		if rb.HasLo {
			f.learn(le(constTerm(constant.MakeInt64(rb.Lo)), out[rb.Result], 0))
		}
		if rb.HasHi {
			f.learn(le(out[rb.Result], constTerm(constant.MakeInt64(rb.Hi)), 0))
		}
	}
	for i := 0; retNonNil>>i != 0 && i < len(out); i++ {
		if retNonNil&(1<<i) == 0 {
			continue
		}
		if out[i] == "" {
			text := name
			if v := sig.Results().At(i); v.Name() != "" {
				text = v.Name()
			}
			out[i] = f.fresh(e.Lparen, i, text)
		}
		f.learn(ne(out[i], "nil"))
	}
	return out
}

func callArgTypes(info *types.Info, e *ast.CallExpr) []types.Type {
	if len(e.Args) == 1 && isTuple(info, e.Args[0]) {
		tup := info.TypeOf(e.Args[0]).(*types.Tuple)
		out := make([]types.Type, tup.Len())
		for i := range tup.Len() {
			out[i] = tup.At(i).Type()
		}
		return out
	}
	out := make([]types.Type, len(e.Args))
	for i, a := range e.Args {
		out[i] = info.TypeOf(a)
	}
	return out
}

func callArgPos(e *ast.CallExpr, i int) token.Pos {
	if i < len(e.Args) {
		return e.Args[i].Pos()
	}
	if len(e.Args) > 0 {
		return e.Args[0].Pos()
	}
	return e.Pos()
}

// namesRecvToken reports whether ct says something about a token of its receiver.
func namesRecvToken(ct *Contract) bool {
	if ct == nil {
		return false
	}
	var names func(a Assert) bool
	names = func(a Assert) bool {
		if a.Token != "" && slices.ContainsFunc(a.Args, func(t term) bool { return strings.Contains(string(t), recvPH) }) {
			return true
		}
		return slices.ContainsFunc(a.Or, names)
	}
	return slices.ContainsFunc(ct.Clauses, func(cl Clause) bool { return slices.ContainsFunc(cl.A, names) })
}

func (f *fn) stdlibCallPre(e *ast.CallExpr, fun *types.Func, ops []term, places map[string][]placeCand, safe *bool) {
	argTypes := callArgTypes(f.info, e)
	checkMapCopyType := func(t types.Type) {
		if m, ok := under(t).(*types.Map); ok {
			for _, et := range []types.Type{m.Key(), m.Elem()} {
				if nc := f.hasNoCopy(et); nc != nil {
					f.report(e.Pos(), "a %s must never be copied", f.checker.str(nc))
				}
				f.copiedDefs(e.Pos(), et)
			}
		}
	}
	for _, cand := range places[recvPH] {
		if len(f.defsOf(cand.key)) > 0 {
			ct := f.checker.contract(fun)
			if !namesRecvToken(ct) && !(f.checker.funcNoEscape(fun, ct, -1) && f.checker.funcNever(fun, ct, -1, "write")) {
				f.report(e.Pos(), "calling %s would let its rules be used through another name", src(e.Fun))
				break
			}
		}
	}
	fk := funcKey(fun)
	switch fk {
	case "slices.Clone", "slices.Clip":
		*safe = true
	case "slices.Equal", "slices.Contains", "slices.Index":
		if len(argTypes) >= 1 {
			if sl, ok := under(argTypes[0]).(*types.Slice); ok && hashable(sl.Elem()) {
				*safe = true
			}
		}
	case "maps.Equal":
		if len(argTypes) >= 1 {
			if m, ok := under(argTypes[0]).(*types.Map); ok && hashable(m.Key()) && hashable(m.Elem()) {
				*safe = true
			}
		}
	case "slices.Delete", "slices.DeleteFunc", "slices.Compact", "slices.CompactFunc":
		if len(argTypes) >= 1 {
			sliceTyp := argTypes[0]
			if f.zeroUnsafeElem[typeKey(sliceTyp)] {
				if fk == "slices.Delete" && len(ops) >= 4 && ops[2] != "" && ops[3] != "" && f.st.entails(eq(ops[2], ops[3])) {
					break
				}
				f.report(e.Pos(), "%s zeroes removed backing-array elements of %s, which breaks its element invariant", fk, f.checker.str(sliceTyp))
			}
		}
	case "maps.Clone":
		*safe = true
		if len(argTypes) >= 1 {
			checkMapCopyType(argTypes[0])
		}
	case "slices.Insert", "slices.Replace":
		start := 2
		if fun.Name() == "Replace" {
			start = 3
		}
		if len(argTypes) >= 1 {
			sliceTyp := argTypes[0]
			if fk == "slices.Replace" && f.zeroUnsafeElem[typeKey(sliceTyp)] {
				shrinkSafe := len(ops) >= 4 && ops[2] != "" && ops[3] != "" &&
					(f.st.entails(eq(ops[2], ops[3])) || (!e.Ellipsis.IsValid() && f.st.entails(le(ops[3], ops[2], int64(max(0, len(argTypes)-3))))))
				if !shrinkSafe {
					f.report(e.Pos(), "slices.Replace may zero removed backing-array elements of %s, which breaks its element invariant", f.checker.str(sliceTyp))
				}
			}
			if f.hasElemInvariants(sliceTyp) {
				if e.Ellipsis.IsValid() && len(argTypes) == start+1 {
					argTyp := argTypes[start]
					if typeKey(argTyp) != typeKey(sliceTyp) {
						f.report(callArgPos(e, start), "inserting %s into %s would bypass the element invariant", f.checker.str(argTyp), f.checker.str(sliceTyp))
					}
				} else {
					for k := start; k < len(argTypes); k++ {
						op := term("")
						if k+1 < len(ops) {
							op = ops[k+1]
						}
						f.checkElemInvariants(typeKey(sliceTyp), op, callArgPos(e, k), f.checker.str(sliceTyp))
					}
				}
			}
		}
	case "maps.Copy":
		if len(argTypes) >= 2 {
			checkMapCopyType(argTypes[1])
			dstTyp, srcTyp := argTypes[0], argTypes[1]
			if f.hasMapInvariants(dstTyp) && typeKey(srcTyp) != typeKey(dstTyp) {
				f.report(e.Pos(), "copying %s into %s would bypass the map invariant", f.checker.str(srcTyp), f.checker.str(dstTyp))
			}
			if len(ops) > 1 && ops[1] != "" && f.st.entails(ne(ops[1], "nil")) {
				*safe = true
			}
		}
	}
}

func (f *fn) stdlibCallPost(e *ast.CallExpr, fun *types.Func, ops, out []term) {
	if len(out) == 0 {
		return
	}
	ensureOut0 := func() term {
		if out[0] == "" {
			out[0] = f.fresh(e.Lparen, 0, fun.Name())
			if rt := f.info.TypeOf(e); rt != nil {
				f.recordKind(out[0], rt)
				f.learnPureDefs(rt, out[0], e.Pos())
			}
		}
		return out[0]
	}
	switch funcKey(fun) {
	case "slices.Clone", "slices.Clip":
		if len(ops) > 1 && ops[1] != "" {
			r := ensureOut0()
			f.learn(eq("len("+r+")", "len("+ops[1]+")"))
			if f.st.entails(ne(ops[1], "nil")) {
				f.learn(ne(r, "nil"))
			}
		}
	case "slices.Grow":
		if len(ops) > 1 && ops[1] != "" {
			r := ensureOut0()
			f.learn(eq("len("+r+")", "len("+ops[1]+")"))
		}
	case "slices.Delete":
		if len(ops) > 1 && ops[1] != "" {
			r := ensureOut0()
			f.learn(le("len("+r+")", "len("+ops[1]+")", 0))
		}
	case "slices.Concat":
		if len(ops) > 1 {
			r := ensureOut0()
			for _, op := range ops[1:] {
				if op != "" {
					f.learn(le("len("+op+")", "len("+r+")", 0))
				}
			}
		}
	case "maps.Clone":
		if len(ops) > 1 && ops[1] != "" {
			r := ensureOut0()
			if f.st.entails(ne(ops[1], "nil")) {
				f.learn(ne(r, "nil"))
			}
		}
	case "slices.Repeat":
		if len(ops) > 2 && ops[1] != "" && ops[2] != "" {
			r := ensureOut0()
			if f.st.entails(eq(ops[2], zero)) || f.st.entails(eq("len("+ops[1]+")", zero)) {
				f.learn(eq("len("+r+")", zero))
			} else if f.st.entails(eq("len("+ops[1]+")", "c:1")) && f.st.entails(le(zero, ops[2], 0)) {
				f.learn(eq("len("+r+")", ops[2]))
			}
		}
	}
}

func embeddedFieldType(typ types.Type, idx []int) types.Type {
	for _, i := range idx {
		if p, ok := typ.Underlying().(*types.Pointer); ok {
			typ = p.Elem()
		}
		st, ok := typ.Underlying().(*types.Struct)
		if !ok {
			return nil
		}
		typ = st.Field(i).Type()
	}
	return typ
}

func recvType(fn *types.Func) types.Type {
	if r := fn.Signature().Recv(); r != nil {
		return r.Type()
	}
	return types.Typ[types.Int]
}

type placeCand struct {
	key  string
	tail string
}

// places finds which arguments, and receivers, are fields that something
// abstract is defined for.
func (f *fn) places(e *ast.CallExpr, pre string) map[string][]placeCand {
	out := map[string][]placeCand{}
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
				key, _, _, _, _ := f.lastFieldExpr(sel, s)
				return key
			}
		}
		return ""
	}
	shift := 0
	if sel, ok := called(f.info, e).(*ast.SelectorExpr); ok {
		if s := f.info.Selections[sel]; s != nil && (s.Kind() == types.MethodVal || s.Kind() == types.MethodExpr) {
			var recvExpr ast.Expr
			if s.Kind() == types.MethodVal {
				recvExpr = sel.X
			} else {
				shift = 1
				if len(e.Args) > 0 && !isTuple(f.info, e.Args[0]) {
					recvExpr = e.Args[0]
				}
			}
			if recvExpr != nil {
				idx := s.Index()
				if len(idx) > 1 { // promoted from one or more embedded fields
					hops := idx[:len(idx)-1]
					recvKey := f.exprTypeKey(recvExpr)
					var cands []placeCand
					for k := len(hops); k >= 1; k-- {
						if key := embeddedWithKey(s.Recv(), recvKey, hops[:k]); key != "" {
							tail := embeddedSuffix(s.Recv(), hops, k)
							cands = append(cands, placeCand{key: key, tail: tail})
						}
					}
					if key := field(recvExpr); key != "" {
						tail := embeddedSuffix(s.Recv(), hops, 0)
						cands = append(cands, placeCand{key: key, tail: tail})
					}
					out[recvPH] = cands
				} else if key := field(recvExpr); key != "" {
					out[recvPH] = []placeCand{{key: key}}
				}
			}
		}
	}
	sig, _ := under(f.info.TypeOf(e.Fun)).(*types.Signature)
	vIdx := -1
	if sig != nil && sig.Variadic() && !e.Ellipsis.IsValid() {
		vIdx = sig.Params().Len() - 1 - shift
	}
	if len(e.Args) != 1 || !isTuple(f.info, e.Args[0]) {
		for i := shift; i < len(e.Args); i++ {
			pIdx := i - shift
			if vIdx >= 0 && pIdx >= vIdx {
				break
			}
			if key := field(e.Args[i]); key != "" {
				out[ph(pre, pIdx)] = []placeCand{{key: key}}
			}
		}
	}
	return out
}

func embeddedSuffix(t types.Type, hops []int, from int) string {
	var b strings.Builder
	for n, i := range hops {
		if p, ok := t.Underlying().(*types.Pointer); ok {
			t = p.Elem()
		}
		st, ok := t.Underlying().(*types.Struct)
		if !ok {
			return ""
		}
		fd := st.Field(i)
		if n >= from {
			b.WriteByte('.')
			b.WriteString(fd.Name())
		}
		t = fd.Type()
	}
	return b.String()
}

func embedded(t types.Type, idx []int) string {
	return embeddedWithKey(t, "", idx)
}

func embeddedWithKey(t types.Type, curKey string, idx []int) string {
	if curKey == "" {
		curKey = typeKey(t)
	}
	for n, i := range idx {
		if p, ok := t.Underlying().(*types.Pointer); ok {
			t = p.Elem()
			if curKey == "" {
				curKey = typeKey(t)
			}
		}
		st, ok := t.Underlying().(*types.Struct)
		if !ok {
			return ""
		}
		fd := st.Field(i)
		if n == len(idx)-1 {
			return fieldKeyOf(curKey, fd)
		}
		curKey = fieldTypeKey(curKey, fd)
		t = fd.Type()
	}
	return ""
}

// line binds one line of a contract to a call. A line that mentions an
// abstract token says nothing where that token isn't defined.
func (f *fn) line(e *ast.CallExpr, cl Clause, b binding, places map[string][]placeCand) (out []Assert) {
	for _, a := range cl.A {
		tail := ""
		if a.Place == "" && f.abstract(a.Token) {
			key := strings.TrimPrefix(a.Token, readPrefix)
			for _, cand := range places[a.Args[0]] {
				if f.defs[key+"@"+cand.key] != nil {
					a.Place = cand.key
					tail = cand.tail
					break
				}
			}
		}
		defined := a.Token != "" && f.defs[strings.TrimPrefix(a.Token, readPrefix)+"@"+a.Place] != nil
		bound := b.assert(a)
		if tail != "" && len(bound.Args) > 0 {
			if trimmed, ok := strings.CutSuffix(bound.Args[0], tail); ok {
				bound.Args = slices.Clone(bound.Args)
				bound.Args[0] = trimmed
			} else {
				bound.Args = slices.Clone(bound.Args)
				bound.Args[0] = ""
			}
		}
		as, ok := f.expand(bound)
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
func (f *fn) demand(e *ast.CallExpr, ct *Contract, b binding, places map[string][]placeCand, name string) (lent []tok) {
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
		if cl.Verb != "requires" {
			continue
		}
		as := f.line(e, cl, b, places)
		if len(cl.If) == 0 {
			for _, a := range as {
				f.take(a, pos, name+" requires")
			}
			continue
		}
		conds := b.atoms(cl.If)
		skip := false
		for _, c := range conds {
			if f.entails(c.not()) {
				skip = true
				break
			}
		}
		if skip {
			continue
		}
		st := f.st
		f.st = st.clone()
		for _, c := range conds {
			f.learn(c)
		}
		if !f.st.dead() {
			var parts []string
			for _, c := range conds {
				parts = append(parts, showAtom(c, f.describe))
			}
			who := "when " + strings.Join(parts, " && ") + ", " + name + " requires"
			for _, a := range as {
				f.take(a, pos, who)
			}
		}
		f.st = st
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
	shift := 0
	if s, ok := called(f.info, e).(*ast.SelectorExpr); ok {
		if sel := f.info.Selections[s]; sel != nil && sel.Kind() == types.MethodExpr {
			shift = 1
		}
	}
	tupleArg := len(e.Args) == 1 && isTuple(f.info, e.Args[0])
	for _, spec := range ct.Fns {
		if tupleArg {
			f.report(e.Args[0].Pos(), "%s returns an unknown function, so what %s needs of it can't be proven", src(e.Args[0]), name)
			continue
		}
		argIdx := spec.Param + shift
		if argIdx < 0 || argIdx >= len(e.Args) {
			continue
		}
		arg := ast.Unparen(e.Args[argIdx])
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
			f.checkClosureCaptureConfined(lit, false)
			if len(f.litDirs[lit]) > 0 {
				f.report(lit.Pos(), "a contract on a function literal is only understood on a variable declaration or in a go statement")
			}
			f.closure(lit, &want, nil, nil, "the function passed to "+name)
			continue
		}
		if fn := f.funcRef(arg); fn != nil {
			if fn.Signature().Recv() != nil {
				f.expr(arg)
				f.report(arg.Pos(), "%s is a method value, which can't be checked here yet: pass a function literal", src(arg))
				continue
			}
			if why := f.refines(f.checker.effectiveContract(fn), &want); why != "" {
				f.report(arg.Pos(), "%s can't be passed to %s: it %s", src(arg), name, why)
			}
			continue
		}
		if id, ok := arg.(*ast.Ident); ok {
			if v, ok := f.info.Uses[id].(*types.Var); ok {
				if lc := f.localFnContract(v); lc != nil {
					if why := f.refines(lc, &want); why != "" {
						f.report(arg.Pos(), "%s can't be passed to %s: it %s", v.Name(), name, why)
					}
					continue
				}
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
	if !f.info.Types[e.Args[0]].IsNil() {
		f.sliceType(e.Pos(), from, to)
		f.mapType(e.Pos(), from, to)
		f.structPtrType(e.Pos(), from, to, t)
		if !isPtr(from) {
			f.copied(e.Args[0], from)
			f.copiedExprDefs(e.Args[0], from)
			f.copiedExprConfined(e.Args[0], from)
		}
	}
	if f.newReq(to) != nil && typeKey(from) != typeKey(to) {
		f.madeReqTop(to, t, e.Pos())
	} else if pTo, ok := under(to).(*types.Pointer); ok && f.newReq(pTo.Elem()) != nil {
		if !f.info.Types[e.Args[0]].IsNil() && (t == "" || !f.st.entails(eq(t, "nil"))) {
			if pFrom, ok := under(from).(*types.Pointer); !ok || typeKey(pFrom.Elem()) != typeKey(pTo.Elem()) {
				f.madeReqTop(pTo.Elem(), t, e.Pos())
			}
		}
	}
	if typeKey(from) != typeKey(to) && f.typeHasInvariants(to) {
		f.checkConvertedInvariants(to, t, e.Pos())
	}
	if f.info.Types[e.Args[0]].IsNil() {
		return "nil"
	}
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
		var arr *types.Array
		var isPtrToArr bool
		switch u := to.Underlying().(type) {
		case *types.Array:
			arr = u
		case *types.Pointer:
			if a, ok := under(u.Elem()).(*types.Array); ok {
				arr = a
				isPtrToArr = true
			}
		}
		if arr != nil {
			n := constTerm(constant.MakeInt64(arr.Len()))
			if t == "" || !f.st.entails(le(n, "len("+t+")", 0)) {
				explained := false
				if f.discoverMinLen && arr.Len() > 0 {
					if slot, minVal, okNeed := f.resolveNeedLen(t, arr.Len()); okNeed {
						f.recordNeedMinLen(slot, minVal)
						explained = true
					}
				}
				if !explained {
					f.mayPanic(e.Pos(), "converting a slice to an array")
					return ""
				}
			}
			if isPtrToArr {
				id := f.fresh(e.Lparen, 0, src(e))
				if arr.Len() > 0 {
					f.learn(ne(id, "nil"))
				}
				f.escapeFresh(t)
				f.propagateTethers(id, t)
				return id
			}
			f.checkTetherAccess(e.Args[0], t, e.Pos(), false)
			if arr.Len() > 0 {
				if nc := f.hasNoCopy(arr.Elem()); nc != nil {
					f.report(e.Pos(), "a %s must never be copied", f.checker.str(nc))
				}
				f.copiedDefs(e.Pos(), arr.Elem())
				f.copiedConfined(e.Pos(), arr.Elem())
			}
			return ""
		}
	}
	if types.IsInterface(to) && !types.IsInterface(from) {
		return f.coerce(t, e.Args[0], to)
	}
	if types.Identical(from.Underlying(), to.Underlying()) {
		return t
	}
	if isStringType(to) && isByteOrRuneSlice(from) {
		f.checkTetherAccess(e.Args[0], t, e.Pos(), false)
		id := f.fresh(e.Lparen, 0, src(e))
		if isByteSlice(from) && t != "" {
			f.learn(eq("len("+id+")", "len("+t+")"))
		}
		return id
	}
	if isByteOrRuneSlice(to) && isStringType(from) {
		id := f.fresh(e.Lparen, 0, src(e))
		f.markFresh(id)
		if isByteSlice(to) && t != "" {
			f.learn(eq("len("+id+")", "len("+t+")"))
			if tv := f.info.Types[e.Args[0]]; tv.Value != nil && tv.Value.Kind() == constant.String {
				f.learn(eq("len("+id+")", intTerm(int64(len(constant.StringVal(tv.Value))))))
			} else if s, ok := strings.CutPrefix(f.st.theory().norm(t), "c:String\""); ok {
				if unq, err := strconv.Unquote("\"" + s); err == nil {
					f.learn(eq("len("+id+")", intTerm(int64(len(unq)))))
				}
			}
		}
		return id
	}
	if toB, ok := under(to).(*types.Basic); ok && toB.Kind() == types.UnsafePointer {
		f.escapeFresh(t)
		hasTeth := len(f.st.tethersOf(t)) > 0
		nonNil := isPtr(from) && t != "" && f.st.entails(ne(t, "nil"))
		if hasTeth || nonNil {
			id := f.fresh(e.Lparen, 0, src(e))
			if nonNil {
				f.learn(ne(id, "nil"))
			}
			f.propagateTethers(id, t)
			return id
		}
	}
	if fromB, ok := under(from).(*types.Basic); ok && fromB.Kind() == types.UnsafePointer {
		hasTeth := len(f.st.tethersOf(t)) > 0
		nonNil := isPtr(to) && t != "" && f.st.entails(ne(t, "nil"))
		if hasTeth || nonNil {
			id := f.fresh(e.Lparen, 0, src(e))
			if nonNil {
				f.learn(ne(id, "nil"))
			}
			f.propagateTethers(id, t)
			return id
		}
	}
	if fb, ok1 := under(from).(*types.Basic); ok1 && fb.Info()&types.IsInteger != 0 {
		if tb, ok2 := under(to).(*types.Basic); ok2 && tb.Info()&types.IsInteger != 0 {
			if t != "" && intFits(fb.Kind(), tb.Kind(), f.st.entails(le(zero, t, 0))) {
				id := f.fresh(e.Lparen, 0, src(e))
				f.recordKind(id, to)
				f.learn(eq(id, t))
				f.learnTypeBounds(id, to)
				return id
			}
			fLo, fHi, fHasLo, fHasHi := typeIntBounds(from)
			tLo, tHi, tHasLo, tHasHi := typeIntBounds(to)
			preserveFrom := (fHasLo || fHasHi) && intFits(fb.Kind(), tb.Kind(), fHasLo && fLo >= 0)
			if preserveFrom || tHasLo || tHasHi {
				id := f.fresh(e.Lparen, 0, src(e))
				f.recordKind(id, to)
				if preserveFrom {
					if fHasLo {
						f.learn(le(constTerm(constant.MakeInt64(fLo)), id, 0))
					}
					if fHasHi {
						f.learn(le(id, constTerm(constant.MakeInt64(fHi)), 0))
					}
				}
				if tHasLo {
					f.learn(le(constTerm(constant.MakeInt64(tLo)), id, 0))
				}
				if tHasHi {
					f.learn(le(id, constTerm(constant.MakeInt64(tHi)), 0))
				}
				return id
			}
		}
	}
	return ""
}

func intRange(k types.BasicKind) (minBits, maxBits int, signed, ok bool) {
	switch k {
	case types.Int8:
		return 8, 8, true, true
	case types.Int16:
		return 16, 16, true, true
	case types.Int32:
		return 32, 32, true, true
	case types.Int:
		return 32, 64, true, true
	case types.Int64:
		return 64, 64, true, true
	case types.Uint8:
		return 8, 8, false, true
	case types.Uint16:
		return 16, 16, false, true
	case types.Uint32:
		return 32, 32, false, true
	case types.Uint, types.Uintptr:
		return 32, 64, false, true
	case types.Uint64:
		return 64, 64, false, true
	}
	return 0, 0, false, false
}

func intFits(from, to types.BasicKind, nonNeg bool) bool {
	_, fMax, fSigned, fok := intRange(from)
	tMin, _, tSigned, tok := intRange(to)
	if !fok || !tok {
		return false
	}
	switch {
	case fSigned && tSigned:
		return fMax <= tMin
	case !fSigned && !tSigned:
		return fMax <= tMin
	case !fSigned && tSigned:
		return fMax < tMin
	default: // fSigned && !tSigned
		return nonNeg && (fMax <= tMin || from == types.Int && to == types.Uint)
	}
}

func containsTypeParam(t types.Type, seen map[*types.Named]bool) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if _, ok := t.(*types.TypeParam); ok {
		return true
	}
	if n, ok := t.(*types.Named); ok {
		if seen[n] {
			return false
		}
		seen[n] = true
	}
	switch u := t.Underlying().(type) {
	case *types.Array:
		return containsTypeParam(u.Elem(), seen)
	case *types.Struct:
		for fd := range u.Fields() {
			if containsTypeParam(fd.Type(), seen) {
				return true
			}
		}
	}
	return false
}

func (f *fn) elemSizeof(t types.Type) (int64, bool) {
	if t == nil || containsTypeParam(t, map[*types.Named]bool{}) {
		return 0, false
	}
	sizes := f.pass.TypesSizes
	if sizes == nil {
		sizes = types.SizesFor("gc", "amd64")
	}
	if sizes == nil {
		return 0, false
	}
	sz := sizes.Sizeof(t)
	if sz < 0 {
		return 0, false
	}
	return sz, true
}

func (f *fn) builtin(e *ast.CallExpr, name string, ops []term) term {
	switch name {
	case "len":
		if len(e.Args) >= 1 && len(ops) >= 1 {
			if _, isMap := under(f.info.TypeOf(e.Args[0])).(*types.Map); isMap {
				f.checkTetherAccess(e.Args[0], ops[0], e.Pos(), false)
			}
			if ops[0] != "" && fixedLen(f.info.TypeOf(e.Args[0])) {
				return "len(" + ops[0] + ")"
			}
		}
	case "append":
		argTypes := callArgTypes(f.info, e)
		tupleCall := len(e.Args) == 1 && isTuple(f.info, e.Args[0])
		var elem types.Type
		var sliceTyp types.Type
		if len(argTypes) >= 1 {
			sliceTyp = argTypes[0]
			if sl, ok := under(sliceTyp).(*types.Slice); ok {
				elem = sl.Elem()
			}
		}
		if len(ops) >= 1 && ops[0] != "" {
			var sArg ast.Expr
			if !tupleCall && len(e.Args) >= 1 {
				sArg = e.Args[0]
			}
			f.checkTetherAccess(sArg, ops[0], e.Pos(), true)
		}
		hasElemInv := f.hasElemInvariants(sliceTyp)
		sliceTK := typeKey(sliceTyp)
		for i := 1; i < len(argTypes); i++ {
			t := argTypes[i]
			pos := callArgPos(e, i)
			if e.Ellipsis.IsValid() {
				if i < len(ops) && ops[i] != "" {
					var a ast.Expr
					if !tupleCall && i < len(e.Args) {
						a = e.Args[i]
					}
					f.checkTetherAccess(a, ops[i], pos, false)
				}
				isNilArg := !tupleCall && f.info.Types[e.Args[i]].IsNil()
				if hasElemInv && !isNilArg && typeKey(t) != sliceTK {
					f.report(pos, "appending %s to %s would bypass the element invariant on %s", f.checker.str(t), f.checker.str(sliceTyp), f.checker.str(sliceTyp))
				}
				if sl, ok := under(t).(*types.Slice); ok {
					if nc := f.hasNoCopy(sl.Elem()); nc != nil {
						f.report(pos, "a %s must never be copied", f.checker.str(nc))
					}
					f.copiedDefs(pos, sl.Elem())
					f.copiedConfined(pos, sl.Elem())
				}
				continue
			}
			var op term
			if i < len(ops) {
				op = ops[i]
			}
			if op != "" {
				label := "appending this value"
				if !tupleCall && i < len(e.Args) {
					label = "appending " + src(e.Args[i])
				}
				f.checkTetherEscape(label, op, pos)
			}
			if hasElemInv {
				f.checkElemInvariants(sliceTK, op, pos, f.checker.str(sliceTyp))
			}
			if !tupleCall {
				a := e.Args[i]
				f.implicitNew(a, elem, op)
				f.copied(a, t)
				f.copiedExprDefs(a, t)
				f.copiedExprConfined(a, t)
			} else {
				if elem != nil && t != nil && typeKey(t) != typeKey(elem) {
					f.channelType(pos, t, elem)
					f.sliceType(pos, t, elem)
					f.mapType(pos, t, elem)
					f.structPtrType(pos, t, elem, op)
					if f.newReq(elem) != nil {
						f.madeReqTop(elem, op, pos)
					}
					if f.typeHasInvariants(elem) {
						f.checkConvertedInvariants(elem, op, pos)
					}
				}
				if nc := f.hasNoCopy(t); nc != nil {
					f.report(pos, "a %s must never be copied", f.checker.str(nc))
				}
				f.copiedDefs(pos, t)
				f.copiedConfined(pos, t)
			}
		}
		isNilBase := len(ops) >= 1 && (ops[0] == "nil" || (!tupleCall && len(e.Args) >= 1 && f.info.Types[e.Args[0]].IsNil()) || (ops[0] != "" && f.st.entails(eq(ops[0], "nil"))))
		if ct := f.hasConst(elem); ct != nil && len(argTypes) > 1 && !isNilBase {
			safeAppend := !tupleCall && f.getSliceSafety().safeAppendCalls[e.Lparen]
			if !safeAppend {
				f.report(e.Pos(), "appending could overwrite a whole %s in its backing array and change its const fields", f.checker.str(ct))
			}
		}
		if len(ops) >= 1 {
			if len(f.st.tethersOf(ops[0])) > 0 {
				id := f.fresh(e.Lparen, 0, src(e))
				f.propagateTethers(id, ops[0])
				return id
			}
			if isNilBase {
				id := f.fresh(e.Lparen, 0, src(e))
				f.markFresh(id)
				return id
			}
			if _, ok := f.st.freshOf(ops[0]); ok {
				id := f.fresh(e.Lparen, 0, src(e))
				f.propagateFresh(id, ops[0])
				return id
			}
		}
	case "copy":
		argTypes := callArgTypes(f.info, e)
		tupleCall := len(e.Args) == 1 && isTuple(f.info, e.Args[0])
		if len(ops) >= 1 && ops[0] != "" {
			var dstExpr ast.Expr
			if !tupleCall && len(e.Args) >= 1 {
				dstExpr = e.Args[0]
			}
			f.checkTetherAccess(dstExpr, ops[0], e.Pos(), true)
		}
		if len(ops) >= 2 && ops[1] != "" {
			var srcExpr ast.Expr
			if !tupleCall && len(e.Args) >= 2 {
				srcExpr = e.Args[1]
			}
			f.checkTetherAccess(srcExpr, ops[1], e.Pos(), false)
		}
		if len(argTypes) >= 2 {
			dstTyp, srcTyp := argTypes[0], argTypes[1]
			isNilSrc := !tupleCall && f.info.Types[e.Args[1]].IsNil()
			if f.hasElemInvariants(dstTyp) && !isNilSrc && typeKey(srcTyp) != typeKey(dstTyp) {
				f.report(e.Pos(), "copying %s into %s would bypass the element invariant on %s", f.checker.str(srcTyp), f.checker.str(dstTyp), f.checker.str(dstTyp))
			}
			if sl, ok := under(dstTyp).(*types.Slice); ok {
				if ct := f.hasConst(sl.Elem()); ct != nil {
					f.report(e.Pos(), "overwriting a whole %s would change its const fields", f.checker.str(ct))
				}
				if nc := f.hasNoCopy(sl.Elem()); nc != nil {
					f.report(e.Pos(), "a %s must never be copied", f.checker.str(nc))
				}
				f.copiedDefs(e.Pos(), sl.Elem())
				f.copiedConfined(e.Pos(), sl.Elem())
			}
		}
	case "clear":
		if len(e.Args) >= 1 {
			if len(ops) >= 1 && ops[0] != "" {
				f.checkTetherAccess(e.Args[0], ops[0], e.Pos(), true)
			}
			sliceTyp := f.info.TypeOf(e.Args[0])
			if sl, ok := under(sliceTyp).(*types.Slice); ok {
				if ct := f.hasConst(sl.Elem()); ct != nil {
					f.report(e.Pos(), "overwriting a whole %s would change its const fields", f.checker.str(ct))
				}
				if f.hasNewReq(sl.Elem()) && (len(ops) == 0 || ops[0] == "" || (!f.st.entails(eq("len("+ops[0]+")", zero)) && !f.st.entails(eq(ops[0], "nil")))) {
					f.madeZero(sl.Elem(), e.Pos())
				}
				if f.hasElemInvariants(sliceTyp) && (len(ops) == 0 || ops[0] == "" || (!f.st.entails(eq("len("+ops[0]+")", zero)) && !f.st.entails(eq(ops[0], "nil")))) {
					f.checkZeroElemInvariants(sliceTyp, e.Pos())
				}
			}
		}
	case "min", "max":
		if b, ok := under(f.info.TypeOf(e)).(*types.Basic); ok && b.Info()&types.IsInteger != 0 {
			id := f.fresh(e.Lparen, 0, src(e))
			f.recordKind(id, f.info.TypeOf(e))
			allNonNeg := len(ops) > 0
			for _, op := range ops {
				if op == "" {
					allNonNeg = false
					continue
				}
				if name == "max" {
					f.learn(le(op, id, 0))
				} else {
					f.learn(le(id, op, 0))
					if !f.st.entails(le(zero, op, 0)) {
						allNonNeg = false
					}
				}
			}
			if name == "min" && allNonNeg {
				f.learn(le(zero, id, 0))
			}
			return id
		}
	case "StringData", "SliceData":
		if name == "SliceData" && len(e.Args) >= 1 {
			if sliceTyp := f.info.TypeOf(e.Args[0]); f.hasElemInvariants(sliceTyp) {
				f.report(e.Pos(), "unsafe.SliceData on %s would expose a pointer that could break its element invariant", f.checker.str(sliceTyp))
			}
		}
		if len(ops) >= 1 && ops[0] != "" {
			id := f.fresh(e.Lparen, 0, src(e))
			f.dataOf[id] = ops[0]
			if name == "SliceData" {
				f.escapeFresh(ops[0])
				f.propagateTethers(id, ops[0])
			}
			return id
		}
	case "String", "Slice":
		if name == "String" && len(ops) >= 1 && ops[0] != "" {
			f.checkTetherEscape("unsafe.String("+src(e.Args[0])+")", ops[0], e.Pos())
		}
		safe := false
		if len(ops) >= 2 && ops[1] != "" {
			n := ops[1]
			if f.st.entails(eq(n, zero)) {
				safe = true
			} else if ops[0] != "" && f.st.entails(le(zero, n, 0)) {
				backing := f.dataOf[ops[0]]
				if backing == "" && len(f.dataOf) > 0 {
					th := f.st.theory()
					np := th.norm(ops[0])
					for k, v := range f.dataOf {
						if th.norm(k) == np {
							backing = v
							break
						}
					}
				}
				if backing != "" {
					if f.st.entails(le(n, "len("+backing+")", 0)) {
						safe = true
					} else if f.discoverMinLen {
						if d, okD := f.st.theory().dist(f.st.theory().norm(n), zero); okD && d >= 1 && d <= maxInferredMinLen {
							if slot, minVal, okNeed := f.resolveNeedLen(backing, d); okNeed {
								f.recordNeedMinLen(slot, minVal)
								safe = true
							}
						}
					}
				}
			}
		}
		if !safe {
			f.mayPanic(e.Pos(), name)
		}
		id := f.fresh(e.Lparen, 0, src(e))
		if len(ops) >= 2 && ops[1] != "" {
			f.learn(le("len("+id+")", ops[1], 0))
			f.learn(le(ops[1], "len("+id+")", 0))
		}
		if name == "Slice" && len(ops) >= 1 && ops[0] != "" {
			f.propagateTethers(id, ops[0])
		}
		return id
	case "cap", "print", "println", "recover", "real", "imag", "complex",
		"Sizeof", "Offsetof", "Alignof", "Add":
	case "new":
		id := f.fresh(e.Lparen, 0, src(e))
		f.learn(ne(id, "nil"))
		f.markFresh(id)
		if t := f.info.TypeOf(e.Args[0]); f.info.Types[e.Args[0]].IsType() {
			if st, ok := t.Underlying().(*types.Struct); ok {
				f.zeroConstFields(t, st, id, e.Pos())
			}
			f.made(t, id, e.Pos())
			if st, ok := t.Underlying().(*types.Struct); ok {
				f.checkZeroInvariants(t, e.Pos())
				f.fill(t, st, id, e.Pos(), true)
				f.fillNested(t, st, id, e.Pos())
			} else if arr, ok := t.Underlying().(*types.Array); ok && arr.Len() > 0 {
				f.madeZero(arr.Elem(), e.Pos())
			}
		} else {
			if len(ops) >= 1 {
				f.checkTetherEscape("new("+src(e.Args[0])+")", ops[0], e.Pos())
			}
			f.copied(e.Args[0], t)
			f.copiedExprDefs(e.Args[0], t)
			f.copiedExprConfined(e.Args[0], t)
		}
		return id
	case "make":
		limit := int64(1 << 20)
		var elem types.Type
		switch u := under(f.info.TypeOf(e)).(type) {
		case *types.Slice:
			elem = u.Elem()
		case *types.Chan:
			elem = u.Elem()
		}
		if elem != nil {
			if sz, ok := f.elemSizeof(elem); !ok {
				limit = 0
			} else if sz > 0 {
				const maxMakeBytes = 1 << 26
				if byBytes := maxMakeBytes / sz; byBytes < limit {
					limit = byBytes
				}
			}
		}
		maxMake := constTerm(constant.MakeInt64(limit))
		safe := true
		for i, a := range e.Args[1:] {
			v := f.info.Types[a].Value
			n, small := int64(0), false
			if v != nil {
				n, small = constant.Int64Val(constant.ToInt(v))
				small = small && n >= 0 && n <= limit
			}
			if !small {
				op := ""
				if i+1 < len(ops) {
					op = ops[i+1]
				}
				if op == "" || !f.st.entails(le(zero, op, 0)) || !f.st.entails(le(op, maxMake, 0)) {
					safe = false
					break
				}
			}
		}
		if safe && len(e.Args) == 3 {
			if len(ops) <= 2 || ops[1] == "" || ops[2] == "" || !f.st.entails(le(ops[1], ops[2], 0)) {
				safe = false
			}
		}
		if !safe {
			f.mayPanic(e.Pos(), "make with a variable size")
		}
		id := f.fresh(e.Lparen, 0, src(e))
		f.learn(ne(id, "nil"))
		switch under(f.info.TypeOf(e)).(type) {
		case *types.Slice, *types.Map:
			f.markFresh(id)
		}
		if sl, ok := under(f.info.TypeOf(e)).(*types.Slice); ok {
			if f.hasNewReq(sl.Elem()) {
				capArg := ""
				if len(ops) >= 3 {
					capArg = ops[2]
				} else if len(ops) >= 2 {
					capArg = ops[1]
				}
				if capArg == "" || !f.st.entails(eq(capArg, zero)) {
					f.madeZero(sl.Elem(), e.Pos())
				}
			}
			if f.hasElemInvariants(f.info.TypeOf(e)) {
				if len(ops) <= 1 || ops[1] == "" || !f.st.entails(eq(ops[1], zero)) {
					f.checkZeroElemInvariants(f.info.TypeOf(e), e.Pos())
				}
			}
			if len(ops) > 1 && ops[1] != "" {
				f.learn(le("len("+id+")", ops[1], 0))
				f.learn(le(ops[1], "len("+id+")", 0))
			}
		}
		return id
	case "close":
		if len(e.Args) >= 1 {
			if t := f.info.TypeOf(e.Args[0]); t != nil {
				if op := f.op(t, "close"); op != nil && op.Never {
					f.report(e.Pos(), "a %s must never be closed", f.checker.str(t))
					return ""
				}
			}
		}
		f.mayPanic(e.Pos(), name)
	case "delete":
		if len(e.Args) >= 1 && len(ops) >= 1 && ops[0] != "" {
			f.checkTetherAccess(e.Args[0], ops[0], e.Pos(), true)
		}
		if m, ok := under(f.info.TypeOf(e.Args[0])).(*types.Map); !ok || !hashable(m.Key()) {
			f.mayPanic(e.Pos(), "hashing an interface key")
		} else if len(e.Args) >= 2 {
			var op term
			if len(ops) >= 2 {
				op = ops[1]
			}
			f.implicitNew(e.Args[1], m.Key(), op)
		}
	case "panic":
		if len(e.Args) >= 1 && len(ops) >= 1 && ops[0] != "" {
			f.checkTetherEscape("panicking with "+src(e.Args[0]), ops[0], e.Pos())
		}
		f.mayPanic(e.Pos(), "this call to panic")
	default:
		f.mayPanic(e.Pos(), name)
	}
	return ""
}

// litContract compiles the contract directives attached to a function literal.
func (f *fn) litContract(lit *ast.FuncLit, forGo bool) *Contract {
	ds := f.litDirs[lit]
	if len(ds) == 0 {
		return nil
	}
	sig := f.info.TypeOf(lit).(*types.Signature)
	resPrefix := "r"
	if forGo {
		resPrefix = ""
	}
	in := sigLookup(sig, "p", resPrefix)
	ct := new(Contract)
	for _, d := range ds {
		if forGo && d.verb != "requires" && d.verb != "nopanic" {
			f.report(d.pos, "a goroutine can only use //pact:requires or //pact:nopanic")
			continue
		}
		if d.verb == "free" || d.verb == "pure" {
			f.report(d.pos, "//pact:%s can't be used on a function literal", d.verb)
			continue
		}
		trusts := d.verb != "requires" && d.verb != "fn"
		if d.assume && !trusts {
			f.report(d.pos, "%s is a demand on callers, so there is nothing to assume", d.verb)
			continue
		}
		outer := f.compiler(d.pos)
		k := &compiler{c: f.checker, pos: d.pos, lookup: func(name string) (symbol, error) {
			m, ok, err := in(name)
			if err != nil {
				return symbol{}, err
			}
			if ok {
				if !m.explicit {
					if _, outerErr := outer.lookup(name); outerErr == nil {
						return symbol{}, ambiguousError(name + " is ambiguous: matches both " + name + " and " + m.desc)
					}
				}
				return m.sym, nil
			}
			if !forGo {
				if scope := f.pass.Pkg.Scope().Innermost(d.pos); scope != nil {
					if _, obj := scope.LookupParent(name, d.pos); obj != nil {
						if v, ok := obj.(*types.Var); ok && f.assigned[v] {
							return symbol{}, errText(name + " is reassigned, so it can't be named in a closure contract")
						}
					}
				}
			}
			return outer.lookup(name)
		}, addr: outer.addr}
		one := new(Contract)
		if err := k.clause(one, d.verb, d.text, d.assume, sig); err != nil {
			f.report(d.pos, "%v", err)
			continue
		}
		if len(one.Fns) > 0 && ct.fn(one.Fns[0].Param) != nil {
			have := ct.fn(one.Fns[0].Param)
			have.Clauses = append(have.Clauses, one.Fns[0].C[0].Clauses...)
		} else {
			ct.Fns = append(ct.Fns, one.Fns...)
		}
		ct.Clauses = append(ct.Clauses, one.Clauses...)
	}
	return ct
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
					if e.Ellipsis.IsValid() {
						to = sig.Params().At(n - 1).Type()
					} else if s, ok := under(sig.Params().At(n - 1).Type()).(*types.Slice); ok {
						to = s.Elem()
					}
				} else if i < n {
					to = sig.Params().At(i).Type()
				}
			}
			op := f.named(f.coerce(f.expr(a), a, to), a, i)
			f.checkTetherEscape("passing "+src(a)+" to a goroutine", op, a.Pos())
			ops = append(ops, op)
		}
		f.checkClosureCaptureConfined(lit, true)
		ct := f.litContract(lit, true)
		var given []Assert
		if ct != nil {
			b := binding{}
			for i, t := range ops[1:] {
				b = append(b, [2]string{ph("p", i), t})
			}
			rest := &Contract{}
			for _, cl := range ct.Clauses {
				if cl.Verb == "nopanic" {
					rest.Clauses = append(rest.Clauses, cl)
					continue
				}
				var as []Assert
				for _, a := range cl.A {
					as = append(as, f.stands(b.assert(a))...)
				}
				if len(cl.If) > 0 {
					conds := b.atoms(cl.If)
					skip := false
					for _, c := range conds {
						if f.entails(c.not()) {
							skip = true
							break
						}
					}
					if !skip {
						st := f.st
						f.st = st.clone()
						for _, c := range conds {
							f.learn(c)
						}
						if !f.st.dead() {
							var parts []string
							for _, c := range conds {
								parts = append(parts, showAtom(c, f.describe))
							}
							who := "when " + strings.Join(parts, " && ") + ", this goroutine requires"
							for _, a := range as {
								f.take(a, e.Pos(), who)
							}
						}
						f.st = st
					}
					rest.Clauses = append(rest.Clauses, cl)
					continue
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
			ct = rest
		}
		if !f.probe {
			f.closure(lit, ct, given, ops[1:], "this goroutine")
		}
		return
	}
	ops := f.prepare(e)
	for i, op := range ops {
		if op == "" {
			continue
		}
		label := "passing " + f.describe(op) + " to a goroutine"
		pos := e.Pos()
		if i > 0 && i-1 < len(e.Args) {
			label = "passing " + src(e.Args[i-1]) + " to a goroutine"
			pos = e.Args[i-1].Pos()
		}
		f.checkTetherEscape(label, op, pos)
	}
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
				} else if lc := f.localFnContract(v); lc != nil {
					ct = lc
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
	sig, _ := under(f.info.TypeOf(e.Fun)).(*types.Signature)
	for i, t := range f.variadicOps(e, sig, ops)[1:] {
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
			case "clears":
				f.clearTok(a)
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
