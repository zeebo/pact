package check

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"github.com/zeebo/pact/internal/events"
)

func (f *fn) evCall(bs *evBlockState, ei int, ev events.Event) {
	pos := ev.Pos
	if !pos.IsValid() {
		pos = bs.eg.fn.Pos
	}

	// Evaluate receiver, callee, and argument terms.
	var recvID events.ValID
	var calleeID events.ValID
	var argIDs []events.ValID
	for _, op := range ev.Ops {
		switch op.Role {
		case events.RoleRecv:
			recvID = op.Val
		case events.RoleCallee:
			calleeID = op.Val
		case events.RoleArg:
			for len(argIDs) <= op.Index {
				argIDs = append(argIDs, 0)
			}
			argIDs[op.Index] = op.Val
		}
	}

	ops := make([]term, 1+len(argIDs))
	if recvID != 0 {
		ops[0] = f.evValTerm(bs, recvID)
	}
	for i, aid := range argIDs {
		ops[i+1] = f.evValTerm(bs, aid)
	}
	fnTerm := ""
	fnNonNil := false
	if calleeID != 0 {
		fnTerm = f.evValTerm(bs, calleeID)
		if fnTerm != "" {
			fnNonNil = f.st.entails(ne(fnTerm, "nil"))
		}
	}

	switch ev.Sub {
	case events.CallDefer:
		f.evCheckConstCallWrite(bs, ev, pos)
		noRec := false
		if fnTerm != "" {
			if u, ok := f.st.find(mkTok(noRecoverTok, []term{fnTerm})); ok && f.st.toks[u].certain() {
				noRec = true
			}
		}
		d := deferred{
			evFn:     bs.eg.fn,
			evBlk:    bs.blk.Index,
			evIdx:    ei,
			evPos:    pos,
			args:     strings.Join(ops, "\x00"),
			noRec:    noRec,
			nonNilFn: fnNonNil,
		}
		lvl := len(f.frames) - 1
		dsite := d.site()
		merged := false
		for i := range f.st.defers[lvl] {
			if f.st.defers[lvl][i].site() == dsite && f.st.defers[lvl][i].multi {
				f.st.defers[lvl][i].noRec = f.st.defers[lvl][i].noRec && d.noRec
				if f.st.defers[lvl][i].args != d.args {
					oldArgs := strings.Split(f.st.defers[lvl][i].args, "\x00")
					newArgs := strings.Split(d.args, "\x00")
					for k := range oldArgs {
						if k < len(newArgs) && oldArgs[k] == newArgs[k] {
							continue
						}
						if len(f.st.tethersOf(oldArgs[k])) > 0 {
							continue
						}
						if k < len(newArgs) && len(f.st.tethersOf(newArgs[k])) > 0 {
							oldArgs[k] = newArgs[k]
							continue
						}
						oldArgs[k] = "‹old?›"
					}
					f.st.defers[lvl][i].args = strings.Join(oldArgs, "\x00")
				}
				merged = true
				break
			}
		}
		if !merged {
			f.st.defers[lvl] = append(f.st.defers[lvl], d)
		}
		return

	case events.CallGo:
		f.evCheckConstCallWrite(bs, ev, pos)
		f.evGoCall(bs, ev, ops, recvID, calleeID, argIDs, pos)
		return
	}

	// CallDirect
	if ev.CallKind == events.CallBuiltin {
		res := f.evBuiltin(bs, ev, argIDs, ops[1:], pos)
		if ev.Result != 0 && res != "" {
			f.evSetVal(bs, ev.Result, res)
		}
		return
	}

	if anon := evDirectLitTarget(bs.eg.fn, ev); anon != nil {
		if len(f.evLitDirs[anon.Pos]) > 0 {
			f.report(anon.Pos, "a contract on a function literal is only understood on a variable declaration or in a go statement")
		}
		outs := f.evInline(anon, ops[1:], pos)
		f.evStoreCallResult(bs, ev, outs)
		return
	}

	// Check range-over-func call (`for ... := range fn`) when permits are held or in nopanic functions.
	for _, aid := range argIDs {
		if av := bs.eg.fn.ValOf(aid); av != nil && av.Kind == events.ValLocal && av.DefBlock >= 0 {
			if isRangeFuncClosure(bs.eg.fn, bs.eg.fn.Blocks[av.DefBlock].Events[av.DefEvent]) {
				f.mayPanic(pos, "ranging over a function")
				if f.holdsAny() {
					f.report(pos, "ranging over a function isn't supported while permits are held")
				}
				break
			}
		}
	}

	outs := f.evPerformCall(bs, bs.eg.fn, ev, ops, fnTerm, fnNonNil, "call")
	f.evStoreCallResult(bs, ev, outs)
}

func (f *fn) evStoreCallResult(bs *evBlockState, ev events.Event, outs []term) {
	if ev.Result == 0 {
		return
	}
	resTy := f.evValType(bs, ev.Result)
	if tup, ok := resTy.(*types.Tuple); ok {
		for len(outs) < tup.Len() {
			outs = append(outs, f.evFresh(bs.eg.fn, ev.Result, len(outs), ""))
		}
		f.evSetTuple(bs, ev.Result, outs)
		return
	}
	if len(outs) > 0 && outs[0] != "" {
		f.evSetVal(bs, ev.Result, outs[0])
	} else {
		f.evSetVal(bs, ev.Result, f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source))
	}
}

func (f *fn) evBuiltin(bs *evBlockState, ev events.Event, argIDs []events.ValID, args []term, pos token.Pos) term {
	switch ev.Builtin {
	case "len":
		if len(args) >= 1 && args[0] != "" {
			if len(argIDs) >= 1 {
				if ty := f.evValType(bs, argIDs[0]); ty != nil {
					if _, isMap := under(ty).(*types.Map); isMap {
						f.evCheckTetherAccess(f.evValLabel(bs, argIDs[0]), args[0], pos, false)
					}
					if arr, ok := under(ty).(*types.Array); ok {
						return constTerm(constant.MakeInt64(arr.Len()))
					}
					if p, ok := under(ty).(*types.Pointer); ok {
						if arr, ok := under(p.Elem()).(*types.Array); ok {
							return constTerm(constant.MakeInt64(arr.Len()))
						}
					}
				}
			}
			t := "len(" + args[0] + ")"
			f.learn(le(zero, t, 0))
			return t
		}
		id := f.fresh(pos, 0, "len")
		f.learn(le(zero, id, 0))
		return id

	case "cap":
		if len(args) >= 1 && args[0] != "" {
			if len(argIDs) >= 1 {
				if ty := f.evValType(bs, argIDs[0]); ty != nil {
					if arr, ok := under(ty).(*types.Array); ok {
						return constTerm(constant.MakeInt64(arr.Len()))
					}
				}
			}
			t := "cap(" + args[0] + ")"
			f.learn(le(zero, t, 0))
			f.learn(le("len("+args[0]+")", t, 0))
			return t
		}
		id := f.fresh(pos, 0, "cap")
		f.learn(le(zero, id, 0))
		return id

	case "append":
		var elem types.Type
		resTy := f.evValType(bs, ev.Result)
		if resTy != nil {
			if sl, ok := under(resTy).(*types.Slice); ok {
				elem = sl.Elem()
			}
		}
		if len(args) >= 1 && args[0] != "" {
			f.evCheckTetherAccess(f.evValLabel(bs, argIDs[0]), args[0], pos, true)
		}
		isNilBase := len(args) >= 1 && (args[0] == "nil" || (args[0] != "" && f.st.entails(eq(args[0], "nil"))))
		isNilAdd := len(args) < 2 || args[1] == "nil" || (args[1] != "" && f.st.entails(eq(args[1], "nil")))
		if elem != nil {
			if ct := f.hasConst(elem); ct != nil && !isNilAdd && !isNilBase {
				safeAppend := f.getSliceSafety().safeAppendCalls[ev.Pos]
				if !safeAppend {
					f.report(pos, "appending could overwrite a whole %s in its backing array and change its const fields", f.checker.str(ct))
				}
			}
			if !isNilAdd {
				if nc := f.hasNoCopy(elem); nc != nil {
					f.report(pos, "a %s must never be copied", f.checker.str(nc))
				}
				f.copiedDefs(pos, elem)
				f.copiedConfined(pos, elem)
			}
		}
		if resTy != nil && f.hasElemInvariants(resTy) && len(argIDs) >= 2 {
			if elems, ok := evVarArgsElems(bs, argIDs[1]); ok {
				for _, eid := range elems {
					f.checkElemInvariants(typeKey(resTy), f.evValTerm(bs, eid), pos, f.checker.str(resTy))
				}
			} else if args[1] != "nil" && !(args[1] != "" && f.st.entails(eq(args[1], "nil"))) {
				srcID := argIDs[1]
				if sv := bs.eg.fn.ValOf(srcID); sv != nil && sv.Kind == events.ValLocal && sv.DefBlock >= 0 {
					sdef := bs.eg.fn.Blocks[sv.DefBlock].Events[sv.DefEvent]
					if sdef.Kind == events.Convert && sdef.Sub == events.ConvName {
						srcID = sdef.OpByRole(events.RoleBase)
					}
				}
				if srcTy := f.evValType(bs, srcID); srcTy != nil && typeKey(srcTy) != typeKey(resTy) {
					f.report(pos, "appending %s to %s would bypass the element invariant", f.checker.str(srcTy), f.checker.str(resTy))
				}
			}
		}
		if len(args) >= 1 && len(argIDs) >= 2 {
			if elemThs := f.fieldElemTethers(args[0]); len(elemThs) > 0 {
				dstLbl := f.evValLabel(bs, argIDs[0])
				if elems, ok := evVarArgsElems(bs, argIDs[1]); ok {
					for _, th := range elemThs {
						for _, eid := range elems {
							f.checkFieldElemInvariants(th.field, th.owner, f.evValTerm(bs, eid), pos, dstLbl)
						}
					}
				} else if !isNilAdd {
					srcLbl := f.evValLabel(bs, argIDs[1])
					for _, th := range elemThs {
						matched := false
						for _, sth := range f.fieldElemTethers(args[1]) {
							if sth.field == th.field && f.fieldCollOwnerMatches(th.field, sth.owner, th.owner) {
								matched = true
								break
							}
						}
						if !matched {
							if fm, _, ok := f.freshCollOf(args[1]); ok && !fm.tainted && fm.kind == "sliceLit" {
								for _, e := range fm.elems {
									f.checkFieldElemInvariants(th.field, th.owner, e, pos, dstLbl)
								}
								if fm.hasZero {
									f.checkFieldZeroElemInvariants(th.field, th.owner, elem, pos, dstLbl)
								}
								matched = true
							}
						}
						if !matched {
							f.report(pos, "appending %s to %s would bypass the element invariant on %s", srcLbl, dstLbl, f.fieldInvLabel(th.field))
						}
					}
				}
			}
		}
		id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
		if len(args) >= 1 && args[0] != "" {
			if len(f.st.tethersOf(args[0])) > 0 {
				f.propagateTethers(id, args[0])
			} else if isNilBase {
				f.markFresh(id)
				if len(argIDs) >= 2 {
					if elems, ok := evVarArgsElems(bs, argIDs[1]); ok {
						et := make([]term, len(elems))
						for i, eid := range elems {
							et[i] = f.evValTerm(bs, eid)
						}
						f.recordFreshColl(id, &freshCollMeta{kind: "sliceLit", elems: et})
					} else if isNilAdd {
						f.recordFreshColl(id, &freshCollMeta{kind: "sliceLit"})
					}
				}
			} else if alloc, ok := f.st.freshOf(args[0]); ok {
				f.propagateFresh(id, args[0])
				if fm := f.st.freshColls[alloc]; fm != nil && !fm.tainted {
					if len(argIDs) >= 2 {
						if elems, ok := evVarArgsElems(bs, argIDs[1]); ok {
							if fm.kind == "makeSlice" && f.st.entails(eq("len("+args[0]+")", zero)) {
								fm.kind = "sliceLit"
							}
							if fm.kind == "sliceLit" {
								for _, eid := range elems {
									fm.elems = append(fm.elems, f.evValTerm(bs, eid))
								}
							} else {
								fm.tainted = true
							}
						} else if !isNilAdd {
							fm.tainted = true
						}
					}
				}
			}
			if len(argIDs) >= 2 {
				if elems, ok := evVarArgsElems(bs, argIDs[1]); ok {
					k := int64(len(elems))
					if isNilBase {
						f.learn(eq("len("+id+")", intTerm(k)))
					} else {
						f.learn(le("len("+args[0]+")", "len("+id+")", -k))
						f.learn(le("len("+id+")", "len("+args[0]+")", k))
					}
				} else {
					f.learn(le("len("+args[0]+")", "len("+id+")", 0))
				}
			} else {
				f.learn(le("len("+args[0]+")", "len("+id+")", 0))
			}
		}
		f.learn(le(zero, "len("+id+")", 0))
		return id

	case "copy":
		if len(args) >= 1 && args[0] != "" {
			f.evCheckTetherAccess(f.evValLabel(bs, argIDs[0]), args[0], pos, true)
		}
		if len(args) >= 2 && args[1] != "" {
			f.evCheckTetherAccess(f.evValLabel(bs, argIDs[1]), args[1], pos, false)
		}
		if len(args) >= 2 && args[0] != "" {
			isNilSrc := args[1] == "nil" || (args[1] != "" && f.st.entails(eq(args[1], "nil")))
			if !isNilSrc {
				if elemThs := f.fieldElemTethers(args[0]); len(elemThs) > 0 {
					dstLbl := f.evValLabel(bs, argIDs[0])
					srcLbl := f.evValLabel(bs, argIDs[1])
					var elemTy types.Type
					if dt := f.evValType(bs, argIDs[0]); dt != nil {
						if sl, ok := under(dt).(*types.Slice); ok {
							elemTy = sl.Elem()
						}
					}
					for _, th := range elemThs {
						matched := false
						for _, sth := range f.fieldElemTethers(args[1]) {
							if sth.field == th.field && f.fieldCollOwnerMatches(th.field, sth.owner, th.owner) {
								matched = true
								break
							}
						}
						if !matched {
							if fm, _, ok := f.freshCollOf(args[1]); ok && !fm.tainted && fm.kind == "sliceLit" {
								for _, e := range fm.elems {
									f.checkFieldElemInvariants(th.field, th.owner, e, pos, dstLbl)
								}
								if fm.hasZero {
									f.checkFieldZeroElemInvariants(th.field, th.owner, elemTy, pos, dstLbl)
								}
								matched = true
							}
						}
						if !matched {
							f.report(pos, "copying %s into %s would bypass the element invariant on %s", srcLbl, dstLbl, f.fieldInvLabel(th.field))
						}
					}
				}
				if fm, _, ok := f.freshCollOf(args[0]); ok {
					fm.tainted = true
				}
			}
		}
		if len(argIDs) >= 1 {
			dstID := argIDs[0]
			if dv := bs.eg.fn.ValOf(dstID); dv != nil && dv.Kind == events.ValLocal && dv.DefBlock >= 0 {
				ddef := bs.eg.fn.Blocks[dv.DefBlock].Events[dv.DefEvent]
				if ddef.Kind == events.Convert && ddef.Sub == events.ConvName {
					dstID = ddef.OpByRole(events.RoleBase)
				}
			}
			if dstTy := f.evValType(bs, dstID); dstTy != nil {
				if f.hasElemInvariants(dstTy) && len(argIDs) >= 2 {
					srcID := argIDs[1]
					if sv := bs.eg.fn.ValOf(srcID); sv != nil && sv.Kind == events.ValLocal && sv.DefBlock >= 0 {
						sdef := bs.eg.fn.Blocks[sv.DefBlock].Events[sv.DefEvent]
						if sdef.Kind == events.Convert && sdef.Sub == events.ConvName {
							srcID = sdef.OpByRole(events.RoleBase)
						}
					}
					if srcTy := f.evValType(bs, srcID); srcTy != nil && typeKey(srcTy) != typeKey(dstTy) {
						f.report(pos, "copying %s into %s would bypass the element invariant", f.checker.str(srcTy), f.checker.str(dstTy))
					}
				}
				if sl, ok := under(dstTy).(*types.Slice); ok {
					if ct := f.hasConst(sl.Elem()); ct != nil && !f.getSliceSafety().safeCopyCalls[ev.Pos] {
						f.report(pos, "overwriting a whole %s would change its const fields", f.checker.str(ct))
					}
					if nc := f.hasNoCopy(sl.Elem()); nc != nil {
						f.report(pos, "a %s must never be copied", f.checker.str(nc))
					}
					f.copiedDefs(pos, sl.Elem())
					f.copiedConfined(pos, sl.Elem())
				}
			}
		}
		id := f.fresh(pos, 0, "copy")
		f.learn(le(zero, id, 0))
		return id

	case "delete":
		if len(args) >= 1 && args[0] != "" {
			f.evCheckTetherAccess(f.evValLabel(bs, argIDs[0]), args[0], pos, true)
		}
		if len(argIDs) >= 1 {
			if ty := f.evValType(bs, argIDs[0]); ty != nil {
				if m, ok := under(ty).(*types.Map); !ok || !hashable(m.Key()) {
					f.mayPanic(pos, "hashing an interface key")
				}
			}
		}
		return ""

	case "clear":
		if len(args) >= 1 && args[0] != "" {
			f.evCheckTetherAccess(f.evValLabel(bs, argIDs[0]), args[0], pos, true)
		}
		if len(argIDs) >= 1 {
			isEmpty := len(args) >= 1 && (args[0] == "nil" || (args[0] != "" && (f.st.entails(eq(args[0], "nil")) || f.st.entails(eq("len("+args[0]+")", zero)))))
			if ty := f.evValType(bs, argIDs[0]); ty != nil {
				if sl, ok := under(ty).(*types.Slice); ok && !isEmpty {
					if ct := f.hasConst(sl.Elem()); ct != nil {
						f.report(pos, "overwriting a whole %s would change its const fields", f.checker.str(ct))
					}
					f.madeZero(sl.Elem(), pos)
					f.checkZeroInvariants(sl.Elem(), pos)
					f.checkZeroElemInvariants(ty, pos)
					if len(args) >= 1 {
						for _, th := range f.fieldElemTethers(args[0]) {
							f.checkFieldZeroElemInvariants(th.field, th.owner, sl.Elem(), pos, f.evValLabel(bs, argIDs[0]))
						}
						if fm, _, ok := f.freshCollOf(args[0]); ok {
							fm.hasZero = true
						}
					}
				} else if _, ok := under(ty).(*types.Map); ok && len(args) >= 1 {
					if fm, _, ok := f.freshCollOf(args[0]); ok && fm.kind == "makeMap" {
						fm.keys = nil
						fm.elems = nil
						fm.tainted = false
					}
				}
			}
		}
		return ""

	case "close":
		if len(argIDs) >= 1 {
			if chTy := f.evValType(bs, argIDs[0]); chTy != nil {
				if op := f.op(chTy, "close"); op != nil && op.Never {
					f.report(pos, "a %s must never be closed", f.checker.str(chTy))
					return ""
				}
			}
			f.mayPanic(pos, "close")
		}
		return ""

	case "recover":
		return f.fresh(pos, 0, "recover")

	case "min", "max":
		resTy := f.evValType(bs, ev.Result)
		id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Builtin)
		f.recordKind(id, resTy)
		f.learnTypeBounds(id, resTy)
		if resTy != nil {
			if b, ok := under(resTy).(*types.Basic); ok && b.Info()&types.IsInteger != 0 {
				allNonNeg := len(args) > 0
				for _, op := range args {
					if op == "" {
						allNonNeg = false
						continue
					}
					if ev.Builtin == "max" {
						f.learn(le(op, id, 0))
					} else {
						f.learn(le(id, op, 0))
						if !f.st.entails(le(zero, op, 0)) {
							allNonNeg = false
						}
					}
				}
				if ev.Builtin == "min" && allNonNeg {
					f.learn(le(zero, id, 0))
				}
			}
		}
		return id

	case "SliceData", "unsafe.SliceData", "StringData", "unsafe.StringData":
		isSliceData := ev.Builtin == "SliceData" || ev.Builtin == "unsafe.SliceData"
		if isSliceData && len(argIDs) >= 1 {
			srcID := argIDs[0]
			if sv := bs.eg.fn.ValOf(srcID); sv != nil && sv.Kind == events.ValLocal && sv.DefBlock >= 0 {
				sdef := bs.eg.fn.Blocks[sv.DefBlock].Events[sv.DefEvent]
				if sdef.Kind == events.Convert && sdef.Sub == events.ConvName {
					srcID = sdef.OpByRole(events.RoleBase)
				}
			}
			if sliceTyp := f.evValType(bs, srcID); sliceTyp != nil && f.hasElemInvariants(sliceTyp) {
				f.report(pos, "unsafe.SliceData on %s would expose a pointer that could break its element invariant", f.checker.str(sliceTyp))
			}
		}
		id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
		if len(args) >= 1 && args[0] != "" {
			f.dataOf[id] = args[0]
			if isSliceData {
				f.escapeFresh(args[0])
				f.propagateTethers(id, args[0])
			}
		}
		return id

	case "Slice", "unsafe.Slice", "String", "unsafe.String":
		isString := ev.Builtin == "String" || ev.Builtin == "unsafe.String"
		if isString && len(args) >= 1 && args[0] != "" {
			f.checkTetherEscape("unsafe.String("+f.evValLabel(bs, argIDs[0])+")", args[0], pos)
		}
		id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
		safe := false
		if len(args) >= 2 && args[1] != "" {
			n := args[1]
			if f.st.entails(eq(n, zero)) {
				safe = true
			} else if args[0] != "" && f.st.entails(le(zero, n, 0)) {
				backing := f.dataOf[args[0]]
				if backing == "" && len(f.dataOf) > 0 {
					th := f.st.theory()
					np := th.norm(args[0])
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
			f.learn(le(zero, n, 0))
			f.learn(le("len("+id+")", n, 0))
			f.learn(le(n, "len("+id+")", 0))
		}
		if !safe {
			bname := ev.Builtin
			if idx := strings.LastIndex(bname, "."); idx >= 0 {
				bname = bname[idx+1:]
			}
			f.mayPanic(pos, bname)
		}
		if len(args) >= 1 && args[0] != "" && !isString {
			f.propagateTethers(id, args[0])
		}
		return id

	case "Add", "unsafe.Add":
		id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
		if len(args) >= 1 && args[0] != "" {
			f.propagateTethers(id, args[0])
		}
		return id
	}
	if ev.Result != 0 {
		return f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
	}
	return ""
}

func (f *fn) evCallLabel(bs *evBlockState, ef *events.Func, ev events.Event, fun *types.Func, ops []term) string {
	var recvID events.ValID
	for _, op := range ev.Ops {
		if op.Role == events.RoleRecv {
			recvID = op.Val
			break
		}
	}
	fnName := ""
	if fun != nil {
		fnName = fun.Name()
	} else if ev.Func != nil && ev.Func.Name != "" {
		fnName = ev.Func.Name
	}
	if recvID != 0 && fnName != "" {
		if ev.Func != nil && (ev.Func.Kind == events.FuncThunk || ev.Func.Kind == events.FuncWrapper) {
			if rv := ef.ValOf(recvID); rv != nil && rv.Type != nil {
				return f.checker.str(rv.Type) + "." + fnName
			}
		}
		rLabel := ""
		if bs != nil {
			if m, ok := f.evAddrMetaOf(bs, recvID); ok && m.label != "" {
				rLabel = m.label
			} else if m, ok := f.evFieldOf(bs, recvID); ok && m.label != "" {
				rLabel = m.label
			} else {
				rLabel = f.evValLabel(bs, recvID)
			}
		} else if len(ops) > 0 && ops[0] != "" {
			rLabel = f.describe(ops[0])
		}
		if rLabel != "" && rLabel != "this value" && rLabel != "?" && rLabel != "…" {
			return rLabel + "." + fnName
		}
		return fnName
	}
	if fun != nil {
		base := fun.Name()
		if fun.Pkg() != nil && fun.Pkg() != f.pkg {
			base = fun.Pkg().Name() + "." + base
		}
		if ev.Func != nil && len(ev.Func.TypeArgs) > 0 && ev.Source != "" {
			calleeSrc := ev.Source
			if i := strings.IndexByte(calleeSrc, '('); i >= 0 {
				calleeSrc = calleeSrc[:i]
			}
			if strings.Contains(calleeSrc, "[") {
				args := make([]string, len(ev.Func.TypeArgs))
				for i, ta := range ev.Func.TypeArgs {
					args[i] = f.checker.str(ta)
				}
				base += "[" + strings.Join(args, ", ") + "]"
			}
		}
		return base
	}
	if cid := ev.OpByRole(events.RoleCallee); cid != 0 {
		if bs != nil {
			if cl := f.evValLabel(bs, cid); cl != "" && cl != "this value" {
				return cl
			}
		} else if cl := evStaticValLabel(ef, cid); cl != "" {
			return cl
		}
	}
	if ev.Source != "" {
		if i := strings.IndexByte(ev.Source, '('); i > 0 {
			return ev.Source[:i]
		}
		return ev.Source
	}
	if fnName != "" {
		return fnName
	}
	return "call"
}

func evFieldKeys(ef *events.Func, id events.ValID) (baseKey, fieldKey, structKey string) {
	v := ef.ValOf(id)
	if v == nil || v.Kind != events.ValLocal || v.DefBlock < 0 {
		if v != nil && v.Type != nil {
			bt := v.Type
			if p, ok := under(bt).(*types.Pointer); ok {
				bt = p.Elem()
			}
			sk := typeKey(bt)
			return sk, "", sk
		}
		return "", "", ""
	}
	def := ef.Blocks[v.DefBlock].Events[v.DefEvent]
	if def.Kind == events.Load && def.Sub == events.LoadMem {
		return evFieldKeys(ef, def.OpByRole(events.RoleAddr))
	}
	if def.Kind == events.Addr && def.Sub == events.AddrField && def.Field != nil {
		baseID := def.OpByRole(events.RoleBase)
		_, _, parentSK := evFieldKeys(ef, baseID)
		if parentSK == "" {
			if bv := ef.ValOf(baseID); bv != nil && bv.Type != nil {
				bt := bv.Type
				if p, ok := under(bt).(*types.Pointer); ok {
					bt = p.Elem()
				}
				parentSK = typeKey(bt)
			}
		}
		fk := fieldKeyOf(parentSK, def.Field)
		sk := fieldTypeKey(parentSK, def.Field)
		return parentSK, fk, sk
	}
	if v.Type != nil {
		bt := v.Type
		if p, ok := under(bt).(*types.Pointer); ok {
			bt = p.Elem()
		}
		sk := typeKey(bt)
		return sk, "", sk
	}
	return "", "", ""
}

func (f *fn) evPlaces(bs *evBlockState, ef *events.Func, ev events.Event, pre string) map[string][]placeCand {
	out := map[string][]placeCand{}
	if len(f.defs) == 0 || ef == nil {
		return out
	}
	candsFor := func(id events.ValID) []placeCand {
		var cands []placeCand
		tail := ""
		cur := id
		for depth := 0; depth < 8 && cur != 0; depth++ {
			v := ef.ValOf(cur)
			if v == nil || v.Kind != events.ValLocal || v.DefBlock < 0 {
				break
			}
			def := ef.Blocks[v.DefBlock].Events[v.DefEvent]
			switch def.Kind {
			case events.Load:
				if def.Sub == events.LoadMem {
					cur = def.OpByRole(events.RoleAddr)
					continue
				}
			case events.Box:
				cur = def.OpByRole(events.RoleBase)
				continue
			case events.Addr:
				if def.Sub == events.AddrField && def.Field != nil {
					baseID := def.OpByRole(events.RoleBase)
					fk := ""
					if bs != nil {
						if m, ok := f.evAddrMetaOf(bs, cur); ok && m.fieldKey != "" {
							fk = m.fieldKey
						}
					}
					if fk == "" {
						_, fk, _ = evFieldKeys(ef, cur)
					}
					if fk != "" {
						cands = append(cands, placeCand{key: fk, tail: tail})
					}
					tail = "." + def.Field.Name() + tail
					cur = baseID
					continue
				}
			}
			break
		}
		return cands
	}
	for _, op := range ev.Ops {
		switch op.Role {
		case events.RoleRecv:
			if cs := candsFor(op.Val); len(cs) > 0 {
				out[recvPH] = cs
			}
		case events.RoleArg:
			if cs := candsFor(op.Val); len(cs) > 0 {
				out[ph(pre, op.Index)] = cs
				if op.Index == 0 && ev.Func != nil && (ev.Func.Kind == events.FuncThunk || ev.Func.Kind == events.FuncWrapper) {
					out[recvPH] = cs
				}
			}
		}
	}
	return out
}

func (f *fn) evLine(pos token.Pos, cl Clause, b binding, places map[string][]placeCand) (out []Assert) {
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
				f.report(pos, "can't tell which %s this is; put what it belongs to in a local variable first", a.Place[strings.LastIndex(a.Place, ".")+1:])
			}
			return nil
		}
		out = append(out, as...)
	}
	return out
}

func (f *fn) evDemand(pos token.Pos, ct *Contract, b binding, places map[string][]placeCand, name string) (lent []tok) {
	if ct == nil {
		return nil
	}
	var reads []Assert
	for _, cl := range ct.Clauses {
		if cl.Verb != "borrows" {
			continue
		}
		for _, a := range f.evLine(pos, cl, b, places) {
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
		as := f.evLine(pos, cl, b, places)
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

func (f *fn) evFunctionArgs(bs *evBlockState, ef *events.Func, ev events.Event, ct *Contract, b binding, name string, pos token.Pos) {
	if ct == nil || len(ct.Fns) == 0 {
		return
	}
	argOp := func(idx int) events.ValID {
		for _, op := range ev.Ops {
			if op.Role == events.RoleArg && op.Index == idx {
				return op.Val
			}
		}
		return 0
	}
	for _, spec := range ct.Fns {
		aid := argOp(spec.Param)
		if aid == 0 {
			continue
		}
		av := ef.ValOf(aid)
		var argSig *types.Signature
		if av != nil && av.Type != nil {
			argSig, _ = under(av.Type).(*types.Signature)
		}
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

		// Case 1: function literal / declared func / method value via Closure or ValFunc.
		if av != nil && av.Kind == events.ValFunc && av.Func != nil {
			fn := av.Func.Target
			if fn == nil {
				fn = av.Func.Obj
			}
			if fn != nil {
				if why := f.refines(f.checker.effectiveContract(fn), &want); why != "" {
					f.report(pos, "%s can't be passed to %s: it %s", fn.Name(), name, why)
				}
				continue
			}
		}
		if av != nil && av.Kind == events.ValLocal && av.DefBlock >= 0 {
			def := ef.Blocks[av.DefBlock].Events[av.DefEvent]
			if def.Kind == events.Closure && def.Func != nil {
				switch def.Func.Kind {
				case events.FuncLiteral:
					if anon := def.Func.Anon; anon != nil {
						if len(f.evLitDirs[anon.Pos]) > 0 {
							f.report(anon.Pos, "a contract on a function literal is only understood on a variable declaration or in a go statement")
						}
						for _, cop := range def.Ops {
							if cop.Role == events.RoleBind && bs != nil {
								if tv := bs.eg.slotVar[cop.Val]; tv != nil {
									if vt := f.st.env[tv]; vt != "" {
										cpos := evFirstFreeVarUsePos(anon, tv, pos)
										f.checkTetherEscape("capturing "+tv.Name()+" in a closure", vt, cpos)
									}
								}
							}
						}
						if f.reporting {
							f.evRunChildLit(anon, &want, "the function passed to "+name, nil, nil)
						}
						continue
					}
				case events.FuncDeclared, events.FuncInstance:
					fn := def.Func.Target
					if fn == nil {
						fn = def.Func.Obj
					}
					if fn != nil {
						if why := f.refines(f.checker.effectiveContract(fn), &want); why != "" {
							f.report(pos, "%s can't be passed to %s: it %s", fn.Name(), name, why)
						}
						continue
					}
				case events.FuncBound:
					f.report(pos, "%s is a method value, which can't be checked here yet: pass a function literal", strings.TrimSuffix(def.Func.Name, "$bound"))
					continue
				}
			}
			// Case 2: local function variable or function parameter loaded from slot.
			if def.Kind == events.Load && def.Sub == events.LoadMem {
				slot := def.OpByRole(events.RoleAddr)
				if g := f.evGraphs[ef]; g != nil {
					if tv := g.slotVar[slot]; tv != nil {
						if lc := f.localFnContract(tv); lc != nil {
							if why := f.refines(lc, &want); why != "" {
								f.report(pos, "%s can't be passed to %s: it %s", tv.Name(), name, why)
							}
							continue
						}
						if i := f.paramIndex(tv); i >= 0 {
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
								f.report(pos, "%s can't be passed to %s: it %s (say so with //pact:fn %s ...)", tv.Name(), name, why, tv.Name())
							}
							continue
						}
					}
				}
			}
		}
		if av != nil && av.Kind == events.ValLocal && av.DefBlock >= 0 {
			def := ef.Blocks[av.DefBlock].Events[av.DefEvent]
			callEv := def
			if def.Kind == events.Extract {
				if bv := ef.ValOf(def.OpByRole(events.RoleBase)); bv != nil && bv.Kind == events.ValLocal && bv.DefBlock >= 0 {
					callEv = ef.Blocks[bv.DefBlock].Events[bv.DefEvent]
				}
			}
			if callEv.Kind == events.Call {
				cfun, _ := f.evStaticCallee(callEv)
				clbl := f.evCallLabel(bs, ef, callEv, cfun, nil)
				f.report(pos, "%s() returns an unknown function, so what %s needs of it can't be proven", clbl, name)
				continue
			}
		}
		label := "this value"
		if bs != nil {
			label = f.evValLabel(bs, aid)
		}
		f.report(pos, "%s is an unknown function, so what %s needs of it can't be proven", label, name)
	}
}

func (f *fn) evPerformCall(bs *evBlockState, ef *events.Func, ev events.Event, ops []term, fnTerm term, fnNonNil bool, mode string) []term {
	pos := ev.Pos
	if !pos.IsValid() {
		pos = ef.Pos
	}

	var fun *types.Func
	var ct *Contract
	var sig *types.Signature
	pre, res := "p", "r"
	isContractedFnParam := false
	probeFnSafe := false

	switch ev.CallKind {
	case events.CallStatic:
		fun, ct = f.evStaticCallee(ev)
		if ev.Func != nil {
			sig = ev.Func.Sig
		}
		if fun != nil && sig == nil {
			sig = fun.Signature()
		}
	case events.CallInvoke:
		fun = ev.Method
		if fun != nil {
			ct = f.checker.contract(fun)
			sig = fun.Signature()
		}
	case events.CallIndirect:
		if cid := ev.OpByRole(events.RoleCallee); cid != 0 {
			if cv := ef.ValOf(cid); cv != nil {
				if s, ok := under(cv.Type).(*types.Signature); ok {
					sig = s
				}
				var tv *types.Var
				if cv.Kind == events.ValParam {
					tv, _ = cv.Obj.(*types.Var)
				} else if cv.Kind == events.ValLocal && cv.DefBlock >= 0 {
					cdef := ef.Blocks[cv.DefBlock].Events[cv.DefEvent]
					if cdef.Kind == events.Load && cdef.Sub == events.LoadMem {
						slot := cdef.OpByRole(events.RoleAddr)
						if g := f.evGraphs[ef]; g != nil {
							tv = g.slotVar[slot]
						}
					}
				}
				if tv != nil {
					if pi := f.paramIndex(tv); pi >= 0 && f.contract.fn(pi) != nil {
						ct = f.contract.fn(pi)
						pre, res = "a", "b"
						isContractedFnParam = true
					} else if lc := f.localFnContract(tv); lc != nil {
						ct = lc
						isContractedFnParam = true
					}
					if f.probe {
						if slot, ok := f.paramSlotIfEntry(tv); ok && slot < 64 && f.probeFnNoPanic&(1<<slot) != 0 {
							probeFnSafe = true
							isContractedFnParam = true
						}
					}
				}
			}
		}
	}

	name := f.evCallLabel(bs, ef, ev, fun, ops)

	// For promoted method thunks/wrappers (`goodEmbWrap.Check(w)`, `(*ENode).Lock(n)`,
	// `(*state).Inc(st)`), step `ops[0]` through the embedded field path, registering
	// field definitions (like `ENode.Mutex` -> `Own(n.st)`) and checking access rules
	// on enclosing owned/guarded structs.
	embPlaces := f.evStepEmbeddedRecv(bs, ef, ev, fun, ct, ops, pos)

	// Build binding for contract clauses.
	b := binding{{recvPH, ops[0]}}
	for i := 1; i < len(ops); i++ {
		b = append(b, [2]string{ph(pre, i-1), ops[i]})
	}
	if pre == "a" {
		b = append(b, f.bind...)
	}

	places := f.evPlaces(bs, ef, ev, pre)
	if len(embPlaces) > 0 {
		places[recvPH] = append(embPlaces, places[recvPH]...)
	}

	isGoExit := ct != nil && ct.exitsGoroutine()
	safe := probeFnSafe || (ct != nil && ct.exitsProcess())

	var retBounds []retBound
	var retNonNil uint64
	if !isGoExit && fun != nil {
		if info, ok := f.checker.inferredNoPanicInfo(fun); ok {
			nonNilOK := true
			if info.NonNil&1 != 0 {
				nonNilOK = len(ops) > 0 && ops[0] != "" && f.st.entails(ne(ops[0], "nil"))
			}
			for i := 0; nonNilOK && info.NonNil>>(i+1) != 0; i++ {
				if info.NonNil&(1<<(i+1)) != 0 {
					argIdx := i + 1
					nonNilOK = argIdx < len(ops) && ops[argIdx] != "" && f.st.entails(ne(ops[argIdx], "nil"))
				}
			}
			if nonNilOK && info.FnNoPanic != 0 {
				for slot := 0; nonNilOK && info.FnNoPanic>>slot != 0; slot++ {
					if info.FnNoPanic&(1<<slot) == 0 {
						continue
					}
					var argID events.ValID
					if slot == 0 {
						argID = ev.OpByRole(events.RoleRecv)
					} else {
						for _, op := range ev.Ops {
							if op.Role == events.RoleArg && op.Index == slot-1 {
								argID = op.Val
								break
							}
						}
					}
					if !f.evArgIsNoPanic(ef, argID) {
						nonNilOK = false
					}
				}
			}
			if nonNilOK {
				var need []minLenReq
				for _, req := range info.MinLen {
					if req.Slot >= len(ops) || ops[req.Slot] == "" {
						nonNilOK = false
						break
					}
					n := constTerm(constant.MakeInt64(req.Min))
					if !f.st.entails(le(n, "len("+ops[req.Slot]+")", 0)) {
						if f.discoverMinLen {
							if slot, minVal, okNeed := f.resolveNeedLen(ops[req.Slot], req.Min); okNeed {
								need = append(need, minLenReq{Slot: slot, Min: minVal})
								continue
							}
						}
						nonNilOK = false
						break
					}
				}
				if nonNilOK {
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

	// Covered-field call access & confined / tether call check (using shallowEscapeFact).
	var accessReported map[events.ValID]bool
	if bs != nil {
		accessReported = f.evCheckAddrCallAccess(bs, ev, fun, ct, sig, pos)
	}
	f.evCheckConfinedCall(bs, ef, ev, fun, ct, sig, ops, name, pos, accessReported)

	// Nil receiver / nil function dispatch check.
	nilDispatch := false
	if fun != nil && types.IsInterface(recvType(fun)) {
		nilDispatch = len(ops) == 0 || ops[0] == "" || !f.st.entails(ne(ops[0], "nil"))
	} else if ev.CallKind == events.CallIndirect && !isContractedFnParam && !fnNonNil {
		nilDispatch = fnTerm == "" || !f.st.entails(ne(fnTerm, "nil"))
	}
	if nilDispatch {
		f.mayPanicKind(pos, name, true, false)
	}

	var lent []tok
	if ct != nil {
		if !isGoExit {
			safe = safe || ct.has("nopanic")
			if fun != nil && types.IsInterface(recvType(fun)) {
				safe = safe && len(ops) > 0 && ops[0] != "" && f.st.entails(ne(ops[0], "nil"))
			} else if fun != nil && isPtr(recvType(fun)) && slices.ContainsFunc(ct.Clauses, func(cl Clause) bool {
				return cl.Verb == "nopanic" && cl.From == preludePath
			}) {
				safe = safe && len(ops) > 0 && ops[0] != "" && f.st.entails(ne(ops[0], "nil"))
			}
		}
		f.evFunctionArgs(bs, ef, ev, ct, b, name, pos)
		lent = f.evDemand(pos, ct, b, places, name)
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
				for _, a := range f.evLine(pos, cl, b, places) {
					f.clearTok(a)
				}
			}
		}
	}
	resetMutated := func() {
		g := f.evGraphs[ef]
		if g == nil {
			return
		}
		idx := 0
		for _, op := range ev.Ops {
			if op.Role != events.RoleRecv && op.Role != events.RoleArg {
				continue
			}
			tv := g.slotVar[op.Val]
			if tv == nil && bs != nil {
				tv = f.evRootCleanLocalVar(bs, op.Val)
			}
			if tv == nil || !f.clean(tv) {
				continue
			}
			pIdx := op.Index
			if op.Role == events.RoleRecv {
				pIdx = -1
			}
			if f.checker.funcNever(fun, ct, pIdx, "write") {
				continue
			}
			oldTerm := f.st.env[tv]
			delete(f.st.env, tv)
			nt := f.evFresh(ef, ev.Result, 32+idx, tv.Name())
			idx++
			f.recordKind(nt, tv.Type())
			f.st.env[tv] = nt
			f.propagateTethers(nt, oldTerm)
			f.learnPureDefs(tv.Type(), nt, pos)
		}
	}

	if fun != nil {
		f.evCheckZeroTypeParams(ev, fun, pos)
		f.evStdlibPre(bs, ef, ev, fun, ops, places, &safe, pos, name)
	}

	if !safe {
		st := f.st
		f.st = st.clone()
		give()
		clearToks()
		resetMutated()
		recoverable := !isGoExit && (fun == nil || fun.FullName() != "runtime.Goexit")
		f.mayPanicKind(pos, name, recoverable, isGoExit)
		f.st = st
	}
	give()
	clearToks()
	resetMutated()

	if fun != nil && types.IsInterface(recvType(fun)) && len(ops) > 0 && ops[0] != "" {
		recvIsTP := false
		if rid := ev.OpByRole(events.RoleRecv); rid != 0 {
			if rv := ef.ValOf(rid); rv != nil && rv.Type != nil {
				_, recvIsTP = rv.Type.(*types.TypeParam)
			}
		}
		if !recvIsTP {
			f.learn(ne(ops[0], "nil"))
		}
	} else if ev.CallKind == events.CallIndirect && fnTerm != "" {
		f.learn(ne(fnTerm, "nil"))
	}

	nRes := 0
	if sig != nil {
		nRes = sig.Results().Len()
	}
	out := make([]term, nRes)
	if fun != nil && len(out) == 1 && f.checker.isPure(fun) {
		if sig.Recv() != nil {
			allOps := len(ops) == 1+sig.Params().Len()
			for _, op := range ops {
				if op == "" {
					allOps = false
					break
				}
			}
			if allOps {
				out[0] = ops[0] + "." + fun.Name() + "(" + strings.Join(ops[1:], ",") + ")"
				f.recordKind(out[0], sig.Results().At(0).Type())
				if pd, ok := f.pureCallDefs[funcKey(fun)]; ok && pd.hasRecv && len(ops)-1 == pd.nParams {
					pb := make(binding, len(ops))
					pb[0] = [2]string{recvPH, ops[0]}
					for i, a := range ops[1:] {
						pb[i+1] = [2]string{ph("p", i), a}
					}
					f.applyPureDef(out[0], pd, pb, pos, 1)
				}
			}
		} else if len(ops) == 1+sig.Params().Len() {
			args := ops[1:]
			allArgs := true
			for _, op := range args {
				if op == "" {
					allArgs = false
					break
				}
			}
			if allArgs {
				if fk := funcKey(fun); fk != "" {
					out[0] = "fn:" + fk + "(" + strings.Join(args, ",") + ")"
					f.recordKind(out[0], sig.Results().At(0).Type())
					if pd, ok := f.pureCallDefs[fk]; ok && !pd.hasRecv && len(args) == pd.nParams {
						pb := make(binding, len(args))
						for i, a := range args {
							pb[i] = [2]string{ph("p", i), a}
						}
						f.applyPureDef(out[0], pd, pb, pos, 1)
					}
				}
			}
		}
	}
	for i := range nRes {
		if out[i] == "" {
			text := name
			if v := sig.Results().At(i); v.Name() != "" {
				text = v.Name()
			}
			out[i] = f.evFresh(ef, ev.Result, i, text)
		}
		b = append(b, [2]string{ph(res, i), out[i]})
	}
	if ct != nil {
		for _, cl := range ct.Clauses {
			if cl.Verb == "provides" {
				for _, a := range f.evLine(pos, cl, b, places) {
					f.give(a, b.atoms(cl.If), pos)
				}
			}
		}
	}
	for i := range out {
		if out[i] != "" && sig != nil {
			rt := sig.Results().At(i).Type()
			f.recordKind(out[i], rt)
			f.learnTypeBounds(out[i], rt)
			f.learnPureDefs(rt, out[i], pos)
			f.giveStructInvariants(rt, out[i], pos)
		}
	}

	f.evStdlibPost(bs, ev, fun, ops, out, pos)
	f.evConfinedCallPost(fun, ct, b, ops, out, name, pos)

	for _, rb := range retBounds {
		if rb.Result < 0 || rb.Result >= len(out) {
			continue
		}
		if out[rb.Result] != "" {
			if rb.HasLo {
				f.learn(le(constTerm(constant.MakeInt64(rb.Lo)), out[rb.Result], 0))
			}
			if rb.HasHi {
				f.learn(le(out[rb.Result], constTerm(constant.MakeInt64(rb.Hi)), 0))
			}
		}
	}
	for i := 0; retNonNil>>i != 0 && i < len(out); i++ {
		if retNonNil&(1<<i) != 0 && out[i] != "" {
			f.learn(ne(out[i], "nil"))
		}
	}

	if ct != nil && ct.exitsProcess() {
		f.learn(eq("true", "false"))
	} else if isGoExit {
		f.learn(eq("true", "false"))
	}
	return out
}

func evVarArgsElems(bs *evBlockState, sliceID events.ValID) ([]events.ValID, bool) {
	if bs == nil || sliceID == 0 {
		return nil, false
	}
	ef := bs.eg.fn
	sv := ef.ValOf(sliceID)
	if sv == nil || sv.Kind != events.ValLocal || sv.DefBlock < 0 {
		return nil, false
	}
	sdef := ef.Blocks[sv.DefBlock].Events[sv.DefEvent]
	if sdef.Kind != events.Addr || sdef.Sub != events.AddrSlice {
		return nil, false
	}
	arrID := sdef.OpByRole(events.RoleBase)
	av := ef.ValOf(arrID)
	if av == nil || av.Kind != events.ValLocal || av.DefBlock < 0 {
		return nil, false
	}
	adef := ef.Blocks[av.DefBlock].Events[av.DefEvent]
	if adef.Kind != events.Alloc || adef.Sub != events.AllocVarArgs {
		return nil, false
	}
	var elems []events.ValID
	for _, u := range bs.eg.uses[arrID] {
		uev := ef.Blocks[u.blk].Events[u.idx]
		if uev.Kind == events.Addr && uev.Sub == events.AddrIndex && uev.OpByRole(events.RoleBase) == arrID {
			for _, su := range bs.eg.uses[uev.Result] {
				sev := ef.Blocks[su.blk].Events[su.idx]
				if sev.Kind == events.Store && sev.Sub == events.StoreMem && sev.OpByRole(events.RoleAddr) == uev.Result {
					elems = append(elems, sev.OpByRole(events.RoleValue))
				}
			}
		}
	}
	return elems, true
}

func (f *fn) evCheckConstCallWrite(bs *evBlockState, ev events.Event, pos token.Pos) {
	if bs == nil {
		return
	}
	fun := evCallFunc(ev)
	var ct *Contract
	var sig *types.Signature
	if fun != nil {
		ct = f.checker.contract(fun)
		sig = fun.Signature()
	}
	nParams := 0
	if sig != nil {
		nParams = sig.Params().Len()
	}
	for _, op := range ev.Ops {
		if op.Role != events.RoleRecv && op.Role != events.RoleArg {
			continue
		}
		meta, ok := f.evAddrMetaOf(bs, op.Val)
		if !ok || meta.isCompLit || meta.constField == "" {
			continue
		}
		if meta.kind != evAddrField && meta.kind != evAddrIndex {
			continue
		}
		if meta.kind == evAddrField && f.evIsDefFieldChain(bs, op.Val) {
			continue
		}
		pIdx := op.Index
		if op.Role == events.RoleRecv {
			pIdx = -1
		} else if sig != nil && sig.Variadic() && nParams > 0 && pIdx >= nParams-1 {
			pIdx = nParams - 1
		}
		write := !(f.checker.funcNever(fun, ct, pIdx, "write") && f.checker.funcNoEscape(fun, ct, pIdx))
		if !write {
			continue
		}
		label := meta.label
		if meta.kind == evAddrIndex && meta.idxLabel != "" {
			label = meta.idxLabel
		}
		if label == "" {
			label = f.evValLabel(bs, op.Val)
		}
		if fun != nil {
			f.report(pos, "calling %s on %s could change the const field %s", fun.Name(), label, meta.constField)
		} else {
			f.report(pos, "calling a function on %s could change the const field %s", label, meta.constField)
		}
	}
}

func (f *fn) evCheckAddrCallAccess(bs *evBlockState, ev events.Event, fun *types.Func, ct *Contract, sig *types.Signature, pos token.Pos) map[events.ValID]bool {
	var reported map[events.ValID]bool
	nParams := 0
	if sig != nil {
		nParams = sig.Params().Len()
	}
	for _, op := range ev.Ops {
		if op.Role != events.RoleRecv && op.Role != events.RoleArg {
			continue
		}
		meta, ok := f.evAddrMetaOf(bs, op.Val)
		if !ok || meta.isCompLit {
			continue
		}
		if op.Role == events.RoleRecv && meta.invKind != "" && fun != nil {
			lbl := meta.label
			if meta.kind == evAddrIndex && meta.idxLabel != "" {
				lbl = meta.idxLabel
			}
			if lbl == "" {
				lbl = f.evValLabel(bs, op.Val)
			}
			f.report(pos, "calling %s on %s takes its address and could break the %s on %s", fun.Name(), lbl, meta.invKind, meta.invName)
		}
		if op.Role == events.RoleRecv && fun != nil {
			if vt := f.evValType(bs, op.Val); vt != nil {
				if p, ok := under(vt).(*types.Pointer); ok {
					if opR := f.op(p.Elem(), "addr"); opR != nil && opR.Never {
						f.report(pos, "a %s must never have its address taken", f.checker.str(p.Elem()))
					}
				}
			}
		}
		if meta.kind != evAddrField && meta.kind != evAddrIndex {
			continue
		}
		// Skip def-bearing fields (like mutex fields `b.mu.Lock()` or embedded lock wrappers),
		// handled by evPlaces/evLine.
		if meta.kind == evAddrField && f.evIsDefFieldChain(bs, op.Val) {
			continue
		}
		pIdx := op.Index
		if op.Role == events.RoleRecv {
			pIdx = -1
		} else if sig != nil && sig.Variadic() && nParams > 0 && pIdx >= nParams-1 {
			pIdx = nParams - 1
		}
		write := !(f.checker.funcNever(fun, ct, pIdx, "write") && f.checker.funcNoEscape(fun, ct, pIdx))
		label := meta.label
		if meta.kind == evAddrIndex && meta.idxLabel != "" {
			label = meta.idxLabel
		}
		if label == "" {
			label = f.evValLabel(bs, op.Val)
		}
		if write && meta.constField != "" {
			if fun != nil {
				f.report(pos, "calling %s on %s could change the const field %s", fun.Name(), label, meta.constField)
			} else {
				f.report(pos, "calling a function on %s could change the const field %s", label, meta.constField)
			}
			if reported == nil {
				reported = map[events.ValID]bool{}
			}
			reported[op.Val] = true
			continue
		}
		before := len(f.checker.seen)
		if meta.kind == evAddrField {
			if meta.baseKey != "" && !f.consts[meta.fieldKey] {
				f.evAccessKey(label, meta.owner, meta.baseKey, pos, write)
			}
			if meta.fieldKey != "" {
				f.evAccessKey(label, meta.owner, meta.fieldKey, pos, write)
			}
			if !f.consts[meta.fieldKey] {
				f.evCheckAncestorAccess(bs, meta.baseVal, pos, write, false)
				if meta.owner != "" && meta.behindPtr {
					f.evCheckTetherAccess(label, meta.owner, pos, write)
				}
			}
		} else {
			f.evCheckAncestorAccess(bs, meta.baseVal, pos, write, false)
			if meta.owner != "" {
				f.evCheckTetherAccess(label, meta.owner, pos, write)
			}
		}
		if len(f.checker.seen) > before {
			if reported == nil {
				reported = map[events.ValID]bool{}
			}
			reported[op.Val] = true
		}
	}
	return reported
}

func (f *fn) evIsDefFieldChain(bs *evBlockState, id events.ValID) bool {
	cur := id
	for depth := 0; depth < 8 && cur != 0; depth++ {
		m, ok := f.evAddrMetaOf(bs, cur)
		if !ok || m.kind != evAddrField {
			return false
		}
		if m.fieldKey != "" && len(f.defsOf(m.fieldKey)) > 0 {
			return true
		}
		cur = m.baseVal
	}
	return false
}

func (f *fn) evCheckZeroTypeParams(ev events.Event, fun *types.Func, pos token.Pos) {
	if fun == nil || f.probe || f.quiet {
		return
	}
	ops := f.checker.typeParamOps(fun)
	if ops.isZero() {
		return
	}
	var args []types.Type
	if ev.Func != nil && len(ev.Func.TypeArgs) > 0 {
		args = ev.Func.TypeArgs
	} else {
		args = f.checker.instTypeArgs(fun, nil)
	}
	orig := fun.Origin()
	if orig == nil {
		orig = fun
	}
	var safeAppendArgs map[int]bool
	if len(ops.AppendParams) > 0 {
		safeAppendArgs = f.getSliceSafety().safeAppendArgs[ev.Pos]
	}
	recvTPs := orig.Signature().RecvTypeParams().Len()
	for i, a := range args {
		if i >= 64 {
			break
		}
		bit := uint64(1) << i
		if f.hasAnyNewReq && ops.Mask&bit != 0 {
			f.madeZero(a, pos)
		}
		if i < recvTPs {
			f.checker.checkTypeParamArg(pos, orig, a, ops, bit, safeAppendArgs)
		}
	}
}

func (f *fn) evArgIsNoPanic(ef *events.Func, id events.ValID) bool {
	if id == 0 {
		return false
	}
	v := ef.ValOf(id)
	if v == nil {
		return false
	}
	if v.Kind == events.ValFunc && v.Func != nil {
		fn := v.Func.Target
		if fn == nil {
			fn = v.Func.Obj
		}
		if fn != nil {
			if ct := f.checker.contract(fn); ct != nil && ct.has("nopanic") {
				return true
			}
			if info, ok := f.checker.inferredNoPanicInfo(fn); ok && info.NonNil == 0 && info.FnNoPanic == 0 && len(info.MinLen) == 0 {
				return true
			}
		}
	}
	if v.Kind == events.ValLocal && v.DefBlock >= 0 {
		def := ef.Blocks[v.DefBlock].Events[v.DefEvent]
		if def.Kind == events.Closure && def.Func != nil {
			switch def.Func.Kind {
			case events.FuncDeclared, events.FuncInstance:
				fn := def.Func.Target
				if fn == nil {
					fn = def.Func.Obj
				}
				if fn != nil {
					if ct := f.checker.contract(fn); ct != nil && ct.has("nopanic") {
						return true
					}
					if info, ok := f.checker.inferredNoPanicInfo(fn); ok && info.NonNil == 0 && info.FnNoPanic == 0 && len(info.MinLen) == 0 {
						return true
					}
				}
			case events.FuncLiteral:
				if def.Func.Anon != nil {
					if f.evProbeLitNoPanic(def.Func.Anon, nil) {
						return true
					}
				}
			}
		}
		if def.Kind == events.Load && def.Sub == events.LoadMem {
			slot := def.OpByRole(events.RoleAddr)
			if g := f.evGraphs[ef]; g != nil {
				if tv := g.slotVar[slot]; tv != nil {
					if lc := f.localFnContract(tv); lc != nil && lc.has("nopanic") {
						return true
					}
					if i := f.paramIndex(tv); i >= 0 {
						if own := f.contract.fn(i); own != nil && own.has("nopanic") {
							return true
						}
					}
					if f.probe {
						if slot, ok := f.paramSlotIfEntry(tv); ok && slot < 64 && f.probeFnNoPanic&(1<<slot) != 0 {
							return true
						}
					}
				}
			}
		}
	}
	return false
}

func (f *fn) evCheckConfinedCall(bs *evBlockState, ef *events.Func, ev events.Event, fun *types.Func, ct *Contract, sig *types.Signature, ops []term, name string, pos token.Pos, accessReported map[events.ValID]bool) {
	if len(f.st.tied) == 0 && len(f.st.fresh) == 0 {
		return
	}
	fk := ""
	if fun != nil {
		fk = funcKey(fun)
	}
	if isShallowReadOnlyClone(fk) {
		for i := 1; i < len(ops); i++ {
			if ops[i] != "" && len(f.st.tethersOf(ops[i])) > 0 {
				f.evCheckTetherAccess(f.describe(ops[i]), ops[i], pos, false)
			}
		}
		return
	}
	switch fk {
	case "slices.Clip", "slices.Grow":
		if len(ops) > 1 && ops[1] != "" {
			f.evCheckTetherAccess(f.describe(ops[1]), ops[1], pos, false)
		}
		return
	case "slices.Delete":
		if len(ops) > 1 && ops[1] != "" {
			f.evCheckTetherAccess(f.describe(ops[1]), ops[1], pos, true)
			noOp := len(ops) >= 4 && ops[2] != "" && ops[3] != "" && f.st.entails(eq(ops[2], ops[3]))
			if !noOp {
				if fm, _, ok := f.freshCollOf(ops[1]); ok {
					fm.hasZero = true
				}
				if elemThs := f.fieldElemTethers(ops[1]); len(elemThs) > 0 {
					var elemTy types.Type
					for _, op := range ev.Ops {
						if op.Role == events.RoleArg && op.Index == 0 {
							if at := f.evValType(bs, op.Val); at != nil {
								if sl, ok := under(at).(*types.Slice); ok {
									elemTy = sl.Elem()
								}
							}
							break
						}
					}
					for _, th := range elemThs {
						f.checkFieldZeroElemInvariants(th.field, th.owner, elemTy, pos, f.describe(ops[1]))
					}
				}
			}
		}
		return
	}

	checkSlot := func(t term, labelOverride string, paramIdx int, skipAccess bool) {
		if t == "" || t == "nil" || f.st.entails(eq(t, "nil")) {
			return
		}
		noEsc := f.checker.funcShallowNever(fun, ct, paramIdx, "store") &&
			f.checker.funcShallowNever(fun, ct, paramIdx, "go")
		if !noEsc {
			f.escapeFresh(t)
		} else if !f.checker.funcNever(fun, ct, paramIdx, "write") {
			if fm, _, ok := f.freshCollOf(t); ok {
				fm.tainted = true
			}
		}
		ths := f.st.tethersOf(t)
		if len(ths) == 0 {
			return
		}
		label := labelOverride
		if label == "" {
			label = f.describe(t)
		}
		if !noEsc {
			for _, th := range ths {
				if th.tok.name == confinedLostTok {
					f.report(pos, "passing %s to %s would escape its guard (parameter must promise noescape)", label, name)
				} else if th.tok.name == fieldInvTok {
					f.report(pos, "passing %s to %s would escape %s (parameter must promise noescape)", label, name, f.tetherTokStr(th, false))
				} else {
					f.report(pos, "passing %s to %s would escape its guard %s (parameter must promise noescape)", label, name, f.tetherTokStr(th, false))
				}
			}
			return
		}
		if !skipAccess {
			write := !f.checker.funcNever(fun, ct, paramIdx, "write")
			f.evCheckTetherAccess(label, t, pos, write)
			if write {
				for _, th := range ths {
					if th.tok.name == fieldInvTok {
						f.report(pos, "passing %s to %s could break %s (parameter must promise never write)", label, name, f.tetherTokStr(th, false))
					}
				}
			}
		}
	}

	if len(ops) > 0 && ops[0] != "" {
		skipRecv := false
		isAddrFieldRecv := false
		if bs != nil {
			if rid := ev.OpByRole(events.RoleRecv); rid != 0 {
				if accessReported[rid] {
					skipRecv = true
				}
				if !skipRecv {
					if tv := bs.eg.slotVar[rid]; tv != nil && f.clean(tv) {
						if vt := f.st.env[tv]; vt != "" && len(f.st.tethersOf(vt)) > 0 {
							checkSlot(vt, tv.Name(), -1, false)
							skipRecv = true
						}
					}
				}
				if !skipRecv {
					if f.evIsDefFieldChain(bs, rid) {
						skipRecv = true
					} else if m, ok := f.evAddrMetaOf(bs, rid); ok && (m.kind == evAddrField || m.kind == evAddrIndex) {
						isAddrFieldRecv = true
					}
				}
			}
		}
		if !skipRecv {
			checkSlot(ops[0], "", -1, isAddrFieldRecv)
		}
	}
	nParams := 0
	if sig != nil {
		nParams = sig.Params().Len()
	}
	var argIDs []events.ValID
	for _, op := range ev.Ops {
		if op.Role == events.RoleArg {
			argIDs = append(argIDs, op.Val)
		}
	}
	for i := 1; i < len(ops); i++ {
		pIdx := i - 1
		if sig != nil && sig.Variadic() && nParams > 0 && pIdx >= nParams-1 {
			pIdx = nParams - 1
		}
		lbl := ""
		if i-1 < len(argIDs) {
			if bs != nil {
				if tv := bs.eg.slotVar[argIDs[i-1]]; tv != nil && f.clean(tv) {
					if vt := f.st.env[tv]; vt != "" && len(f.st.tethersOf(vt)) > 0 {
						checkSlot(vt, "&"+tv.Name(), pIdx, false)
						continue
					}
				}
			} else {
				lbl = evStaticValLabel(ef, argIDs[i-1])
			}
		}
		checkSlot(ops[i], lbl, pIdx, false)
	}
}

func (f *fn) evConfinedCallPost(fun *types.Func, ct *Contract, b binding, ops, out []term, name string, pos token.Pos) {
	if len(out) == 0 {
		return
	}
	if ct != nil {
		for _, cl := range ct.Clauses {
			if cl.Verb != "confined" || cl.Param < 0 || cl.Param >= len(out) {
				continue
			}
			r := out[cl.Param]
			for _, a := range cl.A {
				a = b.assert(a)
				if a.Token == "" {
					continue
				}
				full, wasRead := strings.CutPrefix(a.Token, readPrefix)
				f.addTether(r, tether{
					tok:      mkTok(full, a.Args),
					readOnly: cl.Op == "read" || wasRead,
				})
			}
		}
	}
	fk := ""
	if fun != nil {
		fk = funcKey(fun)
	}
	if isFreshStdlibReturn(fk) {
		f.markFresh(out[0])
		if (fk == "slices.Clone" || fk == "maps.Clone") && len(ops) >= 2 && ops[1] != "" {
			f.recordFreshColl(out[0], &freshCollMeta{kind: "clone", cloneSrc: ops[1]})
		}
		return
	}
	if isShallowReadOnlyClone(fk) {
		return
	}
	for i, op := range ops {
		if op == "" || len(f.st.tethersOf(op)) == 0 {
			continue
		}
		pIdx := i - 1
		if !f.checker.funcShallowNever(fun, ct, pIdx, "return") {
			for _, r := range out {
				f.propagateTethers(r, op)
			}
		}
	}
	switch fk {
	case "slices.Clip", "slices.Grow", "slices.Delete":
		if len(ops) > 1 && ops[1] != "" {
			if fk != "slices.Delete" {
				f.learn(eq("len("+out[0]+")", "len("+ops[1]+")"))
			}
			if len(f.st.tethersOf(ops[1])) > 0 {
				f.propagateTethers(out[0], ops[1])
			} else if _, ok := f.st.freshOf(ops[1]); ok {
				f.propagateFresh(out[0], ops[1])
			}
		}
	}
}

func (f *fn) evStdlibPre(bs *evBlockState, ef *events.Func, ev events.Event, fun *types.Func, ops []term, places map[string][]placeCand, safe *bool, pos token.Pos, name string) {
	var argTypes []types.Type
	for _, op := range ev.Ops {
		if op.Role == events.RoleArg {
			for len(argTypes) <= op.Index {
				argTypes = append(argTypes, nil)
			}
			if v := ef.ValOf(op.Val); v != nil {
				argTypes[op.Index] = v.Type
			}
		}
	}
	checkMapCopyType := func(t types.Type) {
		if m, ok := under(t).(*types.Map); ok {
			for _, et := range []types.Type{m.Key(), m.Elem()} {
				if nc := f.hasNoCopy(et); nc != nil {
					f.report(pos, "a %s must never be copied", f.checker.str(nc))
				}
				f.copiedDefs(pos, et)
			}
		}
	}
	for _, cand := range places[recvPH] {
		if len(f.defsOf(cand.key)) > 0 {
			ct := f.checker.contract(fun)
			if !namesRecvToken(ct) && !(f.checker.funcNoEscape(fun, ct, -1) && f.checker.funcNever(fun, ct, -1, "write")) {
				f.report(pos, "calling %s would let its rules be used through another name", name)
				break
			}
		}
	}
	fk := funcKey(fun)
	switch fk {
	case "slices.Clone", "slices.Clip":
		*safe = true
	case "slices.Equal", "slices.Contains", "slices.Index":
		if len(argTypes) >= 1 && argTypes[0] != nil {
			if sl, ok := under(argTypes[0]).(*types.Slice); ok && hashable(sl.Elem()) {
				*safe = true
			}
		}
	case "maps.Equal":
		if len(argTypes) >= 1 && argTypes[0] != nil {
			if m, ok := under(argTypes[0]).(*types.Map); ok && hashable(m.Key()) && hashable(m.Elem()) {
				*safe = true
			}
		}
	case "slices.Delete", "slices.DeleteFunc", "slices.Compact", "slices.CompactFunc":
		if len(argTypes) >= 1 && argTypes[0] != nil {
			sliceTyp := argTypes[0]
			if f.zeroUnsafeElem[typeKey(sliceTyp)] {
				if fk == "slices.Delete" && len(ops) >= 4 && ops[2] != "" && ops[3] != "" && f.st.entails(eq(ops[2], ops[3])) {
					break
				}
				f.report(pos, "%s zeroes removed backing-array elements of %s, which breaks its element invariant", fk, f.checker.str(sliceTyp))
			}
		}
	case "slices.Insert", "slices.Replace":
		start := 2
		if fun.Name() == "Replace" {
			start = 3
		}
		var varArgID events.ValID
		for _, op := range ev.Ops {
			if op.Role == events.RoleArg && op.Index == start {
				varArgID = op.Val
				break
			}
		}
		if len(argTypes) >= 1 && argTypes[0] != nil {
			sliceTyp := argTypes[0]
			if fk == "slices.Replace" && f.zeroUnsafeElem[typeKey(sliceTyp)] {
				elems, isVA := evVarArgsElems(bs, varArgID)
				shrinkSafe := len(ops) >= 4 && ops[2] != "" && ops[3] != "" &&
					(f.st.entails(eq(ops[2], ops[3])) || (isVA && f.st.entails(le(ops[3], ops[2], int64(len(elems))))))
				if !shrinkSafe {
					f.report(pos, "slices.Replace may zero removed backing-array elements of %s, which breaks its element invariant", f.checker.str(sliceTyp))
				}
			}
			if f.hasElemInvariants(sliceTyp) && varArgID != 0 {
				if elems, isVA := evVarArgsElems(bs, varArgID); isVA {
					for _, eid := range elems {
						f.checkElemInvariants(typeKey(sliceTyp), f.evValTerm(bs, eid), pos, f.checker.str(sliceTyp))
					}
				} else if argTyp := f.evValType(bs, varArgID); argTyp != nil && typeKey(argTyp) != typeKey(sliceTyp) {
					f.report(pos, "inserting %s into %s would bypass the element invariant", f.checker.str(argTyp), f.checker.str(sliceTyp))
				}
			}
		}
	case "maps.Clone":
		*safe = true
		if len(argTypes) >= 1 && argTypes[0] != nil {
			checkMapCopyType(argTypes[0])
		}
	case "maps.Copy":
		if len(argTypes) >= 2 && argTypes[0] != nil && argTypes[1] != nil {
			checkMapCopyType(argTypes[1])
			dstTyp, srcTyp := argTypes[0], argTypes[1]
			if f.hasMapInvariants(dstTyp) && typeKey(srcTyp) != typeKey(dstTyp) {
				f.report(pos, "copying %s into %s would bypass the map invariant", f.checker.str(srcTyp), f.checker.str(dstTyp))
			}
			if len(ops) > 1 && ops[1] != "" && f.st.entails(ne(ops[1], "nil")) {
				*safe = true
			}
		}
	}
}

func (f *fn) evStdlibPost(bs *evBlockState, ev events.Event, fun *types.Func, ops, out []term, pos token.Pos) {
	if fun == nil || len(out) == 0 {
		return
	}
	fk := funcKey(fun)
	switch fk {
	case "context.Context.Done":
		if len(ops) > 0 && ops[0] != "" && out[0] != "" {
			f.doneOf[out[0]] = ops[0]
		}
	case "context.Context.Err":
		if len(ops) > 0 && ops[0] != "" && out[0] != "" {
			if u, ok := f.st.find(mkTok(ctxDoneTok, []term{ops[0]})); ok && f.st.toks[u].certain() {
				f.learn(ne(out[0], "nil"))
			}
		}
	case "context.WithCancel", "context.WithCancelCause",
		"context.WithTimeout", "context.WithTimeoutCause",
		"context.WithDeadline", "context.WithDeadlineCause":
		if len(out) >= 2 && out[1] != "" {
			f.st.toks[mkTok(noRecoverTok, []term{out[1]})] = hold{}
		}
	case "slices.Clone", "slices.Clip":
		if len(ops) > 1 && ops[1] != "" && out[0] != "" {
			f.learn(eq("len("+out[0]+")", "len("+ops[1]+")"))
			if f.st.entails(ne(ops[1], "nil")) {
				f.learn(ne(out[0], "nil"))
			}
		}
	case "slices.Grow":
		if len(ops) > 1 && ops[1] != "" && out[0] != "" {
			f.learn(eq("len("+out[0]+")", "len("+ops[1]+")"))
		}
	case "slices.Delete":
		if len(ops) > 1 && ops[1] != "" && out[0] != "" {
			f.learn(le("len("+out[0]+")", "len("+ops[1]+")", 0))
		}
	case "slices.Concat":
		if len(ops) > 1 && out[0] != "" {
			var varArgID events.ValID
			for _, op := range ev.Ops {
				if op.Role == events.RoleArg && op.Index == 0 {
					varArgID = op.Val
					break
				}
			}
			if elems, ok := evVarArgsElems(bs, varArgID); ok {
				for _, eid := range elems {
					if t := f.evValTerm(bs, eid); t != "" {
						f.learn(le("len("+t+")", "len("+out[0]+")", 0))
					}
				}
			} else {
				for _, op := range ops[1:] {
					if op != "" {
						f.learn(le("len("+op+")", "len("+out[0]+")", 0))
					}
				}
			}
		}
	case "maps.Clone":
		if len(ops) > 1 && ops[1] != "" && out[0] != "" {
			if f.st.entails(ne(ops[1], "nil")) {
				f.learn(ne(out[0], "nil"))
			}
		}
	case "slices.Repeat":
		if len(ops) > 2 && ops[1] != "" && ops[2] != "" && out[0] != "" {
			if f.st.entails(eq(ops[2], zero)) || f.st.entails(eq("len("+ops[1]+")", zero)) {
				f.learn(eq("len("+out[0]+")", zero))
			} else if f.st.entails(eq("len("+ops[1]+")", intTerm(1))) && f.st.entails(le(zero, ops[2], 0)) {
				f.learn(eq("len("+out[0]+")", ops[2]))
			}
		}
	}
}

func evStaticValLabel(ef *events.Func, id events.ValID) string {
	if ef == nil || id == 0 {
		return ""
	}
	v := ef.ValOf(id)
	if v == nil {
		return ""
	}
	if v.Source != "" {
		return v.Source
	}
	if v.Kind == events.ValParam || v.Kind == events.ValFreeVar || v.Kind == events.ValGlobal {
		if v.Name != "" {
			return v.Name
		}
	}
	if v.Kind == events.ValLocal && v.DefBlock >= 0 {
		def := ef.Blocks[v.DefBlock].Events[v.DefEvent]
		switch def.Kind {
		case events.Alloc:
			if tv, ok := v.Obj.(*types.Var); ok && tv != nil {
				return tv.Name()
			}
		case events.Load:
			if def.Sub == events.LoadMem {
				return evStaticValLabel(ef, def.OpByRole(events.RoleAddr))
			}
		case events.Addr:
			if def.Sub == events.AddrField && def.Field != nil {
				bl := evStaticValLabel(ef, def.OpByRole(events.RoleBase))
				if def.Field.Embedded() {
					return bl
				}
				if bl != "" {
					return bl + "." + def.Field.Name()
				}
				return def.Field.Name()
			}
		}
	}
	return ""
}

func (f *fn) evStepEmbeddedRecv(bs *evBlockState, ef *events.Func, ev events.Event, fun *types.Func, ct *Contract, ops []term, pos token.Pos) []placeCand {
	if fun == nil || len(ops) == 0 || ops[0] == "" || ev.Func == nil {
		return nil
	}
	if ev.Func.Kind != events.FuncThunk && ev.Func.Kind != events.FuncWrapper {
		return nil
	}
	recvID := ev.OpByRole(events.RoleRecv)
	if recvID == 0 {
		return nil
	}
	rv := ef.ValOf(recvID)
	if rv == nil || rv.Type == nil {
		return nil
	}
	actual := rv.Type
	if p, ok := under(actual).(*types.Pointer); ok {
		actual = p.Elem()
	}
	want := recvType(fun)
	if p, ok := under(want).(*types.Pointer); ok {
		want = p.Elem()
	}
	if actual == nil || want == nil || types.Identical(actual, want) {
		return nil
	}
	_, idx, _ := types.LookupFieldOrMethod(rv.Type, true, f.pkg, fun.Name())
	if len(idx) <= 1 {
		return nil
	}
	write := !(f.checker.funcNever(fun, ct, -1, "write") && f.checker.funcNoEscape(fun, ct, -1))
	recvLabel := ""
	if bs != nil {
		recvLabel = f.evValLabel(bs, recvID)
	}
	if recvLabel == "" || recvLabel == "this value" {
		recvLabel = f.describe(ops[0])
	}
	cur := rv.Type
	path := ops[0]
	var stepKeys []struct {
		fk   string
		name string
	}
	for _, k := range idx[:len(idx)-1] {
		isPtrCur := false
		if p, ok := under(cur).(*types.Pointer); ok {
			isPtrCur = true
			cur = p.Elem()
		}
		curKey := typeKey(cur)
		st, ok := under(cur).(*types.Struct)
		if !ok || k >= st.NumFields() {
			return nil
		}
		fd := st.Field(k)
		fk := fieldKeyOf(curKey, fd)
		if len(f.defsOf(fk)) == 0 && isPtrCur && curKey != "" {
			f.evAccessKey(recvLabel, path, curKey, pos, write)
		}
		stepKeys = append(stepKeys, struct {
			fk   string
			name string
		}{fk: fk, name: fd.Name()})
		path = path + "." + fd.Name()
		cur = fd.Type()
	}
	ops[0] = path
	var cands []placeCand
	tail := ""
	for i := len(stepKeys) - 1; i >= 0; i-- {
		if stepKeys[i].fk != "" {
			cands = append(cands, placeCand{key: stepKeys[i].fk, tail: tail})
		}
		tail = "." + stepKeys[i].name + tail
	}
	return cands
}

func (f *fn) evGoCall(bs *evBlockState, ev events.Event, ops []term, recvID, calleeID events.ValID, argIDs []events.ValID, pos token.Pos) {
	if len(ops) > 0 && ops[0] != "" {
		f.checkTetherEscape("passing "+f.evValLabel(bs, recvID)+" to a goroutine", ops[0], pos)
	}
	for i, aid := range argIDs {
		if ops[i+1] != "" {
			f.checkTetherEscape("passing "+f.evValLabel(bs, aid)+" to a goroutine", ops[i+1], pos)
		}
	}
	if calleeID != 0 {
		if ct := f.evValTerm(bs, calleeID); ct != "" {
			f.checkTetherEscape("passing "+f.evValLabel(bs, calleeID)+" to a goroutine", ct, pos)
		}
	}

	if anon := evDirectLitTarget(bs.eg.fn, ev); anon != nil {
		if cv := bs.eg.fn.ValOf(calleeID); cv != nil && cv.Kind == events.ValLocal && cv.DefBlock >= 0 {
			cdef := bs.eg.fn.Blocks[cv.DefBlock].Events[cv.DefEvent]
			if cdef.Kind == events.Closure {
				for _, op := range cdef.Ops {
					if op.Role == events.RoleBind {
						if tv := bs.eg.slotVar[op.Val]; tv != nil {
							if vt := f.st.env[tv]; vt != "" {
								cpos := evFirstFreeVarUsePos(anon, tv, pos)
								f.checkTetherEscape("capturing "+tv.Name()+" in a goroutine", vt, cpos)
							}
						}
					}
				}
			}
		}
		ct := f.evLitContract(anon, true)
		var given []Assert
		var childCt *Contract
		if ct != nil {
			childCt = new(Contract)
			b := binding{}
			for i := 1; i < len(ops); i++ {
				b = append(b, [2]string{ph("p", i-1), ops[i]})
			}
			for _, cl := range ct.Clauses {
				if cl.Verb != "requires" && cl.Verb != "borrows" {
					childCt.Clauses = append(childCt.Clauses, cl)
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
								f.take(a, pos, who)
							}
						}
						f.st = st
					}
					childCt.Clauses = append(childCt.Clauses, cl)
					continue
				}
				for _, a := range as {
					if len(a.Or) > 0 {
						f.report(pos, "a goroutine can't be offered a choice")
						continue
					}
					if _, ok := f.take(a, pos, "this goroutine requires"); ok {
						given = append(given, a)
					}
				}
			}
		}
		if f.reporting {
			f.evRunChildLit(anon, childCt, "goroutine", given, ops[1:])
		}
		return
	}

	fun, ct := f.evStaticCallee(ev)
	if ev.CallKind == events.CallInvoke {
		rLabel := f.evValLabel(bs, recvID)
		if len(ops) == 0 || ops[0] == "" || !f.st.entails(ne(ops[0], "nil")) {
			f.mayPanic(pos, "calling "+rLabel+" on nil interface")
		}
	} else if ev.CallKind == events.CallIndirect && calleeID != 0 {
		fnTerm := f.evValTerm(bs, calleeID)
		if fnTerm == "" || !f.st.entails(ne(fnTerm, "nil")) {
			f.mayPanic(pos, "calling nil "+f.evValLabel(bs, calleeID))
		}
	}
	embPlaces := f.evStepEmbeddedRecv(bs, bs.eg.fn, ev, fun, ct, ops, pos)
	if fun != nil {
		f.evCheckZeroTypeParams(ev, fun, pos)
	}
	if ct != nil {
		b := binding{{recvPH, ops[0]}}
		for i := 1; i < len(ops); i++ {
			b = append(b, [2]string{ph("p", i-1), ops[i]})
		}
		name := "goroutine"
		if fun != nil {
			name = fun.Name()
		}
		f.evFunctionArgs(bs, bs.eg.fn, ev, ct, b, name, pos)
		places := f.evPlaces(bs, bs.eg.fn, ev, "p")
		if len(embPlaces) > 0 {
			places[recvPH] = append(embPlaces, places[recvPH]...)
		}
		for _, cl := range ct.Clauses {
			switch cl.Verb {
			case "requires", "borrows", "uses":
				for _, a := range f.evLine(pos, cl, b, places) {
					f.take(a, pos, fmt.Sprintf("go %s requires", name))
				}
			case "clears":
				for _, a := range f.evLine(pos, cl, b, places) {
					f.clearTok(a)
				}
			}
		}
	}
}
