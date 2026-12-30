package check

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"

	"github.com/zeebo/pact/internal/events"
)

// sliceSafety summarizes which append and copy calls inside a function body
// cannot overwrite any existing element of a slice that another reference may
// observe, plus whether the function returns a freshly allocated slice.
// Per-call maps are keyed by call event Pos (matching call.Lparen).
type sliceSafety struct {
	safeAppendCalls map[token.Pos]bool
	safeAppendArgs  map[token.Pos]map[int]bool
	safeCopyCalls   map[token.Pos]bool
	appendParamOf   map[token.Pos]int
	argParamOf      map[token.Pos]map[int]int
	freshRet        bool
	freshIfNil      uint64
}

type evLoc struct {
	blk int
	idx int
}

// evFuncForNode finds the lowered *events.Func corresponding to a *ast.FuncDecl
// or *ast.FuncLit (or nil if unavailable).
func (c *checker) evFuncForNode(node ast.Node) *events.Func {
	epkg := c.eventsPkg()
	if epkg == nil || node == nil {
		return nil
	}
	switch n := node.(type) {
	case *ast.FuncDecl:
		if fn, ok := c.info.Defs[n.Name].(*types.Func); ok {
			return epkg.ByObj[fn]
		}
	case *ast.FuncLit:
		for _, ef := range epkg.Funcs {
			if ef.Kind == events.FuncLiteral && ef.Pos == n.Pos() {
				return ef
			}
		}
	}
	return nil
}

// analyzeSliceSafetyFromEvents identifies append/copy calls on ef (and its
// nested function literals) that write only to unaliased local slices or
// safe-append parameters, and computes fresh-slice return info for ef.
func (c *checker) analyzeSliceSafetyFromEvents(ef *events.Func, lookupOps func(*types.Func) zeroTypeParamFact) sliceSafety {
	res := sliceSafety{
		safeAppendCalls: map[token.Pos]bool{},
		safeAppendArgs:  map[token.Pos]map[int]bool{},
		safeCopyCalls:   map[token.Pos]bool{},
		appendParamOf:   map[token.Pos]int{},
		argParamOf:      map[token.Pos]map[int]int{},
	}
	if ef == nil || ef.Sig == nil || len(ef.Blocks) == 0 {
		return res
	}
	c.analyzeSliceSafetyOne(ef, lookupOps, &res, true)
	// Also merge per-call results from nested function literals so inlined
	// literals and closures inside ef get their own safe-append/copy facts.
	var mergeAnons func(parent *events.Func)
	mergeAnons = func(parent *events.Func) {
		for _, a := range parent.Anons {
			c.analyzeSliceSafetyOne(a, lookupOps, &res, false)
			mergeAnons(a)
		}
	}
	mergeAnons(ef)
	return res
}

func (c *checker) analyzeSliceSafetyOne(ef *events.Func, lookupOps func(*types.Func) zeroTypeParamFact, res *sliceSafety, computeRet bool) {
	if ef == nil || ef.Sig == nil || len(ef.Blocks) == 0 {
		return
	}
	sig := ef.Sig

	// Identify return value slots (the Alloc(s) loaded directly into Return).
	retSlots := map[events.ValID]int{} // slot ValID -> result index
	var ret0Slot events.ValID
	var ret0Named bool
	var ret0Direct []events.ValID
	hasRet := false
	for _, b := range ef.Blocks {
		for _, ev := range b.Events {
			if ev.Kind != events.Return {
				continue
			}
			hasRet = true
			for _, op := range ev.Ops {
				if op.Role != events.RoleResult {
					continue
				}
				v := ef.ValOf(op.Val)
				if v != nil && v.Kind == events.ValLocal && v.DefBlock >= 0 {
					def := ef.Blocks[v.DefBlock].Events[v.DefEvent]
					if def.Kind == events.Load && def.Sub == events.LoadMem {
						addrID := def.OpByRole(events.RoleAddr)
						retSlots[addrID] = op.Index
						if op.Index == 0 {
							ret0Slot = addrID
							if sig.Results().Len() > 0 {
								rn := sig.Results().At(0).Name()
								ret0Named = rn != "" && rn != "_"
							}
						}
						continue
					}
				}
				if op.Index == 0 {
					ret0Direct = append(ret0Direct, op.Val)
				}
			}
		}
	}

	// Identify candidate local and parameter slice Alloc slots.
	paramSlot := map[events.ValID]int{}  // slot ValID -> 0-based param index (excluding recv)
	paramByIdx := map[int]events.ValID{} // param index -> slot ValID
	localSlot := map[events.ValID]bool{} // local slice var Alloc slots (incl. named results, excl. unnamed retSlots & recv)
	var recvSlot events.ValID

	for _, ev := range ef.Blocks[0].Events {
		if ev.Kind == events.Store && ev.Sub == events.StoreMem {
			addrID := ev.OpByRole(events.RoleAddr)
			valID := ev.OpByRole(events.RoleValue)
			vv := ef.ValOf(valID)
			if vv != nil && vv.Kind == events.ValParam {
				pi := vv.ParamIndex
				if ef.HasRecv {
					if pi == 0 {
						recvSlot = addrID
						continue
					}
					pi--
				}
				if _, isSlice := under(vv.Type).(*types.Slice); isSlice {
					paramSlot[addrID] = pi
					paramByIdx[pi] = addrID
				}
			}
		}
	}

	for _, b := range ef.Blocks {
		for _, ev := range b.Events {
			if ev.Kind != events.Alloc || ev.Result == 0 {
				continue
			}
			if ev.Sub != events.AllocLocalVar && ev.Sub != events.AllocHeapVar {
				continue
			}
			if ev.Result == recvSlot {
				continue
			}
			if _, isParam := paramSlot[ev.Result]; isParam {
				continue
			}
			// Unnamed synthetic return slot is not a user local variable.
			if ri, isRet := retSlots[ev.Result]; isRet {
				if ri < sig.Results().Len() {
					rn := sig.Results().At(ri).Name()
					if rn == "" || rn == "_" {
						continue
					}
				}
			}
			v := ef.ValOf(ev.Result)
			if v == nil || v.Type == nil {
				continue
			}
			if p, ok := under(v.Type).(*types.Pointer); ok {
				if _, isSlice := under(p.Elem()).(*types.Slice); isSlice {
					localSlot[ev.Result] = true
				}
			}
		}
	}

	isCandidate := func(slot events.ValID) bool {
		if localSlot[slot] {
			return true
		}
		_, ok := paramSlot[slot]
		return ok
	}

	// Quick pre-scan for interesting calls and return type.
	retIsSlice := computeRet && sig.Results().Len() >= 1 && func() bool {
		_, ok := under(sig.Results().At(0).Type()).(*types.Slice)
		return ok
	}()
	var appendCalls []evLoc
	var copyCalls []evLoc
	var paramAppendCalls []evLoc
	var allStaticCalls []evLoc
	hasInteresting := retIsSlice
	for bi, b := range ef.Blocks {
		for ei, ev := range b.Events {
			if ev.Kind != events.Call || ev.Sub != events.CallDirect {
				continue
			}
			loc := evLoc{bi, ei}
			if ev.CallKind == events.CallBuiltin {
				switch ev.Builtin {
				case "append":
					appendCalls = append(appendCalls, loc)
					hasInteresting = true
				case "copy":
					copyCalls = append(copyCalls, loc)
					hasInteresting = true
				}
			} else if ev.CallKind == events.CallStatic && ev.Func != nil {
				allStaticCalls = append(allStaticCalls, loc)
				fn := evCallFunc(ev)
				if fn != nil && lookupOps != nil && len(lookupOps(fn).AppendParams) > 0 {
					paramAppendCalls = append(paramAppendCalls, loc)
					hasInteresting = true
				}
			}
		}
	}
	if !hasInteresting && len(allStaticCalls) == 0 {
		return
	}

	// Build use lists for every SSA ValID.
	uses := make([][]evLoc, len(ef.Vals))
	for bi, b := range ef.Blocks {
		for ei, ev := range b.Events {
			loc := evLoc{bi, ei}
			for _, op := range ev.Ops {
				if op.Val > 0 && int(op.Val) < len(uses) {
					uses[op.Val] = append(uses[op.Val], loc)
				}
			}
			for _, pe := range ev.PhiEdges {
				if pe.Val > 0 && int(pe.Val) < len(uses) {
					uses[pe.Val] = append(uses[pe.Val], loc)
				}
			}
			for _, sc := range ev.SelectCases {
				if sc.Chan > 0 && int(sc.Chan) < len(uses) {
					uses[sc.Chan] = append(uses[sc.Chan], loc)
				}
				if sc.Dir == events.SelectSend && sc.Send > 0 && int(sc.Send) < len(uses) {
					uses[sc.Send] = append(uses[sc.Send], loc)
				}
			}
		}
	}

	// Classify captured and addrTaken candidate slots, and collect range-over-func
	// synthetic closures (e.g. `for v := range seq { s = append(s, v) }`).
	captured := map[events.ValID]bool{}
	addrTaken := map[events.ValID]bool{}
	type rangeFuncBinding struct {
		anon       *events.Func
		fv         events.ValID
		slot       events.ValID
		closureLoc evLoc
	}
	var rangeFuncBindings []rangeFuncBinding
	classifySlot := func(slot events.ValID) {
		for _, u := range uses[slot] {
			ev := ef.Blocks[u.blk].Events[u.idx]
			switch ev.Kind {
			case events.Load:
				if ev.Sub == events.LoadMem && ev.OpByRole(events.RoleAddr) == slot {
					continue
				}
				addrTaken[slot] = true
			case events.Store:
				if ev.Sub == events.StoreMem && ev.OpByRole(events.RoleAddr) == slot {
					continue
				}
				addrTaken[slot] = true
			case events.Closure:
				if isRangeFuncClosure(ef, ev) {
					anon := ev.Func.Anon
					for _, op := range ev.Ops {
						if op.Role == events.RoleBind && op.Val == slot && op.Index < len(anon.FreeVars) {
							rangeFuncBindings = append(rangeFuncBindings, rangeFuncBinding{
								anon:       anon,
								fv:         anon.FreeVars[op.Index],
								slot:       slot,
								closureLoc: u,
							})
						}
					}
					continue
				}
				captured[slot] = true
			default:
				addrTaken[slot] = true
			}
		}
	}
	for slot := range localSlot {
		classifySlot(slot)
	}
	for slot := range paramSlot {
		classifySlot(slot)
	}

	// Inspect range-over-func bodies for any captured candidate slice slots.
	type rangeFuncAppend struct {
		pos        token.Pos
		slot       events.ValID
		closureLoc evLoc
	}
	var rfAppends []rangeFuncAppend
	for _, rfb := range rangeFuncBindings {
		if ok, positions := analyzeRangeFuncSliceFreeVar(rfb.anon, rfb.fv); ok {
			for _, pos := range positions {
				rfAppends = append(rfAppends, rangeFuncAppend{pos: pos, slot: rfb.slot, closureLoc: rfb.closureLoc})
			}
		} else {
			captured[rfb.slot] = true
		}
	}

	// Helper: check if two ValIDs denote the same pure expression (same ValID,
	// equal constants, or consecutive loads of the same un-mutated local slot).
	var samePureVal func(a, b events.ValID, blk int, depth int) bool
	samePureVal = func(a, b events.ValID, blk int, depth int) bool {
		if a == b && a != 0 {
			return true
		}
		if a == 0 || b == 0 || depth > 6 {
			return false
		}
		va, vb := ef.ValOf(a), ef.ValOf(b)
		if va == nil || vb == nil {
			return false
		}
		if va.Kind == events.ValConst && vb.Kind == events.ValConst {
			if va.IsNil && vb.IsNil {
				return true
			}
			if va.Const != nil && vb.Const != nil {
				return constant.Compare(va.Const, token.EQL, vb.Const)
			}
			return false
		}
		if va.Kind != events.ValLocal || vb.Kind != events.ValLocal || va.DefBlock < 0 || vb.DefBlock < 0 {
			return false
		}
		da := ef.Blocks[va.DefBlock].Events[va.DefEvent]
		db := ef.Blocks[vb.DefBlock].Events[vb.DefEvent]
		if da.Kind != db.Kind || da.Sub != db.Sub {
			return false
		}
		switch da.Kind {
		case events.Load:
			if da.Sub == events.LoadMem && va.DefBlock == vb.DefBlock {
				aa := da.OpByRole(events.RoleAddr)
				ab := db.OpByRole(events.RoleAddr)
				if aa != ab {
					return false
				}
				// Ensure it's a local non-addr-taken Alloc with no intervening store or call.
				av := ef.ValOf(aa)
				if av == nil || av.Kind != events.ValLocal || av.DefBlock < 0 {
					return false
				}
				adef := ef.Blocks[av.DefBlock].Events[av.DefEvent]
				if adef.Kind != events.Alloc || (adef.Sub != events.AllocLocalVar && adef.Sub != events.AllocHeapVar) {
					return false
				}
				if addrTaken[aa] || captured[aa] {
					return false
				}
				lo, hi := va.DefEvent, vb.DefEvent
				if lo > hi {
					lo, hi = hi, lo
				}
				for i := lo + 1; i < hi; i++ {
					mid := ef.Blocks[va.DefBlock].Events[i]
					if mid.Kind == events.Store && mid.OpByRole(events.RoleAddr) == aa {
						return false
					}
					if mid.Kind == events.Call && mid.CallKind != events.CallBuiltin {
						return false
					}
				}
				return true
			}
		case events.BinOp:
			if da.Op == db.Op {
				return samePureVal(da.OpByRole(events.RoleX), db.OpByRole(events.RoleX), blk, depth+1) &&
					samePureVal(da.OpByRole(events.RoleY), db.OpByRole(events.RoleY), blk, depth+1)
			}
		case events.Call:
			if da.CallKind == events.CallBuiltin && db.CallKind == events.CallBuiltin &&
				da.Builtin == db.Builtin && (da.Builtin == "len" || da.Builtin == "cap") {
				return samePureVal(da.OpByRole(events.RoleArg), db.OpByRole(events.RoleArg), blk, depth+1)
			}
		case events.Convert:
			if types.Identical(da.Type, db.Type) {
				return samePureVal(da.OpByRole(events.RoleBase), db.OpByRole(events.RoleBase), blk, depth+1)
			}
		}
		return false
	}

	// isFreshVal reports whether id evaluates to a fresh slice assuming slots
	// in freshSlots (and optional nilParamSlot) hold only fresh/nil slices.
	var isFreshVal func(id events.ValID, freshSlots map[events.ValID]bool, nilParamSlot events.ValID, depth int) bool
	isFreshVal = func(id events.ValID, freshSlots map[events.ValID]bool, nilParamSlot events.ValID, depth int) bool {
		if id == 0 || depth > 16 {
			return false
		}
		v := ef.ValOf(id)
		if v == nil {
			return false
		}
		if v.Kind == events.ValConst && v.IsNil {
			return true
		}
		if v.Kind != events.ValLocal || v.DefBlock < 0 {
			return false
		}
		def := ef.Blocks[v.DefBlock].Events[v.DefEvent]
		switch def.Kind {
		case events.Alloc:
			return def.Sub == events.AllocMakeSlice || def.Sub == events.AllocSliceLit
		case events.Load:
			if def.Sub == events.LoadMem {
				addr := def.OpByRole(events.RoleAddr)
				if freshSlots != nil && freshSlots[addr] {
					return true
				}
				if nilParamSlot != 0 && addr == nilParamSlot {
					return true
				}
				if av := ef.ValOf(addr); av != nil && av.Kind == events.ValLocal && av.DefBlock >= 0 {
					adef := ef.Blocks[av.DefBlock].Events[av.DefEvent]
					if adef.Kind == events.Alloc && adef.Sub == events.AllocCompLit {
						return true
					}
				}
			}
		case events.Addr:
			if def.Sub == events.AddrSlice {
				return isFreshVal(def.OpByRole(events.RoleBase), freshSlots, nilParamSlot, depth+1)
			}
		case events.Convert:
			return isFreshVal(def.OpByRole(events.RoleBase), freshSlots, nilParamSlot, depth+1)
		case events.Call:
			if def.CallKind == events.CallBuiltin && def.Builtin == "append" {
				return isFreshVal(def.OpByRole(events.RoleArg), freshSlots, nilParamSlot, depth+1)
			}
			if def.CallKind == events.CallStatic && lookupOps != nil {
				if fn := evCallFunc(def); fn != nil {
					ops := lookupOps(fn)
					if ops.FreshRet {
						return true
					}
					if ops.FreshIfNil != 0 {
						for _, op := range def.Ops {
							if op.Role == events.RoleArg && op.Index < 64 && ops.FreshIfNil&(1<<op.Index) != 0 {
								if isFreshVal(op.Val, freshSlots, nilParamSlot, depth+1) {
									return true
								}
							}
						}
					}
				}
			}
		}
		return false
	}

	// isSafeAppendBase reports whether id is directly safe to append to without
	// overwriting any aliased backing array (nil, make, slice lit, s[:hi:hi],
	// s[:cap(s)], slices.Clip, or FreshRet/FreshIfNil call).
	var isSafeAppendBase func(id events.ValID, blk int, depth int) bool
	isSafeAppendBase = func(id events.ValID, blk int, depth int) bool {
		if id == 0 || depth > 16 {
			return false
		}
		if isFreshVal(id, nil, 0, depth) {
			return true
		}
		v := ef.ValOf(id)
		if v == nil || v.Kind != events.ValLocal || v.DefBlock < 0 {
			return false
		}
		def := ef.Blocks[v.DefBlock].Events[v.DefEvent]
		switch def.Kind {
		case events.Addr:
			if def.Sub == events.AddrSlice {
				base := def.OpByRole(events.RoleBase)
				high := def.OpByRole(events.RoleHigh)
				maxV := def.OpByRole(events.RoleMax)
				if maxV != 0 && high != 0 && samePureVal(high, maxV, v.DefBlock, 0) {
					return true
				}
				if maxV == 0 && high != 0 {
					if hv := ef.ValOf(high); hv != nil && hv.Kind == events.ValLocal && hv.DefBlock >= 0 {
						hdef := ef.Blocks[hv.DefBlock].Events[hv.DefEvent]
						if hdef.Kind == events.Call && hdef.CallKind == events.CallBuiltin && hdef.Builtin == "cap" {
							if samePureVal(base, hdef.OpByRole(events.RoleArg), v.DefBlock, 0) {
								return true
							}
						}
					}
				}
			}
		case events.Convert:
			return isSafeAppendBase(def.OpByRole(events.RoleBase), blk, depth+1)
		case events.Call:
			if def.CallKind == events.CallStatic {
				if fn := evCallFunc(def); fn != nil && funcKey(fn) == "slices.Clip" {
					return true
				}
			}
		}
		return false
	}

	// Mark literal/nil/clipped/fresh safe args on all static calls (used by
	// inferZeroTypeParamsFromEvents even before AppendParams converges).
	for _, loc := range allStaticCalls {
		ev := ef.Blocks[loc.blk].Events[loc.idx]
		if !ev.Pos.IsValid() {
			continue
		}
		for _, op := range ev.Ops {
			if op.Role == events.RoleArg && isSafeAppendBase(op.Val, loc.blk, 0) {
				if res.safeAppendArgs[ev.Pos] == nil {
					res.safeAppendArgs[ev.Pos] = map[int]bool{}
				}
				res.safeAppendArgs[ev.Pos][op.Index] = true
			}
		}
	}
	if !hasInteresting {
		return
	}

	// Helper: check if value id is ONLY stored directly into slot (or returned
	// via an unnamed return slot).
	storedOnlyInto := func(valID events.ValID) (dstSlot events.ValID, isTailRet bool) {
		if valID == 0 || len(uses[valID]) != 1 {
			return 0, false
		}
		u := uses[valID][0]
		uev := ef.Blocks[u.blk].Events[u.idx]
		if uev.Kind == events.Store && uev.Sub == events.StoreMem && uev.OpByRole(events.RoleValue) == valID {
			addr := uev.OpByRole(events.RoleAddr)
			if isCandidate(addr) {
				return addr, false
			}
			if _, isRet := retSlots[addr]; isRet {
				return 0, true
			}
		}
		if uev.Kind == events.Return {
			return 0, true
		}
		return 0, false
	}

	// Recognize self-append and tail-append calls, and slices.Grow patterns.
	// selfAppendLoad maps the LoadMem ValID of arg0 -> the call evLoc.
	selfAppendLoad := map[events.ValID]evLoc{}
	tailAppendCall := map[evLoc]bool{}
	callAssignsSlot := map[evLoc]events.ValID{}
	growSliceLoad := map[events.ValID]bool{} // LoadMem ValID used in `s = append(s[:cap(s)], ...)[:len(s)]`

	recordSelfAppend := func(callLoc evLoc, argVal events.ValID, callRes events.ValID) {
		if argVal == 0 || callRes == 0 {
			return
		}
		av := ef.ValOf(argVal)
		if av == nil || av.Kind != events.ValLocal || av.DefBlock < 0 {
			return
		}
		adef := ef.Blocks[av.DefBlock].Events[av.DefEvent]
		if adef.Kind != events.Load || adef.Sub != events.LoadMem {
			return
		}
		slot := adef.OpByRole(events.RoleAddr)
		if !isCandidate(slot) {
			return
		}
		dst, isTail := storedOnlyInto(callRes)
		if dst == slot {
			selfAppendLoad[argVal] = callLoc
			callAssignsSlot[callLoc] = slot
		} else if isTail {
			selfAppendLoad[argVal] = callLoc
			tailAppendCall[callLoc] = true
		}
	}

	for _, loc := range appendCalls {
		ev := ef.Blocks[loc.blk].Events[loc.idx]
		arg0 := ev.OpByRole(events.RoleArg)
		recordSelfAppend(loc, arg0, ev.Result)
		// Also detect slices.Grow pattern: s = append(s[:cap(s)], ...)[:len(s)]
		if arg0 != 0 && ev.Result != 0 {
			if av := ef.ValOf(arg0); av != nil && av.Kind == events.ValLocal && av.DefBlock >= 0 {
				slDef := ef.Blocks[av.DefBlock].Events[av.DefEvent]
				if slDef.Kind == events.Addr && slDef.Sub == events.AddrSlice {
					baseID := slDef.OpByRole(events.RoleBase)
					if bv := ef.ValOf(baseID); bv != nil && bv.Kind == events.ValLocal && bv.DefBlock >= 0 {
						ldDef := ef.Blocks[bv.DefBlock].Events[bv.DefEvent]
						if ldDef.Kind == events.Load && ldDef.Sub == events.LoadMem {
							slot := ldDef.OpByRole(events.RoleAddr)
							if isCandidate(slot) {
								dst, _ := storedOnlyInto(ev.Result)
								if dst == slot {
									growSliceLoad[baseID] = true
								} else if len(uses[ev.Result]) == 1 {
									u := uses[ev.Result][0]
									uev := ef.Blocks[u.blk].Events[u.idx]
									if uev.Kind == events.Addr && uev.Sub == events.AddrSlice && uev.OpByRole(events.RoleBase) == ev.Result {
										if dst2, _ := storedOnlyInto(uev.Result); dst2 == slot {
											growSliceLoad[baseID] = true
										}
									}
								}
							}
						}
					}
				}
			}
		}
	}
	for _, loc := range paramAppendCalls {
		ev := ef.Blocks[loc.blk].Events[loc.idx]
		fn := evCallFunc(ev)
		if fn == nil || lookupOps == nil {
			continue
		}
		ops := lookupOps(fn)
		if len(ops.AppendParams) == 1 {
			ap := ops.AppendParams[0]
			for _, op := range ev.Ops {
				if op.Role == events.RoleArg && op.Index == ap.Param {
					recordSelfAppend(loc, op.Val, ev.Result)
					break
				}
			}
		}
	}

	// Mark copy(v, ...) / copy(v[lo:], ...) destination loads.
	copyDstSlot := map[evLoc]events.ValID{}
	copyUseLoad := map[events.ValID]bool{}
	for _, loc := range copyCalls {
		ev := ef.Blocks[loc.blk].Events[loc.idx]
		arg0 := ev.OpByRole(events.RoleArg)
		if arg0 == 0 {
			continue
		}
		v := ef.ValOf(arg0)
		if v == nil || v.Kind != events.ValLocal || v.DefBlock < 0 {
			continue
		}
		def := ef.Blocks[v.DefBlock].Events[v.DefEvent]
		if def.Kind == events.Load && def.Sub == events.LoadMem {
			slot := def.OpByRole(events.RoleAddr)
			if localSlot[slot] {
				copyUseLoad[arg0] = true
				copyDstSlot[loc] = slot
			}
		} else if def.Kind == events.Addr && def.Sub == events.AddrSlice {
			baseID := def.OpByRole(events.RoleBase)
			if bv := ef.ValOf(baseID); bv != nil && bv.Kind == events.ValLocal && bv.DefBlock >= 0 {
				bdef := ef.Blocks[bv.DefBlock].Events[bv.DefEvent]
				if bdef.Kind == events.Load && bdef.Sub == events.LoadMem {
					slot := bdef.OpByRole(events.RoleAddr)
					if localSlot[slot] {
						copyUseLoad[baseID] = true
						copyDstSlot[loc] = slot
					}
				}
			}
		}
	}

	// Classify stores into candidate slots (excluding initial param-to-slot store in block 0).
	badAssign := map[events.ValID]bool{}
	notFreshLocal := map[events.ValID]bool{}
	nonNilParamReassigned := map[int]bool{}
	type localStore struct {
		slot events.ValID
		val  events.ValID
	}
	var localStores []localStore
	freshOnlySlots := map[events.ValID]bool{}
	for slot := range localSlot {
		freshOnlySlots[slot] = true
	}

	for bi, b := range ef.Blocks {
		for ei, ev := range b.Events {
			if ev.Kind != events.Store || ev.Sub != events.StoreMem {
				continue
			}
			slot := ev.OpByRole(events.RoleAddr)
			if !isCandidate(slot) {
				continue
			}
			valID := ev.OpByRole(events.RoleValue)
			// Skip entry-block parameter copy store.
			if bi == 0 {
				if vv := ef.ValOf(valID); vv != nil && vv.Kind == events.ValParam {
					continue
				}
			}
			if localSlot[slot] {
				localStores = append(localStores, localStore{slot, valID})
			}
			// Check if valID is a self-append result assigned back to slot.
			isSelfApp := false
			if vv := ef.ValOf(valID); vv != nil && vv.Kind == events.ValLocal && vv.DefBlock >= 0 {
				defLoc := evLoc{vv.DefBlock, vv.DefEvent}
				if callAssignsSlot[defLoc] == slot {
					isSelfApp = true
				}
			}
			if isSelfApp {
				continue
			}
			if pi, isParam := paramSlot[slot]; isParam {
				badAssign[slot] = true
				if !isFreshVal(valID, nil, slot, 0) {
					nonNilParamReassigned[pi] = true
				}
			} else if !isFreshVal(valID, nil, 0, 0) {
				badAssign[slot] = true
				notFreshLocal[slot] = true
			}
			_ = ei
		}
	}

	// Classify every LoadMem from a candidate slot to find alias uses and elemAddr uses.
	aliasAppendLocs := map[events.ValID][]evLoc{}
	aliasCopyLocs := map[events.ValID][]evLoc{}
	elemAddrLocs := map[events.ValID][]evLoc{}
	freshRetAlias := map[events.ValID]bool{}

	// Helper: is an AddrIndex result only ever directly loaded/stored (not &s[i])?
	isDirectElemAccessOnly := func(addrID events.ValID) bool {
		cur := []events.ValID{addrID}
		for len(cur) > 0 {
			id := cur[len(cur)-1]
			cur = cur[:len(cur)-1]
			for _, u := range uses[id] {
				uev := ef.Blocks[u.blk].Events[u.idx]
				switch uev.Kind {
				case events.Load:
					if uev.Sub == events.LoadMem && uev.OpByRole(events.RoleAddr) == id {
						continue
					}
					return false
				case events.Store:
					if uev.Sub == events.StoreMem && uev.OpByRole(events.RoleAddr) == id {
						continue
					}
					return false
				case events.Addr:
					if (uev.Sub == events.AddrField || uev.Sub == events.AddrIndex) && uev.OpByRole(events.RoleBase) == id {
						cur = append(cur, uev.Result)
						continue
					}
					return false
				default:
					return false
				}
			}
		}
		return true
	}

	isNonAliasUse := func(loadID events.ValID, slot events.ValID, u evLoc, forCopy bool) bool {
		uev := ef.Blocks[u.blk].Events[u.idx]
		if _, ok := selfAppendLoad[loadID]; ok && u == selfAppendLoad[loadID] {
			return true
		}
		if forCopy && copyUseLoad[loadID] {
			if uev.Kind == events.Call && uev.CallKind == events.CallBuiltin && uev.Builtin == "copy" {
				return true
			}
			if uev.Kind == events.Addr && uev.Sub == events.AddrSlice && uev.OpByRole(events.RoleBase) == loadID {
				allCopy := len(uses[uev.Result]) > 0
				for _, su := range uses[uev.Result] {
					sev := ef.Blocks[su.blk].Events[su.idx]
					if sev.Kind != events.Call || sev.CallKind != events.CallBuiltin || sev.Builtin != "copy" {
						allCopy = false
						break
					}
				}
				if allCopy {
					return true
				}
			}
		}
		switch uev.Kind {
		case events.Call:
			if uev.CallKind == events.CallBuiltin && (uev.Builtin == "len" || uev.Builtin == "cap") {
				return true
			}
		case events.BinOp:
			if uev.Op == token.EQL || uev.Op == token.NEQ {
				other := uev.OpByRole(events.RoleY)
				if other == loadID {
					other = uev.OpByRole(events.RoleX)
				}
				if ov := ef.ValOf(other); ov != nil && ov.Kind == events.ValConst && ov.IsNil {
					return true
				}
			}
		case events.Addr:
			if uev.Sub == events.AddrIndex && uev.OpByRole(events.RoleBase) == loadID {
				return true
			}
			if forCopy && uev.Sub == events.AddrSlice && uev.OpByRole(events.RoleBase) == loadID {
				allCopy := len(uses[uev.Result]) > 0
				for _, su := range uses[uev.Result] {
					sev := ef.Blocks[su.blk].Events[su.idx]
					if sev.Kind != events.Call || sev.CallKind != events.CallBuiltin || sev.Builtin != "copy" {
						allCopy = false
						break
					}
				}
				if allCopy {
					return true
				}
			}
		}
		return false
	}

	isFreshRetAllowedUse := func(loadID events.ValID, slot events.ValID, u evLoc) bool {
		if isNonAliasUse(loadID, slot, u, true) {
			return true
		}
		uev := ef.Blocks[u.blk].Events[u.idx]
		if uev.Kind == events.Return {
			for _, op := range uev.Ops {
				if op.Role == events.RoleResult && op.Index == 0 && op.Val == loadID {
					return true
				}
			}
		}
		if uev.Kind == events.Store && uev.Sub == events.StoreMem && uev.OpByRole(events.RoleValue) == loadID {
			if ret0Slot != 0 && uev.OpByRole(events.RoleAddr) == ret0Slot {
				return true
			}
		}
		if growSliceLoad[loadID] && uev.Kind == events.Addr && uev.Sub == events.AddrSlice && uev.OpByRole(events.RoleBase) == loadID {
			return true
		}
		return false
	}

	for bi, b := range ef.Blocks {
		for ei, ev := range b.Events {
			if ev.Kind != events.Load || ev.Sub != events.LoadMem || ev.Result == 0 {
				continue
			}
			slot := ev.OpByRole(events.RoleAddr)
			if !isCandidate(slot) {
				continue
			}
			loadID := ev.Result
			// Track &s[i] escaping element addresses.
			for _, u := range uses[loadID] {
				uev := ef.Blocks[u.blk].Events[u.idx]
				if uev.Kind == events.Addr && uev.Sub == events.AddrIndex && uev.OpByRole(events.RoleBase) == loadID {
					if !isDirectElemAccessOnly(uev.Result) {
						elemAddrLocs[slot] = append(elemAddrLocs[slot], u)
					}
				}
				if !isFreshRetAllowedUse(loadID, slot, u) {
					freshRetAlias[slot] = true
				}
				if badAssign[slot] || captured[slot] || addrTaken[slot] {
					continue
				}
				if !isNonAliasUse(loadID, slot, u, false) {
					aliasAppendLocs[slot] = append(aliasAppendLocs[slot], evLoc{bi, ei})
				}
				if localSlot[slot] && !isNonAliasUse(loadID, slot, u, true) {
					aliasCopyLocs[slot] = append(aliasCopyLocs[slot], evLoc{bi, ei})
				}
			}
		}
	}

	// anyLocReaches reports whether any source location can execute before target
	// on any CFG path (including loop back-edges).
	anyLocReaches := func(sources []evLoc, target evLoc) bool {
		if len(sources) == 0 {
			return false
		}
		reachBlk := make([]bool, len(ef.Blocks))
		var queue []int
		for _, p := range ef.Blocks[target.blk].Preds {
			if !reachBlk[p] {
				reachBlk[p] = true
				queue = append(queue, p)
			}
		}
		for len(queue) > 0 {
			cur := queue[0]
			queue = queue[1:]
			for _, p := range ef.Blocks[cur].Preds {
				if !reachBlk[p] {
					reachBlk[p] = true
					queue = append(queue, p)
				}
			}
		}
		for _, src := range sources {
			if src.blk == target.blk {
				if src.idx < target.idx || reachBlk[target.blk] {
					return true
				}
			} else if reachBlk[src.blk] {
				return true
			}
		}
		return false
	}

	// Classify append calls.
	for _, loc := range appendCalls {
		ev := ef.Blocks[loc.blk].Events[loc.idx]
		if !ev.Pos.IsValid() {
			continue
		}
		arg0 := ev.OpByRole(events.RoleArg)
		if isSafeAppendBase(arg0, loc.blk, 0) {
			res.safeAppendCalls[ev.Pos] = true
			continue
		}
		av := ef.ValOf(arg0)
		if av == nil || av.Kind != events.ValLocal || av.DefBlock < 0 {
			continue
		}
		adef := ef.Blocks[av.DefBlock].Events[av.DefEvent]
		if adef.Kind != events.Load || adef.Sub != events.LoadMem {
			continue
		}
		slot := adef.OpByRole(events.RoleAddr)
		if !isCandidate(slot) || badAssign[slot] || captured[slot] || addrTaken[slot] {
			continue
		}
		if callAssignsSlot[loc] != slot && !tailAppendCall[loc] {
			continue
		}
		if anyLocReaches(aliasAppendLocs[slot], loc) {
			continue
		}
		if localSlot[slot] {
			res.safeAppendCalls[ev.Pos] = true
		} else if pi, isParam := paramSlot[slot]; isParam {
			res.appendParamOf[ev.Pos] = pi
		}
	}

	// Classify range-over-func self-append calls on candidate slots (e.g. slices.AppendSeq).
	for _, rfa := range rfAppends {
		slot := rfa.slot
		if !rfa.pos.IsValid() || badAssign[slot] || captured[slot] || addrTaken[slot] {
			continue
		}
		if anyLocReaches(aliasAppendLocs[slot], rfa.closureLoc) {
			continue
		}
		if localSlot[slot] {
			res.safeAppendCalls[rfa.pos] = true
		} else if pi, isParam := paramSlot[slot]; isParam {
			res.appendParamOf[rfa.pos] = pi
		}
	}

	// Classify copy calls.
	for _, loc := range copyCalls {
		ev := ef.Blocks[loc.blk].Events[loc.idx]
		if !ev.Pos.IsValid() {
			continue
		}
		slot := copyDstSlot[loc]
		if slot == 0 || badAssign[slot] || captured[slot] || addrTaken[slot] {
			continue
		}
		if anyLocReaches(aliasCopyLocs[slot], loc) || anyLocReaches(elemAddrLocs[slot], loc) {
			continue
		}
		res.safeCopyCalls[ev.Pos] = true
	}

	// Classify arguments to generic calls with AppendParams.
	for _, loc := range paramAppendCalls {
		ev := ef.Blocks[loc.blk].Events[loc.idx]
		if !ev.Pos.IsValid() {
			continue
		}
		fn := evCallFunc(ev)
		if fn == nil || lookupOps == nil {
			continue
		}
		ops := lookupOps(fn)
		for _, ap := range ops.AppendParams {
			var argID events.ValID
			for _, op := range ev.Ops {
				if op.Role == events.RoleArg && op.Index == ap.Param {
					argID = op.Val
					break
				}
			}
			if argID == 0 {
				continue
			}
			if isSafeAppendBase(argID, loc.blk, 0) {
				if res.safeAppendArgs[ev.Pos] == nil {
					res.safeAppendArgs[ev.Pos] = map[int]bool{}
				}
				res.safeAppendArgs[ev.Pos][ap.Param] = true
				continue
			}
			av := ef.ValOf(argID)
			if av == nil || av.Kind != events.ValLocal || av.DefBlock < 0 {
				continue
			}
			adef := ef.Blocks[av.DefBlock].Events[av.DefEvent]
			if adef.Kind != events.Load || adef.Sub != events.LoadMem {
				continue
			}
			slot := adef.OpByRole(events.RoleAddr)
			if !isCandidate(slot) || badAssign[slot] || captured[slot] || addrTaken[slot] {
				continue
			}
			if callAssignsSlot[loc] != slot && !tailAppendCall[loc] {
				continue
			}
			if anyLocReaches(aliasAppendLocs[slot], loc) {
				continue
			}
			if localSlot[slot] {
				if res.safeAppendArgs[ev.Pos] == nil {
					res.safeAppendArgs[ev.Pos] = map[int]bool{}
				}
				res.safeAppendArgs[ev.Pos][ap.Param] = true
			} else if pi, isParam := paramSlot[slot]; isParam {
				if res.argParamOf[ev.Pos] == nil {
					res.argParamOf[ev.Pos] = map[int]int{}
				}
				res.argParamOf[ev.Pos][ap.Param] = pi
			}
		}
	}

	// Compute freshRet and freshIfNil if result 0 is a slice.
	if retIsSlice && hasRet {
		checkFreshRet := func(nilParam int) bool {
			var nilParamSlot events.ValID
			if nilParam >= 0 {
				nilParamSlot = paramByIdx[nilParam]
				if nonNilParamReassigned[nilParam] || freshRetAlias[nilParamSlot] || len(elemAddrLocs[nilParamSlot]) > 0 {
					return false
				}
			}
			freshLocs := map[events.ValID]bool{}
			for slot := range freshOnlySlots {
				if !notFreshLocal[slot] && !captured[slot] && !addrTaken[slot] && !freshRetAlias[slot] && len(elemAddrLocs[slot]) == 0 {
					freshLocs[slot] = true
				}
			}
			for {
				changed := false
				for _, ls := range localStores {
					if !freshLocs[ls.slot] {
						continue
					}
					if !isFreshVal(ls.val, freshLocs, nilParamSlot, 0) {
						delete(freshLocs, ls.slot)
						changed = true
					}
				}
				if !changed {
					break
				}
			}
			if ret0Named {
				if ret0Slot == 0 || !freshLocs[ret0Slot] {
					return false
				}
			} else if ret0Slot != 0 {
				// Every store into the unnamed return-0 slot must be fresh.
				for _, u := range uses[ret0Slot] {
					uev := ef.Blocks[u.blk].Events[u.idx]
					if uev.Kind == events.Store && uev.Sub == events.StoreMem && uev.OpByRole(events.RoleAddr) == ret0Slot {
						if !isFreshVal(uev.OpByRole(events.RoleValue), freshLocs, nilParamSlot, 0) {
							return false
						}
					}
				}
			}
			for _, dv := range ret0Direct {
				if !isFreshVal(dv, freshLocs, nilParamSlot, 0) {
					return false
				}
			}
			return true
		}
		res.freshRet = checkFreshRet(-1)
		if !res.freshRet {
			for slot, pi := range paramSlot {
				if pi < 64 && !captured[slot] && !addrTaken[slot] && checkFreshRet(pi) {
					res.freshIfNil |= uint64(1) << pi
				}
			}
		}
	}
}

func isRangeFuncClosure(ef *events.Func, ev events.Event) bool {
	if ev.Kind != events.Closure || ev.Func == nil || ev.Func.Kind != events.FuncLiteral || ev.Func.Anon == nil {
		return false
	}
	for _, op := range ev.Ops {
		if op.Role == events.RoleBind && op.Index == 0 {
			v := ef.ValOf(op.Val)
			if v != nil && v.Kind == events.ValLocal && v.DefBlock >= 0 {
				def := ef.Blocks[v.DefBlock].Events[v.DefEvent]
				if def.Kind == events.Alloc && def.Sub == events.AllocSynthetic &&
					len(v.Name) >= 5 && v.Name[:5] == "jump$" {
					return true
				}
			}
		}
	}
	return false
}

// analyzeRangeFuncSliceFreeVar checks whether a range-over-func closure only
// uses freevar fv via non-aliasing operations or self-append (`fv = append(fv, ...)`),
// returning the Pos of each such self-append call.
func analyzeRangeFuncSliceFreeVar(anon *events.Func, fv events.ValID) (bool, []token.Pos) {
	if anon == nil || fv == 0 {
		return false, nil
	}
	uses := make([][]evLoc, len(anon.Vals))
	for bi, b := range anon.Blocks {
		for ei, ev := range b.Events {
			loc := evLoc{bi, ei}
			for _, op := range ev.Ops {
				if op.Val > 0 && int(op.Val) < len(uses) {
					uses[op.Val] = append(uses[op.Val], loc)
				}
			}
			for _, pe := range ev.PhiEdges {
				if pe.Val > 0 && int(pe.Val) < len(uses) {
					uses[pe.Val] = append(uses[pe.Val], loc)
				}
			}
		}
	}
	var appendPositions []token.Pos
	selfAppRes := map[events.ValID]bool{}
	for _, u := range uses[fv] {
		ev := anon.Blocks[u.blk].Events[u.idx]
		if ev.Kind == events.Load && ev.Sub == events.LoadMem && ev.OpByRole(events.RoleAddr) == fv && ev.Result != 0 {
			for _, lu := range uses[ev.Result] {
				lev := anon.Blocks[lu.blk].Events[lu.idx]
				if lev.Kind == events.Call && lev.CallKind == events.CallBuiltin && lev.Builtin == "append" && lev.OpByRole(events.RoleArg) == ev.Result && lev.Result != 0 {
					if len(uses[lev.Result]) == 1 {
						su := uses[lev.Result][0]
						sev := anon.Blocks[su.blk].Events[su.idx]
						if sev.Kind == events.Store && sev.Sub == events.StoreMem && sev.OpByRole(events.RoleAddr) == fv && sev.OpByRole(events.RoleValue) == lev.Result {
							selfAppRes[lev.Result] = true
							appendPositions = append(appendPositions, lev.Pos)
							continue
						}
					}
					return false, nil
				}
				if lev.Kind == events.Call && lev.CallKind == events.CallBuiltin && (lev.Builtin == "len" || lev.Builtin == "cap") {
					continue
				}
				if lev.Kind == events.BinOp && (lev.Op == token.EQL || lev.Op == token.NEQ) {
					other := lev.OpByRole(events.RoleY)
					if other == ev.Result {
						other = lev.OpByRole(events.RoleX)
					}
					if ov := anon.ValOf(other); ov != nil && ov.Kind == events.ValConst && ov.IsNil {
						continue
					}
				}
				return false, nil
			}
			continue
		}
		if ev.Kind == events.Store && ev.Sub == events.StoreMem && ev.OpByRole(events.RoleAddr) == fv {
			continue
		}
		return false, nil
	}
	// Every store to fv must be a self-append result.
	for _, u := range uses[fv] {
		ev := anon.Blocks[u.blk].Events[u.idx]
		if ev.Kind == events.Store && ev.Sub == events.StoreMem && ev.OpByRole(events.RoleAddr) == fv {
			if !selfAppRes[ev.OpByRole(events.RoleValue)] {
				return false, nil
			}
		}
	}
	return true, appendPositions
}

func evCallFunc(ev events.Event) *types.Func {
	if ev.Func == nil {
		return nil
	}
	if ev.Func.Origin != nil {
		return ev.Func.Origin
	}
	if ev.Func.Target != nil {
		return ev.Func.Target
	}
	return ev.Func.Obj
}
