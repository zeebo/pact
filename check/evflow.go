package check

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"

	"github.com/zeebo/pact/internal/events"
)

// evGraph holds the CFG metadata and pre-scanned per-function facts for one
// lowered *events.Func (either the outermost function or an inlined literal).
type evGraph struct {
	fn            *events.Func
	reach         [][]bool
	site          map[string]int
	synthVar      map[events.ValID]*types.Var   // synthetic *types.Var for cross-block SSA vals & Phis
	ownerVar      map[events.ValID]*types.Var   // synthetic *types.Var for cross-block evAddrMeta.owner
	idxVar        map[events.ValID]*types.Var   // synthetic *types.Var for cross-block evAddrMeta.idxTerm
	tupleVars     map[events.ValID][]*types.Var // synthetic *types.Var per tuple elem for cross-block tuples
	resVars       []*types.Var                  // synthetic *types.Var per result for inlined literal exits
	slotVar       map[events.ValID]*types.Var   // Alloc/FreeVar ValID -> *types.Var
	varSlot       map[*types.Var]events.ValID   // *types.Var -> Alloc/FreeVar ValID
	paramSlot     map[events.ValID]int          // Alloc slot -> param index (0=recv if HasRecv)
	retSlots      map[events.ValID]int          // Alloc slot -> result index
	isNamedRes    map[events.ValID]bool         // true if named result slot
	synthSlots    map[events.ValID]bool         // AllocSynthetic ValIDs
	uses          [][]evLoc                     // ValID -> all use locations in fn
	loopInvs      map[int][]*events.GhostData   // block index -> loop invariant ghosts at start of block
	phiTargets    map[int][]events.Event        // block index -> Phi events at start of block
	compLits      map[events.ValID]bool         // AllocCompLit ValIDs
	lastInitStore map[evLoc]events.ValID        // location of last FlagInit store -> AllocCompLit ValID
	compHasInit   map[events.ValID]bool         // AllocCompLit ValID -> has at least one FlagInit store
	inlined       map[*events.Func]bool         // child literals inlined at direct/defer call
	fnArgLits     map[*events.Func]bool         // child literals checked by evFunctionArgs
	fnArgVals     map[events.ValID]bool         // ValIDs passed solely as //pact:fn arguments
	litBySlot     map[events.ValID]*events.Func
	selectEvents  map[events.ValID]events.Event // Select ValID -> Select event
	// Per-ValID provenance populated during execution so values defined in a
	// dominating block keep their metadata when used in later basic blocks.
	addrMeta map[events.ValID]evAddrMeta
	fieldOf  map[events.ValID]evAddrMeta
	selects  map[events.ValID]evSelectMeta
	mapLoads map[events.ValID]evMapMeta
	asserts  map[events.ValID]evAssertMeta
	// rechecks maps a call/recv event location to earlier non-dependent events in
	// the same Go statement that Go's evaluation order allows to execute after it.
	rechecks map[evLoc][]evLoc
}

// evAddrMeta records the memory provenance of an address ValID (Alloc, AddrField,
// AddrIndex, AddrSlice, ValGlobal, etc.) within a block.
type evAddrMeta struct {
	kind        evAddrKind
	baseVal     events.ValID
	owner       term
	label       string
	baseKey     string // struct type/field key before field step
	structKey   string // struct type/field key after field step
	field       *types.Var
	fieldKey    string
	behindPtr   bool
	isCompLit   bool
	elemType    types.Type
	idxTerm     term
	idxLabel    string
	tethers     []tether   // tethers inherited from confined/tethered values (flow to loaded field values)
	addrTethers []tether   // tethers on the address itself (includes covered-memory fieldTethers; flows through AddrField/AddrIndex, NOT to unconfined LoadMem)
	invKind     string     // "invariant" or "element invariant"
	invName     string     // field, variable, or slice type name carrying the invariant
	invDepth    int        // 0 = direct invariant target; >0 = subfield/element inside it
	sliceLitT   types.Type // named slice type for AllocSliceLit (e.g. badValidRoots)
	ownedElem   types.Type // enclosing owned struct type along non-pointer chain
	constField  string     // label of enclosing immutable //pact:const field along non-pointer chain
}

type evAddrKind uint8

const (
	evAddrNone evAddrKind = iota
	evAddrLocalSlot
	evAddrField
	evAddrIndex
	evAddrGlobal
	evAddrCompLit
	evAddrSynthetic
)

type evSelectMeta struct {
	cases  []events.SelectCase
	chans  []term
	sends  []term
	idxVal events.ValID
}

type evMapMeta struct {
	mapVal  events.ValID
	keyVal  events.ValID
	mapTerm term
	mapKey  string
	keyTerm term
	valTerm term
}

type evAssertMeta struct {
	baseVal  events.ValID
	baseTerm term
	toType   types.Type
	valTerm  term
}

// evBlockState holds ephemeral per-block SSA value caches while stepping
// through a basic block's events. Cross-block metadata lives on evGraph
// (and cross-block terms live in f.st.env via evGraph.synthVar/ownerVar/tupleVars).
type evBlockState struct {
	eg     *evGraph
	blk    *events.Block
	terms  map[events.ValID]term
	atoms  map[events.ValID]Atom
	tuples map[events.ValID][]term
}

func newEvBlockState(eg *evGraph, b *events.Block) *evBlockState {
	return &evBlockState{
		eg:     eg,
		blk:    b,
		terms:  map[events.ValID]term{},
		atoms:  map[events.ValID]Atom{},
		tuples: map[events.ValID][]term{},
	}
}

func (f *fn) evGraph(ef *events.Func) *evGraph {
	if g := f.evGraphs[ef]; g != nil {
		return g
	}
	n := len(ef.Blocks)
	reach := make([][]bool, n)
	for i := range n {
		reach[i] = make([]bool, n)
		var visit func(int)
		visit = func(cur int) {
			for _, s := range ef.Blocks[cur].Succs {
				if !reach[i][s] {
					reach[i][s] = true
					visit(s)
				}
			}
		}
		visit(i)
	}

	eg := &evGraph{
		fn:            ef,
		reach:         reach,
		site:          map[string]int{},
		synthVar:      map[events.ValID]*types.Var{},
		ownerVar:      map[events.ValID]*types.Var{},
		idxVar:        map[events.ValID]*types.Var{},
		tupleVars:     map[events.ValID][]*types.Var{},
		slotVar:       map[events.ValID]*types.Var{},
		varSlot:       map[*types.Var]events.ValID{},
		paramSlot:     map[events.ValID]int{},
		retSlots:      map[events.ValID]int{},
		isNamedRes:    map[events.ValID]bool{},
		synthSlots:    map[events.ValID]bool{},
		uses:          make([][]evLoc, len(ef.Vals)),
		loopInvs:      map[int][]*events.GhostData{},
		phiTargets:    map[int][]events.Event{},
		compLits:      map[events.ValID]bool{},
		lastInitStore: map[evLoc]events.ValID{},
		compHasInit:   map[events.ValID]bool{},
		inlined:       map[*events.Func]bool{},
		fnArgLits:     map[*events.Func]bool{},
		fnArgVals:     map[events.ValID]bool{},
		litBySlot:     map[events.ValID]*events.Func{},
		selectEvents:  map[events.ValID]events.Event{},
		addrMeta:      map[events.ValID]evAddrMeta{},
		fieldOf:       map[events.ValID]evAddrMeta{},
		selects:       map[events.ValID]evSelectMeta{},
		mapLoads:      map[events.ValID]evMapMeta{},
		asserts:       map[events.ValID]evAssertMeta{},
		rechecks:      map[evLoc][]evLoc{},
	}

	if ef.Sig != nil {
		for i := range ef.Sig.Results().Len() {
			r := ef.Sig.Results().At(i)
			eg.resVars = append(eg.resVars, types.NewVar(ef.Pos, f.pkg, fmt.Sprintf("‹%d_evres%d", ef.Pos, i), r.Type()))
		}
	}

	// Build use lists, collect Phis, loop invariants, return slots, param slots,
	// local variable slots, and cross-block values.
	for bi, b := range ef.Blocks {
		for ei, ev := range b.Events {
			loc := evLoc{bi, ei}
			for _, op := range ev.Ops {
				if op.Val > 0 && int(op.Val) < len(eg.uses) {
					eg.uses[op.Val] = append(eg.uses[op.Val], loc)
				}
			}
			for _, pe := range ev.PhiEdges {
				if pe.Val > 0 && int(pe.Val) < len(eg.uses) {
					eg.uses[pe.Val] = append(eg.uses[pe.Val], loc)
				}
			}
			for _, sc := range ev.SelectCases {
				if sc.Chan > 0 && int(sc.Chan) < len(eg.uses) {
					eg.uses[sc.Chan] = append(eg.uses[sc.Chan], loc)
				}
				if sc.Dir == events.SelectSend && sc.Send > 0 && int(sc.Send) < len(eg.uses) {
					eg.uses[sc.Send] = append(eg.uses[sc.Send], loc)
				}
			}
			switch ev.Kind {
			case events.Phi:
				eg.phiTargets[bi] = append(eg.phiTargets[bi], ev)
			case events.Ghost:
				if ev.Ghost != nil && ev.Ghost.IsLoop {
					eg.loopInvs[bi] = append(eg.loopInvs[bi], ev.Ghost)
				}
			case events.Select:
				if ev.Result != 0 {
					eg.selectEvents[ev.Result] = ev
				}
			case events.Alloc:
				if ev.Sub == events.AllocCompLit && ev.Result != 0 {
					eg.compLits[ev.Result] = true
				}
				if ev.Sub == events.AllocSynthetic && ev.Result != 0 {
					eg.synthSlots[ev.Result] = true
				}
			case events.Return:
				for _, op := range ev.Ops {
					if op.Role != events.RoleResult {
						continue
					}
					v := ef.ValOf(op.Val)
					if v != nil && v.Kind == events.ValLocal && v.DefBlock >= 0 {
						def := ef.Blocks[v.DefBlock].Events[v.DefEvent]
						if def.Kind == events.Load && def.Sub == events.LoadMem {
							slot := def.OpByRole(events.RoleAddr)
							eg.retSlots[slot] = op.Index
							if ef.Sig != nil && op.Index < ef.Sig.Results().Len() {
								rn := ef.Sig.Results().At(op.Index).Name()
								if rn != "" && rn != "_" {
									eg.isNamedRes[slot] = true
								}
							}
						}
					}
				}
			}
		}
	}

	// Map ValParam, ValFreeVar, and AllocLocalVar/AllocHeapVar to *types.Var.
	for _, pid := range ef.Params {
		if v := ef.ValOf(pid); v != nil {
			if tv, ok := v.Obj.(*types.Var); ok && tv != nil {
				eg.slotVar[pid] = tv
				if eg.varSlot[tv] == 0 {
					eg.varSlot[tv] = pid
				}
			}
		}
	}
	for _, fvid := range ef.FreeVars {
		if v := ef.ValOf(fvid); v != nil {
			if tv, ok := v.Obj.(*types.Var); ok && tv != nil {
				eg.slotVar[fvid] = tv
				eg.varSlot[tv] = fvid
			}
		}
	}
	if len(ef.Blocks) > 0 {
		for _, ev := range ef.Blocks[0].Events {
			if ev.Kind == events.Store && ev.Sub == events.StoreMem {
				addrID := ev.OpByRole(events.RoleAddr)
				valID := ev.OpByRole(events.RoleValue)
				if vv := ef.ValOf(valID); vv != nil && vv.Kind == events.ValParam {
					eg.paramSlot[addrID] = vv.ParamIndex
					if tv, ok := vv.Obj.(*types.Var); ok && tv != nil {
						eg.slotVar[addrID] = tv
						eg.varSlot[tv] = addrID
					}
				}
			}
		}
	}
	for _, b := range ef.Blocks {
		for _, ev := range b.Events {
			if ev.Kind == events.Alloc && (ev.Sub == events.AllocLocalVar || ev.Sub == events.AllocHeapVar) && ev.Result != 0 {
				if v := ef.ValOf(ev.Result); v != nil {
					if tv, ok := v.Obj.(*types.Var); ok && tv != nil {
						eg.slotVar[ev.Result] = tv
						eg.varSlot[tv] = ev.Result
					} else if _, isRet := eg.retSlots[ev.Result]; !isRet {
						// Unnamed compiler-temp local alloc (e.g. rangeint.iter) is a synthetic stack slot.
						eg.synthSlots[ev.Result] = true
					}
				}
			}
		}
	}

	// Track the last FlagInit store for each AllocCompLit so fillKey runs right
	// after all fields of a struct literal are initialized.
	for compID := range eg.compLits {
		var last evLoc
		has := false
		for _, u := range eg.uses[compID] {
			uev := ef.Blocks[u.blk].Events[u.idx]
			if uev.Kind == events.Addr && uev.Sub == events.AddrField && uev.OpByRole(events.RoleBase) == compID {
				for _, su := range eg.uses[uev.Result] {
					sev := ef.Blocks[su.blk].Events[su.idx]
					if sev.Kind == events.Store && sev.Flags&events.FlagInit != 0 {
						if !has || su.blk > last.blk || (su.blk == last.blk && su.idx > last.idx) {
							last = su
							has = true
						}
					}
				}
			}
		}
		if has {
			eg.compHasInit[compID] = true
			eg.lastInitStore[last] = compID
		}
	}

	// Compute same-statement post-call re-checks (Go evaluation order: non-call
	// reads/ops and calls in the same statement have unspecified relative order).
	recheckCrossBlock := computeEvRechecks(eg)

	// Allocate synthetic *types.Var for any Phi result, synthSlot, retSlot,
	// or ValLocal used outside its defining block (so state.env + joiner track
	// it across CFG joins). Also allocate per-element tupleVars for tuple-valued
	// events extracted in another block (e.g. rangechan, select, comma-ok).
	for i := 1; i < len(ef.Vals); i++ {
		v := &ef.Vals[i]
		id := events.ValID(i)
		if v.Kind != events.ValLocal || v.DefBlock < 0 {
			continue
		}
		def := ef.Blocks[v.DefBlock].Events[v.DefEvent]
		usedCrossBlock := recheckCrossBlock[id]
		if !usedCrossBlock {
			for _, u := range eg.uses[id] {
				if u.blk != v.DefBlock {
					usedCrossBlock = true
					break
				}
			}
		}
		if usedCrossBlock {
			if tup, ok := v.Type.(*types.Tuple); ok && tup.Len() > 0 {
				tvs := make([]*types.Var, tup.Len())
				for ti := range tup.Len() {
					tvs[ti] = types.NewVar(def.Pos, f.pkg, fmt.Sprintf("‹%d_v%d_%d", ef.Pos, id, ti), tup.At(ti).Type())
				}
				eg.tupleVars[id] = tvs
				continue
			}
			if def.Kind == events.Select {
				nElem := 2
				for _, sc := range def.SelectCases {
					if sc.Dir == events.SelectRecv {
						nElem++
					}
				}
				tvs := make([]*types.Var, nElem)
				for ti := range nElem {
					tvs[ti] = types.NewVar(def.Pos, f.pkg, fmt.Sprintf("‹%d_v%d_%d", ef.Pos, id, ti), types.Typ[types.Int])
				}
				eg.tupleVars[id] = tvs
				continue
			}
		}
		_, isRet := eg.retSlots[id]
		_, isSlot := eg.slotVar[id]
		needSynth := def.Kind == events.Phi || eg.synthSlots[id] || isRet || (usedCrossBlock && !(def.Kind == events.Alloc && isSlot))
		if needSynth {
			ty := v.Type
			if (eg.synthSlots[id] || isRet) && ty != nil {
				if p, ok := under(ty).(*types.Pointer); ok {
					ty = p.Elem()
				}
			}
			if ty == nil {
				ty = types.Typ[types.Int]
			}
			eg.synthVar[id] = types.NewVar(def.Pos, f.pkg, fmt.Sprintf("‹%d_v%d", ef.Pos, id), ty)
		}
		if usedCrossBlock && (def.Kind == events.Addr || (def.Kind == events.Alloc && !isSlot)) {
			eg.ownerVar[id] = types.NewVar(def.Pos, f.pkg, fmt.Sprintf("‹%d_o%d", ef.Pos, id), types.Universe.Lookup("any").Type())
			if def.Kind == events.Addr && def.Sub == events.AddrIndex {
				eg.idxVar[id] = types.NewVar(def.Pos, f.pkg, fmt.Sprintf("‹%d_i%d", ef.Pos, id), types.Typ[types.Int])
			}
		}
	}

	// Identify inlined literals (direct or deferred Closure calls made in place)
	// and literals passed directly to a callee's //pact:fn parameter.
	for _, b := range ef.Blocks {
		for _, ev := range b.Events {
			if ev.Kind == events.Call && (ev.Sub == events.CallDirect || ev.Sub == events.CallDefer) {
				if anon := evDirectLitTarget(ef, ev); anon != nil {
					eg.inlined[anon] = true
				}
				_, ct := f.evStaticCallee(ev)
				if ct != nil && len(ct.Fns) > 0 {
					for _, spec := range ct.Fns {
						for _, op := range ev.Ops {
							if op.Role == events.RoleArg && op.Index == spec.Param {
								if len(eg.uses[op.Val]) == 1 {
									eg.fnArgVals[op.Val] = true
								}
								if av := ef.ValOf(op.Val); av != nil && av.Kind == events.ValLocal && av.DefBlock >= 0 {
									def := ef.Blocks[av.DefBlock].Events[av.DefEvent]
									if def.Kind == events.Closure && def.Func != nil && def.Func.Kind == events.FuncLiteral && def.Func.Anon != nil {
										eg.fnArgLits[def.Func.Anon] = true
									}
								}
							}
						}
					}
				}
			}
		}
	}

	f.evGraphs[ef] = eg
	return eg
}

func evDirectLitTarget(ef *events.Func, ev events.Event) *events.Func {
	if ev.CallKind == events.CallStatic && ev.Func != nil && ev.Func.Kind == events.FuncLiteral && ev.Func.Anon != nil {
		return ev.Func.Anon
	}
	if ev.CallKind == events.CallIndirect {
		cid := ev.OpByRole(events.RoleCallee)
		if cv := ef.ValOf(cid); cv != nil && cv.Kind == events.ValLocal && cv.DefBlock >= 0 {
			def := ef.Blocks[cv.DefBlock].Events[cv.DefEvent]
			if def.Kind == events.Closure && def.Func != nil && def.Func.Kind == events.FuncLiteral && def.Func.Anon != nil {
				return def.Func.Anon
			}
		}
	}
	return nil
}

func (f *fn) evIndirectCalleeContract(ef *events.Func, g *evGraph, cid events.ValID) *Contract {
	cv := ef.ValOf(cid)
	if cv == nil {
		return nil
	}
	var tv *types.Var
	if cv.Kind == events.ValParam || cv.Kind == events.ValFreeVar {
		tv = g.slotVar[cid]
	} else if cv.Kind == events.ValLocal && cv.DefBlock >= 0 {
		cdef := ef.Blocks[cv.DefBlock].Events[cv.DefEvent]
		if cdef.Kind == events.Load && cdef.Sub == events.LoadMem {
			tv = g.slotVar[cdef.OpByRole(events.RoleAddr)]
		}
	}
	if tv == nil {
		return nil
	}
	if lc := f.localFnContract(tv); lc != nil {
		return lc
	}
	if oc := f.outerFns[tv]; oc != nil {
		return oc
	}
	if i := f.paramIndex(tv); i >= 0 && f.contract != nil {
		return f.contract.fn(i)
	}
	return nil
}

// evScan scans ef (and its inlined literals) to populate f.assigned, f.captured,
// f.dirty, f.nonEscapingAddr, f.localFns, f.evLocals — the event equivalent of fn.scan.
func (f *fn) evScan(root *events.Func) {
	if f.evLocals == nil {
		f.evLocals = map[*types.Var]bool{}
	}
	eg := f.evGraph(root)

	if f.sig != nil {
		if r := f.sig.Recv(); r != nil {
			f.evLocals[r] = true
		}
		for v := range f.sig.Params().Variables() {
			f.evLocals[v] = true
		}
		for v := range f.sig.Results().Variables() {
			f.evLocals[v] = true
		}
	}

	// Index c.litDirs by lit.Pos().
	if f.evLitDirs == nil {
		f.evLitDirs = map[token.Pos][]directive{}
		for lit, ds := range f.litDirs {
			f.evLitDirs[lit.Pos()] = ds
		}
	}

	storeCount := map[*types.Var]int{}
	addrTaken := map[*types.Var]bool{}
	nonEscAddr := map[*types.Var]bool{}
	var walk func(ef *events.Func, inNonInlined bool)
	walk = func(ef *events.Func, inNonInlined bool) {
		g := f.evGraph(ef)
		if !inNonInlined {
			for slot, tv := range g.slotVar {
				if tv == nil {
					continue
				}
				if sv := ef.ValOf(slot); sv != nil && sv.Kind != events.ValFreeVar {
					f.evLocals[tv] = true
				}
			}
			if ef.Sig != nil {
				for v := range ef.Sig.Params().Variables() {
					f.evLocals[v] = true
				}
				for v := range ef.Sig.Results().Variables() {
					f.evLocals[v] = true
				}
			}
		}
		for bi, b := range ef.Blocks {
			for _, ev := range b.Events {
				switch ev.Kind {
				case events.Store:
					if ev.Sub == events.StoreMem {
						addr := ev.OpByRole(events.RoleAddr)
						if tv := g.slotVar[addr]; tv != nil {
							// Skip entry-block parameter copy store.
							valID := ev.OpByRole(events.RoleValue)
							if bi == 0 {
								if vv := ef.ValOf(valID); vv != nil && vv.Kind == events.ValParam {
									continue
								}
							}
							storeCount[tv]++
							if storeCount[tv] > 1 || inNonInlined {
								f.assigned[tv] = true
							}
							// Track `v := func(...) { //pact:... }` local function variable contracts.
							if vv := ef.ValOf(valID); vv != nil && vv.Kind == events.ValLocal && vv.DefBlock >= 0 {
								vdef := ef.Blocks[vv.DefBlock].Events[vv.DefEvent]
								if vdef.Kind == events.Closure && vdef.Func != nil && vdef.Func.Kind == events.FuncLiteral && vdef.Func.Anon != nil {
									if ds := f.evLitDirs[vdef.Func.Anon.Pos]; len(ds) > 0 {
										if ct := f.evLitContract(vdef.Func.Anon, false); ct != nil {
											f.localFns[tv] = ct
										}
									}
									g.litBySlot[addr] = vdef.Func.Anon
								}
							}
						}
					}
				case events.Call:
					if ev.Func != nil && ev.Func.Kind == events.FuncLiteral && ev.Func.Anon != nil {
						anon := ev.Func.Anon
						inlined := !inNonInlined && g.inlined[anon]
						walk(anon, inNonInlined || !inlined)
					}
				case events.Closure:
					if ev.Func != nil && ev.Func.Kind == events.FuncLiteral && ev.Func.Anon != nil {
						anon := ev.Func.Anon
						inlined := !inNonInlined && g.inlined[anon]
						if !inlined {
							for _, op := range ev.Ops {
								if op.Role == events.RoleBind {
									if tv := g.slotVar[op.Val]; tv != nil {
										f.captured[tv] = true
									}
								}
							}
						}
						walk(anon, inNonInlined || !inlined)
					}
				}
			}
		}

		// Check if any local variable's address is taken (other than LoadMem,
		// StoreMem, Closure bind, or AddrField/AddrIndex of a local struct/array).
		for slot, tv := range g.slotVar {
			if slot == 0 || tv == nil {
				continue
			}
			sv := ef.ValOf(slot)
			if sv == nil {
				continue
			}
			switch sv.Kind {
			case events.ValLocal:
			case events.ValFreeVar:
				p, ok := under(sv.Type).(*types.Pointer)
				if !ok || !types.Identical(p.Elem(), tv.Type()) {
					continue
				}
			default:
				continue
			}
			if _, isParam := g.paramSlot[slot]; !isParam && sv.DefBlock >= 0 && g.reach[sv.DefBlock][sv.DefBlock] {
				blk := ef.Blocks[sv.DefBlock]
				if blk.Comment == "rangeindex.body" || blk.Comment == "rangeiter.body" || blk.Comment == "rangeint.body" {
					// Mark range loop key/value variables (initialized at the range statement's pos),
					// not ordinary `var x T` declarations inside the loop body.
					slotPos := blk.Events[sv.DefEvent].Pos
					for _, u := range g.uses[slot] {
						uev := ef.Blocks[u.blk].Events[u.idx]
						if uev.Kind == events.Store && uev.Sub == events.StoreMem && uev.OpByRole(events.RoleAddr) == slot && uev.Pos == slotPos {
							f.noAddr[tv] = true
							break
						}
					}
				}
			}
			for _, u := range g.uses[slot] {
				uev := ef.Blocks[u.blk].Events[u.idx]
				switch uev.Kind {
				case events.Load:
					if uev.Sub == events.LoadMem && uev.OpByRole(events.RoleAddr) == slot {
						continue
					}
				case events.Store:
					if uev.Sub == events.StoreMem && uev.OpByRole(events.RoleAddr) == slot {
						continue
					}
				case events.Closure:
					continue
				case events.Addr:
					if uev.Sub == events.AddrLocal && uev.OpByRole(events.RoleBase) == slot {
						if uev.Flags&events.FlagDiscard != 0 {
							addrTaken[tv] = true
						}
						continue
					}
					if uev.Sub == events.AddrField && uev.OpByRole(events.RoleBase) == slot {
						// Direct field load/store on local struct is not taking &v,
						// UNLESS the field address itself escapes or is mutated through a call.
						if evAddrOnlyLoadStore(ef, g.uses, uev.Result) {
							continue
						}
						if f.evAddrOnlyNoEscapeCalls(ef, g, uev.Result) {
							nonEscAddr[tv] = true
							continue
						}
					}
					if uev.Sub == events.AddrIndex && uev.OpByRole(events.RoleBase) == slot {
						if evAddrOnlyLoadStore(ef, g.uses, uev.Result) {
							continue
						}
					}
				case events.Call:
					if uev.Sub == events.CallDirect {
						calleeFn, calleeCt := f.evStaticCallee(uev)
						if calleeCt == nil && uev.CallKind == events.CallIndirect {
							if cid := uev.OpByRole(events.RoleCallee); cid != 0 {
								calleeCt = f.evIndirectCalleeContract(ef, g, cid)
							}
						}
						allNoEsc := true
						for _, op := range uev.Ops {
							if op.Val != slot {
								continue
							}
							pi := op.Index
							if op.Role == events.RoleRecv {
								pi = -1
							}
							if !f.checker.funcNoEscape(calleeFn, calleeCt, pi) {
								allNoEsc = false
								break
							}
						}
						if allNoEsc {
							nonEscAddr[tv] = true
							continue
						}
					}
				}
				addrTaken[tv] = true
			}
		}
	}
	walk(root, false)

	for tv := range addrTaken {
		if _, isParam := eg.paramSlot[eg.varSlot[tv]]; !isParam && !f.assigned[tv] {
			// Address taken of a local variable makes it dirty unless noescape-only.
		}
		f.dirty[tv] = "has its address taken"
	}
	for tv := range nonEscAddr {
		if f.dirty[tv] == "" {
			f.nonEscapingAddr[tv] = true
		}
	}
	for tv := range f.captured {
		if f.assigned[tv] && f.dirty[tv] == "" {
			f.dirty[tv] = "is modified and captured by a closure"
		}
	}
	_ = eg
}

func evAddrOnlyLoadStore(ef *events.Func, uses [][]evLoc, addrID events.ValID) bool {
	stack := []events.ValID{addrID}
	for len(stack) > 0 {
		id := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		for _, u := range uses[id] {
			ev := ef.Blocks[u.blk].Events[u.idx]
			switch ev.Kind {
			case events.Load:
				if ev.Sub == events.LoadMem && ev.OpByRole(events.RoleAddr) == id {
					continue
				}
				return false
			case events.Store:
				if ev.Sub == events.StoreMem && ev.OpByRole(events.RoleAddr) == id {
					continue
				}
				return false
			case events.Addr:
				if (ev.Sub == events.AddrField || ev.Sub == events.AddrIndex) && ev.OpByRole(events.RoleBase) == id {
					stack = append(stack, ev.Result)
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

func (f *fn) evAddrOnlyNoEscapeCalls(ef *events.Func, g *evGraph, addrID events.ValID) bool {
	stack := []events.ValID{addrID}
	for len(stack) > 0 {
		id := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if len(g.uses[id]) == 0 {
			return false
		}
		for _, u := range g.uses[id] {
			ev := ef.Blocks[u.blk].Events[u.idx]
			switch ev.Kind {
			case events.Load:
				if ev.Sub == events.LoadMem && ev.OpByRole(events.RoleAddr) == id {
					continue
				}
				return false
			case events.Store:
				if ev.Sub == events.StoreMem && ev.OpByRole(events.RoleAddr) == id {
					continue
				}
				return false
			case events.Addr:
				if (ev.Sub == events.AddrField || ev.Sub == events.AddrIndex) && ev.OpByRole(events.RoleBase) == id {
					stack = append(stack, ev.Result)
					continue
				}
				return false
			case events.Call:
				if ev.Sub == events.CallDirect {
					calleeFn, calleeCt := f.evStaticCallee(ev)
					if calleeCt == nil && ev.CallKind == events.CallIndirect {
						if cid := ev.OpByRole(events.RoleCallee); cid != 0 {
							calleeCt = f.evIndirectCalleeContract(ef, g, cid)
						}
					}
					for _, op := range ev.Ops {
						if op.Val != id {
							continue
						}
						pi := op.Index
						if op.Role == events.RoleRecv {
							pi = -1
						}
						if !f.checker.funcNoEscape(calleeFn, calleeCt, pi) {
							return false
						}
					}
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

// evFirstFreeVarUsePos returns the source position of the first use of captured
// variable tv inside closure anon, falling back to fallback if none is found.
func evFirstFreeVarUsePos(anon *events.Func, tv *types.Var, fallback token.Pos) token.Pos {
	if anon == nil || tv == nil {
		return fallback
	}
	var fvID events.ValID
	for i := 1; i < len(anon.Vals); i++ {
		if anon.Vals[i].Kind == events.ValFreeVar && anon.Vals[i].Obj == tv {
			fvID = anon.Vals[i].ID
			break
		}
	}
	if fvID == 0 {
		return fallback
	}
	var best token.Pos
	for _, b := range anon.Blocks {
		for _, ev := range b.Events {
			for _, op := range ev.Ops {
				if op.Val == fvID && ev.Pos.IsValid() {
					if !best.IsValid() || ev.Pos < best {
						best = ev.Pos
					}
				}
			}
		}
	}
	if best.IsValid() {
		return best
	}
	return fallback
}

func (f *fn) evStaticCallee(ev events.Event) (*types.Func, *Contract) {
	switch ev.CallKind {
	case events.CallStatic:
		if ev.Func == nil {
			return nil, nil
		}
		fn := ev.Func.Target
		if fn == nil {
			fn = ev.Func.Origin
		}
		if fn == nil {
			fn = ev.Func.Obj
		}
		if fn != nil {
			return fn, f.checker.contract(fn)
		}
	case events.CallInvoke:
		if ev.Method != nil {
			return ev.Method, f.checker.contract(ev.Method)
		}
	}
	return nil, nil
}

// evLitContract builds a *Contract from the directives attached to a function
// literal (analogous to fn.litContract).
func (f *fn) evLitContract(anon *events.Func, forGo bool) *Contract {
	ds := f.evLitDirs[anon.Pos]
	if len(ds) == 0 {
		return nil
	}
	ct := new(Contract)
	sig := anon.Sig
	for _, d := range ds {
		if d.verb == "nopanic" {
			ct.Clauses = append(ct.Clauses, Clause{Verb: "nopanic", Assumed: d.assume})
			continue
		}
		if forGo && d.verb != "requires" && d.verb != "borrows" && d.verb != "exits" {
			f.report(d.pos, "//pact:%s isn't understood on a go statement", d.verb)
			continue
		}
		k := f.evLitCompiler(d.pos, anon, forGo)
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

func (f *fn) evLitCompiler(pos token.Pos, anon *events.Func, forGo bool) *compiler {
	resPrefix := "r"
	if forGo {
		resPrefix = ""
	}
	in := sigLookup(anon.Sig, "p", resPrefix)
	outer := f.compiler(pos)
	return &compiler{c: f.checker, pos: pos, lookup: func(name string) (symbol, error) {
		m, ok, err := in(name)
		if err != nil {
			return symbol{}, err
		}
		if ok {
			if !m.explicit {
				if sym, outerErr := outer.lookup(name); outerErr == nil {
					return sym, nil
				}
			}
			return m.sym, nil
		}
		return outer.lookup(name)
	}}
}

func (f *fn) evProbeLitNoPanic(anon *events.Func, ct *Contract) bool {
	if anon == nil || anon.Sig == nil {
		return false
	}
	in := newFn(f.checker, nil, nil, anon.Sig, ct, "function literal")
	in.evMode = true
	in.evRoot = anon
	in.evLitDirs = f.evLitDirs
	in.probe = true
	for v, fc := range f.localFns {
		if f.clean(v) && !f.assigned[v] {
			in.localFns[v] = fc
		}
	}
	in.st = newState()
	for v, t := range f.st.env {
		if f.clean(v) && !f.assigned[v] {
			in.captured[v] = true
			in.st.env[v] = t
			for _, th := range f.st.tethersOf(t) {
				if !th.expired && th.tok.name != confinedLostTok && (f.kind(th.tok.name) == Fact || th.tok.name == fieldInvTok) {
					addTetherTo(in.st.tied, t, th)
				}
			}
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
	maps.Copy(in.intHeadroom, f.intHeadroom)
	maps.Copy(in.termTypes, f.termTypes)
	maps.Copy(in.doneOf, f.doneOf)
	maps.Copy(in.dataOf, f.dataOf)
	in.evStart(anon, nil, nil)
	return !in.panicked
}

// evStart runs the event-based path engine on ef from f.st.
func (f *fn) evStart(ef *events.Func, given []Assert, args []term) {
	f.evMode = true
	f.evRoot = ef
	f.reporting = true
	f.evScan(ef)
	eg := f.evGraph(ef)
	f.frames = []*frame{{eg: eg, sig: f.sig}}

	param := func(v *types.Var, place string, slot int) term {
		if v == nil {
			return ""
		}
		id := f.fresh(ef.Pos, 1000+len(f.bind), v.Name())
		f.recordKind(id, v.Type())
		f.learnTypeBounds(id, v.Type())
		f.learnPureDefs(v.Type(), id, ef.Pos)
		f.giveStructInvariants(v.Type(), id, ef.Pos)
		if f.probe && hasLenForNoPanic(v.Type()) {
			f.lenParams = append(f.lenParams, lenParamSlot{slot: slot, id: id})
		}
		if f.probe {
			for _, req := range f.probeMinLen {
				if req.Slot == slot {
					f.learn(le(constTerm(constant.MakeInt64(req.Min)), "len("+id+")", 0))
				}
			}
		}
		f.bind = append(f.bind, [2]string{place, id})
		if f.clean(v) {
			f.st.env[v] = id
		}
		delete(eg.site, id)
		return id
	}
	if id := param(f.sig.Recv(), recvPH, 0); id != "" && f.probeNonNil&1 != 0 {
		f.learn(ne(id, "nil"))
	}
	for i := range f.sig.Params().Len() {
		id := param(f.sig.Params().At(i), ph("p", i), i+1)
		if id != "" && i < 63 && f.probeNonNil&(1<<(i+1)) != 0 {
			f.learn(ne(id, "nil"))
		}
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
		f.give(a, nil, ef.Pos)
	}
	alts := 0
	for _, cl := range f.contract.Clauses {
		if cl.Verb != "requires" && cl.Verb != "borrows" {
			continue
		}
		cond := f.bind.atoms(cl.If)
		for _, a := range f.meaning(cl.A) {
			if len(a.Or) == 0 {
				f.give(a, cond, ef.Pos)
				continue
			}
			alts++
			alt := f.fresh(ef.Pos, 5000+alts, "the first choice")
			delete(eg.site, alt)
			if a.Or[0].Token != "" {
				f.st.toks[mkTok(a.Or[0].Token, a.Or[0].Args)] = when(eq(alt, "true"))
				f.propagateToken(a.Or[0], []Atom{eq(alt, "true")}, ef.Pos, 1)
			}
			if a.Or[1].Token != "" {
				f.st.toks[mkTok(a.Or[1].Token, a.Or[1].Args)] = when(eq(alt, "false"))
				f.propagateToken(a.Or[1], []Atom{eq(alt, "false")}, ef.Pos, 1)
			}
		}
	}
	for v := range f.sig.Results().Variables() {
		if v.Name() != "" && v.Name() != "_" {
			f.madeZero(v.Type(), v.Pos())
		}
	}

	f.evRun(eg, f.st)
	if f.tooBig {
		f.report(ef.Pos, "%s has too many paths to check", f.name)
	}
}

// evRun executes eg from entry to a fixed point, then once more to report.
func (f *fn) evRun(eg *evGraph, entry *state) {
	clear(eg.addrMeta)
	clear(eg.fieldOf)
	clear(eg.selects)
	clear(eg.mapLoads)
	clear(eg.asserts)
	type edge struct{ from, to int }
	outs := map[edge]*state{}
	n := len(eg.fn.Blocks)
	prev := make([]*state, n)

	in := func(b int, report bool) *state {
		type incoming struct {
			s        *state
			backEdge bool
		}
		var ss []*state
		var incomings []incoming
		invs := eg.loopInvs[b]
		if b == 0 {
			ss = append(ss, entry)
			incomings = append(incomings, incoming{s: entry, backEdge: false})
		}
		for _, pred := range eg.fn.Blocks[b].Preds {
			if s := outs[edge{pred, b}]; s != nil {
				ss = append(ss, s)
				isBack := false
				if len(invs) > 0 {
					isBack = slices.Contains(invs[0].LoopBackPreds, pred)
				}
				incomings = append(incomings, incoming{s: s, backEdge: isBack})
			}
		}
		if len(ss) == 0 {
			return nil
		}
		if len(invs) > 0 && report {
			for _, inc := range incomings {
				f.evCheckLoopInvs(invs, inc.s, inc.backEdge)
			}
		}
		var out *state
		if len(ss) == 1 && (b != 0 && len(eg.fn.Blocks[b].Preds) == 1 || !eg.reach[b][b]) {
			out = ss[0].clone()
		} else {
			j := joiner{
				c:      f.checker,
				at:     fmt.Sprintf("%d_%d", eg.fn.Pos, b),
				loop:   eg.reach[b][b],
				prev:   prev[b],
				derive: f.deriveInState,
			}
			j.kill = func(id string) bool {
				s, ok := eg.site[id]
				if !ok {
					return false
				}
				if eg.reach[b][s] {
					return true
				}
				// For go/ssa's do-while rangeint lowering, rangeint.done exits directly
				// from the loop body; kill loop-local IDs already reported at rangeint.body.
				if eg.fn.Blocks[b].Comment == "rangeint.done" {
					for _, pred := range eg.fn.Blocks[b].Preds {
						for _, psucc := range eg.fn.Blocks[pred].Succs {
							if psucc != b && eg.fn.Blocks[psucc].Comment == "rangeint.body" &&
								eg.reach[psucc][psucc] && eg.reach[psucc][s] && outs[edge{pred, psucc}] != nil {
								return true
							}
						}
					}
				}
				return false
			}
			j.lost = func(s *state, t tok) {
				if report {
					// If this is a rangeint.done join killing a loop-body ID whose back-edge
					// already ran into rangeint.body, rangeint.body already reported the leak.
					if eg.fn.Blocks[b].Comment == "rangeint.done" {
						for _, pred := range eg.fn.Blocks[b].Preds {
							for _, psucc := range eg.fn.Blocks[pred].Succs {
								if psucc != b && eg.fn.Blocks[psucc].Comment == "rangeint.body" &&
									eg.reach[psucc][psucc] && outs[edge{pred, psucc}] != nil {
									return
								}
							}
						}
					}
					f.st = s
					pos := eg.fn.Pos
					if eg.fn.Blocks[b].Comment == "rangeint.body" {
						// Use the `for range n` statement's position from the back-edge pred's iter update.
						for _, pred := range eg.fn.Blocks[b].Preds {
							if eg.reach[b][pred] {
								pb := eg.fn.Blocks[pred]
								for i := len(pb.Events) - 1; i >= 0; i-- {
									if pb.Events[i].Pos.IsValid() {
										pos = pb.Events[i].Pos
										break
									}
								}
								break
							}
						}
					}
					if pos == eg.fn.Pos {
						for _, ev := range eg.fn.Blocks[b].Events {
							if ev.Pos.IsValid() {
								pos = ev.Pos
								break
							}
						}
					}
					f.report(pos, "%s is still held when its value goes out of reach here", f.tokStr(t))
				}
			}
			out = j.join(ss)
			for v, t := range out.env {
				f.recordKind(t, v.Type())
				addTypeBounds(out, t, v.Type())
			}
			for _, id := range out.allIDs() {
				if strings.HasPrefix(id, idOpen+"φ"+j.at+".") {
					eg.site[id] = b
				}
			}
			if eg.fn.Blocks[b].Comment == "binop.done" && len(ss) == 2 && !out.dead() {
				f.evAnnotateBinopDone(eg, b, ss, out)
			}
		}
		if len(invs) > 0 {
			f.evAssumeLoopInvs(invs, out)
		}
		return out
	}

	reporting := f.reporting
	f.reporting = false
	seen := make([]string, n)
	visits := make([]int, n)
	budget := 500 + 20*n
	work := []int{0}
	queued := map[int]bool{0: true}
	for len(work) > 0 {
		if f.panicked {
			f.reporting = reporting
			return
		}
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
		if eg.reach[b][b] {
			prev[b] = s.clone()
		}
		if visits[b]++; visits[b] > 60 || budget == 0 {
			f.tooBig = true
			break
		}
		budget--
		f.st = s
		blk := eg.fn.Blocks[b]
		for i, o := range f.evBlock(eg, blk) {
			if f.panicked {
				f.reporting = reporting
				return
			}
			if o != nil && !o.dead() && i < len(blk.Succs) {
				succ := blk.Succs[i]
				outs[edge{b, succ}] = o
				if !queued[succ] {
					queued[succ] = true
					work = append(work, succ)
				}
			}
		}
		if f.panicked {
			f.reporting = reporting
			return
		}
	}

	if f.tooBig {
		f.reporting = reporting
		if reporting {
			f.st = entry
			f.report(eg.fn.Pos, "%s is too complicated for the analysis to settle", f.name)
		}
		return
	}
	if reporting {
		f.reporting = true
		for b := range n {
			if f.panicked {
				f.reporting = reporting
				return
			}
			blk := eg.fn.Blocks[b]
			// Preserve short-circuit disjunction branches (`if A || B { return ... }`,
			// `if !(A && B) { return ... }`) for terminal branch blocks with no Phis.
			if len(blk.Succs) == 0 && len(blk.Preds) > 1 && len(blk.Preds) <= 4 &&
				len(eg.phiTargets[b]) == 0 && !eg.reach[b][b] &&
				(blk.Comment == "if.then" || blk.Comment == "if.else") {
				for _, pred := range blk.Preds {
					if f.panicked {
						f.reporting = reporting
						return
					}
					if ps := outs[edge{pred, b}]; ps != nil && !ps.dead() {
						f.st = ps.clone()
						f.evBlock(eg, blk)
					}
				}
				continue
			}
			if s := in(b, true); s != nil {
				f.st = s
				f.evBlock(eg, blk)
			}
		}
		// Check any function literals that go/ssa elided (e.g. `_ = func() { ... }`).
		if !f.probe && len(eg.fn.Anons) > 0 {
			seenAnons := map[*events.Func]bool{}
			for i := 1; i < len(eg.fn.Vals); i++ {
				if v := &eg.fn.Vals[i]; v.Func != nil && v.Func.Kind == events.FuncLiteral && v.Func.Anon != nil {
					seenAnons[v.Func.Anon] = true
				}
			}
			for _, b := range eg.fn.Blocks {
				for _, ev := range b.Events {
					if ev.Func != nil && ev.Func.Kind == events.FuncLiteral && ev.Func.Anon != nil {
						seenAnons[ev.Func.Anon] = true
					}
				}
			}
			for _, a := range eg.fn.Anons {
				if seenAnons[a] {
					continue
				}
				ct := f.evLitContract(a, false)
				if ct != nil && (len(ct.Clauses) > 0 || len(ct.Fns) > 0) {
					f.report(a.Pos, "a contract on a function literal is only understood on a variable declaration or in a go statement")
				}
				f.evRunChildLit(a, nil, "this closure", nil, nil)
			}
		}
	}
	f.reporting = reporting
}

// evBlock executes all events in b and returns one outgoing *state per entry in
// b.Succs (applying Phi edge copies for each successor).
func (f *fn) evBlock(eg *evGraph, b *events.Block) []*state {
	f.frame().block = b.Index
	bs := newEvBlockState(eg, b)
	prevCur := f.evCur
	f.evCur = bs
	defer func() { f.evCur = prevCur }()

	// Populate Phi results from their synthetic vars in f.st.env.
	for _, ev := range eg.phiTargets[b.Index] {
		if sv := eg.synthVar[ev.Result]; sv != nil {
			if t := f.st.env[sv]; t != "" {
				bs.terms[ev.Result] = t
			}
		}
	}

	if f.st == nil || f.st.dead() || f.panicked {
		return nil
	}
	var out []*state
	isPkgInit := eg.fn.Kind == events.FuncInit && eg.fn.Name == "init"
	for ei, ev := range b.Events {
		if f.st == nil || f.panicked || f.st.knownDead() {
			return nil
		}
		if isPkgInit && f.checker.inExtern(ev.Pos) {
			continue
		}
		switch ev.Kind {
		case events.Phi:
			continue
		case events.Ghost:
			if ev.Ghost != nil && !ev.Ghost.IsLoop {
				f.evGhost(ev.Ghost)
				if f.st.dead() {
					return nil
				}
			}
		case events.If:
			if f.st.dead() {
				return nil
			}
			out = f.evIf(bs, ev)
		case events.Jump:
			out = []*state{f.st}
		case events.Return:
			if f.st.dead() {
				return nil
			}
			f.evReturn(bs, ev)
			return nil
		case events.Panic:
			if f.st.dead() {
				return nil
			}
			f.evPanic(bs, ev)
			return nil
		default:
			mp := f.mayPanicCount
			f.evStep(bs, ei, ev)
			if f.st != nil && (f.mayPanicCount != mp || ev.Kind == events.Call || ev.Kind == events.Assert) && f.st.dead() {
				return nil
			}
			if (ev.Kind == events.Call || ev.Kind == events.Recv) && f.st != nil && !f.panicked && !f.st.knownDead() {
				if list := eg.rechecks[evLoc{b.Index, ei}]; len(list) > 0 {
					mp2 := f.mayPanicCount
					f.evRecheckAfterCall(bs, list)
					if f.st != nil && f.mayPanicCount != mp2 && f.st.dead() {
						return nil
					}
				}
			}
		}
	}

	// Apply Phi-edge copies onto each outgoing edge state for successor blocks.
	for i, s := range out {
		if s == nil || s.dead() || i >= len(b.Succs) {
			continue
		}
		succ := b.Succs[i]
		phis := eg.phiTargets[succ]
		if len(phis) == 0 {
			continue
		}
		// Evaluate all incoming values before writing any Phi target (simultaneous copy).
		vals := make([]term, len(phis))
		for pi, pev := range phis {
			for _, pe := range pev.PhiEdges {
				if pe.Pred == b.Index {
					vals[pi] = f.evValTermIn(bs, s, pe.Val)
					break
				}
			}
		}
		for pi, pev := range phis {
			if sv := eg.synthVar[pev.Result]; sv != nil && vals[pi] != "" {
				s.env[sv] = vals[pi]
			}
		}
	}
	return out
}

func (f *fn) evAnnotateBinopDone(eg *evGraph, b int, ss []*state, out *state) {
	phis := eg.phiTargets[b]
	if len(phis) != 1 || len(phis[0].PhiEdges) != 2 {
		return
	}
	sv := eg.synthVar[phis[0].Result]
	if sv == nil {
		return
	}
	phiTerm := out.env[sv]
	if phiTerm == "" || phiTerm == "true" || phiTerm == "false" {
		return
	}
	// Identify which incoming state is the short-circuit constant ("false" for &&, "true" for ||)
	// and which is the RHS branch.
	var rhsIdx, scIdx int = -1, -1
	var scVal term
	for i, s := range ss {
		v := s.env[sv]
		if v == "false" || v == "true" {
			scIdx = i
			scVal = v
		} else if v != "" {
			rhsIdx = i
		}
	}
	if rhsIdx < 0 || scIdx < 0 {
		return
	}
	guardVal := term("true")
	if scVal == "true" {
		guardVal = "false"
	}
	// Derive facts under `rhs == guardVal` on a cloned RHS state (captures pure-method defs
	// like `!o.IsRejected()` when `o.state != outcomeApplied && o.state != outcomeRejected`).
	saved := f.st
	f.st = ss[rhsIdx].clone()
	f.learn(eq(ss[rhsIdx].env[sv], guardVal))
	derived := f.st
	f.st = saved
	if derived.dead() {
		return
	}
	guard := eq(phiTerm, guardVal)
	n := 0
	for _, a := range slices.SortedFunc(maps.Keys(derived.atoms), cmpAtom) {
		if n >= 8 {
			break
		}
		if atomicBool(a) && !out.entails(a) {
			out.toks[mkTok(implied, []term{a.A, a.B, fmt.Sprintf("c:%s:%d", a.Op, a.K)})] = when(guard)
			n++
		}
	}
}

func (f *fn) evGhost(g *events.GhostData) {
	if !f.probe {
		f.used[g.Pos] = true
	}
	f.directive(directive{
		pos:    g.Pos,
		verb:   g.Verb,
		text:   g.Text,
		assume: g.Assume,
	})
}

func (f *fn) evCompileLoopInv(g *events.GhostData) (Invariant, bool) {
	fail := func(format string, args ...any) {
		if f.reporting && !f.loopInvReported[g.Pos] {
			f.loopInvReported[g.Pos] = true
			f.report(g.Pos, format, args...)
		}
	}
	if strings.TrimSpace(g.Text) == "" {
		fail("invariant needs something after it")
		return Invariant{}, false
	}
	// Resolve names via Ghost.Locals (which already used lexical scope at ScopePos),
	// falling back to f.compiler(g.Pos).
	eg := f.frame().eg
	base := f.compiler(g.Pos)
	k := &compiler{c: f.checker, pos: g.Pos, lookup: func(name string) (symbol, error) {
		if id := g.Locals[name]; id != 0 && eg != nil {
			if tv := eg.slotVar[id]; tv != nil {
				t := f.variable(tv)
				if t == "" {
					why := f.dirty[tv]
					if why == "" {
						why = "isn't a variable of this function"
					}
					return symbol{}, errText(name + " " + why + ", so it can't be named here")
				}
				return symbol{t: t, typ: tv.Type()}, nil
			}
		}
		return base.lookup(name)
	}}
	text := g.Text
	var cond []Atom
	if body, condText, ok := splitKeyword(text, "if", true); ok {
		as, err := k.asserts(condText)
		if err != nil {
			fail("invariant: %v", err)
			return Invariant{}, false
		}
		for _, a := range as {
			if len(a.Cmp) != 1 {
				fail("invariant: conditions are comparisons joined by &&")
				return Invariant{}, false
			}
			cond = append(cond, a.Cmp[0])
		}
		slices.SortFunc(cond, cmpAtom)
		text = body
	}
	as, err := k.asserts(text)
	if err != nil {
		fail("invariant: %v", err)
		return Invariant{}, false
	}
	bad := false
	for _, a := range as {
		if len(a.Or) > 0 {
			fail("an invariant can't offer a choice")
			bad = true
		}
		if a.Token != "" && f.kind(a.Token) != Fact {
			fail("an invariant can only hold facts and comparisons, not the %s %s", kindLabel(f.kind(a.Token)), f.show(a))
			bad = true
		}
	}
	if bad {
		return Invariant{}, false
	}
	return Invariant{A: as, If: cond}, true
}

func (f *fn) evCheckLoopInvs(invs []*events.GhostData, s *state, backEdge bool) {
	if s == nil || s.dead() {
		return
	}
	saved := f.st
	f.st = s.clone()
	where := "on loop entry"
	if backEdge {
		where = "after loop iteration"
	}
	for _, g := range invs {
		inv, ok := f.evCompileLoopInv(g)
		if !ok {
			continue
		}
		f.checkBoundInvariants([]Invariant{inv}, nil, g.Pos, "loop invariant "+where, "")
	}
	f.st = saved
}

func (f *fn) evAssumeLoopInvs(invs []*events.GhostData, out *state) {
	if out == nil || out.dead() {
		return
	}
	saved := f.st
	f.st = out
	for _, g := range invs {
		inv, ok := f.evCompileLoopInv(g)
		if !ok {
			continue
		}
		trial := out.clone()
		f.st = trial
		f.giveBoundInvariants([]Invariant{inv}, nil, nil, g.Pos)
		if !trial.dead() {
			*out = *trial
		}
		f.st = out
	}
	f.st = saved
}

// evInline executes an inlined function literal's event CFG.
func (f *fn) evInline(anon *events.Func, args []term, pos token.Pos) []term {
	if anon == nil || len(anon.Blocks) == 0 {
		return nil
	}
	ag := f.evGraph(anon)
	fr := &frame{eg: ag, evLit: anon, sig: anon.Sig}
	f.frames = append(slices.Clone(f.frames), fr)
	f.st.defers = append(f.st.defers, nil)

	if anon.Sig != nil {
		for i := range anon.Sig.Params().Len() {
			v := anon.Sig.Params().At(i)
			if i < len(args) && args[i] != "" && f.clean(v) {
				f.st.env[v] = args[i]
			}
		}
		for v := range anon.Sig.Results().Variables() {
			if v.Name() != "" {
				f.madeZero(v.Type(), pos)
				f.checkZeroInvariants(v.Type(), pos)
				if f.clean(v) {
					f.st.env[v] = f.zeroValue(v)
				}
			}
		}
	}

	f.evRun(ag, f.st)
	f.frames = f.frames[:len(f.frames)-1]

	if len(fr.exits) == 0 {
		f.learn(eq("true", "false"))
		return nil
	}
	for _, s := range fr.exits {
		if len(s.defers) > len(f.frames) {
			s.defers = s.defers[:len(f.frames)]
		}
	}
	if len(fr.exits) == 1 {
		f.st = fr.exits[0]
	} else {
		j := joiner{
			c:      f.checker,
			at:     fmt.Sprintf("lit%d", anon.Pos),
			kill:   func(id string) bool { _, ok := ag.site[id]; return ok },
			derive: f.deriveInState,
		}
		j.lost = func(s *state, t tok) {
			if f.reporting {
				old := f.st
				f.st = s
				f.report(pos, "%s is still held when its value goes out of reach here", f.tokStr(t))
				f.st = old
			}
		}
		f.st = j.join(fr.exits)
	}
	var out []term
	for _, rv := range ag.resVars {
		out = append(out, f.st.env[rv])
		delete(f.st.env, rv)
	}
	return out
}

func (f *fn) evRunChildLit(anon *events.Func, ct *Contract, name string, given []Assert, args []term) {
	outerFns := map[*types.Var]*Contract{}
	maps.Copy(outerFns, f.outerFns)
	if f.sig != nil && f.contract != nil {
		for i := range f.sig.Params().Len() {
			if fc := f.contract.fn(i); fc != nil {
				outerFns[f.sig.Params().At(i)] = fc
			}
		}
	}
	in := newFnWithOuter(f.checker, nil, nil, anon.Sig, ct, name, outerFns)
	maps.Copy(in.localFns, f.localFns)
	in.probe = f.probe
	in.st = newState()
	for v, t := range f.st.env {
		if strings.HasPrefix(v.Name(), "‹") {
			continue
		}
		if f.clean(v) && !f.assigned[v] {
			in.captured[v] = true
			in.st.env[v] = t
			for _, th := range f.st.tethersOf(t) {
				if !th.expired && th.tok.name != confinedLostTok && (f.kind(th.tok.name) == Fact || th.tok.name == fieldInvTok) {
					addTetherTo(in.st.tied, t, th)
				}
			}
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
	maps.Copy(in.intHeadroom, f.intHeadroom)
	maps.Copy(in.termTypes, f.termTypes)
	maps.Copy(in.doneOf, f.doneOf)
	in.evStart(anon, given, args)
	if !f.probe && ct != nil {
		f.checker.neversFromEventsFunc(anon, anon.Sig, ct)
	}
	if in.panicked {
		f.panicked = true
	}
}

func deadState() *state {
	s := newState()
	s.atoms[eq("true", "false")] = true
	return s
}

func isPureQueryBuiltin(ev events.Event) bool {
	if ev.Kind != events.Call || ev.CallKind != events.CallBuiltin {
		return false
	}
	switch ev.Builtin {
	case "len", "cap", "min", "max", "real", "imag", "complex":
		return true
	}
	return false
}

func isEvalOrderBarrier(ev events.Event) bool {
	if ev.Kind == events.Recv {
		return true
	}
	return ev.Kind == events.Call && ev.Sub == events.CallDirect && !isPureQueryBuiltin(ev)
}

func isRecheckableEvent(ev events.Event) bool {
	switch ev.Kind {
	case events.Load, events.BinOp, events.UnOp, events.Convert, events.Proj, events.Assert:
		return true
	case events.Addr:
		return ev.Sub != events.AddrLocal
	case events.Store:
		return ev.Sub == events.StoreMem && ev.Flags&events.FlagInit != 0
	case events.Call:
		return isPureQueryBuiltin(ev)
	}
	return false
}

// computeEvDominators returns dom[a][b] == true iff block a dominates block b
// (for blocks reachable from block 0).
func computeEvDominators(ef *events.Func, reach [][]bool) [][]bool {
	n := len(ef.Blocks)
	dom := make([][]bool, n)
	for a := range n {
		dom[a] = make([]bool, n)
	}
	if n == 0 {
		return dom
	}
	dom[0][0] = true
	for b := 1; b < n; b++ {
		if !reach[0][b] {
			continue
		}
		for a := range n {
			dom[a][b] = true
		}
	}
	changed := true
	for changed {
		changed = false
		for b := 1; b < n; b++ {
			if !reach[0][b] {
				continue
			}
			for a := range n {
				if a == b || !dom[a][b] {
					continue
				}
				keep := true
				for _, p := range ef.Blocks[b].Preds {
					if p != 0 && !reach[0][p] {
						continue
					}
					if !dom[a][p] {
						keep = false
						break
					}
				}
				if !keep {
					dom[a][b] = false
					changed = true
				}
			}
		}
	}
	return dom
}

// computeEvRechecks populates eg.rechecks for Go's unspecified evaluation order
// between non-call reads/operations and calls/receives in the same statement.
// It returns the set of ValIDs that become cross-block due to re-checking.
func computeEvRechecks(eg *evGraph) map[events.ValID]bool {
	ef := eg.fn
	byStmt := map[int][]evLoc{}
	hasBarrier := map[int]bool{}
	hasRecheck := map[int]bool{}
	for bi, b := range ef.Blocks {
		for ei, ev := range b.Events {
			if ev.Stmt == 0 {
				continue
			}
			loc := evLoc{bi, ei}
			byStmt[ev.Stmt] = append(byStmt[ev.Stmt], loc)
			if isEvalOrderBarrier(ev) {
				hasBarrier[ev.Stmt] = true
			} else if isRecheckableEvent(ev) {
				hasRecheck[ev.Stmt] = true
			}
		}
	}
	var dom [][]bool
	cross := map[events.ValID]bool{}

	for stmt, locs := range byStmt {
		if !hasBarrier[stmt] || !hasRecheck[stmt] {
			continue
		}
		multiBlock := false
		firstBlk := locs[0].blk
		for _, l := range locs[1:] {
			if l.blk != firstBlk {
				multiBlock = true
				break
			}
		}
		if multiBlock && dom == nil {
			dom = computeEvDominators(ef, eg.reach)
		}

		var barriers []evLoc
		var ifs []evLoc
		for _, l := range locs {
			ev := ef.Blocks[l.blk].Events[l.idx]
			if isEvalOrderBarrier(ev) {
				barriers = append(barriers, l)
			} else if ev.Kind == events.If {
				ifs = append(ifs, l)
			}
		}

		for _, cl := range barriers {
			cb, ci := cl.blk, cl.idx
			cev := ef.Blocks[cb].Events[ci]

			// Build mustBefore: events in stmt that must evaluate before cl via
			// data dependence on cl, earlier barriers in stmt, or control-dependent
			// short-circuit Ifs in stmt.
			mustBefore := map[evLoc]bool{}
			var work []events.ValID
			seedOps := func(ev events.Event) {
				for _, op := range ev.Ops {
					if op.Val != 0 {
						work = append(work, op.Val)
					}
				}
			}
			seedOps(cev)
			for _, bl := range barriers {
				if bl == cl {
					continue
				}
				if (bl.blk == cb && bl.idx < ci) || (bl.blk != cb && eg.reach[bl.blk][cb]) {
					seedOps(ef.Blocks[bl.blk].Events[bl.idx])
				}
			}
			if multiBlock {
				for _, il := range ifs {
					if il.blk == cb || !eg.reach[il.blk][cb] {
						continue
					}
					iev := ef.Blocks[il.blk].Events[il.idx]
					tReach := iev.TrueBlock == cb || eg.reach[iev.TrueBlock][cb]
					fReach := iev.FalseBlock == cb || eg.reach[iev.FalseBlock][cb]
					if tReach != fReach {
						seedOps(iev)
					}
				}
			}
			for len(work) > 0 {
				vid := work[len(work)-1]
				work = work[:len(work)-1]
				v := ef.ValOf(vid)
				if v == nil || v.Kind != events.ValLocal || v.DefBlock < 0 {
					continue
				}
				dl := evLoc{v.DefBlock, v.DefEvent}
				if mustBefore[dl] {
					continue
				}
				dev := ef.Blocks[dl.blk].Events[dl.idx]
				if dev.Stmt != stmt {
					continue
				}
				mustBefore[dl] = true
				for _, op := range dev.Ops {
					if op.Val != 0 {
						work = append(work, op.Val)
					}
				}
				for _, pe := range dev.PhiEdges {
					if pe.Val != 0 {
						work = append(work, pe.Val)
					}
				}
			}

			var list []evLoc
			for _, el := range locs {
				if mustBefore[el] {
					continue
				}
				ev := ef.Blocks[el.blk].Events[el.idx]
				if !isRecheckableEvent(ev) {
					continue
				}
				if el.blk == cb {
					if el.idx >= ci {
						continue
					}
				} else if !multiBlock || !dom[el.blk][cb] {
					continue
				}
				list = append(list, el)
			}
			if len(list) == 0 {
				continue
			}
			if multiBlock && len(list) > 1 {
				slices.SortFunc(list, func(a, b evLoc) int {
					if a.blk == b.blk {
						return a.idx - b.idx
					}
					if dom[a.blk][b.blk] {
						return -1
					}
					return 1
				})
			}
			eg.rechecks[cl] = list
			for _, el := range list {
				ev := ef.Blocks[el.blk].Events[el.idx]
				if el.blk != cb {
					if ev.Result != 0 {
						cross[ev.Result] = true
					}
					for _, op := range ev.Ops {
						if op.Val == 0 {
							continue
						}
						if ov := ef.ValOf(op.Val); ov != nil && ov.Kind == events.ValLocal && ov.DefBlock >= 0 && ov.DefBlock != cb {
							cross[op.Val] = true
						}
					}
				}
			}
		}
	}
	return cross
}

// evRecheckAfterCall re-validates earlier non-dependent reads and operations
// from the same Go statement after a call or channel receive.
func (f *fn) evRecheckAfterCall(bs *evBlockState, list []evLoc) {
	prevRechecking := f.rechecking
	f.rechecking = true
	defer func() { f.rechecking = prevRechecking }()

	changed := map[events.ValID]bool{}
	opsChanged := func(ev events.Event) bool {
		for _, op := range ev.Ops {
			if changed[op.Val] {
				return true
			}
		}
		return false
	}

	for _, el := range list {
		if f.st == nil || f.panicked || f.st.knownDead() {
			return
		}
		ev := bs.eg.fn.Blocks[el.blk].Events[el.idx]
		switch ev.Kind {
		case events.Load:
			switch ev.Sub {
			case events.LoadMem:
				addrID := ev.OpByRole(events.RoleAddr)
				if tv := bs.eg.slotVar[addrID]; tv != nil {
					oldT := f.evValTerm(bs, ev.Result)
					if f.clean(tv) {
						newT := f.variable(tv)
						if newT != oldT {
							f.evSetVal(bs, ev.Result, newT)
							changed[ev.Result] = true
						}
					} else {
						f.evLoad(bs, ev)
						changed[ev.Result] = true
					}
					continue
				}
				if _, isRet := bs.eg.retSlots[addrID]; isRet || bs.eg.synthSlots[addrID] {
					continue
				}
				meta, hasMeta := f.evAddrMetaOf(bs, addrID)
				if hasMeta && meta.kind == evAddrSynthetic {
					continue
				}
				oldT := f.evValTerm(bs, ev.Result)
				f.evLoad(bs, ev)
				newT := f.evValTerm(bs, ev.Result)
				if opsChanged(ev) || newT != oldT || !hasMeta || meta.kind == evAddrIndex ||
					(meta.kind == evAddrField && meta.behindPtr && !f.consts[meta.fieldKey] && len(f.defsOf(meta.fieldKey)) == 0) {
					changed[ev.Result] = true
				}
			case events.LoadMap:
				f.evLoad(bs, ev)
				changed[ev.Result] = true
			case events.LoadString:
				if opsChanged(ev) {
					f.evLoad(bs, ev)
					changed[ev.Result] = true
				}
			}

		case events.Addr:
			switch ev.Sub {
			case events.AddrField:
				baseID := ev.OpByRole(events.RoleBase)
				need := opsChanged(ev)
				if !need {
					if tv := bs.eg.slotVar[baseID]; tv != nil && f.clean(tv) {
						oldMeta, ok := f.evAddrMetaOf(bs, ev.Result)
						if !ok || oldMeta.owner != f.variable(tv) {
							need = true
						}
					}
				}
				if need {
					f.evAddr(bs, ev)
					changed[ev.Result] = true
				}
			case events.AddrIndex:
				baseID := ev.OpByRole(events.RoleBase)
				need := opsChanged(ev)
				if !need {
					if tv := bs.eg.slotVar[baseID]; tv != nil && f.clean(tv) {
						oldMeta, ok := f.evAddrMetaOf(bs, ev.Result)
						if !ok || oldMeta.owner != f.variable(tv) {
							need = true
						}
					}
				}
				if need {
					f.evAddr(bs, ev)
					changed[ev.Result] = true
				}
			case events.AddrSlice, events.AddrSliceToArrayPtr:
				if opsChanged(ev) {
					f.evAddr(bs, ev)
					changed[ev.Result] = true
				}
			}

		case events.BinOp:
			if opsChanged(ev) {
				f.evBinOp(bs, ev)
				changed[ev.Result] = true
			}
		case events.UnOp:
			if opsChanged(ev) {
				f.evUnOp(bs, ev)
				changed[ev.Result] = true
			}
		case events.Convert:
			if opsChanged(ev) {
				f.evConvert(bs, ev)
				changed[ev.Result] = true
			}
		case events.Proj:
			if opsChanged(ev) {
				f.evProj(bs, ev)
				changed[ev.Result] = true
			}
		case events.Assert:
			if opsChanged(ev) {
				f.evAssert(bs, ev)
				changed[ev.Result] = true
			}
		case events.Store:
			if ev.Sub == events.StoreMem && ev.Flags&events.FlagInit != 0 && opsChanged(ev) {
				pos := f.evEventPos(bs, ev)
				addrID := ev.OpByRole(events.RoleAddr)
				valID := ev.OpByRole(events.RoleValue)
				valTerm := f.evValTerm(bs, valID)
				if meta, ok := f.evAddrMetaOf(bs, addrID); ok {
					switch meta.kind {
					case evAddrField:
						invOK := true
						if meta.fieldKey != "" {
							label := meta.label
							if label == "" {
								label = ev.Source
							}
							if label == "" && meta.field != nil {
								label = meta.field.Name()
							}
							invOK = f.checkFieldInvariants(meta.fieldKey, valTerm, pos, label)
						}
						if meta.owner != "" && meta.field != nil && len(f.defsOf(meta.fieldKey)) == 0 {
							fieldTerm := meta.owner + "." + meta.field.Name()
							for a := range f.st.atoms {
								if termMentionsField(a.A, fieldTerm) || termMentionsField(a.B, fieldTerm) {
									delete(f.st.atoms, a)
									f.st.th = nil
								}
							}
							if invOK && valTerm != "" {
								f.learn(eq(fieldTerm, valTerm))
							}
						}
						if compID := bs.eg.lastInitStore[el]; compID != 0 {
							if cm, ok := f.evAddrMetaOf(bs, compID); ok {
								if ct := f.evValType(bs, compID); ct != nil {
									if p, ok := under(ct).(*types.Pointer); ok {
										ct = p.Elem()
									}
									if _, ok := under(ct).(*types.Struct); ok && cm.structKey == typeKey(ct) {
										f.checkStructInvariants(cm.structKey, cm.owner, pos, f.checker.str(ct))
									}
								}
							}
						}
					case evAddrIndex:
						if meta.sliceLitT != nil && f.hasElemInvariants(meta.sliceLitT) {
							f.checkElemInvariants(typeKey(meta.sliceLitT), valTerm, pos, f.checker.str(meta.sliceLitT))
						}
					}
				}
			}
		case events.Call:
			need := opsChanged(ev)
			if !need && ev.Builtin == "len" && len(ev.Ops) > 0 {
				if ty := f.evValType(bs, ev.Ops[0].Val); ty != nil {
					if _, isMap := under(ty).(*types.Map); isMap {
						need = true
					}
				}
			}
			if need {
				f.evCall(bs, el.idx, ev)
				changed[ev.Result] = true
			}
		}
	}
}

func termMentionsField(t, field term) bool {
	if isConst(t) || len(t) < len(field) {
		return false
	}
	for i := 0; i <= len(t)-len(field); {
		j := strings.Index(t[i:], field)
		if j < 0 {
			return false
		}
		end := i + j + len(field)
		if end == len(t) || t[end] == '.' || t[end] == ')' {
			return true
		}
		i += j + 1
	}
	return false
}

func evHasRecoverBuiltin(ef *events.Func) bool {
	if ef == nil {
		return false
	}
	for _, b := range ef.Blocks {
		for _, ev := range b.Events {
			if ev.Kind == events.Call && ev.CallKind == events.CallBuiltin && ev.Builtin == "recover" {
				return true
			}
			if ev.Kind == events.Closure && ev.Func != nil && ev.Func.Kind == events.FuncLiteral && ev.Func.Anon != nil {
				if evHasRecoverBuiltin(ev.Func.Anon) {
					return true
				}
			}
		}
	}
	return false
}

func (f *fn) evMayRecover(d deferred) bool {
	if d.evFn == nil || d.evBlk < 0 || d.evBlk >= len(d.evFn.Blocks) || d.evIdx < 0 || d.evIdx >= len(d.evFn.Blocks[d.evBlk].Events) {
		return false
	}
	ev := d.evFn.Blocks[d.evBlk].Events[d.evIdx]
	if ev.CallKind == events.CallBuiltin {
		return ev.Builtin == "recover"
	}
	if anon := evDirectLitTarget(d.evFn, ev); anon != nil {
		return evHasRecoverBuiltin(anon)
	}
	if ev.CallKind == events.CallInvoke {
		return true
	}
	if ev.CallKind == events.CallStatic {
		fn, _ := f.evStaticCallee(ev)
		if fn != nil {
			if types.IsInterface(recvType(fn)) {
				return true
			}
			return f.recovers[funcKey(fn)]
		}
	}
	return ev.CallKind == events.CallIndirect
}

func (f *fn) evMustRecover(d deferred) bool {
	if d.may || d.multi || d.when != (Atom{}) || d.evFn == nil {
		return false
	}
	ev := d.evFn.Blocks[d.evBlk].Events[d.evIdx]
	if ev.CallKind == events.CallBuiltin && ev.Builtin == "recover" {
		return true
	}
	if anon := evDirectLitTarget(d.evFn, ev); anon != nil {
		return evAlwaysRecovers(anon)
	}
	return false
}

// evAlwaysRecovers reports whether anon unconditionally calls recover() on its
// entry block before any branch or return.
func evAlwaysRecovers(anon *events.Func) bool {
	if anon == nil || len(anon.Blocks) == 0 {
		return false
	}
	for _, ev := range anon.Blocks[0].Events {
		if ev.Kind == events.Call && ev.Sub == events.CallDirect && ev.CallKind == events.CallBuiltin && ev.Builtin == "recover" {
			return true
		}
	}
	return false
}

func (f *fn) evPerformDefer(d deferred, args []term) {
	if d.evFn == nil || d.evBlk < 0 || d.evBlk >= len(d.evFn.Blocks) {
		return
	}
	ev := d.evFn.Blocks[d.evBlk].Events[d.evIdx]
	if anon := evDirectLitTarget(d.evFn, ev); anon != nil {
		f.evInline(anon, args[1:], ev.Pos)
		return
	}
	f.evPerformCall(nil, d.evFn, ev, args, "", d.nonNilFn, "defer")
}
