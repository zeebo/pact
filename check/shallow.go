package check

import (
	"go/ast"
	"go/types"

	"github.com/zeebo/pact/internal/events"
)

const shallowAll = neverStore | neverReturn | neverGo

// inferShallowEscapeFromEvents computes per-parameter shallow escape facts
// over lowered events for functions in this package.
//
// Shallow escape asks whether the parameter value itself, or a pointer/slice
// derived directly into the parameter's own memory (&x.f, &x[i], x[:],
// closures capturing x, etc.), can leave the function via store, return, or
// goroutine. Unlike deep never inference, loading a field value (x.b) and
// mutating or appending to that field does NOT shallowly escape x.
func (c *checker) inferShallowEscapeFromEvents(decls map[*ast.FuncDecl]*Contract, needLocalBodies bool) {
	type cand struct {
		fn  *types.Func
		ef  *events.Func
		sig *types.Signature
		ct  *Contract
	}
	epkg := c.eventsPkg()
	if epkg == nil {
		return
	}

	byFn := map[*types.Func]*cand{}
	var all []*cand
	for _, file := range c.pass.Files {
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body == nil {
				continue
			}
			fn, ok := c.info.Defs[fd.Name].(*types.Func)
			if !ok {
				continue
			}
			orig := fn.Origin()
			if orig == nil {
				orig = fn
			}
			ef := epkg.ByObj[fn]
			if ef == nil || len(ef.Blocks) == 0 {
				continue
			}
			cd := &cand{
				fn:  orig,
				ef:  ef,
				sig: fn.Signature(),
				ct:  decls[fd],
			}
			byFn[orig] = cd
			all = append(all, cd)
		}
	}
	if len(all) == 0 {
		return
	}

	// Build intra-package call graph from lowered Call and Closure events.
	callees := map[*types.Func][]*types.Func{}
	callers := map[*types.Func][]*types.Func{}
	for _, cd := range all {
		seen := map[*types.Func]bool{}
		addRef := func(ref *events.FuncRef) {
			if ref == nil {
				return
			}
			to := ref.Target
			if to == nil {
				to = ref.Origin
			}
			if to == nil {
				to = ref.Obj
			}
			if to == nil {
				return
			}
			if o := to.Origin(); o != nil {
				to = o
			}
			if byFn[to] == nil || seen[to] {
				return
			}
			seen[to] = true
			callees[cd.fn] = append(callees[cd.fn], to)
			callers[to] = append(callers[to], cd.fn)
		}
		var walk func(f *events.Func)
		walk = func(f *events.Func) {
			for _, b := range f.Blocks {
				for _, ev := range b.Events {
					switch ev.Kind {
					case events.Call:
						if ev.CallKind == events.CallStatic {
							addRef(ev.Func)
						}
					case events.Closure:
						addRef(ev.Func)
					}
				}
			}
			for _, a := range f.Anons {
				walk(a)
			}
		}
		walk(cd.ef)
	}

	active := map[*types.Func]bool{}
	var order []*cand
	var queue []*types.Func
	inQueue := map[*types.Func]bool{}
	enqueue := func(fn *types.Func) {
		if !inQueue[fn] {
			inQueue[fn] = true
			queue = append(queue, fn)
		}
	}
	if needLocalBodies {
		for _, cd := range all {
			active[cd.fn] = true
			order = append(order, cd)
		}
	} else {
		var seeds []*types.Func
		for _, cd := range all {
			if cd.fn.Exported() || cd.sig.Recv() != nil {
				active[cd.fn] = true
				seeds = append(seeds, cd.fn)
			}
		}
		for len(seeds) > 0 {
			f := seeds[0]
			seeds = seeds[1:]
			for _, to := range callees[f] {
				if !active[to] {
					active[to] = true
					seeds = append(seeds, to)
				}
			}
		}
		for _, cd := range all {
			if active[cd.fn] {
				order = append(order, cd)
			}
		}
	}
	if len(order) == 0 {
		return
	}

	for _, cd := range order {
		ops := make([]uint8, 1+cd.sig.Params().Len())
		if cd.sig.Recv() != nil {
			ops[0] = shallowAll
		}
		for i := range cd.sig.Params().Len() {
			ops[1+i] = shallowAll
		}
		c.inferredShallow[cd.fn] = shallowEscapeFact{Ops: ops}
		enqueue(cd.fn)
	}

	for len(queue) > 0 {
		fn := queue[0]
		queue = queue[1:]
		inQueue[fn] = false
		cd := byFn[fn]
		cur := c.inferredShallow[fn]
		changed := false
		for i := -1; i < cd.sig.Params().Len(); i++ {
			factSlot := i + 1
			if cur.Ops[factSlot] == 0 {
				continue
			}
			var v *types.Var
			efSlot := i
			if cd.sig.Recv() != nil {
				efSlot = i + 1
				if i == -1 {
					v = cd.sig.Recv()
				} else {
					v = cd.sig.Params().At(i)
				}
			} else {
				if i < 0 {
					continue
				}
				v = cd.sig.Params().At(i)
			}
			if v == nil || efSlot < 0 || efSlot >= len(cd.ef.Params) {
				continue
			}
			if !shares(v.Type()) {
				continue
			}
			sc := c.newShallowCheck(cd.ef, efSlot, cd.ct)
			viol := sc.run()
			next := cur.Ops[factSlot] &^ viol
			if next != cur.Ops[factSlot] {
				cur.Ops[factSlot] = next
				changed = true
			}
		}
		if changed {
			c.inferredShallow[fn] = cur
			for _, caller := range callers[fn] {
				if active[caller] {
					enqueue(caller)
				}
			}
		}
	}

	for _, cd := range order {
		if cd.fn.Exported() || cd.sig.Recv() != nil {
			fact := c.inferredShallow[cd.fn]
			any := false
			for _, b := range fact.Ops {
				if b != 0 {
					any = true
					break
				}
			}
			if any {
				c.pass.ExportObjectFact(cd.fn, &fact)
			}
		}
	}
}

type shallowCheck struct {
	*checker
	root      *events.Func
	funcs     []*events.Func
	paramVal  evValKey
	paramSlot evValKey
	ct        *Contract

	valDepth   map[evValKey]int // 1 = param or addr into param; >=2 = container/ptr holding depth-1
	slotDepth  map[evValKey]int // depth of value stored in a local Alloc / FreeVar slot
	localAll   map[evValKey]bool
	paramSlots map[evValKey]bool
	resSlots   map[evValKey]bool
	reassSlot  map[evValKey]bool
	litAlias   map[evValKey]*events.Func
	freeBind   map[evValKey][]evValKey
	freeOuter  map[evValKey]evValKey
}

func (c *checker) newShallowCheck(root *events.Func, efSlot int, ct *Contract) *shallowCheck {
	sc := &shallowCheck{
		checker:    c,
		root:       root,
		paramVal:   evValKey{root, root.Params[efSlot]},
		ct:         ct,
		valDepth:   map[evValKey]int{},
		slotDepth:  map[evValKey]int{},
		localAll:   map[evValKey]bool{},
		paramSlots: map[evValKey]bool{},
		resSlots:   map[evValKey]bool{},
		reassSlot:  map[evValKey]bool{},
		litAlias:   map[evValKey]*events.Func{},
		freeBind:   map[evValKey][]evValKey{},
		freeOuter:  map[evValKey]evValKey{},
	}

	var collect func(f *events.Func)
	collect = func(f *events.Func) {
		sc.funcs = append(sc.funcs, f)
		for _, a := range f.Anons {
			collect(a)
		}
	}
	collect(root)

	namedRes := map[string]bool{}
	if root.Sig != nil {
		for r := range root.Sig.Results().Variables() {
			if r.Name() != "" && r.Name() != "_" {
				namedRes[r.Name()] = true
			}
		}
	}

	for _, f := range sc.funcs {
		storeCount := map[evValKey]int{}
		addrTaken := map[evValKey]bool{}
		litCand := map[evValKey]*events.Func{}
		closureDef := map[evValKey]*events.Func{}

		for _, b := range f.Blocks {
			for _, ev := range b.Events {
				if ev.Kind == events.Alloc && ev.Result != 0 {
					switch ev.Sub {
					case events.AllocLocalVar, events.AllocHeapVar, events.AllocCompLit,
						events.AllocSliceLit, events.AllocVarArgs, events.AllocNew, events.AllocSynthetic:
						k := evValKey{f, ev.Result}
						sc.localAll[k] = true
						if f == root && (ev.Sub == events.AllocLocalVar || ev.Sub == events.AllocHeapVar) {
							if v := f.ValOf(ev.Result); v != nil && namedRes[v.Name] {
								sc.resSlots[k] = true
							}
						}
					}
				}
				if ev.Kind == events.Closure && ev.Result != 0 && ev.Func != nil && ev.Func.Kind == events.FuncLiteral && ev.Func.Anon != nil {
					closureDef[evValKey{f, ev.Result}] = ev.Func.Anon
					anon := ev.Func.Anon
					for _, op := range ev.Ops {
						if op.Role == events.RoleBind && op.Index < len(anon.FreeVars) {
							fk := evValKey{anon, anon.FreeVars[op.Index]}
							bk := evValKey{f, op.Val}
							sc.freeBind[fk] = append(sc.freeBind[fk], bk)
							sc.freeBind[bk] = append(sc.freeBind[bk], fk)
							sc.freeOuter[fk] = bk
						}
					}
				}
			}
		}

		for _, b := range f.Blocks {
			for _, ev := range b.Events {
				if ev.Kind == events.Store && ev.Sub == events.StoreMem {
					ak := evValKey{f, ev.OpByRole(events.RoleAddr)}
					vk := evValKey{f, ev.OpByRole(events.RoleValue)}
					if sc.localAll[ak] {
						storeCount[ak]++
						if f == root {
							if vv := f.ValOf(vk.id); vv != nil && vv.Kind == events.ValParam {
								sc.paramSlots[ak] = true
							}
							if vk == sc.paramVal && sc.paramSlot.fn == nil {
								sc.paramSlot = ak
							}
						}
						if storeCount[ak] == 1 {
							if lit := closureDef[vk]; lit != nil {
								litCand[ak] = lit
							}
						} else {
							delete(litCand, ak)
						}
					}
				}
				for _, op := range ev.Ops {
					k := evValKey{f, op.Val}
					if !sc.localAll[k] {
						continue
					}
					if (ev.Kind == events.Load || ev.Kind == events.Store) && op.Role == events.RoleAddr {
						continue
					}
					addrTaken[k] = true
				}
			}
		}

		for k, cnt := range storeCount {
			if cnt > 1 || addrTaken[k] {
				sc.reassSlot[k] = true
			}
		}
		for k, lit := range litCand {
			if !addrTaken[k] && storeCount[k] == 1 {
				sc.litAlias[k] = lit
			}
		}
	}

	sc.valDepth[sc.paramVal] = 1
	if sc.paramSlot.fn != nil {
		sc.slotDepth[sc.paramSlot] = 1
	}
	return sc
}

func (s *shallowCheck) setValDepth(k evValKey, d int) bool {
	if d <= 0 {
		return false
	}
	if v := k.fn.ValOf(k.id); v != nil && k != s.paramVal && !shares(v.Type) {
		return false
	}
	changed := false
	cur := s.valDepth[k]
	next := minDepth(cur, d)
	if next != cur {
		s.valDepth[k] = next
		changed = true
	}
	if d >= 2 && (s.localAll[k] || isFreeVarSlot(k)) {
		if s.setSlotDepth(k, d-1) {
			changed = true
		}
	}
	return changed
}

func (s *shallowCheck) setSlotDepth(k evValKey, d int) bool {
	if d <= 0 {
		return false
	}
	cur := s.slotDepth[k]
	next := minDepth(cur, d)
	if next != cur {
		s.slotDepth[k] = next
		return true
	}
	return false
}

func (s *shallowCheck) ptrDepth(k evValKey) int {
	d := s.valDepth[k]
	if sd := s.slotDepth[k]; sd > 0 {
		d = minDepth(d, sd+1)
	}
	return d
}

func (s *shallowCheck) localAllocRoot(f *events.Func, id events.ValID) (evValKey, bool) {
	cur := id
	for range 16 {
		k := evValKey{f, cur}
		if s.localAll[k] || isFreeVarSlot(k) {
			return k, true
		}
		v := f.ValOf(cur)
		if v == nil || v.Kind != events.ValLocal || v.DefBlock < 0 {
			return evValKey{}, false
		}
		def := f.Blocks[v.DefBlock].Events[v.DefEvent]
		if def.Kind == events.Addr && (def.Sub == events.AddrField || def.Sub == events.AddrIndex) {
			baseID := def.OpByRole(events.RoleBase)
			if def.Sub == events.AddrIndex {
				bv := f.ValOf(baseID)
				if bv == nil {
					return evValKey{}, false
				}
				if p, ok := under(bv.Type).(*types.Pointer); !ok {
					return evValKey{}, false
				} else if _, isArr := under(p.Elem()).(*types.Array); !isArr {
					return evValKey{}, false
				}
			}
			cur = baseID
			continue
		}
		return evValKey{}, false
	}
	return evValKey{}, false
}

func (s *shallowCheck) isLocalLitCall(f *events.Func, ev events.Event) *events.Func {
	if ev.CallKind == events.CallStatic && ev.Func != nil && ev.Func.Kind == events.FuncLiteral && ev.Func.Anon != nil {
		return ev.Func.Anon
	}
	if ev.CallKind == events.CallIndirect {
		cid := ev.OpByRole(events.RoleCallee)
		cv := f.ValOf(cid)
		if cv != nil && cv.Kind == events.ValLocal && cv.DefBlock >= 0 {
			def := f.Blocks[cv.DefBlock].Events[cv.DefEvent]
			if def.Kind == events.Closure && def.Func != nil && def.Func.Kind == events.FuncLiteral && def.Func.Anon != nil {
				return def.Func.Anon
			}
			if def.Kind == events.Load && def.Sub == events.LoadMem {
				if lit := s.litAlias[evValKey{f, def.OpByRole(events.RoleAddr)}]; lit != nil {
					return lit
				}
			}
		}
	}
	return nil
}

func (s *shallowCheck) callTarget(f *events.Func, ev events.Event) (*types.Func, *Contract) {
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
			return fn, s.contract(fn)
		}
	case events.CallInvoke:
		if ev.Method != nil {
			return ev.Method, s.contract(ev.Method)
		}
	case events.CallIndirect:
		if s.ct == nil {
			return nil, nil
		}
		cid := ev.OpByRole(events.RoleCallee)
		cv := f.ValOf(cid)
		if cv != nil && cv.Kind == events.ValLocal && cv.DefBlock >= 0 {
			def := f.Blocks[cv.DefBlock].Events[cv.DefEvent]
			if def.Kind == events.Load && def.Sub == events.LoadMem {
				ak := evValKey{f, def.OpByRole(events.RoleAddr)}
				if !s.reassSlot[ak] {
					if fnCt := s.fnParamContract(ak); fnCt != nil {
						return nil, fnCt
					}
				}
			}
		}
	}
	return nil, nil
}

func (s *shallowCheck) fnParamContract(ak evValKey) *Contract {
	if s.ct == nil || s.root.Sig == nil {
		return nil
	}
	cur := ak
	for range 32 {
		if cur.fn == s.root {
			break
		}
		outer, ok := s.freeOuter[cur]
		if !ok {
			return nil
		}
		cur = outer
	}
	if cur.fn != s.root {
		return nil
	}
	for _, ev := range s.root.Blocks[0].Events {
		if ev.Kind == events.Store && ev.Sub == events.StoreMem && ev.OpByRole(events.RoleAddr) == cur.id {
			vv := s.root.ValOf(ev.OpByRole(events.RoleValue))
			if vv != nil && vv.Kind == events.ValParam {
				pi := vv.ParamIndex
				if s.root.HasRecv {
					pi--
				}
				if pi >= 0 {
					return s.ct.fn(pi)
				}
			}
		}
	}
	return nil
}

func (s *shallowCheck) funcMentionsTaint(f *events.Func) bool {
	for _, fv := range f.FreeVars {
		fk := evValKey{f, fv}
		if s.slotDepth[fk] > 0 || s.valDepth[fk] > 0 {
			return true
		}
	}
	for _, p := range f.Params {
		if s.valDepth[evValKey{f, p}] > 0 {
			return true
		}
	}
	for _, b := range f.Blocks {
		for _, ev := range b.Events {
			if ev.Result != 0 {
				k := evValKey{f, ev.Result}
				if s.valDepth[k] > 0 || s.slotDepth[k] > 0 {
					return true
				}
			}
		}
	}
	return false
}

func (s *shallowCheck) isFreshOrLocalSlice(f *events.Func, id events.ValID) bool {
	v := f.ValOf(id)
	if v == nil {
		return false
	}
	if v.Kind == events.ValConst && v.IsNil {
		return true
	}
	if v.Kind != events.ValLocal || v.DefBlock < 0 {
		return false
	}
	def := f.Blocks[v.DefBlock].Events[v.DefEvent]
	switch def.Kind {
	case events.Alloc:
		return def.Sub == events.AllocMakeSlice || def.Sub == events.AllocSliceLit
	case events.Addr:
		if def.Sub == events.AddrSlice {
			if bv := f.ValOf(def.OpByRole(events.RoleBase)); bv != nil && bv.Kind == events.ValLocal && bv.DefBlock >= 0 {
				bdef := f.Blocks[bv.DefBlock].Events[bv.DefEvent]
				return bdef.Kind == events.Alloc && (bdef.Sub == events.AllocSliceLit || bdef.Sub == events.AllocMakeSlice)
			}
		}
	case events.Load:
		if def.Sub == events.LoadMem {
			if rootK, ok := s.localAllocRoot(f, def.OpByRole(events.RoleAddr)); ok && s.localAll[rootK] && !s.paramSlots[rootK] {
				return true
			}
		}
	}
	return false
}

func (s *shallowCheck) isVarArgsSlice(f *events.Func, id events.ValID) (events.ValID, bool) {
	v := f.ValOf(id)
	if v == nil || v.Kind != events.ValLocal || v.DefBlock < 0 {
		return 0, false
	}
	def := f.Blocks[v.DefBlock].Events[v.DefEvent]
	if def.Kind == events.Addr && def.Sub == events.AddrSlice {
		baseID := def.OpByRole(events.RoleBase)
		if bv := f.ValOf(baseID); bv != nil && bv.Kind == events.ValLocal && bv.DefBlock >= 0 {
			bdef := f.Blocks[bv.DefBlock].Events[bv.DefEvent]
			if bdef.Kind == events.Alloc && bdef.Sub == events.AllocVarArgs {
				return baseID, true
			}
		}
	}
	return 0, false
}

func (s *shallowCheck) run() uint8 {
	// 1. Fixed-point taint propagation.
	changed := true
	for changed {
		changed = false
		for k, links := range s.freeBind {
			for _, other := range links {
				if sd := s.slotDepth[k]; sd > 0 {
					if s.setSlotDepth(other, sd) {
						changed = true
					}
				}
				if vd := s.valDepth[k]; vd > 0 {
					if s.setValDepth(other, vd) {
						changed = true
					}
				}
			}
		}

		for _, f := range s.funcs {
			for _, b := range f.Blocks {
				for _, ev := range b.Events {
					resK := evValKey{f, ev.Result}
					switch ev.Kind {
					case events.Store:
						if ev.Sub == events.StoreMem {
							addrID := ev.OpByRole(events.RoleAddr)
							ak := evValKey{f, addrID}
							vk := evValKey{f, ev.OpByRole(events.RoleValue)}
							vd := s.ptrDepth(vk)
							if rootK, ok := s.localAllocRoot(f, addrID); ok {
								if vd > 0 {
									if s.setSlotDepth(rootK, vd) {
										changed = true
									}
								}
								if sd := s.slotDepth[rootK]; sd >= 2 {
									if s.setValDepth(vk, sd) {
										changed = true
									}
								}
							} else if ak.id != 0 {
								if vd > 0 {
									if s.setValDepth(ak, vd+1) {
										changed = true
									}
								}
								if ad := s.valDepth[ak]; ad >= 3 {
									if s.setValDepth(vk, ad-1) {
										changed = true
									}
								}
							}
						} else if ev.Sub == events.StoreMap {
							mk := evValKey{f, ev.OpByRole(events.RoleBase)}
							kk := evValKey{f, ev.OpByRole(events.RoleKey)}
							vk := evValKey{f, ev.OpByRole(events.RoleValue)}
							if kd := s.ptrDepth(kk); kd > 0 {
								if s.setValDepth(mk, kd+1) {
									changed = true
								}
							}
							if vd := s.ptrDepth(vk); vd > 0 {
								if s.setValDepth(mk, vd+1) {
									changed = true
								}
							}
						}

					case events.Load:
						if ev.Sub == events.LoadMem {
							addrID := ev.OpByRole(events.RoleAddr)
							if rootK, ok := s.localAllocRoot(f, addrID); ok {
								if sd := s.slotDepth[rootK]; sd > 0 {
									if s.setValDepth(resK, sd) {
										changed = true
									}
								}
								if rd := s.valDepth[resK]; rd >= 2 {
									if s.setSlotDepth(rootK, rd) {
										changed = true
									}
								}
							} else {
								// KEY SHALLOW RULE: loading from a depth-1 address (e.g. x.b, x.n, *x)
								// reads the field's value, NOT a pointer into x's memory. Only depth >= 2
								// (a container/pointer storing a tainted value) yields depth ad-1.
								ak := evValKey{f, addrID}
								if ad := s.ptrDepth(ak); ad >= 2 {
									if s.setValDepth(resK, ad-1) {
										changed = true
									}
								}
								if rd := s.valDepth[resK]; rd >= 2 {
									if s.setValDepth(ak, rd+1) {
										changed = true
									}
								}
							}
						} else if ev.Sub == events.LoadMap {
							mk := evValKey{f, ev.OpByRole(events.RoleBase)}
							if md := s.ptrDepth(mk); md >= 2 {
								if s.setValDepth(resK, md-1) {
									changed = true
								}
							}
							if rd := s.valDepth[resK]; rd >= 2 {
								if s.setValDepth(mk, rd+1) {
									changed = true
								}
							}
						}

					case events.Addr:
						baseID := ev.OpByRole(events.RoleBase)
						bk := evValKey{f, baseID}
						if s.localAll[bk] || isFreeVarSlot(bk) {
							if sd := s.slotDepth[bk]; sd > 0 {
								if s.setValDepth(resK, sd+1) {
									changed = true
								}
							}
							if rd := s.valDepth[resK]; rd >= 2 {
								if s.setSlotDepth(bk, rd-1) {
									changed = true
								}
							}
						} else {
							// AddrField, AddrIndex, AddrSlice, AddrSliceToArrayPtr into a depth-d
							// pointer/slice yields a pointer/slice into the SAME memory at depth d.
							if bd := s.ptrDepth(bk); bd > 0 {
								if s.setValDepth(resK, bd) {
									changed = true
								}
							}
							if rd := s.valDepth[resK]; rd >= 2 {
								if s.setValDepth(bk, rd) {
									changed = true
								}
							}
						}

					case events.Proj, events.Extract, events.Box, events.Assert, events.Range:
						bk := evValKey{f, ev.OpByRole(events.RoleBase)}
						if bd := s.ptrDepth(bk); bd > 0 {
							if s.setValDepth(resK, bd) {
								changed = true
							}
						}
						if rd := s.valDepth[resK]; rd >= 2 {
							if s.setValDepth(bk, rd) {
								changed = true
							}
						}

					case events.Next:
						ik := evValKey{f, ev.OpByRole(events.RoleBase)}
						if id := s.ptrDepth(ik); id >= 2 {
							if s.setValDepth(resK, id-1) {
								changed = true
							}
						}
						if rd := s.valDepth[resK]; rd >= 2 {
							if s.setValDepth(ik, rd+1) {
								changed = true
							}
						}

					case events.Phi:
						for _, pe := range ev.PhiEdges {
							ek := evValKey{f, pe.Val}
							if ed := s.ptrDepth(ek); ed > 0 {
								if s.setValDepth(resK, ed) {
									changed = true
								}
							}
							if rd := s.valDepth[resK]; rd >= 2 {
								if s.setValDepth(ek, rd) {
									changed = true
								}
							}
						}

					case events.Convert:
						bk := evValKey{f, ev.OpByRole(events.RoleBase)}
						isStrToSlice := false
						if bv := f.ValOf(bk.id); bv != nil && ev.Type != nil {
							if sb, ok := under(bv.Type).(*types.Basic); ok && sb.Info()&types.IsString != 0 {
								if _, ok := under(ev.Type).(*types.Slice); ok {
									isStrToSlice = true
								}
							}
						}
						if !isStrToSlice {
							if bd := s.ptrDepth(bk); bd > 0 {
								if s.setValDepth(resK, bd) {
									changed = true
								}
							}
							if rd := s.valDepth[resK]; rd >= 2 {
								if s.setValDepth(bk, rd) {
									changed = true
								}
							}
						}

					case events.Send:
						ck := evValKey{f, ev.OpByRole(events.RoleChan)}
						vk := evValKey{f, ev.OpByRole(events.RoleValue)}
						if vd := s.ptrDepth(vk); vd > 0 {
							if s.setValDepth(ck, vd+1) {
								changed = true
							}
						}
						if cd := s.valDepth[ck]; cd >= 3 {
							if s.setValDepth(vk, cd-1) {
								changed = true
							}
						}

					case events.Recv:
						ck := evValKey{f, ev.OpByRole(events.RoleChan)}
						if cd := s.ptrDepth(ck); cd >= 2 {
							if s.setValDepth(resK, cd-1) {
								changed = true
							}
						}
						if rd := s.valDepth[resK]; rd >= 2 {
							if s.setValDepth(ck, rd+1) {
								changed = true
							}
						}

					case events.Select:
						for _, sc := range ev.SelectCases {
							ck := evValKey{f, sc.Chan}
							if sc.Dir == events.SelectSend {
								vk := evValKey{f, sc.Send}
								if vd := s.ptrDepth(vk); vd > 0 {
									if s.setValDepth(ck, vd+1) {
										changed = true
									}
								}
								if cd := s.valDepth[ck]; cd >= 3 {
									if s.setValDepth(vk, cd-1) {
										changed = true
									}
								}
							} else {
								if cd := s.ptrDepth(ck); cd >= 2 {
									if s.setValDepth(resK, cd-1) {
										changed = true
									}
								}
								if rd := s.valDepth[resK]; rd >= 2 {
									if s.setValDepth(ck, rd+1) {
										changed = true
									}
								}
							}
						}

					case events.Closure:
						tainted := false
						for _, op := range ev.Ops {
							if op.Role == events.RoleBind && s.ptrDepth(evValKey{f, op.Val}) > 0 {
								tainted = true
								break
							}
						}
						if !tainted && ev.Func != nil && ev.Func.Kind == events.FuncLiteral && ev.Func.Anon != nil && s.funcMentionsTaint(ev.Func.Anon) {
							tainted = true
						}
						if tainted && ev.Result != 0 {
							if s.setValDepth(resK, 1) {
								changed = true
							}
						}

					case events.Call:
						if ev.CallKind == events.CallBuiltin {
							switch ev.Builtin {
							case "append":
								var dstK, srcK evValKey
								for _, op := range ev.Ops {
									if op.Role == events.RoleArg && op.Index == 0 {
										dstK = evValKey{f, op.Val}
									} else if op.Role == events.RoleArg && op.Index == 1 {
										srcK = evValKey{f, op.Val}
									}
								}
								if dd := s.ptrDepth(dstK); dd > 0 {
									if s.setValDepth(resK, dd) {
										changed = true
									}
								}
								if sd := s.ptrDepth(srcK); sd >= 2 {
									if s.setValDepth(resK, sd) {
										changed = true
									}
								}
								if rd := s.valDepth[resK]; rd >= 2 {
									if s.setValDepth(dstK, rd) {
										changed = true
									}
								}
							case "copy":
								var dstK, srcK evValKey
								for _, op := range ev.Ops {
									if op.Role == events.RoleArg && op.Index == 0 {
										dstK = evValKey{f, op.Val}
									} else if op.Role == events.RoleArg && op.Index == 1 {
										srcK = evValKey{f, op.Val}
									}
								}
								if sd := s.ptrDepth(srcK); sd >= 2 {
									if s.setValDepth(dstK, sd) {
										changed = true
									}
								}
							case "min", "max":
								for _, op := range ev.Ops {
									if op.Role == events.RoleArg {
										if ad := s.ptrDepth(evValKey{f, op.Val}); ad > 0 {
											if s.setValDepth(resK, ad) {
												changed = true
											}
										}
									}
								}
							case "Add", "Slice", "SliceData", "unsafe.Add", "unsafe.Slice", "unsafe.SliceData":
								if arg0 := ev.OpByRole(events.RoleArg); arg0 != 0 {
									ak := evValKey{f, arg0}
									if ad := s.ptrDepth(ak); ad > 0 {
										if s.setValDepth(resK, ad) {
											changed = true
										}
									}
									if rd := s.valDepth[resK]; rd >= 2 {
										if s.setValDepth(ak, rd) {
											changed = true
										}
									}
								}
							}
							continue
						}

						if lit := s.isLocalLitCall(f, ev); lit != nil {
							for _, op := range ev.Ops {
								if op.Role == events.RoleArg && op.Index < len(lit.Params) {
									pk := evValKey{lit, lit.Params[op.Index]}
									ak := evValKey{f, op.Val}
									if ad := s.ptrDepth(ak); ad > 0 {
										if s.setValDepth(pk, ad) {
											changed = true
										}
									}
									if pd := s.valDepth[pk]; pd >= 2 {
										if s.setValDepth(ak, pd) {
											changed = true
										}
									}
								}
							}
							if ev.Result != 0 && s.funcMentionsTaint(lit) {
								if s.setValDepth(resK, 1) {
									changed = true
								}
							}
							continue
						}

						calleeFn, calleeCt := s.callTarget(f, ev)
						if ev.Result != 0 {
							retTainted := false
							// Calling a tainted function value may return the captured pointer.
							if ev.CallKind == events.CallIndirect {
								if cid := ev.OpByRole(events.RoleCallee); cid != 0 && s.ptrDepth(evValKey{f, cid}) > 0 {
									retTainted = true
								}
							}
							if !retTainted {
								for _, op := range ev.Ops {
									if op.Role != events.RoleRecv && op.Role != events.RoleArg {
										continue
									}
									paramIdx := op.Index
									if op.Role == events.RoleRecv {
										paramIdx = -1
									}
									if s.ptrDepth(evValKey{f, op.Val}) > 0 && !s.funcShallowNever(calleeFn, calleeCt, paramIdx, "return") {
										retTainted = true
										break
									}
								}
							}
							if retTainted {
								if s.setValDepth(resK, 1) {
									changed = true
								}
							}
						}
					}
				}
			}
		}
	}

	// 2. Check shallow escape sinks.
	var viol uint8
	for _, f := range s.funcs {
		inLit := f != s.root
		for _, b := range f.Blocks {
			for _, ev := range b.Events {
				switch ev.Kind {
				case events.Store:
					if ev.Sub == events.StoreMem {
						addrID := ev.OpByRole(events.RoleAddr)
						valID := ev.OpByRole(events.RoleValue)
						ak := evValKey{f, addrID}
						vk := evValKey{f, valID}
						if f == s.root && ak == s.paramSlot && vk == s.paramVal {
							continue
						}
						if s.ptrDepth(evValKey{f, valID}) > 0 {
							if _, ok := s.localAllocRoot(f, addrID); !ok {
								viol |= neverStore
							}
						}
					} else if ev.Sub == events.StoreMap && ev.Flags&events.FlagInit == 0 {
						kk := evValKey{f, ev.OpByRole(events.RoleKey)}
						vk := evValKey{f, ev.OpByRole(events.RoleValue)}
						if s.ptrDepth(kk) > 0 || s.ptrDepth(vk) > 0 {
							viol |= neverStore
						}
					}

				case events.Send:
					if s.ptrDepth(evValKey{f, ev.OpByRole(events.RoleValue)}) > 0 {
						viol |= neverStore
					}

				case events.Select:
					for _, sc := range ev.SelectCases {
						if sc.Dir == events.SelectSend && s.ptrDepth(evValKey{f, sc.Send}) > 0 {
							viol |= neverStore
						}
					}

				case events.Panic:
					if s.ptrDepth(evValKey{f, ev.OpByRole(events.RoleValue)}) > 0 {
						viol |= neverStore
					}

				case events.Return:
					if !inLit {
						for _, op := range ev.Ops {
							if op.Role == events.RoleResult && s.ptrDepth(evValKey{f, op.Val}) > 0 {
								viol |= neverReturn
							}
						}
						for rk := range s.resSlots {
							if rk != s.paramSlot && s.slotDepth[rk] > 0 {
								viol |= neverReturn
							}
						}
					}

				case events.Closure:
					if ev.Func != nil && ev.Func.Kind == events.FuncBound && len(ev.Ops) > 0 {
						rk := evValKey{f, ev.Ops[0].Val}
						if s.ptrDepth(rk) > 0 {
							target := ev.Func.Target
							var ct *Contract
							if target != nil {
								ct = s.contract(target)
							}
							if !s.funcShallowNever(target, ct, -1, "store") {
								viol |= neverStore
							}
							if !s.funcShallowNever(target, ct, -1, "go") {
								viol |= neverGo
							}
						}
					}

				case events.Call:
					if ev.Sub == events.CallGo {
						for _, op := range ev.Ops {
							if s.ptrDepth(evValKey{f, op.Val}) > 0 {
								viol |= neverGo
							}
						}
						if lit := s.isLocalLitCall(f, ev); lit != nil && s.funcMentionsTaint(lit) {
							viol |= neverGo
						}
					}
					if ev.CallKind == events.CallBuiltin {
						switch ev.Builtin {
						case "copy":
							var arg1 events.ValID
							for _, op := range ev.Ops {
								if op.Role == events.RoleArg && op.Index == 1 {
									arg1 = op.Val
								}
							}
							if arg1 != 0 && s.ptrDepth(evValKey{f, arg1}) >= 2 {
								viol |= neverStore
							}
						case "append":
							var arg0, arg1 events.ValID
							for _, op := range ev.Ops {
								if op.Role == events.RoleArg && op.Index == 0 {
									arg0 = op.Val
								} else if op.Role == events.RoleArg && op.Index == 1 {
									arg1 = op.Val
								}
							}
							if arg1 != 0 && !s.isFreshOrLocalSlice(f, arg0) {
								if vaAlloc, isVA := s.isVarArgsSlice(f, arg1); isVA {
									for _, sb := range f.Blocks {
										for _, sev := range sb.Events {
											if sev.Kind == events.Store && sev.Sub == events.StoreMem {
												if rk, ok := s.localAllocRoot(f, sev.OpByRole(events.RoleAddr)); ok && rk.id == vaAlloc {
													if s.ptrDepth(evValKey{f, sev.OpByRole(events.RoleValue)}) > 0 {
														viol |= neverStore
													}
												}
											}
										}
									}
								} else if s.ptrDepth(evValKey{f, arg1}) >= 2 {
									viol |= neverStore
								}
							}
						}
						continue
					}
					if s.isLocalLitCall(f, ev) != nil {
						continue
					}
					calleeFn, calleeCt := s.callTarget(f, ev)
					for _, op := range ev.Ops {
						if op.Role != events.RoleRecv && op.Role != events.RoleArg {
							continue
						}
						paramIdx := op.Index
						if op.Role == events.RoleRecv {
							paramIdx = -1
						}
						if s.ptrDepth(evValKey{f, op.Val}) == 0 {
							continue
						}
						if !s.funcShallowNever(calleeFn, calleeCt, paramIdx, "store") {
							viol |= neverStore
						}
						if !s.funcShallowNever(calleeFn, calleeCt, paramIdx, "go") {
							viol |= neverGo
						}
					}
				}
			}
		}
	}
	return viol
}
