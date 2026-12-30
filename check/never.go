package check

import (
	"go/ast"
	"go/token"
	"go/types"
	"strings"

	"github.com/zeebo/pact/internal/events"
)

// Event-based checking and inference for //pact:never and //pact:noescape.
//
// For a single parameter (or receiver) of a function, we compute a fixed-point
// taint map over all lowered events in the function and its nested literals:
//   - valDepth[{fn, id}]  : minimum pointer/container indirections from value id
//                           to the parameter's memory (0 = untainted, 1 = direct).
//   - slotDepth[{fn, id}] : minimum depth of any value stored inside a local
//                           Alloc slot id (0 = untainted).
//
// A pointer to a local slot `a` with slotDepth d > 0 has pointer depth d+1;
// loading from an address of depth d yields depth max(1, d-1); storing into an
// address of depth 1 writes parameter memory.

var allNeverDeny = map[string]bool{
	"store":  true,
	"return": true,
	"go":     true,
	"write":  true,
	"addr":   true,
	"copy":   true,
}

// shares reports whether copying a t can share memory with the original.
func shares(t types.Type) bool {
	switch t := under(t).(type) {
	case nil:
		return false
	case *types.Basic:
		return t.Kind() == types.UnsafePointer // strings can't be changed
	case *types.Array:
		return shares(t.Elem())
	case *types.Struct:
		for f := range t.Fields() {
			if shares(f.Type()) {
				return true
			}
		}
		return false
	case *types.Tuple:
		for v := range t.Variables() {
			if shares(v.Type()) {
				return true
			}
		}
		return false
	}
	return true
}

func minDepth(a, b int) int {
	if a == 0 {
		return b
	}
	if b == 0 {
		return a
	}
	return min(a, b)
}

type evValKey struct {
	fn *events.Func
	id events.ValID
}

type evNeverCheck struct {
	*checker
	root      *events.Func
	funcs     []*events.Func // root + all nested Anons
	paramName string
	paramVal  evValKey // root.Params[slot]
	paramSlot evValKey // local Alloc for the parameter in root (if any)
	paramObj  *types.Var
	ct        *Contract // contract of root (for //pact:fn lookup)
	deny      map[string]bool
	probe     bool
	violated  uint8

	valDepth   map[evValKey]int
	slotDepth  map[evValKey]int
	localAll   map[evValKey]bool         // local Alloc slots (var/complit/slicelit/varargs/new)
	paramSlots map[evValKey]bool         // local Alloc slots for ANY parameter of root
	paramAddr  map[evValKey]bool         // addresses inside paramSlot itself (for never addr)
	paramLoad  map[evValKey]bool         // direct LoadMem from paramSlot (for never copy)
	resSlots   map[evValKey]bool         // named result Alloc slots in root
	reassSlot  map[evValKey]bool         // local Alloc slots stored >1 times or addr-taken
	useCount   map[evValKey]int          // total operand uses per value
	litAlias   map[evValKey]*events.Func // single-assigned non-addressed local func-lit slots
	freeBind   map[evValKey][]evValKey   // FreeVar key <-> bound outer ValKeys (for solve sync)
	freeOuter  map[evValKey]evValKey     // FreeVar key -> bound outer ValKey (acyclic upward link)
}

func (c *checker) neversFromEvents(node ast.Node, sig *types.Signature, ct *Contract) {
	if ct == nil {
		return
	}
	ef := c.findEventsFunc(node)
	c.neversFromEventsFunc(ef, sig, ct)
}

func (c *checker) neversFromEventsFunc(ef *events.Func, sig *types.Signature, ct *Contract) {
	if ct == nil || ef == nil || len(ef.Blocks) == 0 || sig == nil {
		return
	}
	byParam := map[int]map[string]bool{}
	for _, cl := range ct.Clauses {
		if cl.Verb == "never" && !cl.Assumed {
			if byParam[cl.Param] == nil {
				byParam[cl.Param] = map[string]bool{}
			}
			byParam[cl.Param][cl.Op] = true
		}
	}
	if len(byParam) == 0 {
		return
	}
	for i := -1; i < sig.Params().Len(); i++ {
		if byParam[i] == nil {
			continue
		}
		slot := i
		var v *types.Var
		if sig.Recv() != nil {
			slot = i + 1
			if i == -1 {
				v = sig.Recv()
			} else {
				v = sig.Params().At(i)
			}
		} else {
			if i < 0 {
				continue
			}
			v = sig.Params().At(i)
		}
		if slot < 0 || slot >= len(ef.Params) || v == nil {
			continue
		}
		nc := c.newEvNeverCheck(ef, slot, v, ct, byParam[i], false)
		nc.solve()
		nc.enforce()
	}
}

func (c *checker) findEventsFunc(node ast.Node) *events.Func {
	epkg := c.eventsPkg()
	if epkg == nil {
		return nil
	}
	switch d := node.(type) {
	case *ast.FuncDecl:
		if fn, ok := c.info.Defs[d.Name].(*types.Func); ok {
			return epkg.ByObj[fn]
		}
	case *ast.FuncLit:
		for _, f := range epkg.Funcs {
			if f.Kind == events.FuncLiteral && f.Pos == d.Pos() {
				return f
			}
		}
	}
	return nil
}

func (c *checker) inferNeverFromEvents(decls map[*ast.FuncDecl]*Contract, needLocalBodies bool) {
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
			to := ref.Origin
			if to == nil {
				to = ref.Target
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
			ops[0] = neverAll
		}
		for i := range cd.sig.Params().Len() {
			ops[1+i] = neverAll
		}
		c.inferredNever[cd.fn] = neverFact{Ops: ops}
		enqueue(cd.fn)
	}

	for len(queue) > 0 {
		fn := queue[0]
		queue = queue[1:]
		inQueue[fn] = false
		cd := byFn[fn]
		cur := c.inferredNever[fn]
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
			nc := c.newEvNeverCheck(cd.ef, efSlot, v, cd.ct, allNeverDeny, true)
			nc.solve()
			nc.enforce()
			viol := nc.violated
			if viol&(neverStore|neverGo) != 0 {
				viol |= neverWrite
			}
			next := cur.Ops[factSlot] &^ viol
			if next != cur.Ops[factSlot] {
				cur.Ops[factSlot] = next
				changed = true
			}
		}
		if changed {
			c.inferredNever[fn] = cur
			for _, caller := range callers[fn] {
				if active[caller] {
					enqueue(caller)
				}
			}
		}
	}

	for _, cd := range order {
		if cd.fn.Exported() || cd.sig.Recv() != nil {
			fact := c.inferredNever[cd.fn]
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

func (c *checker) newEvNeverCheck(root *events.Func, efSlot int, paramObj *types.Var, ct *Contract, deny map[string]bool, probe bool) *evNeverCheck {
	nc := &evNeverCheck{
		checker:    c,
		root:       root,
		paramName:  paramObj.Name(),
		paramVal:   evValKey{root, root.Params[efSlot]},
		paramObj:   paramObj,
		ct:         ct,
		deny:       deny,
		probe:      probe,
		valDepth:   map[evValKey]int{},
		slotDepth:  map[evValKey]int{},
		localAll:   map[evValKey]bool{},
		paramSlots: map[evValKey]bool{},
		paramAddr:  map[evValKey]bool{},
		paramLoad:  map[evValKey]bool{},
		resSlots:   map[evValKey]bool{},
		reassSlot:  map[evValKey]bool{},
		useCount:   map[evValKey]int{},
		litAlias:   map[evValKey]*events.Func{},
		freeBind:   map[evValKey][]evValKey{},
		freeOuter:  map[evValKey]evValKey{},
	}

	var collect func(f *events.Func)
	collect = func(f *events.Func) {
		nc.funcs = append(nc.funcs, f)
		for _, a := range f.Anons {
			collect(a)
		}
	}
	collect(root)

	// Pre-scan: identify local Alloc slots, paramSlot, named result slots,
	// reassigned slots, single-assigned local func-lit aliases, and closure
	// freevar bindings.
	namedRes := map[string]bool{}
	if root.Sig != nil {
		for r := range root.Sig.Results().Variables() {
			if r.Name() != "" && r.Name() != "_" {
				namedRes[r.Name()] = true
			}
		}
	}

	for _, f := range nc.funcs {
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
						nc.localAll[k] = true
						if f == root && (ev.Sub == events.AllocLocalVar || ev.Sub == events.AllocHeapVar) {
							if v := f.ValOf(ev.Result); v != nil && namedRes[v.Name] {
								nc.resSlots[k] = true
							}
						}
					}
				}
				if ev.Kind == events.Closure && ev.Result != 0 && ev.Func != nil && ev.Func.Anon != nil {
					closureDef[evValKey{f, ev.Result}] = ev.Func.Anon
					anon := ev.Func.Anon
					for _, op := range ev.Ops {
						if op.Role == events.RoleBind && op.Index < len(anon.FreeVars) {
							fk := evValKey{anon, anon.FreeVars[op.Index]}
							bk := evValKey{f, op.Val}
							nc.freeBind[fk] = append(nc.freeBind[fk], bk)
							nc.freeBind[bk] = append(nc.freeBind[bk], fk)
							nc.freeOuter[fk] = bk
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
					if nc.localAll[ak] {
						storeCount[ak]++
						if f == root {
							if vv := f.ValOf(vk.id); vv != nil && vv.Kind == events.ValParam {
								nc.paramSlots[ak] = true
							}
							if vk == nc.paramVal && nc.paramSlot.fn == nil {
								nc.paramSlot = ak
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
				// Count uses and check if a local Alloc's address is taken outside direct load/store.
				for _, op := range ev.Ops {
					k := evValKey{f, op.Val}
					nc.useCount[k]++
					if !nc.localAll[k] {
						continue
					}
					if (ev.Kind == events.Load || ev.Kind == events.Store) && op.Role == events.RoleAddr {
						continue
					}
					addrTaken[k] = true
				}
				for _, pe := range ev.PhiEdges {
					nc.useCount[evValKey{f, pe.Val}]++
				}
				for _, sc := range ev.SelectCases {
					if sc.Chan != 0 {
						nc.useCount[evValKey{f, sc.Chan}]++
					}
					if sc.Send != 0 {
						nc.useCount[evValKey{f, sc.Send}]++
					}
				}
			}
		}

		for k, cnt := range storeCount {
			if cnt > 1 || addrTaken[k] {
				nc.reassSlot[k] = true
			}
		}
		for k, lit := range litCand {
			if !addrTaken[k] && storeCount[k] == 1 {
				nc.litAlias[k] = lit
			}
		}
	}

	// Seed parameter taint.
	nc.valDepth[nc.paramVal] = 1
	if nc.paramSlot.fn != nil {
		nc.slotDepth[nc.paramSlot] = 1
		nc.paramAddr[nc.paramSlot] = true
		// Propagate paramAddr to all freevars (including nested closures) capturing paramSlot.
		for fk := range nc.freeOuter {
			if nc.isFreeVarOfParamSlot(fk) {
				nc.paramAddr[fk] = true
			}
		}
	}

	// Mark direct loads from paramSlot (and freevars of paramSlot) for `never copy`.
	for _, f := range nc.funcs {
		for _, b := range f.Blocks {
			for _, ev := range b.Events {
				if ev.Kind == events.Load && ev.Sub == events.LoadMem && ev.Result != 0 {
					ak := evValKey{f, ev.OpByRole(events.RoleAddr)}
					if ak == nc.paramSlot || nc.isFreeVarOfParamSlot(ak) {
						nc.paramLoad[evValKey{f, ev.Result}] = true
					}
				}
				if ev.Kind == events.Addr && ev.Result != 0 && (ev.Sub == events.AddrField || ev.Sub == events.AddrIndex) {
					bk := evValKey{f, ev.OpByRole(events.RoleBase)}
					if nc.paramAddr[bk] {
						// Indexing/selecting inside paramSlot itself (value struct/array param).
						if bv := f.ValOf(bk.id); bv != nil {
							if p, ok := under(bv.Type).(*types.Pointer); ok {
								switch under(p.Elem()).(type) {
								case *types.Struct, *types.Array:
									nc.paramAddr[evValKey{f, ev.Result}] = true
								}
							}
						}
					}
				}
			}
		}
	}
	return nc
}

func (n *evNeverCheck) isFreeVarOfParamSlot(k evValKey) bool {
	if n.paramSlot.fn == nil {
		return false
	}
	cur := k
	for range 32 {
		outer, ok := n.freeOuter[cur]
		if !ok {
			return false
		}
		if outer == n.paramSlot {
			return true
		}
		cur = outer
	}
	return false
}

func (n *evNeverCheck) setValDepth(k evValKey, d int, checkShares bool) bool {
	if d <= 0 {
		return false
	}
	if checkShares {
		if v := k.fn.ValOf(k.id); v != nil && k != n.paramVal && !shares(v.Type) {
			return false
		}
	}
	changed := false
	cur := n.valDepth[k]
	next := minDepth(cur, d)
	if next != cur {
		n.valDepth[k] = next
		changed = true
	}
	// If k is a local Alloc or FreeVar slot (an address of a variable),
	// pointer depth d >= 2 on k means the slot itself holds depth d-1.
	if d >= 2 && (n.localAll[k] || isFreeVarSlot(k)) {
		if n.setSlotDepth(k, d-1) {
			changed = true
		}
	}
	return changed
}

func (n *evNeverCheck) setSlotDepth(k evValKey, d int) bool {
	if d <= 0 {
		return false
	}
	cur := n.slotDepth[k]
	next := minDepth(cur, d)
	if next != cur {
		n.slotDepth[k] = next
		return true
	}
	return false
}

// ptrDepth returns the depth of k when used as a pointer/value (accounting for
// local Alloc slots whose pointer depth is slotDepth+1).
func (n *evNeverCheck) ptrDepth(k evValKey) int {
	d := n.valDepth[k]
	if sd := n.slotDepth[k]; sd > 0 {
		d = minDepth(d, sd+1)
	}
	return d
}

// isLocalLitCall returns the local *events.Func if ev calls a local literal
// directly or through a single-assigned local alias variable.
func (n *evNeverCheck) isLocalLitCall(f *events.Func, ev events.Event) *events.Func {
	if ev.CallKind == events.CallStatic && ev.Func != nil && ev.Func.Anon != nil {
		return ev.Func.Anon
	}
	if ev.CallKind == events.CallIndirect {
		cid := ev.OpByRole(events.RoleCallee)
		cv := f.ValOf(cid)
		if cv != nil && cv.Kind == events.ValLocal && cv.DefBlock >= 0 {
			def := f.Blocks[cv.DefBlock].Events[cv.DefEvent]
			if def.Kind == events.Closure && def.Func != nil && def.Func.Anon != nil {
				return def.Func.Anon
			}
			if def.Kind == events.Load && def.Sub == events.LoadMem {
				if lit := n.litAlias[evValKey{f, def.OpByRole(events.RoleAddr)}]; lit != nil {
					return lit
				}
			}
		}
	}
	return nil
}

// callTarget resolves the callee *types.Func and *Contract for a Call event,
// including //pact:fn contracts on unmodified function-typed parameters.
func (n *evNeverCheck) callTarget(f *events.Func, ev events.Event) (*types.Func, *Contract) {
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
			return fn, n.contract(fn)
		}
	case events.CallInvoke:
		if ev.Method != nil {
			return ev.Method, n.contract(ev.Method)
		}
	case events.CallIndirect:
		if n.ct == nil {
			return nil, nil
		}
		// Check if callee is an unmodified function-typed parameter with //pact:fn.
		cid := ev.OpByRole(events.RoleCallee)
		cv := f.ValOf(cid)
		if cv != nil && cv.Kind == events.ValLocal && cv.DefBlock >= 0 {
			def := f.Blocks[cv.DefBlock].Events[cv.DefEvent]
			if def.Kind == events.Load && def.Sub == events.LoadMem {
				ak := evValKey{f, def.OpByRole(events.RoleAddr)}
				if !n.reassSlot[ak] {
					if fnCt := n.fnParamContract(ak); fnCt != nil {
						return nil, fnCt
					}
				}
			}
		}
	}
	return nil, nil
}

func (n *evNeverCheck) fnParamContract(ak evValKey) *Contract {
	if n.ct == nil || n.root.Sig == nil {
		return nil
	}
	// Resolve freevar back to root slot if needed.
	cur := ak
	for range 32 {
		if cur.fn == n.root {
			break
		}
		outer, ok := n.freeOuter[cur]
		if !ok {
			return nil
		}
		cur = outer
	}
	if cur.fn != n.root {
		return nil
	}
	// Find which root parameter initialized slot cur.
	for _, ev := range n.root.Blocks[0].Events {
		if ev.Kind == events.Store && ev.Sub == events.StoreMem && ev.OpByRole(events.RoleAddr) == cur.id {
			vv := n.root.ValOf(ev.OpByRole(events.RoleValue))
			if vv != nil && vv.Kind == events.ValParam {
				pi := vv.ParamIndex
				if n.root.HasRecv {
					pi--
				}
				if pi >= 0 {
					return n.ct.fn(pi)
				}
			}
		}
	}
	return nil
}

// funcMentionsTaint reports whether f (or any nested anon) mentions any
// tainted value or slot.
func (n *evNeverCheck) funcMentionsTaint(f *events.Func) bool {
	for _, fv := range f.FreeVars {
		fk := evValKey{f, fv}
		if n.slotDepth[fk] > 0 || n.valDepth[fk] > 0 {
			return true
		}
	}
	for _, p := range f.Params {
		if n.valDepth[evValKey{f, p}] > 0 {
			return true
		}
	}
	for _, b := range f.Blocks {
		for _, ev := range b.Events {
			if ev.Result != 0 {
				k := evValKey{f, ev.Result}
				if n.valDepth[k] > 0 || n.slotDepth[k] > 0 {
					return true
				}
			}
		}
	}
	return false
}

func (n *evNeverCheck) isFreshSliceVal(f *events.Func, id events.ValID) bool {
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
	}
	return false
}

func (n *evNeverCheck) isVarArgsSlice(f *events.Func, id events.ValID) (events.ValID, bool) {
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

func (n *evNeverCheck) solve() {
	changed := true
	for changed {
		changed = false
		// Sync slotDepth / valDepth across freevar <-> bound outer slot links.
		for k, links := range n.freeBind {
			for _, other := range links {
				if sd := n.slotDepth[k]; sd > 0 {
					if n.setSlotDepth(other, sd) {
						changed = true
					}
				}
				if vd := n.valDepth[k]; vd > 0 {
					if n.setValDepth(other, vd, false) {
						changed = true
					}
				}
			}
		}

		for _, f := range n.funcs {
			for _, b := range f.Blocks {
				for _, ev := range b.Events {
					resK := evValKey{f, ev.Result}
					switch ev.Kind {
					case events.Store:
						if ev.Sub == events.StoreMem {
							ak := evValKey{f, ev.OpByRole(events.RoleAddr)}
							vk := evValKey{f, ev.OpByRole(events.RoleValue)}
							vd := n.ptrDepth(vk)
							if vd > 0 {
								if n.localAll[ak] || isFreeVarSlot(ak) {
									// Storing into a local variable / complit / slicelit / varargs slot.
									if vv := f.ValOf(vk.id); vv != nil && (shares(vv.Type) || vk == n.paramVal) {
										if n.setSlotDepth(ak, vd) {
											changed = true
										}
									}
								} else if ak.id != 0 {
									// Storing into an address (e.g. *p, s[i], x.f): addr points to memory holding val at depth vd.
									if vv := f.ValOf(vk.id); vv != nil && shares(vv.Type) {
										if n.setValDepth(ak, vd+1, false) {
											changed = true
										}
									}
								}
							}
							// Backward: if local slot ak has slotDepth >= 2, propagate into rhs value vk!
							// If non-local address ak has valDepth >= 3, storing vk into ak means vk has depth >= ad-1!
							if n.localAll[ak] || isFreeVarSlot(ak) {
								if sd := n.slotDepth[ak]; sd >= 2 {
									if n.setValDepth(vk, sd, true) {
										changed = true
									}
								}
							} else if ad := n.valDepth[ak]; ad >= 3 {
								if n.setValDepth(vk, ad-1, true) {
									changed = true
								}
							}
						} else if ev.Sub == events.StoreMap {
							mk := evValKey{f, ev.OpByRole(events.RoleBase)}
							kk := evValKey{f, ev.OpByRole(events.RoleKey)}
							vk := evValKey{f, ev.OpByRole(events.RoleValue)}
							if kd := n.ptrDepth(kk); kd > 0 {
								if n.setValDepth(mk, kd+1, false) {
									changed = true
								}
							}
							if vd := n.ptrDepth(vk); vd > 0 {
								if n.setValDepth(mk, vd+1, false) {
									changed = true
								}
							}
						}

					case events.Load:
						if ev.Sub == events.LoadMem {
							ak := evValKey{f, ev.OpByRole(events.RoleAddr)}
							if n.localAll[ak] || isFreeVarSlot(ak) {
								if sd := n.slotDepth[ak]; sd > 0 {
									checkSh := ak != n.paramSlot && !n.isFreeVarOfParamSlot(ak)
									if n.setValDepth(resK, sd, checkSh) {
										changed = true
									}
								}
								// Backward: if result has depth >= 2, local slot holds depth >= 2.
								if rd := n.valDepth[resK]; rd >= 2 {
									if n.setSlotDepth(ak, rd) {
										changed = true
									}
								}
							} else {
								if ad := n.ptrDepth(ak); ad > 0 {
									if n.setValDepth(resK, max(1, ad-1), true) {
										changed = true
									}
								}
								if rd := n.valDepth[resK]; rd >= 2 {
									if n.setValDepth(ak, rd+1, false) {
										changed = true
									}
								}
							}
						} else if ev.Sub == events.LoadMap {
							mk := evValKey{f, ev.OpByRole(events.RoleBase)}
							if md := n.ptrDepth(mk); md > 0 {
								if n.setValDepth(resK, max(1, md-1), true) {
									changed = true
								}
							}
							if rd := n.valDepth[resK]; rd >= 2 {
								if n.setValDepth(mk, rd+1, false) {
									changed = true
								}
							}
						}

					case events.Addr:
						bk := evValKey{f, ev.OpByRole(events.RoleBase)}
						if n.localAll[bk] || isFreeVarSlot(bk) {
							if sd := n.slotDepth[bk]; sd > 0 {
								if n.setValDepth(resK, sd+1, false) {
									changed = true
								}
							}
							if rd := n.valDepth[resK]; rd >= 2 {
								// Note: AddrSlice of slicelit/varargs/array alloc has rd >= 2 => slot has rd-1.
								if ev.Sub == events.AddrField || ev.Sub == events.AddrIndex || ev.Sub == events.AddrSlice {
									if n.setSlotDepth(bk, rd-1) {
										changed = true
									}
								}
							}
						} else {
							if bd := n.ptrDepth(bk); bd > 0 {
								if n.setValDepth(resK, bd, false) {
									changed = true
								}
							}
							if rd := n.valDepth[resK]; rd >= 2 {
								if n.setValDepth(bk, rd, true) {
									changed = true
								}
							}
						}

					case events.Proj:
						bk := evValKey{f, ev.OpByRole(events.RoleBase)}
						if bd := n.ptrDepth(bk); bd > 0 {
							if n.setValDepth(resK, bd, true) {
								changed = true
							}
						}
						if rd := n.valDepth[resK]; rd >= 2 {
							if n.setValDepth(bk, rd, true) {
								changed = true
							}
						}

					case events.Extract:
						bk := evValKey{f, ev.OpByRole(events.RoleBase)}
						if bd := n.ptrDepth(bk); bd > 0 {
							if n.setValDepth(resK, bd, true) {
								changed = true
							}
						}
						if rd := n.valDepth[resK]; rd >= 2 {
							if n.setValDepth(bk, rd, true) {
								changed = true
							}
						}

					case events.Phi:
						for _, pe := range ev.PhiEdges {
							ek := evValKey{f, pe.Val}
							if ed := n.ptrDepth(ek); ed > 0 {
								if n.setValDepth(resK, ed, true) {
									changed = true
								}
							}
							if rd := n.valDepth[resK]; rd >= 2 {
								if n.setValDepth(ek, rd, true) {
									changed = true
								}
							}
						}

					case events.Box, events.Assert:
						bk := evValKey{f, ev.OpByRole(events.RoleBase)}
						if bd := n.ptrDepth(bk); bd > 0 {
							if n.setValDepth(resK, bd, true) {
								changed = true
							}
						}
						if rd := n.valDepth[resK]; rd >= 2 {
							if n.setValDepth(bk, rd, true) {
								changed = true
							}
						}

					case events.Convert:
						bk := evValKey{f, ev.OpByRole(events.RoleBase)}
						// Converting string -> []byte copies it (does not share memory).
						isStrToSlice := false
						if bv := f.ValOf(bk.id); bv != nil && ev.Type != nil {
							if sb, ok := under(bv.Type).(*types.Basic); ok && sb.Info()&types.IsString != 0 {
								if _, ok := under(ev.Type).(*types.Slice); ok {
									isStrToSlice = true
								}
							}
						}
						if !isStrToSlice {
							if bd := n.ptrDepth(bk); bd > 0 {
								if n.setValDepth(resK, bd, true) {
									changed = true
								}
							}
							if rd := n.valDepth[resK]; rd >= 2 {
								if n.setValDepth(bk, rd, true) {
									changed = true
								}
							}
						}

					case events.Send:
						ck := evValKey{f, ev.OpByRole(events.RoleChan)}
						vk := evValKey{f, ev.OpByRole(events.RoleValue)}
						if vd := n.ptrDepth(vk); vd > 0 {
							if n.setValDepth(ck, vd+1, false) {
								changed = true
							}
						}
						if cd := n.valDepth[ck]; cd >= 3 {
							if n.setValDepth(vk, cd-1, true) {
								changed = true
							}
						}

					case events.Recv:
						ck := evValKey{f, ev.OpByRole(events.RoleChan)}
						if cd := n.ptrDepth(ck); cd > 0 {
							if n.setValDepth(resK, max(1, cd-1), true) {
								changed = true
							}
						}
						if rd := n.valDepth[resK]; rd >= 2 {
							if n.setValDepth(ck, rd+1, false) {
								changed = true
							}
						}

					case events.Select:
						for _, sc := range ev.SelectCases {
							ck := evValKey{f, sc.Chan}
							if sc.Dir == events.SelectSend {
								vk := evValKey{f, sc.Send}
								if vd := n.ptrDepth(vk); vd > 0 {
									if n.setValDepth(ck, vd+1, false) {
										changed = true
									}
								}
								if cd := n.valDepth[ck]; cd >= 3 {
									if n.setValDepth(vk, cd-1, true) {
										changed = true
									}
								}
							} else {
								if cd := n.ptrDepth(ck); cd > 0 {
									if n.setValDepth(resK, max(1, cd-1), true) {
										changed = true
									}
								}
								if rd := n.valDepth[resK]; rd >= 2 {
									if n.setValDepth(ck, rd+1, false) {
										changed = true
									}
								}
							}
						}

					case events.Range:
						bk := evValKey{f, ev.OpByRole(events.RoleBase)}
						if bd := n.ptrDepth(bk); bd > 0 {
							if n.setValDepth(resK, bd, false) {
								changed = true
							}
						}
						if rd := n.valDepth[resK]; rd >= 2 {
							if n.setValDepth(bk, rd, true) {
								changed = true
							}
						}

					case events.Next:
						ik := evValKey{f, ev.OpByRole(events.RoleBase)}
						if id := n.ptrDepth(ik); id > 0 {
							if n.setValDepth(resK, max(1, id-1), true) {
								changed = true
							}
						}
						if rd := n.valDepth[resK]; rd >= 2 {
							if n.setValDepth(ik, rd+1, false) {
								changed = true
							}
						}

					case events.Closure:
						tainted := false
						for _, op := range ev.Ops {
							if op.Role == events.RoleBind {
								bk := evValKey{f, op.Val}
								if n.ptrDepth(bk) > 0 {
									tainted = true
								}
							}
						}
						if !tainted && ev.Func != nil && ev.Func.Anon != nil && n.funcMentionsTaint(ev.Func.Anon) {
							tainted = true
						}
						if tainted && ev.Result != 0 {
							if n.setValDepth(resK, 1, false) {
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
								if dd := n.ptrDepth(dstK); dd > 0 {
									if n.setValDepth(resK, dd, true) {
										changed = true
									}
								}
								if sd := n.ptrDepth(srcK); sd > 0 {
									// src is either varargs slice or `s...`: elements are at depth max(1, sd-1),
									// so the returned slice holds them at max(1, sd-1)+1.
									if sv := f.ValOf(srcK.id); sv != nil {
										if sl, ok := under(sv.Type).(*types.Slice); !ok || shares(sl.Elem()) {
											if n.setValDepth(resK, max(1, sd-1)+1, true) {
												changed = true
											}
										}
									}
								}
								if rd := n.valDepth[resK]; rd >= 2 {
									if n.setValDepth(dstK, rd, true) {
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
								if sd := n.ptrDepth(srcK); sd > 0 {
									if sv := f.ValOf(srcK.id); sv != nil {
										if sl, ok := under(sv.Type).(*types.Slice); ok && shares(sl.Elem()) {
											if n.setValDepth(dstK, max(1, sd-1)+1, true) {
												changed = true
											}
										}
									}
								}
							case "min", "max":
								for _, op := range ev.Ops {
									if op.Role == events.RoleArg {
										if ad := n.ptrDepth(evValKey{f, op.Val}); ad > 0 {
											if n.setValDepth(resK, ad, true) {
												changed = true
											}
										}
									}
								}
							case "Add", "Slice", "SliceData", "unsafe.Add", "unsafe.Slice", "unsafe.SliceData":
								if arg0 := ev.OpByRole(events.RoleArg); arg0 != 0 {
									ak := evValKey{f, arg0}
									if ad := n.ptrDepth(ak); ad > 0 {
										if n.setValDepth(resK, ad, true) {
											changed = true
										}
									}
									if rd := n.valDepth[resK]; rd >= 2 {
										if n.setValDepth(ak, rd, true) {
											changed = true
										}
									}
								}
							}
							continue
						}

						// unsafe.Add / unsafe.Slice / unsafe.SliceData
						if ev.CallKind == events.CallStatic && ev.Func != nil && ev.Func.PkgPath == "unsafe" {
							switch ev.Func.Name {
							case "Add", "Slice", "SliceData":
								if arg0 := ev.OpByRole(events.RoleArg); arg0 != 0 {
									ak := evValKey{f, arg0}
									if ad := n.ptrDepth(ak); ad > 0 {
										if n.setValDepth(resK, ad, true) {
											changed = true
										}
									}
									if rd := n.valDepth[resK]; rd >= 2 {
										if n.setValDepth(ak, rd, true) {
											changed = true
										}
									}
								}
							}
							continue
						}

						// Local function literal call: propagate args <-> params and returns -> result.
						if lit := n.isLocalLitCall(f, ev); lit != nil {
							for _, op := range ev.Ops {
								if op.Role == events.RoleArg && op.Index < len(lit.Params) {
									pk := evValKey{lit, lit.Params[op.Index]}
									ak := evValKey{f, op.Val}
									if ad := n.ptrDepth(ak); ad > 0 {
										if n.setValDepth(pk, ad, true) {
											changed = true
										}
									}
									// Backward: if the literal's parameter (or its param slot) is tainted at depth >= 2,
									// propagate back to the caller's argument.
									if pd := n.valDepth[pk]; pd >= 2 {
										if n.setValDepth(ak, pd, true) {
											changed = true
										}
									}
								}
							}
							if ev.Result != 0 {
								if n.funcMentionsTaint(lit) {
									if n.setValDepth(resK, 1, true) {
										changed = true
									}
								}
							}
							continue
						}

						// General function / method / interface call.
						calleeFn, calleeCt := n.callTarget(f, ev)
						if ev.Result != 0 {
							retTainted := false
							for _, op := range ev.Ops {
								if op.Role != events.RoleRecv && op.Role != events.RoleArg {
									continue
								}
								paramIdx := op.Index
								if op.Role == events.RoleRecv {
									paramIdx = -1
								}
								if n.ptrDepth(evValKey{f, op.Val}) > 0 && !n.funcNever(calleeFn, calleeCt, paramIdx, "return") {
									retTainted = true
									break
								}
							}
							if retTainted {
								if n.setValDepth(resK, 1, true) {
									changed = true
								}
							}
							// Backward: if result has depth >= 2, propagate back to args that may be returned
							// (skip shallow read-only clones at depth 2).
							if rd := n.valDepth[resK]; rd >= 2 {
								skipShallow := calleeFn != nil && isShallowReadOnlyClone(funcKey(calleeFn)) && rd == 2
								if !skipShallow {
									for _, op := range ev.Ops {
										if op.Role != events.RoleRecv && op.Role != events.RoleArg {
											continue
										}
										paramIdx := op.Index
										if op.Role == events.RoleRecv {
											paramIdx = -1
										}
										ak := evValKey{f, op.Val}
										if !n.funcNever(calleeFn, calleeCt, paramIdx, "return") {
											if n.setValDepth(ak, rd, true) {
												changed = true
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
	}
}

func isFreeVarSlot(k evValKey) bool {
	v := k.fn.ValOf(k.id)
	return v != nil && v.Kind == events.ValFreeVar
}

func (n *evNeverCheck) bad(op string, pos token.Pos, how string) {
	if n.probe {
		n.violated |= neverOpBit(op)
		return
	}
	if n.deny[op] {
		n.errorf(pos, "%s is never to be %s, but this %s", n.paramName, map[string]string{
			"store": "stored", "return": "returned", "go": "used by a goroutine",
			"addr": "addressed", "copy": "copied", "write": "written to",
		}[op], how)
	}
}

// isInsideLocalAlloc reports whether addr is a local Alloc slot or a direct
// FieldAddr/IndexAddr (through struct/array only, no pointer/slice deref) into
// a local Alloc slot.
func (n *evNeverCheck) isInsideLocalAlloc(f *events.Func, id events.ValID) bool {
	cur := id
	for range 16 {
		k := evValKey{f, cur}
		if n.localAll[k] || isFreeVarSlot(k) {
			return true
		}
		v := f.ValOf(cur)
		if v == nil || v.Kind != events.ValLocal || v.DefBlock < 0 {
			return false
		}
		def := f.Blocks[v.DefBlock].Events[v.DefEvent]
		switch def.Kind {
		case events.Addr:
			if def.Sub == events.AddrField {
				cur = def.OpByRole(events.RoleBase)
				continue
			}
			if def.Sub == events.AddrIndex {
				baseID := def.OpByRole(events.RoleBase)
				if bv := f.ValOf(baseID); bv != nil {
					if p, ok := under(bv.Type).(*types.Pointer); ok {
						if _, isArr := under(p.Elem()).(*types.Array); isArr {
							cur = baseID
							continue
						}
					}
				}
				return false
			}
			return false
		default:
			return false
		}
	}
	return false
}

// localAllocRoot returns the root local Alloc (or FreeVar) key if id is a
// direct address into a local Alloc slot.
func (n *evNeverCheck) localAllocRoot(f *events.Func, id events.ValID) (evValKey, bool) {
	cur := id
	for range 16 {
		k := evValKey{f, cur}
		if n.localAll[k] || isFreeVarSlot(k) {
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

func (n *evNeverCheck) exprLabel(f *events.Func, id events.ValID, depth int) string {
	if depth > 12 {
		return "it"
	}
	v := f.ValOf(id)
	if v == nil {
		return "it"
	}
	switch v.Kind {
	case events.ValGlobal:
		if v.Obj != nil && v.Obj.Pkg() != nil && v.Obj.Pkg() != n.pkg {
			return v.Obj.Pkg().Name() + "." + v.Obj.Name()
		}
		if v.Obj != nil {
			return v.Obj.Name()
		}
		return v.Name
	case events.ValConst:
		if v.Source != "" {
			return v.Source
		}
		if v.Const != nil {
			return v.Const.ExactString()
		}
		if v.IsNil {
			return "nil"
		}
		return v.Name
	case events.ValParam, events.ValFreeVar:
		if v.Name != "" {
			return v.Name
		}
		return "it"
	case events.ValLocal:
		if n.localAll[evValKey{f, id}] {
			if v.Name != "" {
				return v.Name
			}
			if v.Source != "" {
				return v.Source
			}
			return "it"
		}
		if v.DefBlock >= 0 {
			def := f.Blocks[v.DefBlock].Events[v.DefEvent]
			switch def.Kind {
			case events.Addr:
				baseID := def.OpByRole(events.RoleBase)
				base := n.exprLabel(f, baseID, depth+1)
				switch def.Sub {
				case events.AddrField:
					if def.Field != nil {
						if def.Field.Embedded() && depth > 0 {
							return base
						}
						return base + "." + def.Field.Name()
					}
					return base
				case events.AddrIndex:
					idx := n.exprLabel(f, def.OpByRole(events.RoleIndex), depth+1)
					if strings.HasPrefix(base, "*") {
						base = "(" + base + ")"
					}
					return base + "[" + idx + "]"
				}
			case events.Load:
				switch def.Sub {
				case events.LoadMem:
					addrID := def.OpByRole(events.RoleAddr)
					ak := evValKey{f, addrID}
					av := f.ValOf(addrID)
					if n.localAll[ak] || isFreeVarSlot(ak) || (av != nil && av.Kind == events.ValGlobal) || isAddrOfMem(f, addrID) {
						return n.exprLabel(f, addrID, depth+1)
					}
					return "*" + n.exprLabel(f, addrID, depth+1)
				case events.LoadMap:
					base := n.exprLabel(f, def.OpByRole(events.RoleBase), depth+1)
					key := n.exprLabel(f, def.OpByRole(events.RoleKey), depth+1)
					return base + "[" + key + "]"
				}
			case events.Proj:
				base := n.exprLabel(f, def.OpByRole(events.RoleBase), depth+1)
				if def.Sub == events.ProjField && def.Field != nil {
					return base + "." + def.Field.Name()
				}
				if def.Sub == events.ProjIndex {
					idx := n.exprLabel(f, def.OpByRole(events.RoleIndex), depth+1)
					return base + "[" + idx + "]"
				}
			}
		}
		if v.Source != "" {
			return v.Source
		}
		if v.Name != "" {
			return v.Name
		}
	}
	return "it"
}

func (n *evNeverCheck) storeTargetLabel(f *events.Func, addrID events.ValID) string {
	ak := evValKey{f, addrID}
	av := f.ValOf(addrID)
	if n.localAll[ak] || isFreeVarSlot(ak) || (av != nil && av.Kind == events.ValGlobal) || isAddrOfMem(f, addrID) {
		return n.exprLabel(f, addrID, 0)
	}
	return "*" + n.exprLabel(f, addrID, 0)
}

// isLocalNonParamSlice reports whether id is a slice value loaded directly from
// a local (non-parameter) variable slot.
func (n *evNeverCheck) isLocalNonParamSlice(f *events.Func, id events.ValID) bool {
	v := f.ValOf(id)
	if v == nil || v.Kind != events.ValLocal || v.DefBlock < 0 {
		return false
	}
	def := f.Blocks[v.DefBlock].Events[v.DefEvent]
	if def.Kind == events.Load && def.Sub == events.LoadMem {
		addrID := def.OpByRole(events.RoleAddr)
		if rootK, ok := n.localAllocRoot(f, addrID); ok && n.localAll[rootK] && !n.paramSlots[rootK] {
			return true
		}
	}
	return false
}

func (n *evNeverCheck) enforce() {
	for _, f := range n.funcs {
		inLit := f != n.root
		for _, b := range f.Blocks {
			for _, ev := range b.Events {
				pos := ev.Pos
				if !pos.IsValid() {
					pos = f.Pos
				}
				switch ev.Kind {
				case events.Store:
					if ev.Sub == events.StoreMem {
						addrID := ev.OpByRole(events.RoleAddr)
						valID := ev.OpByRole(events.RoleValue)
						ak := evValKey{f, addrID}
						vk := evValKey{f, valID}

						// Skip entry-block parameter copy into paramSlot and unnamed return temps.
						if f == n.root && ak == n.paramSlot && vk == n.paramVal {
							continue
						}

						// 1. Write to parameter's memory: storing through an address of depth 1
						// (that is not a local variable slot).
						if !n.isInsideLocalAlloc(f, addrID) && n.ptrDepth(ak) == 1 {
							n.bad("write", pos, "writes to "+n.storeTargetLabel(f, addrID))
						}

						// 2. Copy of parameter itself (loaded directly from paramSlot).
						if n.paramLoad[vk] && !isUnnamedReturnTemp(f, addrID) {
							// Check if storing into an AllocVarArgs (append handles it below).
							isVarArgs := false
							if rootK, ok := n.localAllocRoot(f, addrID); ok {
								if rv := rootK.fn.ValOf(rootK.id); rv != nil && rv.DefBlock >= 0 {
									rdef := rootK.fn.Blocks[rv.DefBlock].Events[rv.DefEvent]
									if rdef.Kind == events.Alloc && rdef.Sub == events.AllocVarArgs {
										isVarArgs = true
									}
								}
							}
							if !isVarArgs {
								n.bad("copy", pos, "copies it")
							}
						}

						// 3. Store into non-local memory (global, field behind pointer, slice elem).
						if n.ptrDepth(vk) > 0 && !n.isInsideLocalAlloc(f, addrID) {
							n.bad("store", pos, "stores it in "+n.storeTargetLabel(f, addrID))
						}
					} else if ev.Sub == events.StoreMap {
						mapID := ev.OpByRole(events.RoleBase)
						keyID := ev.OpByRole(events.RoleKey)
						valID := ev.OpByRole(events.RoleValue)
						mk := evValKey{f, mapID}
						kk := evValKey{f, keyID}
						vk := evValKey{f, valID}
						isLitInit := ev.Flags&events.FlagInit != 0

						if n.ptrDepth(mk) == 1 {
							n.bad("write", pos, "writes to "+n.exprLabel(f, mapID, 0))
						}
						if n.paramLoad[kk] {
							n.bad("copy", pos, "copies it")
						}
						if !isLitInit && n.ptrDepth(kk) > 0 {
							n.bad("store", pos, "stores it as a map key in "+n.exprLabel(f, mapID, 0))
						}
						if n.paramLoad[vk] {
							n.bad("copy", pos, "copies it")
						}
						if !isLitInit && n.ptrDepth(vk) > 0 {
							n.bad("store", pos, "stores it in "+n.exprLabel(f, mapID, 0))
						}
					}

				case events.Send:
					vk := evValKey{f, ev.OpByRole(events.RoleValue)}
					if n.paramLoad[vk] {
						n.bad("copy", pos, "copies it")
					}
					if n.ptrDepth(vk) > 0 {
						n.bad("store", pos, "sends it on a channel")
					}

				case events.Select:
					for _, sc := range ev.SelectCases {
						if sc.Dir == events.SelectSend {
							vk := evValKey{f, sc.Send}
							if n.paramLoad[vk] {
								n.bad("copy", sc.Pos, "copies it")
							}
							if n.ptrDepth(vk) > 0 {
								n.bad("store", sc.Pos, "sends it on a channel")
							}
						}
					}

				case events.Panic:
					vk := evValKey{f, ev.OpByRole(events.RoleValue)}
					if n.ptrDepth(vk) > 0 {
						n.bad("store", pos, "panics with it")
					}

				case events.Return:
					if !inLit {
						for _, op := range ev.Ops {
							if op.Role != events.RoleResult {
								continue
							}
							rk := evValKey{f, op.Val}
							if n.paramLoad[rk] {
								n.bad("copy", pos, "copies it")
							}
							if n.ptrDepth(rk) > 0 {
								n.bad("return", pos, "returns it")
							}
						}
						// Named result variables tainted on any path.
						for rk := range n.resSlots {
							if rk != n.paramSlot && n.slotDepth[rk] > 0 {
								n.bad("return", pos, "returns it as "+n.exprLabel(rk.fn, rk.id, 0))
							}
						}
					}

				case events.Addr:
					// Array slicing `p[:]` takes the address of the array.
					if ev.Sub == events.AddrSlice {
						bk := evValKey{f, ev.OpByRole(events.RoleBase)}
						if bv := f.ValOf(bk.id); bv != nil {
							if p, ok := under(bv.Type).(*types.Pointer); ok {
								if _, isArr := under(p.Elem()).(*types.Array); isArr {
									if n.paramAddr[bk] || (!n.isInsideLocalAlloc(f, bk.id) && n.ptrDepth(bk) == 1) {
										n.bad("addr", pos, "takes the address of "+n.exprLabel(f, bk.id, 0))
									}
								}
							}
						}
					}
					// Unused AddrField/AddrIndex into parameter memory (e.g. `_ = &p[0]` or `_ = &p.x`).
					if (ev.Sub == events.AddrField || ev.Sub == events.AddrIndex) && ev.Result != 0 {
						rk := evValKey{f, ev.Result}
						if n.useCount[rk] == 0 {
							if n.paramAddr[rk] || (!n.isInsideLocalAlloc(f, ev.Result) && n.ptrDepth(rk) == 1) {
								n.bad("addr", pos, "takes the address of "+n.exprLabel(f, ev.Result, 0))
							}
						}
					}

				case events.Closure:
					// Bound method value (`p.M`): check receiver like a call that captures recv.
					if ev.Func != nil && ev.Func.Kind == events.FuncBound && len(ev.Ops) > 0 {
						recvID := ev.Ops[0].Val
						rk := evValKey{f, recvID}
						target := ev.Func.Target
						var ct *Contract
						if target != nil {
							ct = n.contract(target)
						}
						recvPtr := target != nil && target.Signature().Recv() != nil && isPtr(target.Signature().Recv().Type())
						if n.paramLoad[rk] && !recvPtr && !n.funcNever(target, ct, -1, "copy") {
							n.bad("copy", pos, "copies it in method value "+ev.Func.Name)
						}
						addrTaken := false
						if recvPtr && (n.paramAddr[rk] || (!n.isInsideLocalAlloc(f, recvID) && n.ptrDepth(rk) == 1 && isAddrOfMem(f, recvID))) {
							n.bad("addr", pos, "takes the address of "+n.exprLabel(f, recvID, 0))
							addrTaken = true
						}
						if n.ptrDepth(rk) > 0 || n.paramAddr[rk] {
							for _, op := range []string{"store", "go", "write", "addr"} {
								if op == "addr" && addrTaken {
									continue
								}
								if n.deny[op] && !n.funcNever(target, ct, -1, op) {
									n.bad(op, pos, "captures it in method value "+ev.Func.Name+", which doesn't promise the same")
									if !n.probe {
										break
									}
								}
							}
						}
					}

				case events.Call:
					if ev.Sub == events.CallGo {
						// Any tainted operand (callee, recv, arg) in `go ...` violates `never go`.
						tainted := false
						for _, op := range ev.Ops {
							okKey := evValKey{f, op.Val}
							if n.ptrDepth(okKey) > 0 || n.paramAddr[okKey] {
								tainted = true
								break
							}
						}
						if !tainted {
							if lit := n.isLocalLitCall(f, ev); lit != nil && n.funcMentionsTaint(lit) {
								tainted = true
							}
						}
						if tainted {
							n.bad("go", pos, "starts a goroutine with it")
						}
					}
					n.enforceCall(f, ev, pos)
				}

				// Explicit `&x` / `&x.f` / `&s[i]`: detect any non-deref use of an address
				// inside the parameter (excluding CallDirect pointer-receiver method calls,
				// which enforceCall handles, and Closure bound methods handled above).
				if ev.Kind != events.Load && ev.Kind != events.Store && ev.Kind != events.Addr {
					for _, op := range ev.Ops {
						if ev.Kind == events.Call && op.Role == events.RoleRecv {
							continue
						}
						if ev.Kind == events.Closure && ev.Func != nil && ev.Func.Kind == events.FuncBound && op.Role == events.RoleBind && op.Index == 0 {
							continue
						}
						if ev.Kind == events.Closure && ev.Func != nil && ev.Func.Anon != nil && op.Role == events.RoleBind {
							// Closure capturing a local variable does not take a user `&x` address.
							continue
						}
						ak := evValKey{f, op.Val}
						if n.paramAddr[ak] {
							n.bad("addr", pos, "takes the address of "+n.exprLabel(f, op.Val, 0))
						} else if isAddrOfMem(f, op.Val) && !n.isInsideLocalAlloc(f, op.Val) && n.ptrDepth(ak) == 1 {
							n.bad("addr", pos, "takes the address of "+n.exprLabel(f, op.Val, 0))
						}
					}
				}
				// Also detect storing `&x` / `&x.f` as the VALUE (not Addr) of a StoreMem/StoreMap!
				if ev.Kind == events.Store {
					valID := ev.OpByRole(events.RoleValue)
					if valID != 0 {
						vk := evValKey{f, valID}
						if n.paramAddr[vk] {
							n.bad("addr", pos, "takes the address of "+n.exprLabel(f, valID, 0))
						} else if isAddrOfMem(f, valID) && !n.isInsideLocalAlloc(f, valID) && n.ptrDepth(vk) == 1 {
							n.bad("addr", pos, "takes the address of "+n.exprLabel(f, valID, 0))
						}
					}
				}
			}
		}
	}
}

// isAddrOfMem reports whether id was defined by an AddrField or AddrIndex event.
func isAddrOfMem(f *events.Func, id events.ValID) bool {
	v := f.ValOf(id)
	if v == nil || v.Kind != events.ValLocal || v.DefBlock < 0 {
		return false
	}
	def := f.Blocks[v.DefBlock].Events[v.DefEvent]
	return def.Kind == events.Addr && (def.Sub == events.AddrField || def.Sub == events.AddrIndex)
}

func (n *evNeverCheck) enforceCall(f *events.Func, ev events.Event, pos token.Pos) {
	if ev.CallKind == events.CallBuiltin {
		switch ev.Builtin {
		case "copy", "append":
			var arg0, arg1 events.ValID
			for _, op := range ev.Ops {
				if op.Role == events.RoleArg && op.Index == 0 {
					arg0 = op.Val
				} else if op.Role == events.RoleArg && op.Index == 1 {
					arg1 = op.Val
				}
			}
			if arg0 != 0 && n.ptrDepth(evValKey{f, arg0}) == 1 {
				n.bad("write", pos, "may write to it with "+ev.Builtin)
			}
			if ev.Builtin == "copy" && arg1 != 0 {
				if n.ptrDepth(evValKey{f, arg1}) > 0 {
					if v1 := f.ValOf(arg1); v1 != nil {
						if sl, ok := under(v1.Type).(*types.Slice); ok && shares(sl.Elem()) {
							n.bad("store", pos, "copies what it points to elsewhere")
						}
					}
				}
			}
			if ev.Builtin == "append" && arg1 != 0 {
				localDst := n.isFreshSliceVal(f, arg0) || n.isLocalNonParamSlice(f, arg0)
				if vaAlloc, isVA := n.isVarArgsSlice(f, arg1); isVA {
					// Check each element stored into the varargs array.
					for _, b := range f.Blocks {
						for _, sev := range b.Events {
							if sev.Kind == events.Store && sev.Sub == events.StoreMem {
								if rk, ok := n.localAllocRoot(f, sev.OpByRole(events.RoleAddr)); ok && rk.id == vaAlloc {
									ek := evValKey{f, sev.OpByRole(events.RoleValue)}
									if n.paramLoad[ek] {
										n.bad("copy", pos, "copies it")
									}
									if n.ptrDepth(ek) > 0 && !localDst {
										n.bad("store", pos, "stores it in "+n.exprLabel(f, arg0, 0))
									}
								}
							}
						}
					}
				} else if n.ptrDepth(evValKey{f, arg1}) > 0 {
					if v1 := f.ValOf(arg1); v1 != nil {
						if sl, ok := under(v1.Type).(*types.Slice); !ok || shares(sl.Elem()) {
							if !localDst {
								n.bad("store", pos, "stores it in "+n.exprLabel(f, arg0, 0))
							}
						}
					}
				}
			}
		case "clear":
			if arg0 := ev.OpByRole(events.RoleArg); arg0 != 0 && n.ptrDepth(evValKey{f, arg0}) == 1 {
				n.bad("write", pos, "clears it")
			}
		case "delete":
			if arg0 := ev.OpByRole(events.RoleArg); arg0 != 0 && n.ptrDepth(evValKey{f, arg0}) == 1 {
				n.bad("write", pos, "deletes from it")
			}
		}
		return
	}

	// Local function literal call: body is already enforced; only check `copy` on args.
	if n.isLocalLitCall(f, ev) != nil {
		for _, op := range ev.Ops {
			if op.Role == events.RoleArg && n.paramLoad[evValKey{f, op.Val}] {
				n.bad("copy", pos, "passes a copy to a function literal")
			}
		}
		return
	}

	calleeFn, calleeCt := n.callTarget(f, ev)
	calleeName := "call"
	if ev.Func != nil {
		calleeName = strings.TrimSuffix(ev.Func.Name, "$thunk")
		if recvID := ev.OpByRole(events.RoleRecv); recvID != 0 {
			calleeName = n.exprLabel(f, recvID, 0) + "." + calleeName
		}
	} else if ev.Method != nil {
		calleeName = ev.Method.Name()
		if recvID := ev.OpByRole(events.RoleRecv); recvID != 0 {
			calleeName = n.exprLabel(f, recvID, 0) + "." + calleeName
		}
	} else if cid := ev.OpByRole(events.RoleCallee); cid != 0 {
		calleeName = n.exprLabel(f, cid, 0)
	}

	// Indirect call whose function value itself came from parameter memory
	// (e.g., `s.hook()`, `(<-s.ch)()`): the called closure may hold and mutate
	// or escape the parameter.
	if ev.CallKind == events.CallIndirect {
		if cid := ev.OpByRole(events.RoleCallee); cid != 0 && n.ptrDepth(evValKey{f, cid}) > 0 {
			for _, nOp := range []string{"store", "go", "write", "addr"} {
				if n.deny[nOp] {
					n.bad(nOp, pos, "passes it to "+calleeName+", which doesn't promise the same")
					if !n.probe {
						break
					}
				}
			}
		}
	}

	for _, op := range ev.Ops {
		if op.Role != events.RoleRecv && op.Role != events.RoleArg {
			continue
		}
		paramIdx := op.Index
		if op.Role == events.RoleRecv {
			paramIdx = -1
		}
		ak := evValKey{f, op.Val}
		if n.paramLoad[ak] && !n.funcNever(calleeFn, calleeCt, paramIdx, "copy") {
			if paramIdx >= 0 || (calleeFn != nil && calleeFn.Signature().Recv() != nil && !isPtr(calleeFn.Signature().Recv().Type())) {
				n.bad("copy", pos, "passes a copy to "+calleeName)
			}
		}
		addrTaken := false
		if op.Role == events.RoleRecv && (n.paramAddr[ak] || (isAddrOfMem(f, op.Val) && !n.isInsideLocalAlloc(f, op.Val) && n.ptrDepth(ak) == 1)) {
			// Implicit address taken for pointer-receiver method on a field/value inside param.
			n.bad("addr", pos, "takes the address of "+n.exprLabel(f, op.Val, 0))
			addrTaken = true
		}
		if n.ptrDepth(ak) == 0 && !n.paramAddr[ak] {
			continue
		}
		// Skip non-sharing values unless it's a pointer-receiver address into param.
		if !n.paramAddr[ak] {
			if av := f.ValOf(op.Val); av != nil && !shares(av.Type) {
				continue
			}
		}
		for _, nOp := range []string{"store", "go", "write", "addr"} {
			if nOp == "addr" && addrTaken {
				continue
			}
			if n.deny[nOp] && !n.funcNever(calleeFn, calleeCt, paramIdx, nOp) {
				n.bad(nOp, pos, "passes it to "+calleeName+", which doesn't promise the same")
				if !n.probe {
					break
				}
			}
		}
	}
}
