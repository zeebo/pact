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

// evFresh allocates a fresh term uniquely keyed by (ef.Pos, valID, subIdx) so
// distinct SSA instructions never collide even when ev.Pos is token.NoPos or
// multiple instructions share a source position.
func (f *fn) evFresh(ef *events.Func, valID events.ValID, subIdx int, text string) term {
	return f.fresh(ef.Pos, 10000+int(valID)*64+subIdx, text)
}

// evSetVal records the term for an SSA ValID in the current block (and in
// f.st.env[synthVar] if the value crosses basic-block boundaries).
func (f *fn) evSetVal(bs *evBlockState, id events.ValID, t term) {
	if id == 0 {
		return
	}
	bs.terms[id] = t
	if sv := bs.eg.synthVar[id]; sv != nil && t != "" {
		f.st.env[sv] = t
	}
}

// evSetTuple records a tuple of terms for id in the current block (and in
// f.st.env[tupleVars] if id is extracted in another block).
func (f *fn) evSetTuple(bs *evBlockState, id events.ValID, vals []term) {
	if id == 0 {
		return
	}
	bs.tuples[id] = vals
	if tvs := bs.eg.tupleVars[id]; len(tvs) > 0 {
		for i, tv := range tvs {
			if i < len(vals) && vals[i] != "" {
				f.st.env[tv] = vals[i]
			}
		}
	}
}

func (f *fn) evTupleOf(bs *evBlockState, id events.ValID) []term {
	if tup, ok := bs.tuples[id]; ok {
		return tup
	}
	if tvs := bs.eg.tupleVars[id]; len(tvs) > 0 {
		out := make([]term, len(tvs))
		for i, tv := range tvs {
			out[i] = f.st.env[tv]
		}
		return out
	}
	return nil
}

func replaceTetherTerm(ths []tether, old, cur term) []tether {
	if len(ths) == 0 || old == "" || old == cur {
		return ths
	}
	out := make([]tether, len(ths))
	for i, th := range ths {
		th.owner = replaceInTerm(th.owner, old, cur)
		th.tok.args = replaceJoined(th.tok.args, old, cur)
		out[i] = th
	}
	return out
}

func (f *fn) evSetAddrMeta(bs *evBlockState, id events.ValID, m evAddrMeta) {
	if id == 0 {
		return
	}
	bs.eg.addrMeta[id] = m
	if ov := bs.eg.ownerVar[id]; ov != nil && m.owner != "" {
		f.st.env[ov] = m.owner
	}
	if iv := bs.eg.idxVar[id]; iv != nil && m.idxTerm != "" {
		f.st.env[iv] = m.idxTerm
	}
}

func (f *fn) evAddrMetaOf(bs *evBlockState, id events.ValID) (evAddrMeta, bool) {
	if bs == nil || id == 0 {
		return evAddrMeta{}, false
	}
	m, ok := bs.eg.addrMeta[id]
	if !ok {
		return evAddrMeta{}, false
	}
	if m.kind == evAddrLocalSlot {
		if tv := bs.eg.slotVar[id]; tv != nil {
			if av := f.addrs[tv]; av != nil {
				if cur := f.st.env[av]; cur != "" {
					m.owner = cur
				}
			}
		}
	}
	if ov := bs.eg.ownerVar[id]; ov != nil {
		if cur := f.st.env[ov]; cur != "" && cur != m.owner {
			old := m.owner
			m.owner = cur
			if old != "" && (len(m.tethers) > 0 || len(m.addrTethers) > 0) {
				m.tethers = replaceTetherTerm(m.tethers, old, cur)
				m.addrTethers = replaceTetherTerm(m.addrTethers, old, cur)
			}
		}
	}
	if iv := bs.eg.idxVar[id]; iv != nil {
		if cur := f.st.env[iv]; cur != "" {
			m.idxTerm = cur
		}
	}
	return m, true
}

func (f *fn) evFieldOf(bs *evBlockState, id events.ValID) (evAddrMeta, bool) {
	if bs == nil || id == 0 {
		return evAddrMeta{}, false
	}
	m, ok := bs.eg.fieldOf[id]
	return m, ok
}

// evValTerm returns the abstract term for ValID id in the current block/state.
func (f *fn) evValTerm(bs *evBlockState, id events.ValID) term {
	return f.evValTermIn(bs, f.st, id)
}

func (f *fn) evValTermIn(bs *evBlockState, st *state, id events.ValID) term {
	if id == 0 {
		return ""
	}
	if t, ok := bs.terms[id]; ok {
		return t
	}
	ef := bs.eg.fn
	v := ef.ValOf(id)
	if v == nil {
		return ""
	}
	switch v.Kind {
	case events.ValConst:
		if v.IsNil {
			return "nil"
		}
		if v.Const != nil {
			return constTerm(v.Const)
		}
		return ""
	case events.ValParam, events.ValFreeVar:
		if tv := bs.eg.slotVar[id]; tv != nil {
			if v.Kind == events.ValFreeVar && v.Type != nil {
				if p, ok := under(v.Type).(*types.Pointer); ok && types.Identical(p.Elem(), tv.Type()) {
					return f.evSlotAddrTerm(bs, id, tv)
				}
			}
			if st != nil {
				if t := st.env[tv]; t != "" {
					return t
				}
			}
			if st == f.st {
				return f.variable(tv)
			}
		}
		return ""
	case events.ValLocal:
		if sv := bs.eg.synthVar[id]; sv != nil && st != nil {
			if t := st.env[sv]; t != "" {
				return t
			}
		}
		// Local Alloc slot: its term as an address is "&" + var or slot id.
		if tv := bs.eg.slotVar[id]; tv != nil {
			return f.evSlotAddrTerm(bs, id, tv)
		}
	case events.ValGlobal:
		if tv, ok := v.Obj.(*types.Var); ok && tv != nil {
			return f.evGlobalAddrTerm(tv)
		}
	}
	return ""
}

func (f *fn) evSlotAddrTerm(bs *evBlockState, id events.ValID, tv *types.Var) term {
	if t, ok := bs.terms[id]; ok && t != "" {
		f.recordKind(t, types.NewPointer(tv.Type()))
		f.learn(ne(t, "nil"))
		return t
	}
	if t := f.addrOf(tv); t != "" {
		f.recordKind(t, types.NewPointer(tv.Type()))
		f.learn(ne(t, "nil"))
		bs.terms[id] = t
		return t
	}
	t := fmt.Sprintf("%s&%d%s", idOpen, tv.Pos(), idClose)
	f.names[t] = "&" + tv.Name()
	f.recordKind(t, types.NewPointer(tv.Type()))
	f.learn(ne(t, "nil"))
	bs.terms[id] = t
	return t
}

func (f *fn) evGlobalAddrTerm(tv *types.Var) term {
	if t := f.addrOf(tv); t != "" {
		f.recordKind(t, types.NewPointer(tv.Type()))
		f.learn(ne(t, "nil"))
		return t
	}
	t := fmt.Sprintf("%s&%d%s", idOpen, tv.Pos(), idClose)
	f.names[t] = "&" + tv.Name()
	f.recordKind(t, types.NewPointer(tv.Type()))
	f.learn(ne(t, "nil"))
	return t
}

func (f *fn) evEventPos(bs *evBlockState, ev events.Event) token.Pos {
	if ev.Pos.IsValid() {
		return ev.Pos
	}
	ef := bs.eg.fn
	for _, op := range ev.Ops {
		if v := ef.ValOf(op.Val); v != nil && v.Kind == events.ValLocal && v.DefBlock >= 0 {
			if p := ef.Blocks[v.DefBlock].Events[v.DefEvent].Pos; p.IsValid() {
				return p
			}
		}
	}
	if ev.Result != 0 {
		for _, u := range bs.eg.uses[ev.Result] {
			if p := ef.Blocks[u.blk].Events[u.idx].Pos; p.IsValid() {
				return p
			}
		}
	}
	return ef.Pos
}

func (f *fn) evValLabel(bs *evBlockState, id events.ValID) string {
	if id == 0 {
		return "this value"
	}
	if m, ok := f.evFieldOf(bs, id); ok && m.label != "" {
		return m.label
	}
	if m, ok := f.evAddrMetaOf(bs, id); ok && m.label != "" {
		return m.label
	}
	v := bs.eg.fn.ValOf(id)
	if v == nil {
		return "this value"
	}
	if v.Source != "" {
		return v.Source
	}
	if v.Kind == events.ValLocal && v.DefBlock >= 0 {
		def := bs.eg.fn.Blocks[v.DefBlock].Events[v.DefEvent]
		if def.Kind == events.Load && def.Sub == events.LoadMem {
			if tv := bs.eg.slotVar[def.OpByRole(events.RoleAddr)]; tv != nil {
				return tv.Name()
			}
		}
	}
	if t := f.evValTerm(bs, id); t != "" {
		if s := f.describe(t); s != "" && s != "?" && s != "…" {
			return s
		}
	}
	if v.Name != "" && !(v.Kind == events.ValLocal && isSSATempName(v.Name)) {
		return v.Name
	}
	return "this value"
}

func isSSATempName(s string) bool {
	if len(s) < 2 || s[0] != 't' {
		return false
	}
	for i := 1; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return false
		}
	}
	return true
}

func (f *fn) evValType(bs *evBlockState, id events.ValID) types.Type {
	if v := bs.eg.fn.ValOf(id); v != nil {
		return v.Type
	}
	return nil
}

func (f *fn) evAccessKey(label string, p term, tk string, pos token.Pos, write bool) {
	name, what := "read", "reading"
	if write {
		name, what = "write", "writing"
	}
	op := f.opKey(tk, name)
	if op == nil {
		return
	}
	if p == "" {
		f.names["‹?›"] = label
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
			f.report(pos, "%s %s needs %s", what, label, f.str(a))
			if p != "" && a.Token != "" {
				t := mkTok(strings.TrimPrefix(a.Token, readPrefix), a.Args)
				f.st.toks[t] = hold{}
			}
		}
	}
}

func (f *fn) evCheckTetherAccess(label string, t term, pos token.Pos, write bool) {
	ths := f.st.tethersOf(t)
	if len(ths) == 0 {
		return
	}
	what := "reading"
	if write {
		what = "writing"
	}
	if label == "" {
		label = "this value"
	}
	for _, th := range ths {
		if th.tok.name == fieldInvTok {
			continue
		}
		if th.tok.name == confinedLostTok {
			f.report(pos, "%s through %s needs its guard, which can no longer be tracked", what, label)
			continue
		}
		if write && th.readOnly {
			f.report(pos, "%s is a read-only confined view, so it can't be written through", label)
			continue
		}
		if th.expired {
			tokName := th.tok.name
			if !write && f.kind(tokName) != Fact {
				tokName = readPrefix + tokName
			}
			a := Assert{Token: tokName, Args: th.tok.terms()}
			if _, why := f.lendable(a); why != "" {
				f.report(pos, "%s through %s needs %s", what, label, f.str(a))
			} else {
				f.report(pos, "%s through %s after its guard %s was released", what, label, f.tetherTokStr(th, false))
			}
			continue
		}
		tokName := th.tok.name
		if !write && f.kind(tokName) != Fact {
			tokName = readPrefix + tokName
		}
		a := Assert{Token: tokName, Args: th.tok.terms()}
		if _, why := f.lendable(a); why != "" {
			f.report(pos, "%s through %s needs %s", what, label, f.str(a))
		}
	}
}

func (f *fn) evDeref(label string, x term, pos token.Pos) {
	if x == "" || !f.st.entails(ne(x, "nil")) {
		f.mayPanic(pos, label+" being nil")
	}
	if x != "" {
		f.learn(ne(x, "nil"))
	}
}

// evStep executes one non-terminator event.
func (f *fn) evStep(bs *evBlockState, ei int, ev events.Event) {
	switch ev.Kind {
	case events.Alloc:
		f.evAlloc(bs, ev)
	case events.Addr:
		f.evAddr(bs, ev)
	case events.Load:
		f.evLoad(bs, ev)
	case events.Store:
		f.evStore(bs, ei, ev)
	case events.Box:
		f.evBox(bs, ev)
	case events.Assert:
		f.evAssert(bs, ev)
	case events.Convert:
		f.evConvert(bs, ev)
	case events.Closure:
		f.evClosure(bs, ev)
	case events.Call:
		f.evCall(bs, ei, ev)
	case events.RunDefers:
		f.runDefers(len(f.frames) - 1)
	case events.Send:
		f.evSend(bs, ev)
	case events.Recv:
		f.evRecv(bs, ev)
	case events.Select:
		f.evSelect(bs, ev)
	case events.Range:
		f.evRange(bs, ev)
	case events.Next:
		f.evNext(bs, ev)
	case events.UnOp:
		f.evUnOp(bs, ev)
	case events.BinOp:
		f.evBinOp(bs, ev)
	case events.Proj:
		f.evProj(bs, ev)
	case events.Extract:
		f.evExtract(bs, ev)
	}
}

func (f *fn) evAlloc(bs *evBlockState, ev events.Event) {
	pos := ev.Pos
	if !pos.IsValid() {
		pos = bs.eg.fn.Pos
	}
	elemTy := ev.Type
	if elemTy == nil {
		if vt := f.evValType(bs, ev.Result); vt != nil {
			if p, ok := under(vt).(*types.Pointer); ok {
				elemTy = p.Elem()
			} else {
				elemTy = vt
			}
		}
	}

	switch ev.Sub {
	case events.AllocLocalVar, events.AllocHeapVar:
		if tv := bs.eg.slotVar[ev.Result]; tv != nil {
			if tv.Name() == "_" {
				return
			}
			// Skip entry-block parameter slots and named results (already initialized in evStart).
			if _, isParam := bs.eg.paramSlot[ev.Result]; isParam {
				addrTerm := f.evSlotAddrTerm(bs, ev.Result, tv)
				f.evSetAddrMeta(bs, ev.Result, evAddrMeta{
					kind:      evAddrLocalSlot,
					owner:     addrTerm,
					structKey: typeKey(tv.Type()),
				})
				return
			}
			if bs.eg.isNamedRes[ev.Result] {
				addrTerm := f.evSlotAddrTerm(bs, ev.Result, tv)
				f.evSetAddrMeta(bs, ev.Result, evAddrMeta{
					kind:      evAddrLocalSlot,
					owner:     addrTerm,
					structKey: typeKey(tv.Type()),
				})
				return
			}
			if _, isRet := bs.eg.retSlots[ev.Result]; isRet {
				addrTerm := f.evSlotAddrTerm(bs, ev.Result, tv)
				f.evSetAddrMeta(bs, ev.Result, evAddrMeta{
					kind:      evAddrLocalSlot,
					owner:     addrTerm,
					structKey: typeKey(tv.Type()),
				})
				return
			}
			// Determine whether var is initialized immediately (`x := expr` or `x := T{...}`).
			hasInitStore := false
			for _, u := range bs.eg.uses[ev.Result] {
				if u.blk != bs.blk.Index {
					continue
				}
				uev := bs.eg.fn.Blocks[u.blk].Events[u.idx]
				if uev.Kind == events.Store && uev.Sub == events.StoreMem && uev.OpByRole(events.RoleAddr) == ev.Result {
					hasInitStore = true
					break
				}
				if uev.Kind == events.Addr && uev.Sub == events.AddrField && uev.OpByRole(events.RoleBase) == ev.Result {
					for _, su := range bs.eg.uses[uev.Result] {
						sev := bs.eg.fn.Blocks[su.blk].Events[su.idx]
						if sev.Kind == events.Store && sev.Flags&events.FlagInit != 0 {
							hasInitStore = true
							break
						}
					}
					if hasInitStore {
						break
					}
				}
				break
			}
			var addrTerm term
			needAddrDecl := (f.dirty[tv] != "" || f.nonEscapingAddr[tv]) && f.addrOf(tv) != ""
			if needAddrDecl {
				addrTerm = f.fresh(tv.Pos(), addrIndex, "&"+tv.Name())
				f.st.env[f.addrs[tv]] = addrTerm
				f.recordKind(addrTerm, types.NewPointer(tv.Type()))
				f.learn(ne(addrTerm, "nil"))
				bs.terms[ev.Result] = addrTerm
			} else {
				addrTerm = f.evSlotAddrTerm(bs, ev.Result, tv)
			}
			invKind, invName := "", ""
			if len(f.varInvariants[tv]) > 0 {
				invKind, invName = "invariant", tv.Name()
			}
			f.evSetAddrMeta(bs, ev.Result, evAddrMeta{
				kind:      evAddrLocalSlot,
				owner:     addrTerm,
				label:     tv.Name(),
				structKey: typeKey(tv.Type()),
				invKind:   invKind,
				invName:   invName,
			})
			if st, ok := under(tv.Type()).(*types.Struct); ok && needAddrDecl {
				if !hasInitStore {
					f.zeroConstFields(tv.Type(), st, addrTerm, pos)
					f.made(tv.Type(), addrTerm, pos)
					f.checkZeroInvariants(tv.Type(), pos)
					f.fill(tv.Type(), st, addrTerm, pos, true)
					f.fillNested(tv.Type(), st, addrTerm, pos)
					z := f.zeroValue(tv)
					invOK := true
					if len(f.varInvariants[tv]) > 0 {
						invOK = f.checkVarInvariants(tv, z, pos)
					}
					if f.clean(tv) {
						if invOK && !f.zeroUnsafeInv[typeKey(tv.Type())] {
							f.st.env[tv] = z
						} else {
							f.st.env[tv] = f.evFresh(bs.eg.fn, ev.Result, 1, tv.Name())
						}
					}
				} else {
					f.madeProvides(tv.Type(), addrTerm, pos)
					f.fill(tv.Type(), st, addrTerm, pos, true)
					f.fillNestedProvides(tv.Type(), st, addrTerm, pos)
				}
			} else if !hasInitStore {
				f.madeZero(tv.Type(), pos)
				f.checkZeroInvariants(tv.Type(), pos)
				z := f.zeroValue(tv)
				invOK := true
				if len(f.varInvariants[tv]) > 0 {
					invOK = f.checkVarInvariants(tv, z, pos)
				}
				if f.clean(tv) {
					if invOK && !f.zeroUnsafeInv[typeKey(tv.Type())] {
						f.st.env[tv] = z
					} else {
						f.st.env[tv] = f.evFresh(bs.eg.fn, ev.Result, 1, tv.Name())
					}
				}
			}
		} else if bs.eg.synthSlots[ev.Result] {
			id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
			f.learn(ne(id, "nil"))
			f.evSetAddrMeta(bs, ev.Result, evAddrMeta{
				kind:  evAddrSynthetic,
				owner: id,
				label: ev.Source,
			})
			if sv := bs.eg.synthVar[ev.Result]; sv != nil && elemTy != nil {
				f.st.env[sv] = f.zeroTypeValue(elemTy, pos, 0, ev.Source)
			}
			bs.terms[ev.Result] = id
		}

	case events.AllocNew:
		id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
		f.learn(ne(id, "nil"))
		f.markFresh(id)
		f.recordKind(id, f.evValType(bs, ev.Result))
		if elemTy != nil {
			f.made(elemTy, id, pos)
			if st, ok := under(elemTy).(*types.Struct); ok {
				for i := range st.NumFields() {
					ft := st.Field(i).Type()
					switch under(ft).(type) {
					case *types.Struct, *types.Array:
						// Handled by fillNested below.
					default:
						f.madeZero(ft, pos)
					}
				}
			} else if arr, ok := under(elemTy).(*types.Array); ok && arr.Len() > 0 {
				f.madeZero(arr.Elem(), pos)
			}
			f.learnZeroFacts(elemTy, id, pos)
			if st, ok := under(elemTy).(*types.Struct); ok {
				f.zeroConstFields(elemTy, st, id, pos)
				f.fill(elemTy, st, id, pos, true)
				f.fillNested(elemTy, st, id, pos)
			}
			f.checkZeroInvariants(elemTy, pos)
		}
		f.evSetVal(bs, ev.Result, id)

	case events.AllocCompLit:
		id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
		f.learn(ne(id, "nil"))
		f.markFresh(id)
		f.recordKind(id, f.evValType(bs, ev.Result))
		tk := typeKey(elemTy)
		compOwner := id
		compLabel := ev.Source
		if elemTy != nil {
			compLabel = f.checker.str(elemTy)
		}
		// If this composite literal directly initializes a by-value struct field
		// of an outer composite literal (e.g. `&Outer{mu: inner{m: fresh}}`),
		// inherit the field's struct key and owner term so guarded/owned/confined/
		// invariant/const rules run once under the outer field's owner term.
		if targetMeta, ok := f.evCompLitTargetFieldMeta(bs, ev.Result); ok {
			if targetMeta.structKey != "" {
				tk = targetMeta.structKey
			}
			if targetMeta.owner != "" && targetMeta.field != nil {
				compOwner = targetMeta.owner + "." + targetMeta.field.Name()
			}
			if targetMeta.label != "" {
				compLabel = targetMeta.label
			}
		}
		f.evSetAddrMeta(bs, ev.Result, evAddrMeta{
			kind:      evAddrCompLit,
			owner:     compOwner,
			label:     compLabel,
			structKey: tk,
			isCompLit: true,
		})
		if elemTy != nil {
			f.madeKey(tk, elemTy, compOwner, pos)
			if st, ok := under(elemTy).(*types.Struct); ok {
				// Record which fields have direct or nested FlagInit stores.
				f.evInitCompStruct(bs, ev.Result, tk, elemTy, st, compOwner, pos)
				if !bs.eg.compHasInit[ev.Result] {
					f.learnPureDefs(elemTy, compOwner, pos)
					f.checkStructInvariants(tk, compOwner, pos, f.checker.str(elemTy))
					f.fillKey(tk, st, compOwner, pos, true)
				}
			} else if arr, ok := under(elemTy).(*types.Array); ok && arr.Len() > 0 {
				if evArrayLitMissingElems(bs.eg, ev.Result, arr.Len()) {
					f.madeZero(arr.Elem(), pos)
					f.checkZeroInvariants(arr.Elem(), pos)
				}
				f.learnPureDefs(elemTy, compOwner, pos)
			} else {
				f.learnPureDefs(elemTy, compOwner, pos)
			}
		}
		f.evSetVal(bs, ev.Result, id)

	case events.AllocSliceLit, events.AllocVarArgs:
		srcLabel := ev.Source
		if srcLabel == "" && ev.Sub == events.AllocVarArgs {
			srcLabel = "variadic"
		}
		id := f.evFresh(bs.eg.fn, ev.Result, 0, srcLabel)
		f.learn(ne(id, "nil"))
		f.markFresh(id)
		var namedSliceTy types.Type
		if ev.Sub == events.AllocSliceLit {
			namedSliceTy = evSliceLitTargetType(bs.eg, ev.Result)
		}
		f.evSetAddrMeta(bs, ev.Result, evAddrMeta{
			kind:      evAddrCompLit,
			owner:     id,
			label:     ev.Source,
			isCompLit: true,
			sliceLitT: namedSliceTy,
		})
		if elemTy != nil {
			if arr, ok := under(elemTy).(*types.Array); ok {
				n := constTerm(constant.MakeInt64(arr.Len()))
				f.learn(eq("len("+id+")", n))
				f.learn(eq("cap("+id+")", n))
				hasMissing := arr.Len() > 0 && ev.Sub == events.AllocSliceLit && evArrayLitMissingElems(bs.eg, ev.Result, arr.Len())
				if ev.Sub == events.AllocSliceLit {
					f.recordFreshColl(id, &freshCollMeta{kind: "sliceLit", hasZero: hasMissing})
				}
				if hasMissing {
					f.madeZero(arr.Elem(), pos)
					f.checkZeroInvariants(arr.Elem(), pos)
					if namedSliceTy != nil {
						f.checkZeroElemInvariants(namedSliceTy, pos)
					}
				}
			}
		}
		f.evSetVal(bs, ev.Result, id)

	case events.AllocMakeSlice:
		id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
		f.learn(ne(id, "nil"))
		f.markFresh(id)
		f.recordFreshColl(id, &freshCollMeta{kind: "makeSlice"})
		lenV := ev.OpByRole(events.RoleLen)
		capV := ev.OpByRole(events.RoleCap)
		lt := f.evValTerm(bs, lenV)
		ct := f.evValTerm(bs, capV)
		resTy := f.evValType(bs, ev.Result)
		if p, ok := under(resTy).(*types.Pointer); ok {
			if arr, ok := under(p.Elem()).(*types.Array); ok {
				n := constTerm(constant.MakeInt64(arr.Len()))
				if !f.evMakeArgSafe(types.NewSlice(arr.Elem()), n) {
					f.mayPanic(pos, "make with a variable size")
				}
				f.learn(eq("len("+id+")", n))
				f.learn(eq("cap("+id+")", n))
				if arr.Len() > 0 {
					f.madeZero(arr.Elem(), pos)
					f.checkZeroInvariants(arr.Elem(), pos)
					if sliceTy := evMakeSliceTargetType(bs.eg, ev.Result); sliceTy != nil {
						f.checkZeroElemInvariants(sliceTy, pos)
					}
				}
				f.evSetVal(bs, ev.Result, id)
				return
			}
		}
		safe := f.evMakeArgSafe(resTy, lt)
		if safe && capV != 0 {
			safe = f.evMakeArgSafe(resTy, ct) && lt != "" && ct != "" && f.st.entails(le(lt, ct, 0))
		}
		if !safe {
			f.mayPanic(pos, "make with a variable size")
		}
		if lt != "" {
			f.learn(le(zero, lt, 0))
			f.learn(eq("len("+id+")", lt))
		}
		if capV != 0 && ct != "" {
			f.learn(le(zero, ct, 0))
			f.learn(eq("cap("+id+")", ct))
			if lt != "" {
				f.learn(le(lt, ct, 0))
			}
		} else if lt != "" {
			f.learn(eq("cap("+id+")", lt))
		}
		if sl, ok := under(resTy).(*types.Slice); ok {
			capArg := lt
			if capV != 0 {
				capArg = ct
			}
			if capArg == "" || !f.st.entails(eq(capArg, zero)) {
				f.madeZero(sl.Elem(), pos)
			}
			if lt == "" || !f.st.entails(eq(lt, zero)) {
				f.checkZeroInvariants(sl.Elem(), pos)
				f.checkZeroElemInvariants(resTy, pos)
			}
		}
		f.evSetVal(bs, ev.Result, id)

	case events.AllocMakeMap:
		id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
		f.learn(ne(id, "nil"))
		f.markFresh(id)
		f.recordFreshColl(id, &freshCollMeta{kind: "makeMap"})
		if hintV := ev.OpByRole(events.RoleLen); hintV != 0 {
			ht := f.evValTerm(bs, hintV)
			if !f.evMakeArgSafe(f.evValType(bs, ev.Result), ht) {
				f.mayPanic(pos, "make with a variable size")
			}
		}
		f.evSetVal(bs, ev.Result, id)

	case events.AllocMakeChan:
		id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
		f.learn(ne(id, "nil"))
		f.markFresh(id)
		if bufV := ev.OpByRole(events.RoleLen); bufV != 0 {
			bt := f.evValTerm(bs, bufV)
			if !f.evMakeArgSafe(f.evValType(bs, ev.Result), bt) {
				f.mayPanic(pos, "make with a variable size")
			}
		}
		if chTy := f.evValType(bs, ev.Result); chTy != nil {
			f.made(chTy, id, pos)
		}
		f.evSetVal(bs, ev.Result, id)

	case events.AllocSynthetic:
		id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
		f.learn(ne(id, "nil"))
		f.evSetAddrMeta(bs, ev.Result, evAddrMeta{
			kind:  evAddrSynthetic,
			owner: id,
			label: ev.Source,
		})
		f.evSetVal(bs, ev.Result, id)
	}
}

func (f *fn) evInitCompStruct(bs *evBlockState, baseID events.ValID, tk string, elemTy types.Type, st *types.Struct, owner term, pos token.Pos) map[int]bool {
	inited := map[int]bool{}
	initedByCompLit := map[int]bool{}
	nestedAddr := map[int]events.ValID{}
	var hasAnyInit func(id events.ValID) bool
	hasAnyInit = func(id events.ValID) bool {
		for _, su := range bs.eg.uses[id] {
			sev := bs.eg.fn.Blocks[su.blk].Events[su.idx]
			if sev.Kind == events.Store && sev.Flags&events.FlagInit != 0 {
				return true
			}
			if sev.Kind == events.Addr && (sev.Sub == events.AddrField || sev.Sub == events.AddrIndex) && sev.OpByRole(events.RoleBase) == id {
				if hasAnyInit(sev.Result) {
					return true
				}
			}
		}
		return false
	}
	for _, u := range bs.eg.uses[baseID] {
		uev := bs.eg.fn.Blocks[u.blk].Events[u.idx]
		if uev.Kind == events.Addr && uev.Sub == events.AddrField && uev.OpByRole(events.RoleBase) == baseID {
			directInit := false
			fromCompLit := false
			subInit := false
			for _, su := range bs.eg.uses[uev.Result] {
				sev := bs.eg.fn.Blocks[su.blk].Events[su.idx]
				if sev.Kind == events.Store && sev.Flags&events.FlagInit != 0 {
					directInit = true
					if evValFromCompLit(bs.eg, sev.OpByRole(events.RoleValue)) {
						fromCompLit = true
					}
				} else if sev.Kind == events.Addr && sev.Sub == events.AddrField && sev.OpByRole(events.RoleBase) == uev.Result {
					if hasAnyInit(sev.Result) {
						subInit = true
					}
				}
			}
			if directInit {
				inited[uev.FieldIndex] = true
				if fromCompLit {
					initedByCompLit[uev.FieldIndex] = true
				}
			} else if subInit {
				inited[uev.FieldIndex] = true
				nestedAddr[uev.FieldIndex] = uev.Result
			}
		}
	}
	for i := range st.NumFields() {
		fd := st.Field(i)
		fk := fieldKeyOf(tk, fd)
		sub := owner + "." + fd.Name()
		if subID, isNested := nestedAddr[i]; isNested {
			if subSt, ok := under(fd.Type()).(*types.Struct); ok {
				subKey := fieldTypeKey(tk, fd)
				f.madeProvidesKey(subKey, sub, pos)
				f.evInitCompStruct(bs, subID, subKey, fd.Type(), subSt, sub, pos)
				f.fillKey(subKey, subSt, sub, pos, true)
				f.fillNestedProvidesKey(subKey, subSt, sub, pos)
			}
			continue
		}
		if inited[i] {
			if !initedByCompLit[i] {
				if subSt, ok := under(fd.Type()).(*types.Struct); ok {
					subKey := fieldTypeKey(tk, fd)
					f.madeProvidesKey(subKey, sub, pos)
					f.fillKey(subKey, subSt, sub, pos, true)
					f.fillNestedProvidesKey(subKey, subSt, sub, pos)
				}
			}
			continue
		}
		z := f.zeroFieldPos(pos, i, fd)
		f.learn(eq(sub, z))
		f.learnZeroFacts(fd.Type(), sub, pos)
		f.learnZeroFacts(fd.Type(), z, pos)
		if len(f.invariants[fk]) > 0 {
			flbl := fd.Name()
			if elemTy != nil {
				flbl = f.checker.str(elemTy) + "." + fd.Name()
			}
			f.checkFieldInvariants(fk, sub, pos, flbl)
		}
		if subSt, ok := under(fd.Type()).(*types.Struct); ok {
			subKey := fieldTypeKey(tk, fd)
			f.madeKey(subKey, fd.Type(), sub, pos)
			f.checkZeroInvariantsKey(subKey, fd.Type(), pos)
			f.fillKey(subKey, subSt, sub, pos, true)
			f.fillNestedKey(subKey, subSt, sub, pos)
		} else if arr, ok := under(fd.Type()).(*types.Array); ok && arr.Len() > 0 {
			f.madeZero(arr.Elem(), pos)
		} else {
			f.madeZero(fd.Type(), pos)
		}
	}
	return inited
}

func (f *fn) evMakeArgSafe(resTy types.Type, t term) bool {
	if t == "" {
		return false
	}
	limit := int64(1 << 20)
	var elem types.Type
	if resTy != nil {
		switch u := under(resTy).(type) {
		case *types.Slice:
			elem = u.Elem()
		case *types.Chan:
			elem = u.Elem()
		}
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
	if n, ok := intConst(t); ok {
		return n >= 0 && n <= limit
	}
	maxMake := constTerm(constant.MakeInt64(limit))
	return f.st.entails(le(zero, t, 0)) && f.st.entails(le(t, maxMake, 0))
}

func (f *fn) evAddr(bs *evBlockState, ev events.Event) {
	pos := ev.Pos
	if !pos.IsValid() {
		pos = bs.eg.fn.Pos
	}
	baseID := ev.OpByRole(events.RoleBase)
	baseTerm := f.evValTerm(bs, baseID)
	baseType := f.evValType(bs, baseID)
	baseMeta, hasBaseMeta := f.evAddrMetaOf(bs, baseID)

	switch ev.Sub {
	case events.AddrLocal:
		if tv := bs.eg.slotVar[baseID]; tv != nil {
			if op := f.op(tv.Type(), "addr"); op != nil && op.Never {
				f.report(pos, "a %s must never have its address taken", f.checker.str(tv.Type()))
			}
			if len(f.varInvariants[tv]) > 0 {
				f.report(pos, "a pointer to %s could break the invariant on %s", tv.Name(), tv.Name())
			}
			if f.owned[typeKey(tv.Type())] && !isPtr(tv.Type()) {
				f.report(pos, "%s is owned, so allocate it with &%s{} to track it", tv.Name(), f.checker.str(tv.Type()))
			}
		}
		return

	case events.AddrField:
		// Determine whether base is a pointer (requiring nil deref check unless local alloc/complit/chained field).
		baseSlotVar := bs.eg.slotVar[baseID]
		isLocalBase := baseSlotVar != nil || bs.eg.synthSlots[baseID] || bs.eg.compLits[baseID] ||
			(hasBaseMeta && (baseMeta.kind == evAddrLocalSlot || baseMeta.kind == evAddrCompLit || baseMeta.kind == evAddrField || baseMeta.kind == evAddrIndex))
		if !isLocalBase && isPtr(baseType) {
			f.evDeref(f.evValLabel(bs, baseID), baseTerm, pos)
		}

		// Compute structKey before this field step.
		baseKey := ""
		if hasBaseMeta && baseMeta.structKey != "" {
			baseKey = baseMeta.structKey
		} else if baseType != nil {
			t := baseType
			if p, ok := under(t).(*types.Pointer); ok {
				t = p.Elem()
			}
			baseKey = typeKey(t)
		}
		fk := ""
		nextKey := ""
		if ev.Field != nil && baseKey != "" {
			fk = fieldKeyOf(baseKey, ev.Field)
			nextKey = fieldTypeKey(baseKey, ev.Field)
		}

		owner := baseTerm
		if baseSlotVar != nil {
			if vterm := f.variable(baseSlotVar); vterm != "" {
				owner = vterm
			}
		} else if hasBaseMeta && baseMeta.kind == evAddrCompLit && baseMeta.owner != "" {
			owner = baseMeta.owner
		} else if len(f.defsOf(fk)) > 0 && evValFromIndexLoad(bs.eg, baseID) {
			owner = ""
		}

		// Propagate inherited tethers (from confined/tethered values) separately from
		// address-only covered-memory tethers (which apply to `&x.f` and sub-addresses,
		// not to loaded values of unconfined pointer/interface/slice/map fields).
		var tethers []tether
		fieldConfineable := ev.Field != nil && typeContainsConfineable(ev.Field.Type())
		if baseSlotVar != nil && f.clean(baseSlotVar) && fieldConfineable {
			if vt := f.st.env[baseSlotVar]; vt != "" {
				for _, th := range f.st.tethersOf(vt) {
					if !containsTether(tethers, th) {
						tethers = append(tethers, th)
					}
				}
			}
		}
		if baseTerm != "" && !hasBaseMeta && (fieldConfineable || (!isLocalBase && isPtr(baseType))) {
			for _, th := range f.st.tethersOf(baseTerm) {
				if !containsTether(tethers, th) {
					tethers = append(tethers, th)
				}
			}
		}
		if hasBaseMeta && len(baseMeta.tethers) > 0 && (fieldConfineable || baseMeta.behindPtr) {
			for _, th := range baseMeta.tethers {
				if !containsTether(tethers, th) {
					tethers = append(tethers, th)
				}
			}
		}
		var addrTethers []tether
		addrTethers = append(addrTethers, tethers...)
		if hasBaseMeta && len(baseMeta.addrTethers) > 0 && !f.consts[fk] {
			for _, th := range baseMeta.addrTethers {
				if !containsTether(addrTethers, th) {
					addrTethers = append(addrTethers, th)
				}
			}
		}
		if !baseMeta.isCompLit && baseKey != "" && fk != "" && len(f.defsOf(fk)) == 0 && !f.consts[fk] {
			if ths := f.fieldTethers(baseKey, fk, owner); len(ths) > 0 {
				for _, th := range ths {
					if !containsTether(addrTethers, th) {
						addrTethers = append(addrTethers, th)
					}
				}
			}
		}

		onlyLoadStore := evAddrOnlyLoadOrStore(bs.eg.fn, bs.eg.uses, ev.Result)
		resTerm := ""
		if owner != "" && ev.Field != nil && !evIsNillableType(ev.Field.Type()) {
			resTerm = owner + "." + ev.Field.Name()
			if !onlyLoadStore {
				f.learn(ne(resTerm, "nil"))
			}
		} else {
			resTerm = f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
			if !onlyLoadStore {
				f.learn(ne(resTerm, "nil"))
			}
		}
		ownerLabel := ""
		if baseSlotVar != nil {
			ownerLabel = baseSlotVar.Name()
		} else if hasBaseMeta && baseMeta.kind == evAddrIndex && baseMeta.idxLabel != "" {
			ownerLabel = baseMeta.idxLabel
		} else if hasBaseMeta && baseMeta.label != "" {
			ownerLabel = baseMeta.label
		} else if owner != "" {
			ownerLabel = f.describe(owner)
		}
		if ownerLabel == "" || ownerLabel == "?" || ownerLabel == "…" {
			ownerLabel = f.evValLabel(bs, baseID)
		}
		fieldLabel := ownerLabel
		if ev.Field != nil {
			// Skip embedded field wrapper names in display labels unless the source explicitly names them.
			if ev.Field.Embedded() && (ev.Source == "" || !strings.Contains(ev.Source, ev.Field.Name())) {
				fieldLabel = ownerLabel
			} else if fieldLabel != "" && fieldLabel != "this value" {
				fieldLabel = fieldLabel + "." + ev.Field.Name()
			} else {
				fieldLabel = ev.Field.Name()
			}
		}
		baseElem := baseType
		if p, ok := under(baseElem).(*types.Pointer); ok {
			baseElem = p.Elem()
		}
		var ownedElem types.Type
		var constField string
		if !baseMeta.isCompLit {
			if f.owned[baseKey] {
				ownedElem = baseElem
			} else if hasBaseMeta && baseMeta.ownedElem != nil {
				// Propagate enclosing owned struct through direct struct/array sub-addresses,
				// but not across pointer loads (LoadMem doesn't carry addrMeta).
				ownedElem = baseMeta.ownedElem
			}
			if hasBaseMeta && baseMeta.constField != "" {
				constField = baseMeta.constField
			} else if f.isImmutableConst(fk) {
				constField = fieldLabel
			}
		}
		// Check explicit address-of-field (`&x.f`) rules when the field address escapes
		// past plain load/store or method receiver calls.
		reportedEscape := false
		if !baseMeta.isCompLit && evAddrEscapesFieldRules(bs.eg.fn, bs.eg.uses, ev.Result, fk, len(f.defsOf(fk)) > 0) {
			if ev.Field != nil {
				if op := f.op(ev.Field.Type(), "addr"); op != nil && op.Never {
					f.report(pos, "a %s must never have its address taken", f.checker.str(ev.Field.Type()))
					reportedEscape = true
				}
			}
			if !reportedEscape {
				switch {
				case len(f.defsOf(fk)) > 0:
					f.report(pos, "a pointer to %s would hide who uses what it stands for", fieldLabel)
					reportedEscape = true
				case nextKey != "" && ev.Field != nil && nextKey != typeKey(ev.Field.Type()) && f.special[nextKey]:
					f.report(pos, "a pointer to %s would escape its access rules", fieldLabel)
					reportedEscape = true
				case f.consts[fk] && !f.assumedConsts[fk]:
					f.report(pos, "a pointer to the const field %s could change it", fieldLabel)
					reportedEscape = true
				case constField != "":
					f.report(pos, "a pointer to %s could change the const field %s", fieldLabel, constField)
					reportedEscape = true
				case ownedElem != nil:
					f.report(pos, "a pointer into the owned %s would escape its owner", f.checker.str(ownedElem))
					reportedEscape = true
				case f.hasAccessKey(baseKey):
					f.report(pos, "a pointer to %s would escape its access rules", fieldLabel)
					reportedEscape = true
				}
			}
		}
		if len(addrTethers) > 0 && !reportedEscape && !evAddrOnlyLoadOrStore(bs.eg.fn, bs.eg.uses, ev.Result) {
			f.addTethers(resTerm, addrTethers)
		}
		invKind, invName, invDepth := "", "", 0
		if !baseMeta.isCompLit {
			if hasBaseMeta && baseMeta.invKind != "" {
				invKind, invName, invDepth = baseMeta.invKind, baseMeta.invName, baseMeta.invDepth+1
			} else if fk != "" && len(f.invariants[fk]) > 0 && ev.Field != nil {
				invKind, invName, invDepth = "invariant", ev.Field.Name(), 0
			} else if fk != "" && f.hasFieldCollInvariants(fk) && ev.Field != nil {
				invKind, invName, invDepth = "element invariant", ev.Field.Name(), 0
				if f.hasFieldMapInvariants(fk) {
					invKind = "map invariant"
				}
			}
			if invKind != "" && evAddrEscapesInvariant(bs.eg.fn, bs.eg.uses, ev.Result, false) {
				f.report(pos, "a pointer to %s could break the %s on %s", fieldLabel, invKind, invName)
			}
		}
		f.evSetAddrMeta(bs, ev.Result, evAddrMeta{
			kind:        evAddrField,
			baseVal:     baseID,
			owner:       owner,
			label:       fieldLabel,
			baseKey:     baseKey,
			structKey:   nextKey,
			field:       ev.Field,
			fieldKey:    fk,
			behindPtr:   (!isLocalBase && isPtr(baseType)) || baseMeta.behindPtr || (baseSlotVar != nil && !f.clean(baseSlotVar)),
			isCompLit:   baseMeta.isCompLit,
			tethers:     tethers,
			addrTethers: addrTethers,
			invKind:     invKind,
			invName:     invName,
			invDepth:    invDepth,
			ownedElem:   ownedElem,
			constField:  constField,
		})
		f.evSetVal(bs, ev.Result, resTerm)

	case events.AddrIndex:
		idxID := ev.OpByRole(events.RoleIndex)
		idxTerm := f.evValTerm(bs, idxID)
		baseLabel := f.evValLabel(bs, baseID)

		idxLabel := ev.Source
		if idxLabel == "" {
			il := f.evValLabel(bs, idxID)
			if il != "" && il != "this value" {
				idxLabel = baseLabel + "[" + il + "]"
			} else {
				idxLabel = baseLabel
			}
		}

		// Bounds check: 0 <= idx < len(base).
		var arrLen int64 = -1
		var elemTy types.Type
		ptrToArrNilPanic := false
		if bt := under(baseType); bt != nil {
			switch u := bt.(type) {
			case *types.Slice:
				elemTy = u.Elem()
			case *types.Pointer:
				if arr, ok := under(u.Elem()).(*types.Array); ok {
					arrLen = arr.Len()
					elemTy = arr.Elem()
					if !hasBaseMeta || baseMeta.kind == evAddrNone {
						if baseTerm == "" || !f.st.entails(ne(baseTerm, "nil")) {
							ptrToArrNilPanic = true
							f.mayPanic(pos, "indexing "+idxLabel)
							if baseTerm != "" {
								f.learn(ne(baseTerm, "nil"))
							}
						}
					}
				}
			case *types.Array:
				arrLen = u.Len()
				elemTy = u.Elem()
			}
		}
		inB := false
		if idxTerm != "" && f.st.entails(le(zero, idxTerm, 0)) {
			if arrLen >= 0 {
				inB = f.st.entails(le(idxTerm, constTerm(constant.MakeInt64(arrLen)), -1))
			} else if baseTerm != "" {
				inB = f.st.entails(le(idxTerm, "len("+baseTerm+")", -1))
			}
		}
		if !inB && !ptrToArrNilPanic {
			explained := false
			if f.discoverMinLen && arrLen < 0 && baseTerm != "" && idxTerm != "" && f.st.entails(le(zero, idxTerm, 0)) {
				if d, okD := f.st.theory().dist(f.st.theory().norm(idxTerm), zero); okD && d >= 0 && d < maxInferredMinLen {
					if slot, minVal, okNeed := f.resolveNeedLen(baseTerm, d+1); okNeed {
						f.recordNeedMinLen(slot, minVal)
						explained = true
					}
				}
			}
			if !explained {
				f.mayPanic(pos, "indexing "+idxLabel)
			}
		}
		if idxTerm != "" {
			f.learn(le(zero, idxTerm, 0))
			if arrLen >= 0 {
				f.learn(le(idxTerm, constTerm(constant.MakeInt64(arrLen)), -1))
			} else if baseTerm != "" {
				f.learn(le(idxTerm, "len("+baseTerm+")", -1))
			}
		}

		resTerm := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
		if !evAddrOnlyLoadOrStore(bs.eg.fn, bs.eg.uses, ev.Result) {
			f.learn(ne(resTerm, "nil"))
		}
		var tethers []tether
		if baseTerm != "" && !hasBaseMeta {
			tethers = append(tethers, f.st.tethersOf(baseTerm)...)
		}
		if hasBaseMeta {
			for _, th := range baseMeta.tethers {
				if !containsTether(tethers, th) {
					tethers = append(tethers, th)
				}
			}
		}
		var addrTethers []tether
		addrTethers = append(addrTethers, tethers...)
		if hasBaseMeta {
			for _, th := range baseMeta.addrTethers {
				if !containsTether(addrTethers, th) {
					addrTethers = append(addrTethers, th)
				}
			}
		}
		if len(addrTethers) > 0 {
			f.addTethers(resTerm, addrTethers)
		}
		var ownedElem types.Type
		if !baseMeta.isCompLit && !evAddrOnlyLoadOrStore(bs.eg.fn, bs.eg.uses, ev.Result) {
			if baseTerm != "" {
				f.escapeFresh(baseTerm)
			}
			if elemTy != nil {
				if op := f.op(elemTy, "addr"); op != nil && op.Never && evAddrEscapesFieldRules(bs.eg.fn, bs.eg.uses, ev.Result, "", false) {
					f.report(pos, "a %s must never have its address taken", f.checker.str(elemTy))
				}
			}
		}
		var constField string
		if !baseMeta.isCompLit && arrLen >= 0 && hasBaseMeta {
			if baseMeta.constField != "" {
				constField = baseMeta.constField
				if evAddrEscapesFieldRules(bs.eg.fn, bs.eg.uses, ev.Result, "", false) {
					f.report(pos, "a pointer to %s could change the const field %s", idxLabel, constField)
				}
			}
			if baseMeta.ownedElem != nil {
				ownedElem = baseMeta.ownedElem
				if constField == "" && evAddrEscapesFieldRules(bs.eg.fn, bs.eg.uses, ev.Result, "", false) {
					f.report(pos, "a pointer into the owned %s would escape its owner", f.checker.str(ownedElem))
				}
			}
		}
		invKind, invName, invDepth := "", "", 0
		if !baseMeta.isCompLit {
			if hasBaseMeta && baseMeta.invKind != "" {
				invKind, invName, invDepth = baseMeta.invKind, baseMeta.invName, baseMeta.invDepth+1
			} else if baseType != nil && f.hasElemInvariants(baseType) {
				invKind, invName, invDepth = "element invariant", f.checker.str(baseType), 0
			} else if len(f.fieldElemTethers(baseTerm)) > 0 {
				invKind, invName, invDepth = "element invariant", baseLabel, 0
			}
			if invKind != "" && evAddrEscapesInvariant(bs.eg.fn, bs.eg.uses, ev.Result, false) {
				f.report(pos, "a pointer to %s could break the %s on %s", idxLabel, invKind, invName)
			}
		}
		f.evSetAddrMeta(bs, ev.Result, evAddrMeta{
			kind:        evAddrIndex,
			baseVal:     baseID,
			owner:       baseTerm,
			label:       baseLabel,
			idxLabel:    idxLabel,
			elemType:    elemTy,
			idxTerm:     idxTerm,
			behindPtr:   true,
			isCompLit:   baseMeta.isCompLit,
			tethers:     tethers,
			addrTethers: addrTethers,
			invKind:     invKind,
			invName:     invName,
			invDepth:    invDepth,
			sliceLitT:   baseMeta.sliceLitT,
			ownedElem:   ownedElem,
			constField:  constField,
		})
		f.evSetVal(bs, ev.Result, resTerm)

	case events.AddrSlice:
		lowID := ev.OpByRole(events.RoleLow)
		highID := ev.OpByRole(events.RoleHigh)
		maxID := ev.OpByRole(events.RoleMax)
		lowT := f.evValTerm(bs, lowID)
		if lowID == 0 {
			lowT = zero
		}
		highT := f.evValTerm(bs, highID)
		maxT := f.evValTerm(bs, maxID)
		baseLabel := f.evValLabel(bs, baseID)

		// Determine base length and capacity terms.
		var arrLen term
		isPtrArr := false
		isStr := false
		if bt := under(baseType); bt != nil {
			switch u := bt.(type) {
			case *types.Basic:
				if u.Info()&types.IsString != 0 {
					isStr = true
				}
			case *types.Pointer:
				if arr, ok := under(u.Elem()).(*types.Array); ok {
					isPtrArr = !hasBaseMeta || baseMeta.kind == evAddrNone
					if isPtrArr && (baseTerm == "" || !f.st.entails(ne(baseTerm, "nil"))) {
						f.mayPanic(pos, "slicing "+baseLabel)
					}
					arrLen = constTerm(constant.MakeInt64(arr.Len()))
				}
			case *types.Array:
				arrLen = constTerm(constant.MakeInt64(u.Len()))
			}
		}
		if highID == 0 {
			if arrLen != "" {
				highT = arrLen
			} else if baseTerm != "" {
				highT = "len(" + baseTerm + ")"
			}
		}

		// Slicing an invariant-bearing array takes its address and could break the invariant.
		if hasBaseMeta && baseMeta.invKind != "" && !baseMeta.isCompLit && arrLen != "" {
			f.report(pos, "slicing %s takes its address and could break the %s on %s", baseLabel, baseMeta.invKind, baseMeta.invName)
		}

		// Check zero-value element invariants when slicing past len(base).
		if !isStr && highID != 0 && baseType != nil && !isPtr(baseType) && arrLen == "" {
			if highT == "" || baseTerm == "" || !f.st.entails(le(highT, "len("+baseTerm+")", 0)) {
				if f.zeroUnsafeElem[typeKey(baseType)] {
					f.report(pos, "slicing %s past its length could expose zero elements, breaking the element invariant on %s", baseLabel, f.checker.str(baseType))
				}
				if sl, ok := under(baseType).(*types.Slice); ok {
					f.madeZero(sl.Elem(), pos)
					for _, th := range f.fieldElemTethers(baseTerm) {
						f.checkFieldZeroElemInvariants(th.field, th.owner, sl.Elem(), pos, baseLabel)
					}
					if fm, _, ok := f.freshCollOf(baseTerm); ok {
						fm.hasZero = true
					}
				}
			}
		}

		// Slice bounds check: 0 <= low <= high [<= max] <= arrLen or len(base) / cap(base).
		if arrLen != "" {
			ok := lowT != "" && highT != "" && f.st.entails(le(zero, lowT, 0)) && f.st.entails(le(lowT, highT, 0))
			if maxID != 0 {
				ok = ok && maxT != "" && f.st.entails(le(highT, maxT, 0)) && f.st.entails(le(maxT, arrLen, 0))
			} else {
				ok = ok && f.st.entails(le(highT, arrLen, 0))
			}
			if !ok {
				f.mayPanic(pos, "slicing "+baseLabel)
			}
		} else {
			all := lowID == 0 && highID == 0 && maxID == 0
			ok := lowT != "" && highT != "" && baseTerm != "" && f.st.entails(le(zero, lowT, 0)) && f.st.entails(le(lowT, highT, 0))
			upperOK := func(t term) bool {
				return f.st.entails(le(t, "len("+baseTerm+")", 0)) || (!isStr && f.st.entails(le(t, "cap("+baseTerm+")", 0)))
			}
			if maxID != 0 {
				ok = ok && maxT != "" && f.st.entails(le(highT, maxT, 0)) && upperOK(maxT)
			} else {
				ok = ok && upperOK(highT)
			}
			if !ok && !all {
				explained := false
				if f.discoverMinLen && lowT != "" && highT != "" && baseTerm != "" && f.st.entails(le(zero, lowT, 0)) {
					if f.st.entails(le(lowT, highT, 0)) {
						top := highT
						topOK := true
						if maxID != 0 {
							top = maxT
							topOK = maxT != "" && f.st.entails(le(highT, maxT, 0))
						}
						if topOK {
							if d, okD := f.st.theory().dist(f.st.theory().norm(top), zero); okD && d >= 1 && d <= maxInferredMinLen {
								if slot, minVal, okNeed := f.resolveNeedLen(baseTerm, d); okNeed {
									f.recordNeedMinLen(slot, minVal)
									explained = true
								}
							}
						}
					} else if highID == 0 && maxID == 0 {
						if d, okD := f.st.theory().dist(f.st.theory().norm(lowT), zero); okD && d >= 1 && d <= maxInferredMinLen {
							if slot, minVal, okNeed := f.resolveNeedLen(baseTerm, d); okNeed {
								f.recordNeedMinLen(slot, minVal)
								explained = true
							}
						}
					}
				}
				if !explained {
					f.mayPanic(pos, "slicing "+baseLabel)
				}
			}
		}

		sliceName := ev.Source
		if sliceName == "" && evValFromVarArgs(bs.eg, baseID) {
			sliceName = "variadic"
		}
		id := f.evFresh(bs.eg.fn, ev.Result, 0, sliceName)
		if !isStr && baseTerm != "" {
			f.propagateTethers(id, baseTerm)
			f.propagateFresh(id, baseTerm)
		}
		if lowT != "" && highT != "" {
			ln := "len(" + id + ")"
			if nl, okl := intConst(lowT); okl && nl >= 0 {
				if nh, okh := intConst(highT); okh && nh >= nl {
					n := constTerm(constant.MakeInt64(nh - nl))
					f.learn(le(ln, n, 0))
					f.learn(le(n, ln, 0))
				} else {
					f.learn(le(ln, highT, -nl))
					f.learn(le(highT, ln, nl))
				}
			} else {
				th := f.st.theory()
				nlo, nhi := th.norm(lowT), th.norm(highT)
				if d, ok := th.dist(nhi, nlo); ok && d >= 0 {
					f.learn(le(ln, constTerm(constant.MakeInt64(d)), 0))
				}
				if d, ok := th.dist(nlo, nhi); ok && d <= 0 {
					f.learn(le(constTerm(constant.MakeInt64(-d)), ln, 0))
				}
			}
			f.learn(le(zero, ln, 0))
		}
		if !isStr && maxID != 0 && lowT != "" && maxT != "" {
			cn := "cap(" + id + ")"
			if nl, okl := intConst(lowT); okl && nl >= 0 {
				if nm, okm := intConst(maxT); okm && nm >= nl {
					f.learn(eq(cn, intTerm(nm-nl)))
				} else if nl == 0 {
					f.learn(eq(cn, maxT))
				}
			}
		}
		if !isStr && baseTerm != "" && f.st.entails(ne(baseTerm, "nil")) {
			f.learn(ne(id, "nil"))
		}
		f.evSetVal(bs, ev.Result, id)

	case events.AddrSliceToArrayPtr:
		to := ev.Type
		if to == nil {
			to = f.evValType(bs, ev.Result)
		}
		if baseType != nil && f.hasElemInvariants(baseType) && to != nil {
			f.report(pos, "converting %s to %s would expose a pointer that could break its element invariant", f.checker.str(baseType), f.checker.str(to))
		}
		if to != nil {
			for _, th := range f.fieldElemTethers(baseTerm) {
				f.report(pos, "converting %s to %s would expose a pointer that could break %s", f.evValLabel(bs, baseID), f.checker.str(to), f.tetherTokStr(th, false))
			}
		}
		if to != nil {
			if p, ok := under(to).(*types.Pointer); ok {
				if arr, ok := under(p.Elem()).(*types.Array); ok {
					need := constTerm(constant.MakeInt64(arr.Len()))
					inBounds := baseTerm != "" && f.st.entails(le(need, "len("+baseTerm+")", 0))
					explained := false
					if !inBounds {
						if f.discoverMinLen && arr.Len() > 0 && baseTerm != "" {
							if slot, minVal, okNeed := f.resolveNeedLen(baseTerm, arr.Len()); okNeed {
								f.recordNeedMinLen(slot, minVal)
								explained = true
							}
						}
						if !explained {
							f.mayPanic(pos, "converting a slice to an array")
						}
					}
					if baseTerm != "" {
						f.learn(le(need, "len("+baseTerm+")", 0))
					}
					id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
					if arr.Len() > 0 && (inBounds || explained) {
						f.learn(ne(id, "nil"))
					}
					if baseTerm != "" {
						f.escapeFresh(baseTerm)
						f.propagateTethers(id, baseTerm)
					}
					f.evSetVal(bs, ev.Result, id)
					return
				}
			}
		}
		id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
		f.evSetVal(bs, ev.Result, id)
	}
}

func (f *fn) evLoad(bs *evBlockState, ev events.Event) {
	pos := ev.Pos
	if !pos.IsValid() && ev.Sub == events.LoadMem {
		if aid := ev.OpByRole(events.RoleAddr); aid != 0 {
			if av := bs.eg.fn.ValOf(aid); av != nil && av.Kind == events.ValLocal && av.DefBlock >= 0 {
				if dp := bs.eg.fn.Blocks[av.DefBlock].Events[av.DefEvent].Pos; dp.IsValid() {
					pos = dp
				}
			}
		}
	}
	if !pos.IsValid() {
		pos = bs.eg.fn.Pos
	}
	resType := f.evValType(bs, ev.Result)

	if ev.Sub == events.LoadMap {
		mapID := ev.OpByRole(events.RoleBase)
		keyID := ev.OpByRole(events.RoleKey)
		mapTerm := f.evValTerm(bs, mapID)
		keyTerm := f.evValTerm(bs, keyID)
		mapLabel := f.evValLabel(bs, mapID)
		if mapTy := f.evValType(bs, mapID); mapTy != nil {
			if m, ok := under(mapTy).(*types.Map); !ok || !hashable(m.Key()) {
				f.mayPanic(pos, "hashing an interface key")
			} else {
				_, isTup := resType.(*types.Tuple)
				if !isTup {
					f.madeZero(m.Elem(), pos)
					f.checkZeroInvariants(m.Elem(), pos)
				} else if evTupleElem0Used(bs.eg, ev.Result, resType) {
					f.madeZero(m.Elem(), pos)
					f.checkZeroInvariants(m.Elem(), pos)
				}
			}
		}
		if mapTerm != "" {
			f.evCheckTetherAccess(mapLabel, mapTerm, pos, false)
		}
		if resType != nil {
			if tup, ok := resType.(*types.Tuple); ok && tup.Len() == 2 {
				valT := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
				okT := f.evFresh(bs.eg.fn, ev.Result, 1, "ok")
				f.recordKind(valT, tup.At(0).Type())
				f.learnTypeBounds(valT, tup.At(0).Type())
				f.learnPureDefs(tup.At(0).Type(), valT, pos)
				f.evSetTuple(bs, ev.Result, []term{valT, okT})
				if mapTy := f.evValType(bs, mapID); mapTy != nil {
					f.giveMapInvariants(typeKey(mapTy), keyTerm, valT, []Atom{eq(okT, "true")}, pos)
				}
				for _, th := range f.fieldMapTethers(mapTerm) {
					f.giveFieldMapInvariants(th.field, th.owner, keyTerm, valT, []Atom{eq(okT, "true")}, pos)
				}
				bs.eg.mapLoads[ev.Result] = evMapMeta{
					mapVal:  mapID,
					keyVal:  keyID,
					mapTerm: mapTerm,
					mapKey:  typeKey(f.evValType(bs, mapID)),
					keyTerm: keyTerm,
					valTerm: valT,
				}
				if evTupleElem0Used(bs.eg, ev.Result, resType) {
					elTy := tup.At(0).Type()
					if nc := f.hasNoCopy(elTy); nc != nil {
						f.report(pos, "a %s must never be copied", f.checker.str(nc))
					}
					f.copiedDefs(pos, elTy)
					f.copiedConfined(pos, elTy)
				}
				return
			}
		}
		valT := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
		f.recordKind(valT, resType)
		f.learnTypeBounds(valT, resType)
		f.learnPureDefs(resType, valT, pos)
		if resType != nil {
			if nc := f.hasNoCopy(resType); nc != nil {
				f.report(pos, "a %s must never be copied", f.checker.str(nc))
			}
			f.copiedDefs(pos, resType)
			f.copiedConfined(pos, resType)
		}
		f.evSetVal(bs, ev.Result, valT)
		return
	}

	// LoadMem
	addrID := ev.OpByRole(events.RoleAddr)
	meta, hasMeta := f.evAddrMetaOf(bs, addrID)
	addrTerm := f.evValTerm(bs, addrID)

	// Case 1: local variable or freevar slot.
	if tv := bs.eg.slotVar[addrID]; tv != nil {
		if lc := f.localFnContract(tv); lc != nil && !evUsedOnlyAsCallOrFnArg(bs.eg, ev.Result) {
			if why := f.refines(lc, nil); why != "" {
				f.report(pos, "%s can't be used as a plain function value: it %s", tv.Name(), why)
			}
		}
		var t term
		if f.clean(tv) {
			t = f.variable(tv)
		} else {
			t = f.evFresh(bs.eg.fn, ev.Result, 0, tv.Name())
			f.recordKind(t, tv.Type())
			f.learnTypeBounds(t, tv.Type())
			f.learnPureDefs(tv.Type(), t, pos)
			if len(f.varInvariants[tv]) > 0 {
				f.giveVarInvariants(tv, t, pos)
			}
			f.giveStructInvariants(tv.Type(), t, pos)
		}
		if f.st.env[tv] != "" {
			f.propagateTethers(t, f.st.env[tv])
			f.propagateFresh(t, f.st.env[tv])
		}
		if ev.Flags&events.FlagWhole != 0 && resType != nil {
			if nc := f.hasNoCopy(resType); nc != nil {
				f.report(pos, "a %s must never be copied", f.checker.str(nc))
			}
			f.copiedDefs(pos, resType)
			f.copiedConfined(pos, resType)
		}
		f.evSetVal(bs, ev.Result, t)
		return
	}
	if _, isRet := bs.eg.retSlots[addrID]; isRet || bs.eg.synthSlots[addrID] || (hasMeta && meta.kind == evAddrSynthetic) {
		if sv := bs.eg.synthVar[addrID]; sv != nil {
			if t := f.st.env[sv]; t != "" {
				f.evSetVal(bs, ev.Result, t)
				return
			}
		}
		id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
		f.evSetVal(bs, ev.Result, id)
		return
	}

	// Case 2: AddrField read (`x.f`).
	if hasMeta && meta.kind == evAddrField {
		label := meta.label
		if label == "" {
			label = ev.Source
		}
		if label == "" {
			label = f.evValLabel(bs, addrID)
		}
		var valTerm term
		if !meta.isCompLit {
			// Walk ancestor AddrField chain so intermediate struct and field invariants fire
			// (e.g. `h.latest.Decided` or `resps[0].DepReply.First`).
			var chain []evAddrMeta
			var idxAnc *evAddrMeta
			cur := meta.baseVal
			for depth := 0; depth < 8 && cur != 0; depth++ {
				pm, ok := f.evAddrMetaOf(bs, cur)
				if !ok || pm.isCompLit {
					break
				}
				if pm.kind == evAddrField {
					chain = append(chain, pm)
					cur = pm.baseVal
					continue
				}
				if pm.kind == evAddrIndex {
					pmCopy := pm
					idxAnc = &pmCopy
					break
				}
				break
			}
			var ancTerm term
			if idxAnc != nil {
				baseTy := f.evValType(bs, idxAnc.baseVal)
				elemThs := f.fieldElemTethers(idxAnc.owner)
				if (baseTy != nil && f.hasElemInvariants(baseTy)) || len(elemThs) > 0 {
					ancTerm = f.evFresh(bs.eg.fn, ev.Result, 1+len(chain), idxAnc.idxLabel)
					f.recordKind(ancTerm, idxAnc.elemType)
					f.learnPureDefs(idxAnc.elemType, ancTerm, pos)
					if baseTy != nil && f.hasElemInvariants(baseTy) {
						f.giveElemInvariants(typeKey(baseTy), ancTerm, pos)
					}
					for _, th := range elemThs {
						f.giveFieldElemInvariants(th.field, th.owner, ancTerm, pos)
					}
					f.giveStructInvariants(idxAnc.elemType, ancTerm, pos)
				}
			}
			for i := len(chain) - 1; i >= 0; i-- {
				pm := chain[i]
				if pm.baseKey != "" && pm.owner != "" && len(f.structInvariants[pm.baseKey]) > 0 {
					f.giveInvariants(f.structInvariants[pm.baseKey], pm.owner, pos)
					if ancTerm == "" && pm.field != nil {
						ancTerm = pm.owner + "." + pm.field.Name()
						f.recordKind(ancTerm, pm.field.Type())
					}
				}
				if pm.fieldKey != "" && pm.field != nil && len(f.invariants[pm.fieldKey]) > 0 {
					if ancTerm == "" {
						if !pm.behindPtr && pm.owner != "" {
							ancTerm = pm.owner + "." + pm.field.Name()
						} else {
							ancTerm = f.evFresh(bs.eg.fn, ev.Result, 1+i, pm.label)
						}
					} else {
						ancTerm = ancTerm + "." + pm.field.Name()
					}
					f.recordKind(ancTerm, pm.field.Type())
					f.giveFieldInvariants(pm.fieldKey, ancTerm, pos)
				} else if ancTerm != "" && pm.field != nil && (pm.baseKey == "" || len(f.structInvariants[pm.baseKey]) == 0) {
					ancTerm = ancTerm + "." + pm.field.Name()
					f.recordKind(ancTerm, pm.field.Type())
				}
			}
			if ancTerm != "" && meta.field != nil {
				valTerm = ancTerm + "." + meta.field.Name()
			}
			if meta.baseKey != "" && meta.owner != "" && len(f.structInvariants[meta.baseKey]) > 0 {
				f.giveInvariants(f.structInvariants[meta.baseKey], meta.owner, pos)
			}
			if meta.baseKey != "" && !f.consts[meta.fieldKey] && (meta.behindPtr || !f.owned[meta.baseKey]) {
				f.evAccessKey(label, meta.owner, meta.baseKey, pos, false)
			}
			if meta.fieldKey != "" {
				f.evAccessKey(label, meta.owner, meta.fieldKey, pos, false)
				if resType != nil && (isPtr(resType) || types.IsInterface(resType)) && len(f.defsOf(meta.fieldKey)) > 0 {
					if !evUsedOnlyAsDefCallRecv(bs.eg.fn, bs.eg.uses, ev.Result) {
						f.report(pos, "reading %s would let its rules be used through another name", label)
					}
				}
			}
			constLeaf := meta.fieldKey != "" && f.isImmutableConst(meta.fieldKey) && meta.baseKey != "" && !strings.Contains(meta.baseKey, "$")
			f.evCheckAncestorAccess(bs, meta.baseVal, pos, false, constLeaf)
			if meta.owner != "" && meta.behindPtr {
				f.evCheckTetherAccess(label, meta.owner, pos, false)
			}
			if ev.Flags&events.FlagWhole != 0 && resType != nil && !isPtr(resType) {
				if rk := typeKey(resType); rk != "" && f.opKey(rk, "read") != nil {
					ft := addrTerm
					if meta.owner != "" && meta.field != nil {
						ft = meta.owner + "." + meta.field.Name()
					}
					f.evAccessKey(label, ft, rk, pos, false)
				}
			}
		}
		if valTerm == "" {
			if meta.owner != "" && meta.field != nil && (f.consts[meta.fieldKey] || !meta.behindPtr || len(f.defsOf(meta.fieldKey)) > 0) {
				valTerm = meta.owner + "." + meta.field.Name()
			} else {
				valTerm = f.evFresh(bs.eg.fn, ev.Result, 0, label)
			}
		}
		bs.eg.fieldOf[ev.Result] = meta
		f.recordKind(valTerm, resType)
		f.learnTypeBounds(valTerm, resType)
		f.learnPureDefs(resType, valTerm, pos)
		if meta.fieldKey != "" {
			f.giveFieldInvariants(meta.fieldKey, valTerm, pos)
			if f.hasFieldCollInvariants(meta.fieldKey) {
				f.addTether(valTerm, tether{tok: tok{name: fieldInvTok}, field: meta.fieldKey, owner: meta.owner})
			}
			if f.confined[meta.fieldKey] {
				if ths := f.fieldTethers(meta.baseKey, meta.fieldKey, meta.owner); len(ths) > 0 {
					f.addTethers(valTerm, ths)
				}
			}
		}
		if !meta.isCompLit && len(meta.tethers) > 0 && resType != nil && typeContainsConfineable(resType) {
			f.addTethers(valTerm, meta.tethers)
		}
		f.giveStructInvariants(resType, valTerm, pos)
		if ev.Flags&events.FlagWhole != 0 && resType != nil {
			// Dead array load emitted by go/ssa for `for i := range x.arr` doesn't copy the array.
			deadArrLoad := false
			if len(bs.eg.uses[ev.Result]) == 0 {
				if _, isArr := under(resType).(*types.Array); isArr {
					deadArrLoad = true
				}
			}
			if !deadArrLoad {
				if !meta.isCompLit && meta.structKey != "" && meta.structKey != typeKey(resType) && f.special[meta.structKey] {
					f.report(pos, "can't copy annotated anonymous struct %s by value", label)
				}
				if nc := f.hasNoCopy(resType); nc != nil {
					f.report(pos, "a %s must never be copied", f.checker.str(nc))
				}
				f.copiedDefs(pos, resType)
				f.copiedConfined(pos, resType)
			}
		}
		f.evSetVal(bs, ev.Result, valTerm)
		return
	}

	// Case 3: AddrIndex read (`s[i]` / `a[i]`).
	if hasMeta && meta.kind == evAddrIndex {
		tetherLabel := meta.label
		if tetherLabel == "" {
			tetherLabel = f.evValLabel(bs, meta.baseVal)
		}
		label := ev.Source
		if label == "" {
			label = tetherLabel
		}
		if meta.owner != "" {
			f.evCheckTetherAccess(tetherLabel, meta.owner, pos, false)
		}
		valTerm := f.evFresh(bs.eg.fn, ev.Result, 0, label)
		f.recordKind(valTerm, resType)
		f.learnTypeBounds(valTerm, resType)
		f.learnPureDefs(resType, valTerm, pos)
		if baseTy := f.evValType(bs, meta.baseVal); baseTy != nil {
			f.giveElemInvariants(typeKey(baseTy), valTerm, pos)
		}
		for _, th := range f.fieldElemTethers(meta.owner) {
			f.giveFieldElemInvariants(th.field, th.owner, valTerm, pos)
		}
		f.giveStructInvariants(resType, valTerm, pos)
		if ev.Flags&events.FlagWhole != 0 && resType != nil {
			if nc := f.hasNoCopy(resType); nc != nil {
				f.report(pos, "a %s must never be copied", f.checker.str(nc))
			}
			f.copiedDefs(pos, resType)
			f.copiedConfined(pos, resType)
		}
		f.evSetVal(bs, ev.Result, valTerm)
		return
	}

	// Case 4: Composite literal load (`T{...}` value).
	if hasMeta && meta.kind == evAddrCompLit {
		if resType != nil && meta.owner != "" {
			f.termTypes[meta.owner] = resType
		}
		f.evSetVal(bs, ev.Result, meta.owner)
		return
	}

	// Case 5: Package global variable read.
	if av := bs.eg.fn.ValOf(addrID); av != nil && av.Kind == events.ValGlobal {
		valTerm := f.evFresh(bs.eg.fn, ev.Result, 0, av.Name)
		f.recordKind(valTerm, resType)
		f.learnTypeBounds(valTerm, resType)
		f.learnPureDefs(resType, valTerm, pos)
		if tv, ok := av.Obj.(*types.Var); ok && tv != nil {
			f.giveVarInvariants(tv, valTerm, pos)
		}
		f.giveStructInvariants(resType, valTerm, pos)
		f.evSetVal(bs, ev.Result, valTerm)
		return
	}

	// Case 6: General pointer dereference `*p`.
	label := f.evValLabel(bs, addrID)
	f.evDeref(label, addrTerm, pos)
	if resType != nil {
		f.evAccessKey(label, addrTerm, typeKey(resType), pos, false)
	}
	if addrTerm != "" {
		f.evCheckTetherAccess(label, addrTerm, pos, false)
	}
	valName := ev.Source
	if valName == "" && label != "" && label != "this value" {
		valName = label
	}
	valTerm := f.evFresh(bs.eg.fn, ev.Result, 0, valName)
	f.recordKind(valTerm, resType)
	f.learnTypeBounds(valTerm, resType)
	f.learnPureDefs(resType, valTerm, pos)
	f.giveStructInvariants(resType, valTerm, pos)
	if ev.Flags&events.FlagWhole != 0 && resType != nil {
		if nc := f.hasNoCopy(resType); nc != nil {
			f.report(pos, "a %s must never be copied", f.checker.str(nc))
		}
		f.copiedDefs(pos, resType)
		f.copiedConfined(pos, resType)
	}
	f.evSetVal(bs, ev.Result, valTerm)
}

func (f *fn) evStore(bs *evBlockState, ei int, ev events.Event) {
	pos := f.evEventPos(bs, ev)

	if ev.Sub == events.StoreMap {
		mapID := ev.OpByRole(events.RoleBase)
		keyID := ev.OpByRole(events.RoleKey)
		valID := ev.OpByRole(events.RoleValue)
		mapTerm := f.evValTerm(bs, mapID)
		keyTerm := f.evValTerm(bs, keyID)
		valTerm := f.evValTerm(bs, valID)
		mapLabel := f.evValLabel(bs, mapID)
		if mapTy := f.evValType(bs, mapID); mapTy != nil {
			if m, ok := under(mapTy).(*types.Map); !ok || !hashable(m.Key()) {
				f.mayPanic(pos, "hashing an interface key")
			}
		}
		if mapTerm == "" || !f.st.entails(ne(mapTerm, "nil")) {
			f.mayPanic(pos, "storing into nil map "+mapLabel)
		}
		if mapTerm != "" {
			if mapTerm != "nil" && !f.st.entails(eq(mapTerm, "nil")) {
				f.learn(ne(mapTerm, "nil"))
			}
			f.evCheckTetherAccess(mapLabel, mapTerm, pos, true)
		}
		if keyTerm != "" {
			f.checkTetherEscape("storing "+f.evValLabel(bs, keyID)+" as a map key", keyTerm, pos)
		}
		if valTerm != "" {
			f.checkTetherEscape("storing "+f.evValLabel(bs, valID)+" in a map", valTerm, pos)
		}
		if mapTy := f.evValType(bs, mapID); mapTy != nil {
			invLabel := mapLabel
			if strings.Contains(invLabel, "{") || invLabel == "" || invLabel == "this value" {
				invLabel = f.checker.str(mapTy)
			} else {
				keyLabel := f.evValLabel(bs, keyID)
				if keyLabel != "" && keyLabel != "this value" {
					invLabel = fmt.Sprintf("%s[%s]", mapLabel, keyLabel)
				}
			}
			f.checkMapInvariants(typeKey(mapTy), keyTerm, valTerm, pos, invLabel)
			for _, th := range f.fieldMapTethers(mapTerm) {
				f.checkFieldMapInvariants(th.field, th.owner, keyTerm, valTerm, pos, invLabel)
			}
		}
		if fm, _, ok := f.freshCollOf(mapTerm); ok {
			if fm.kind == "makeMap" {
				fm.keys = append(fm.keys, keyTerm)
				fm.elems = append(fm.elems, valTerm)
			} else {
				fm.tainted = true
			}
		}
		if valTy := f.evValType(bs, valID); valTy != nil {
			if nc := f.hasNoCopy(valTy); nc != nil {
				f.report(pos, "a %s must never be copied", f.checker.str(nc))
			}
			f.copiedDefs(pos, valTy)
			f.copiedConfined(pos, valTy)
		}
		return
	}

	// StoreMem
	addrID := ev.OpByRole(events.RoleAddr)
	valID := ev.OpByRole(events.RoleValue)
	valTerm := f.evValTerm(bs, valID)
	valType := f.evValType(bs, valID)
	meta, hasMeta := f.evAddrMetaOf(bs, addrID)
	addrTerm := f.evValTerm(bs, addrID)

	// Skip entry-block parameter-to-slot copy store.
	if bs.blk.Index == 0 {
		if vv := bs.eg.fn.ValOf(valID); vv != nil && vv.Kind == events.ValParam {
			return
		}
	}

	// Case 1: local variable slot store (`v = val`).
	if tv := bs.eg.slotVar[addrID]; tv != nil {
		invOK := true
		if len(f.varInvariants[tv]) > 0 {
			invOK = f.checkVarInvariants(tv, valTerm, pos)
		}
		if !f.clean(tv) {
			f.checkTetherEscape("storing into "+tv.Name(), valTerm, pos)
			if ev.Flags&events.FlagWhole != 0 && valType != nil && ev.Pos != tv.Pos() {
				if ct := f.hasConst(valType); ct != nil {
					f.report(pos, "overwriting a whole %s would change its const fields", f.checker.str(ct))
				}
			}
		} else {
			if !invOK {
				valTerm = f.evFresh(bs.eg.fn, ev.Result, 1, tv.Name())
			} else if valTerm == "" {
				valTerm = f.evFresh(bs.eg.fn, ev.Result, 0, tv.Name())
			}
			if f.names[valTerm] == "" {
				f.names[valTerm] = tv.Name()
			}
			f.st.env[tv] = valTerm
		}
		if valTerm != "" {
			f.recordKind(valTerm, tv.Type())
			f.learnTypeBounds(valTerm, tv.Type())
		}
		return
	}
	if _, isRet := bs.eg.retSlots[addrID]; isRet || bs.eg.synthSlots[addrID] || (hasMeta && meta.kind == evAddrSynthetic) {
		if !isRet && valTerm != "" && f.names[valTerm] == "" {
			if av := bs.eg.fn.ValOf(addrID); av != nil && av.Name != "" && !strings.HasPrefix(av.Name, "t") && !strings.HasPrefix(av.Name, "range") {
				f.names[valTerm] = av.Name
			}
		}
		if sv := bs.eg.synthVar[addrID]; sv != nil && valTerm != "" {
			f.st.env[sv] = valTerm
		}
		bs.terms[addrID] = valTerm
		return
	}

	// Case 2: AddrField store (`x.f = val`).
	if hasMeta && meta.kind == evAddrField {
		label := meta.label
		if label == "" {
			label = ev.Source
		}
		if label == "" && meta.field != nil {
			label = meta.field.Name()
		}
		if ev.Flags&events.FlagInit != 0 || meta.isCompLit {
			// Composite literal field initialization.
			if ev.Flags&events.FlagWhole != 0 && meta.structKey != "" && valType != nil && meta.structKey != typeKey(valType) && f.special[meta.structKey] {
				if !evValFromCompLit(bs.eg, valID) {
					fname := label
					if meta.field != nil {
						fname = meta.field.Name()
					}
					f.report(pos, "can't initialize annotated anonymous struct field %s from a value", fname)
				}
			}
			invOK := true
			deferCollCheck := false
			if meta.fieldKey != "" {
				invOK = f.checkFieldInvariants(meta.fieldKey, valTerm, pos, label)
				if f.hasFieldCollInvariants(meta.fieldKey) {
					if bs.eg.compLits[meta.baseVal] {
						deferCollCheck = true
					} else {
						var ft types.Type
						if meta.field != nil {
							ft = meta.field.Type()
						}
						f.checkFieldCollStore(label, meta.fieldKey, meta.owner, valTerm, ft, f.confined[meta.fieldKey], pos)
					}
				}
				if !deferCollCheck {
					if f.confined[meta.fieldKey] {
						f.checkConfinedStore(label, meta.fieldKey, meta.baseKey, meta.owner, valTerm, nil, pos)
					} else if len(f.defsOf(meta.fieldKey)) > 0 {
						f.checkDefPtrStore(label, meta.fieldKey, valTerm, nil, pos)
					} else if !f.hasFieldCollInvariants(meta.fieldKey) && valTerm != "" && meta.field != nil {
						f.checkTetherEscape("storing "+f.evValLabel(bs, valID)+" in "+meta.field.Name(), valTerm, pos)
					}
				}
			} else if valTerm != "" && meta.field != nil {
				f.checkTetherEscape("storing "+f.evValLabel(bs, valID)+" in "+meta.field.Name(), valTerm, pos)
			}
			if invOK && meta.owner != "" && meta.field != nil && valTerm != "" && len(f.defsOf(meta.fieldKey)) == 0 {
				f.learn(eq(meta.owner+"."+meta.field.Name(), valTerm))
			}
			if compID := bs.eg.lastInitStore[evLoc{bs.blk.Index, ei}]; compID != 0 {
				if cm, ok := f.evAddrMetaOf(bs, compID); ok {
					if ct := f.evValType(bs, compID); ct != nil {
						if p, ok := under(ct).(*types.Pointer); ok {
							ct = p.Elem()
						}
						f.learnPureDefs(ct, cm.owner, pos)
						if st, ok := under(ct).(*types.Struct); ok && cm.structKey != "" && (cm.structKey == typeKey(ct) || typeKey(ct) == "") {
							for fd := range st.Fields() {
								fk := fieldKeyOf(cm.structKey, fd)
								if f.hasFieldCollInvariants(fk) {
									ft := cm.owner + "." + fd.Name()
									f.checkFieldCollStore(fd.Name(), fk, cm.owner, ft, fd.Type(), f.confined[fk], pos)
									if f.confined[fk] {
										f.checkConfinedStore(fd.Name(), fk, cm.structKey, cm.owner, ft, nil, pos)
									}
								}
							}
							f.checkStructInvariants(cm.structKey, cm.owner, pos, f.checker.str(ct))
							f.fillKey(cm.structKey, st, cm.owner, pos, true)
						}
					}
				}
			}
			return
		}
		if meta.fieldKey != "" && f.consts[meta.fieldKey] && !f.assumedConsts[meta.fieldKey] {
			f.report(pos, "%s is const, so it can only be set when the struct is built", label)
			return
		}
		if meta.constField != "" {
			f.report(pos, "%s is part of the const field %s, so it can't be modified", label, meta.constField)
			return
		}
		if meta.invKind != "" && meta.invDepth > 0 {
			art := "an"
			f.report(pos, "can't modify a field of %s directly because %s has %s %s; assign %s as a whole", label, meta.invName, art, meta.invKind, meta.invName)
		}
		if meta.baseKey != "" {
			f.evAccessKey(label, meta.owner, meta.baseKey, pos, true)
		}
		if meta.fieldKey != "" {
			f.evAccessKey(label, meta.owner, meta.fieldKey, pos, true)
			f.checkFieldInvariants(meta.fieldKey, valTerm, pos, label)
			if f.hasFieldCollInvariants(meta.fieldKey) {
				var ft types.Type
				if meta.field != nil {
					ft = meta.field.Type()
				}
				f.checkFieldCollStore(label, meta.fieldKey, meta.owner, valTerm, ft, f.confined[meta.fieldKey], pos)
			}
			if f.confined[meta.fieldKey] {
				f.checkConfinedStore(label, meta.fieldKey, meta.baseKey, meta.owner, valTerm, nil, pos)
			} else if !f.hasFieldCollInvariants(meta.fieldKey) && valTerm != "" {
				f.checkTetherEscape("storing into "+label, valTerm, pos)
			}
			if len(f.defsOf(meta.fieldKey)) > 0 {
				f.checkDefPtrStore(label, meta.fieldKey, valTerm, nil, pos)
			}
		} else if valTerm != "" {
			f.checkTetherEscape("storing into "+label, valTerm, pos)
		}
		f.evCheckAncestorAccess(bs, meta.baseVal, pos, true, false)
		if meta.owner != "" && meta.behindPtr {
			f.evCheckTetherAccess(label, meta.owner, pos, true)
		}
		cleanLocal := f.evRootCleanLocalVar(bs, meta.baseVal)
		if cleanLocal != nil {
			oldTerm := f.st.env[cleanLocal]
			delete(f.st.env, cleanLocal)
			nt := f.evFresh(bs.eg.fn, ev.Result, 40+ei, cleanLocal.Name())
			f.st.env[cleanLocal] = nt
			f.propagateTethers(nt, oldTerm)
			if oldTerm != "" && bs.eg.slotVar[meta.baseVal] == cleanLocal {
				if st, ok := cleanLocal.Type().Underlying().(*types.Struct); ok {
					tk := typeKey(cleanLocal.Type())
					for fd := range st.Fields() {
						if fd != meta.field && f.consts[fieldKeyOf(tk, fd)] {
							f.learn(eq(nt+"."+fd.Name(), oldTerm+"."+fd.Name()))
						}
					}
				}
			}
		}
		if ev.Flags&events.FlagWhole != 0 && valType != nil {
			if cleanLocal == nil {
				if ct := f.hasConst(valType); ct != nil {
					f.report(pos, "overwriting a whole %s would change its const fields", f.checker.str(ct))
				}
			}
			if nc := f.hasNoCopy(valType); nc != nil {
				f.report(pos, "a %s must never be copied", f.checker.str(nc))
			}
			f.copiedDefs(pos, valType)
			f.copiedConfined(pos, valType)
		}
		return
	}

	// Case 3: AddrIndex store (`s[i] = val`).
	if hasMeta && meta.kind == evAddrIndex {
		if meta.isCompLit {
			if valTerm != "" {
				f.checkTetherEscape("storing "+f.evValLabel(bs, valID)+" in a composite literal", valTerm, pos)
			}
			if meta.sliceLitT != nil && f.hasElemInvariants(meta.sliceLitT) {
				f.checkElemInvariants(typeKey(meta.sliceLitT), valTerm, pos, f.checker.str(meta.sliceLitT))
			}
			if fm, _, ok := f.freshCollOf(meta.owner); ok && fm.kind == "sliceLit" {
				fm.elems = append(fm.elems, valTerm)
			}
			return
		}
		label := meta.idxLabel
		if label == "" {
			label = ev.Source
		}
		if label == "" {
			label = f.evValLabel(bs, addrID)
		}
		if meta.constField != "" {
			f.report(pos, "%s is part of the const field %s, so it can't be modified", label, meta.constField)
			return
		}
		if meta.invKind != "" && meta.invDepth > 0 {
			f.report(pos, "can't modify an element of %s directly because %s has an %s; assign %s as a whole", meta.label, meta.invName, meta.invKind, meta.invName)
		}
		f.evCheckAncestorAccess(bs, meta.baseVal, pos, true, false)
		if meta.owner != "" {
			f.evCheckTetherAccess(meta.label, meta.owner, pos, true)
		}
		if valTerm != "" {
			f.checkTetherEscape("storing into "+label, valTerm, pos)
		}
		if baseTy := f.evValType(bs, meta.baseVal); baseTy != nil {
			f.checkElemInvariants(typeKey(baseTy), valTerm, pos, label)
		}
		for _, th := range f.fieldElemTethers(meta.owner) {
			f.checkFieldElemInvariants(th.field, th.owner, valTerm, pos, label)
		}
		if fm, _, ok := f.freshCollOf(meta.owner); ok {
			if fm.kind == "sliceLit" || fm.kind == "makeSlice" {
				fm.elems = append(fm.elems, valTerm)
			} else {
				fm.tainted = true
			}
		}
		cleanLocal := f.evRootCleanLocalVar(bs, meta.baseVal)
		if cleanLocal != nil {
			oldTerm := f.st.env[cleanLocal]
			delete(f.st.env, cleanLocal)
			nt := f.evFresh(bs.eg.fn, ev.Result, 40+ei, cleanLocal.Name())
			f.st.env[cleanLocal] = nt
			f.propagateTethers(nt, oldTerm)
		}
		if ev.Flags&events.FlagWhole != 0 && valType != nil {
			if cleanLocal == nil {
				if ct := f.hasConst(valType); ct != nil {
					f.report(pos, "overwriting a whole %s would change its const fields", f.checker.str(ct))
				}
			}
			if nc := f.hasNoCopy(valType); nc != nil {
				f.report(pos, "a %s must never be copied", f.checker.str(nc))
			}
			f.copiedDefs(pos, valType)
			f.copiedConfined(pos, valType)
		}
		return
	}

	// Case 3b: Direct store into an AllocCompLit slot (e.g. slice literal `[]T{...}`).
	if hasMeta && meta.kind == evAddrCompLit {
		if valTerm != "" {
			if meta.owner != "" {
				f.learn(eq(meta.owner, valTerm))
				f.propagateTethers(meta.owner, valTerm)
				f.propagateFresh(meta.owner, valTerm)
			}
			meta.owner = valTerm
			f.evSetAddrMeta(bs, addrID, meta)
		}
		return
	}

	// Case 4: Global variable store.
	if av := bs.eg.fn.ValOf(addrID); av != nil && av.Kind == events.ValGlobal {
		if valTerm != "" {
			f.checkTetherEscape("storing into "+av.Name, valTerm, pos)
		}
		if tv, ok := av.Obj.(*types.Var); ok && tv != nil {
			f.checkVarInvariants(tv, valTerm, pos)
		}
		return
	}

	// Case 5: General pointer store `*p = val`.
	label := f.evValLabel(bs, addrID)
	f.evDeref(label, addrTerm, pos)
	if valType != nil {
		f.evAccessKey(label, addrTerm, typeKey(valType), pos, true)
		if ev.Flags&events.FlagWhole != 0 {
			if ct := f.hasConst(valType); ct != nil {
				f.report(pos, "overwriting a whole %s would change its const fields", f.checker.str(ct))
			}
			if !evValFromCompLit(bs.eg, valID) {
				if nc := f.hasNoCopy(valType); nc != nil {
					f.report(pos, "a %s must never be copied", f.checker.str(nc))
				}
				f.copiedDefs(pos, valType)
				f.copiedConfined(pos, valType)
			}
		}
	}
	if addrTerm != "" {
		f.evCheckTetherAccess(label, addrTerm, pos, true)
	}
	if valTerm != "" {
		f.checkTetherEscape("storing through "+label, valTerm, pos)
	}
}

func (f *fn) evBox(bs *evBlockState, ev events.Event) {
	pos := ev.Pos
	if !pos.IsValid() {
		pos = bs.eg.fn.Pos
	}
	baseID := ev.OpByRole(events.RoleBase)
	baseTerm := f.evValTerm(bs, baseID)
	baseType := f.evValType(bs, baseID)

	if ev.Sub == events.BoxInterface && baseTerm != "" {
		f.evSetVal(bs, ev.Result, baseTerm)
		return
	}

	id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
	if baseType != nil && !types.IsInterface(baseType) && !isPtr(baseType) && !evValFromWholeLoad(bs.eg, baseID) {
		if nc := f.hasNoCopy(baseType); nc != nil {
			f.report(pos, "a %s must never be copied", f.checker.str(nc))
		}
		f.copiedDefs(pos, baseType)
		f.copiedConfined(pos, baseType)
	}
	if baseTerm != "" {
		f.propagateTethers(id, baseTerm)
		f.propagateFresh(id, baseTerm)
	}
	if ev.Sub == events.BoxConcrete {
		f.learn(ne(id, "nil"))
	} else if baseTerm != "" {
		if f.st.entails(ne(baseTerm, "nil")) {
			f.learn(ne(id, "nil"))
		} else if f.st.entails(eq(baseTerm, "nil")) {
			f.learn(eq(id, "nil"))
		}
	}
	f.evSetVal(bs, ev.Result, id)
}

func (f *fn) evAssert(bs *evBlockState, ev events.Event) {
	pos := ev.Pos
	if !pos.IsValid() {
		pos = bs.eg.fn.Pos
	}
	baseID := ev.OpByRole(events.RoleBase)
	baseTerm := f.evValTerm(bs, baseID)
	label := f.evValLabel(bs, baseID)

	if ev.Flags&events.FlagCommaOk != 0 {
		if evTupleElem0UsedOutsideOk(bs.eg, ev.Result, f.evValType(bs, ev.Result)) {
			f.madeZero(ev.Type, pos)
		}
		if ev.Type != nil && !isPtr(ev.Type) {
			if nc := f.hasNoCopy(ev.Type); nc != nil {
				f.report(pos, "a %s must never be copied", f.checker.str(nc))
			}
			f.copiedDefs(pos, ev.Type)
			f.copiedConfined(pos, ev.Type)
		}
		valT := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
		okT := f.evFresh(bs.eg.fn, ev.Result, 1, "ok")
		if baseTerm != "" {
			f.propagateTethers(valT, baseTerm)
		}
		f.recordKind(valT, ev.Type)
		f.learnTypeBounds(valT, ev.Type)
		f.learnPureDefs(ev.Type, valT, pos)
		f.evSetTuple(bs, ev.Result, []term{valT, okT})
		bs.eg.asserts[ev.Result] = evAssertMeta{
			baseVal:  baseID,
			baseTerm: baseTerm,
			toType:   ev.Type,
			valTerm:  valT,
		}
		return
	}
	from := f.evValType(bs, baseID)
	if from != nil && ev.Type != nil && types.AssignableTo(from, ev.Type) && baseTerm != "" && f.st.entails(ne(baseTerm, "nil")) {
		f.evSetVal(bs, ev.Result, baseTerm)
		return
	}
	// go/ssa emits a dead same-type Assert right before a bound interface method
	// value (`e.Error`) to represent the nil-interface evaluation check.
	if len(bs.eg.uses[ev.Result]) == 0 {
		if v := bs.eg.fn.ValOf(ev.Result); v != nil && v.DefBlock == bs.blk.Index && v.DefEvent+1 < len(bs.blk.Events) {
			nextEv := bs.blk.Events[v.DefEvent+1]
			if nextEv.Kind == events.Closure && nextEv.Func != nil && nextEv.Func.Kind == events.FuncBound &&
				len(nextEv.Ops) > 0 && nextEv.Ops[0].Val == baseID {
				mname := strings.TrimSuffix(nextEv.Func.Name, "$bound")
				f.mayPanic(pos, "evaluating method value "+label+"."+mname+" on a nil interface")
				if baseTerm != "" {
					f.learn(ne(baseTerm, "nil"))
				}
				return
			}
		}
	}
	f.mayPanic(pos, "type assertion on "+label)
	valT := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
	if baseTerm != "" {
		f.learn(ne(baseTerm, "nil"))
		f.propagateTethers(valT, baseTerm)
	}
	f.recordKind(valT, ev.Type)
	f.learnTypeBounds(valT, ev.Type)
	f.learnPureDefs(ev.Type, valT, pos)
	f.evSetVal(bs, ev.Result, valT)
}

func (f *fn) evConvert(bs *evBlockState, ev events.Event) {
	pos := f.evEventPos(bs, ev)
	baseID := ev.OpByRole(events.RoleBase)
	baseTerm := f.evValTerm(bs, baseID)
	from := f.evValType(bs, baseID)
	to := ev.Type
	if to == nil {
		to = f.evValType(bs, ev.Result)
	}

	if from != nil && to != nil {
		f.channelType(pos, from, to)
		if baseTerm != "nil" {
			if !evConvertOnlyForBuiltin(bs.eg, ev.Result) {
				f.sliceType(pos, from, to)
			}
			f.mapType(pos, from, to)
			f.structPtrType(pos, from, to, baseTerm)
			if !isPtr(from) && !evValFromWholeLoad(bs.eg, baseID) {
				if nc := f.hasNoCopy(from); nc != nil {
					f.report(pos, "a %s must never be copied", f.checker.str(nc))
				}
				f.copiedDefs(pos, from)
				f.copiedConfined(pos, from)
			}
		}
		if f.newReq(to) != nil && typeKey(from) != typeKey(to) {
			f.madeReqTop(to, baseTerm, pos)
		} else if pTo, ok := under(to).(*types.Pointer); ok && f.newReq(pTo.Elem()) != nil {
			if baseTerm != "nil" && (baseTerm == "" || !f.st.entails(eq(baseTerm, "nil"))) {
				if pFrom, ok := under(from).(*types.Pointer); !ok || typeKey(pFrom.Elem()) != typeKey(pTo.Elem()) {
					f.madeReqTop(pTo.Elem(), baseTerm, pos)
				}
			}
		}
	}

	if from != nil && to != nil {
		if _, isSl := under(from).(*types.Slice); isSl {
			var arr *types.Array
			isPtrToArr := false
			switch u := under(to).(type) {
			case *types.Array:
				arr = u
			case *types.Pointer:
				arr, isPtrToArr = under(u.Elem()).(*types.Array)
			}
			if arr != nil {
				need := constTerm(constant.MakeInt64(arr.Len()))
				inBounds := baseTerm != "" && f.st.entails(le(need, "len("+baseTerm+")", 0))
				explained := false
				if !inBounds {
					if f.discoverMinLen && arr.Len() > 0 && baseTerm != "" {
						if slot, minVal, okNeed := f.resolveNeedLen(baseTerm, arr.Len()); okNeed {
							f.recordNeedMinLen(slot, minVal)
							explained = true
						}
					}
					if !explained {
						f.mayPanic(pos, "converting a slice to an array")
					}
				}
				if baseTerm != "" {
					f.learn(le(need, "len("+baseTerm+")", 0))
				}
				if isPtrToArr && arr.Len() > 0 {
					id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
					if inBounds || explained {
						f.learn(ne(id, "nil"))
					}
					if baseTerm != "" {
						f.propagateTethers(id, baseTerm)
						f.propagateFresh(id, baseTerm)
					}
					f.evSetVal(bs, ev.Result, id)
					return
				}
			}
		}
	}

	// Preserve term for named/identical type conversions, or create fresh for repr conversions.
	if ev.Sub == events.ConvName {
		if baseTerm != "" {
			f.checkConvertedInvariants(to, baseTerm, pos)
			f.evSetVal(bs, ev.Result, baseTerm)
			return
		}
	}

	id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
	f.recordKind(id, to)
	f.learnTypeBounds(id, to)
	f.learnPureDefs(to, id, pos)

	if from != nil && to != nil {
		// []byte(s) and string(b) preserve length.
		if isStringType(to) && isByteOrRuneSlice(from) {
			if baseTerm != "" {
				f.evCheckTetherAccess(f.evValLabel(bs, baseID), baseTerm, pos, false)
			}
			if isByteSlice(from) && baseTerm != "" {
				f.learn(eq("len("+id+")", "len("+baseTerm+")"))
			}
		} else if isByteOrRuneSlice(to) && isStringType(from) {
			f.markFresh(id)
			if isByteSlice(to) && baseTerm != "" {
				f.learn(eq("len("+id+")", "len("+baseTerm+")"))
			}
		} else if toB, ok := under(to).(*types.Basic); ok && toB.Kind() == types.UnsafePointer {
			if baseTerm != "" {
				f.escapeFresh(baseTerm)
				if isPtr(from) && f.st.entails(ne(baseTerm, "nil")) {
					f.learn(ne(id, "nil"))
				}
				f.propagateTethers(id, baseTerm)
			}
		} else if fromB, ok := under(from).(*types.Basic); ok && fromB.Kind() == types.UnsafePointer {
			if baseTerm != "" {
				if isPtr(to) && f.st.entails(ne(baseTerm, "nil")) {
					f.learn(ne(id, "nil"))
				}
				f.propagateTethers(id, baseTerm)
			}
		} else if isPtr(to) && isPtr(from) && baseTerm != "" {
			f.propagateTethers(id, baseTerm)
			f.propagateFresh(id, baseTerm)
			if f.st.entails(ne(baseTerm, "nil")) {
				f.learn(ne(id, "nil"))
			}
		} else if fb, ok1 := under(from).(*types.Basic); ok1 && fb.Info()&types.IsInteger != 0 {
			if tb, ok2 := under(to).(*types.Basic); ok2 && tb.Info()&types.IsInteger != 0 {
				if baseTerm != "" {
					if n, ok := intConst(baseTerm); ok {
						if lo, hi, hasLo, hasHi := typeIntBounds(to); (!hasLo || n >= lo) && (!hasHi || n <= hi) {
							if intFits(fb.Kind(), tb.Kind(), n >= 0) {
								f.evSetVal(bs, ev.Result, intTerm(n))
								return
							}
						}
					}
					if intFits(fb.Kind(), tb.Kind(), f.st.entails(le(zero, baseTerm, 0))) {
						f.learn(eq(id, baseTerm))
					} else {
						fLo, fHi, fHasLo, fHasHi := typeIntBounds(from)
						if (fHasLo || fHasHi) && intFits(fb.Kind(), tb.Kind(), fHasLo && fLo >= 0) {
							if fHasLo {
								f.learn(le(intTerm(fLo), id, 0))
							}
							if fHasHi {
								f.learn(le(id, intTerm(fHi), 0))
							}
						}
					}
				}
			}
		}
	}
	f.checkConvertedInvariants(to, id, pos)
	f.evSetVal(bs, ev.Result, id)
}

func isIntType(t types.Type) bool {
	if t == nil {
		return false
	}
	b, ok := under(t).(*types.Basic)
	return ok && b.Info()&types.IsInteger != 0
}

func intTypeRange(t types.Type) (lo, hi int64, ok bool) {
	b, okB := under(t).(*types.Basic)
	if !okB {
		return 0, 0, false
	}
	switch b.Kind() {
	case types.Int8:
		return -128, 127, true
	case types.Int16:
		return -32768, 32767, true
	case types.Int32:
		return -2147483648, 2147483647, true
	case types.Uint8:
		return 0, 255, true
	case types.Uint16:
		return 0, 65535, true
	case types.Uint32:
		return 0, 4294967295, true
	}
	return 0, 0, false
}

func (f *fn) evClosure(bs *evBlockState, ev events.Event) {
	pos := ev.Pos
	if !pos.IsValid() {
		pos = bs.eg.fn.Pos
	}
	id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
	f.learn(ne(id, "nil"))
	if ev.Func != nil {
		switch ev.Func.Kind {
		case events.FuncDeclared, events.FuncInstance:
			fn := evCallFunc(ev)
			if fn != nil {
				if !bs.eg.fnArgVals[ev.Result] {
					f.funcValue(fn, pos)
				}
				f.evCheckZeroTypeParams(ev, fn, pos)
				if !f.recovers[funcKey(fn)] {
					f.st.toks[mkTok(noRecoverTok, []term{id})] = hold{}
				}
			}
		case events.FuncBound:
			target := ev.Func.Target
			if target != nil {
				if !bs.eg.fnArgVals[ev.Result] {
					f.funcValue(target, pos)
				}
				if !types.IsInterface(recvType(target)) && !f.recovers[funcKey(target)] {
					f.st.toks[mkTok(noRecoverTok, []term{id})] = hold{}
				}
			}
			if len(ev.Ops) > 0 {
				recvID := ev.Ops[0].Val
				recvTerm := f.evValTerm(bs, recvID)
				recvTy := f.evValType(bs, recvID)
				if recvTy != nil {
					if _, isTP := recvTy.(*types.TypeParam); isTP || types.IsInterface(recvTy) {
						if recvTerm == "" || !f.st.entails(ne(recvTerm, "nil")) {
							f.mayPanic(pos, f.evValLabel(bs, recvID)+" being nil")
						}
					}
				}
				if recvTerm != "" {
					// Check if bound receiver is a tethered value (or covered memory).
					if len(f.st.tethersOf(recvTerm)) > 0 {
						if !f.evBoundMethodOnlyNonEscapingArg(bs, ev.Result) {
							mname := strings.TrimSuffix(ev.Func.Name, "$bound")
							if rl := f.evValLabel(bs, recvID); rl != "" && rl != "this value" {
								mname = rl + "." + mname
							}
							f.checkTetherEscape("method value "+mname, recvTerm, pos)
						} else {
							var ct *Contract
							if target != nil {
								ct = f.checker.contract(target)
							}
							write := !(f.checker.funcNever(target, ct, -1, "write") && f.checker.funcNoEscape(target, ct, -1))
							f.evCheckTetherAccess(f.evValLabel(bs, recvID), recvTerm, pos, write)
						}
					}
					// Check lock field method value (`s.mu.Lock` / `s.mu.Unlock`) and const field method value (`s.mu.csub.set`).
					if meta, ok := f.evAddrMetaOf(bs, recvID); ok && !meta.isCompLit {
						var ct *Contract
						if target != nil {
							ct = f.checker.contract(target)
						}
						mut := !(f.checker.funcNoEscape(target, ct, -1) && f.checker.funcNever(target, ct, -1, "write"))
						if mut && meta.fieldKey != "" && len(f.defsOf(meta.fieldKey)) > 0 {
							mname := strings.TrimSuffix(ev.Func.Name, "$bound")
							if meta.label != "" {
								mname = meta.label + "." + mname
							}
							f.report(pos, "taking method value %s would let its rules be used through another name", mname)
						} else if mut && meta.constField != "" {
							mname := strings.TrimSuffix(ev.Func.Name, "$bound")
							if meta.label != "" {
								mname = meta.label + "." + mname
							}
							f.report(pos, "method value %s could change the const field %s", mname, meta.constField)
						}
					}
				}
			}
		case events.FuncThunk, events.FuncWrapper:
			if ev.Func.Target != nil {
				if !bs.eg.fnArgVals[ev.Result] {
					f.funcValue(ev.Func.Target, pos)
				}
				if !types.IsInterface(recvType(ev.Func.Target)) && !f.recovers[funcKey(ev.Func.Target)] {
					f.st.toks[mkTok(noRecoverTok, []term{id})] = hold{}
				}
			}
		case events.FuncLiteral:
			anon := ev.Func.Anon
			if anon != nil {
				if !evHasRecoverBuiltin(anon) {
					f.st.toks[mkTok(noRecoverTok, []term{id})] = hold{}
				}
				// Check whether this closure is NOT inlined and NOT immediately called by `go`.
				inlined := bs.eg.inlined[anon]
				fnArg := bs.eg.fnArgLits[anon]
				isGo := false
				if len(bs.eg.uses[ev.Result]) == 1 {
					u := bs.eg.uses[ev.Result][0]
					uev := bs.eg.fn.Blocks[u.blk].Events[u.idx]
					if uev.Kind == events.Call && uev.Sub == events.CallGo && uev.OpByRole(events.RoleCallee) == ev.Result {
						isGo = true
					}
				}
				if !inlined && !isGo && !fnArg {
					// Check captured variables for tethered/confined escape.
					for _, op := range ev.Ops {
						if op.Role == events.RoleBind {
							if tv := bs.eg.slotVar[op.Val]; tv != nil {
								if vt := f.st.env[tv]; vt != "" {
									cpos := evFirstFreeVarUsePos(anon, tv, pos)
									f.checkTetherEscape("capturing "+tv.Name()+" in a closure", vt, cpos)
								}
							}
						}
					}
					// Check if closure is assigned to a local variable for its name and contract rules.
					var assignedVar *types.Var
					if len(bs.eg.uses[ev.Result]) == 1 {
						u := bs.eg.uses[ev.Result][0]
						uev := bs.eg.fn.Blocks[u.blk].Events[u.idx]
						if uev.Kind == events.Store && uev.Sub == events.StoreMem && uev.OpByRole(events.RoleValue) == ev.Result {
							assignedVar = bs.eg.slotVar[uev.OpByRole(events.RoleAddr)]
						}
					}
					// Check standalone literal body (on reporting pass, once; not during nopanic probing).
					if f.reporting && !f.probe {
						ct := f.evLitContract(anon, false)
						hasContract := ct != nil && (len(ct.Clauses) > 0 || len(ct.Fns) > 0)
						var checkCT *Contract
						closureName := "this closure"
						if hasContract {
							switch {
							case assignedVar == nil:
								f.report(anon.Pos, "a contract on a function literal is only understood on a variable declaration or in a go statement")
							case !f.clean(assignedVar) || f.assigned[assignedVar]:
								f.report(anon.Pos, "%s has a contract, so it can't be reassigned or have its address taken", assignedVar.Name())
							default:
								checkCT = ct
								closureName = assignedVar.Name()
							}
						} else if assignedVar != nil {
							closureName = assignedVar.Name()
						}
						f.evRunChildLit(anon, checkCT, closureName, nil, nil)
					}
				}
			}
		}
	}
	f.evSetVal(bs, ev.Result, id)
}

func evBoolOnlyIfCond(bs *evBlockState, v events.ValID) bool {
	us := bs.eg.uses[v]
	if len(us) == 0 {
		return true
	}
	for _, u := range us {
		if u.blk != bs.blk.Index {
			return false
		}
		ev := bs.eg.fn.Blocks[u.blk].Events[u.idx]
		if ev.Kind == events.If {
			continue
		}
		if ev.Kind == events.UnOp && ev.Op == token.NOT {
			if evBoolOnlyIfCond(bs, ev.Result) {
				continue
			}
		}
		return false
	}
	return true
}

func (f *fn) evUnOp(bs *evBlockState, ev events.Event) {
	pos := ev.Pos
	if !pos.IsValid() {
		pos = bs.eg.fn.Pos
	}
	xID := ev.OpByRole(events.RoleValue)
	xt := f.evValTerm(bs, xID)
	switch ev.Op {
	case token.NOT:
		if a, ok := bs.atoms[xID]; ok {
			bs.atoms[ev.Result] = a.not()
		} else if xt != "" {
			bs.atoms[ev.Result] = eq(xt, "false")
		}
		if xt == "true" || (xt != "" && f.st.entails(eq(xt, "true"))) {
			f.evSetVal(bs, ev.Result, "false")
			return
		}
		if xt == "false" || (xt != "" && f.st.entails(eq(xt, "false"))) {
			f.evSetVal(bs, ev.Result, "true")
			return
		}
		if _, hasAtom := bs.atoms[ev.Result]; hasAtom && evBoolOnlyIfCond(bs, ev.Result) {
			return
		}
		if xt != "" {
			id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
			f.give(Assert{Cmp: []Atom{eq(xt, "false")}}, []Atom{eq(id, "true")}, pos)
			f.give(Assert{Cmp: []Atom{eq(xt, "true")}}, []Atom{eq(id, "false")}, pos)
			f.give(Assert{Cmp: []Atom{eq(id, "false")}}, []Atom{eq(xt, "true")}, pos)
			f.give(Assert{Cmp: []Atom{eq(id, "true")}}, []Atom{eq(xt, "false")}, pos)
			f.evSetVal(bs, ev.Result, id)
			return
		}
	case token.SUB:
		if n, ok := intConst(xt); ok {
			if resTy := f.evValType(bs, ev.Result); resTy != nil {
				if b, isBasic := under(resTy).(*types.Basic); isBasic && b.Info()&types.IsInteger != 0 {
					if n == 0 {
						f.evSetVal(bs, ev.Result, zero)
						return
					}
					if b.Info()&types.IsUnsigned == 0 {
						if minV, okMin := intMin(b.Kind()); okMin && n > minV {
							if maxV, okMax := intMax(b.Kind()); okMax && -n <= maxV {
								f.evSetVal(bs, ev.Result, intTerm(-n))
								return
							}
						}
					}
				}
			}
		}
	}
	id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
	f.recordKind(id, f.evValType(bs, ev.Result))
	f.learnTypeBounds(id, f.evValType(bs, ev.Result))
	f.evSetVal(bs, ev.Result, id)
}

func (f *fn) evBinOp(bs *evBlockState, ev events.Event) {
	pos := ev.Pos
	if !pos.IsValid() {
		pos = bs.eg.fn.Pos
	}
	xID := ev.OpByRole(events.RoleX)
	yID := ev.OpByRole(events.RoleY)
	xt := f.evValTerm(bs, xID)
	yt := f.evValTerm(bs, yID)
	xTy := f.evValType(bs, xID)
	yTy := f.evValType(bs, yID)

	switch ev.Op {
	case token.EQL, token.NEQ:
		// Comparing two values containing interfaces can panic if both hold the same uncomparable dynamic type.
		if xTy != nil && yTy != nil && !hashable(xTy) && !hashable(yTy) {
			xNil := xt == "nil" || (xt != "" && f.st.entails(eq(xt, "nil")))
			yNil := yt == "nil" || (yt != "" && f.st.entails(eq(yt, "nil")))
			if !xNil && !yNil {
				f.mayPanic(pos, "comparing interface values")
			}
		}
		if xt != "" && yt != "" && (xt == "nil" || yt == "nil" || ((xTy == nil || simpleType(xTy)) && (yTy == nil || simpleType(yTy)))) {
			var a Atom
			if ev.Op == token.EQL {
				a = eq(xt, yt)
			} else {
				a = ne(xt, yt)
			}
			bs.atoms[ev.Result] = a
			if f.st.entails(a) {
				f.evSetVal(bs, ev.Result, "true")
				return
			}
			if f.st.entails(a.not()) {
				f.evSetVal(bs, ev.Result, "false")
				return
			}
			if evBoolOnlyIfCond(bs, ev.Result) {
				return
			}
			id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
			f.give(Assert{Cmp: []Atom{a}}, []Atom{eq(id, "true")}, pos)
			f.give(Assert{Cmp: []Atom{a.not()}}, []Atom{eq(id, "false")}, pos)
			f.evSetVal(bs, ev.Result, id)
			return
		}
		id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
		f.evSetVal(bs, ev.Result, id)

	case token.LSS, token.LEQ, token.GTR, token.GEQ:
		if xt != "" && yt != "" && (isIntType(xTy) || isStringType(xTy)) {
			mk := le
			if isStringType(xTy) {
				mk = sle
			}
			var a Atom
			switch ev.Op {
			case token.LSS:
				a = mk(xt, yt, -1)
			case token.LEQ:
				a = mk(xt, yt, 0)
			case token.GTR:
				a = mk(yt, xt, -1)
			case token.GEQ:
				a = mk(yt, xt, 0)
			}
			bs.atoms[ev.Result] = a
			if f.st.entails(a) {
				f.evSetVal(bs, ev.Result, "true")
				return
			}
			if f.st.entails(a.not()) {
				f.evSetVal(bs, ev.Result, "false")
				return
			}
			if evBoolOnlyIfCond(bs, ev.Result) {
				return
			}
			id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
			f.give(Assert{Cmp: []Atom{a}}, []Atom{eq(id, "true")}, pos)
			f.give(Assert{Cmp: []Atom{a.not()}}, []Atom{eq(id, "false")}, pos)
			f.evSetVal(bs, ev.Result, id)
			return
		}
		id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
		f.evSetVal(bs, ev.Result, id)

	case token.QUO, token.REM:
		if isIntType(xTy) {
			if yt == "" || !f.st.entails(ne(yt, zero)) {
				f.mayPanic(pos, "dividing by "+f.evValLabel(bs, yID))
			}
			if yt != "" {
				f.learn(ne(yt, zero))
			}
		}
		id := f.evArith(bs, ev, xt, yt, pos)
		f.evSetVal(bs, ev.Result, id)

	case token.SHL, token.SHR:
		if yTy != nil {
			if b, ok := under(yTy).(*types.Basic); ok && b.Info()&types.IsUnsigned == 0 {
				if yt == "" || !f.st.entails(le(zero, yt, 0)) {
					f.mayPanic(pos, "shifting by "+f.evValLabel(bs, yID))
				}
				if yt != "" {
					f.learn(le(zero, yt, 0))
				}
			}
		}
		id := f.evArith(bs, ev, xt, yt, pos)
		f.evSetVal(bs, ev.Result, id)

	default:
		id := f.evArith(bs, ev, xt, yt, pos)
		f.evSetVal(bs, ev.Result, id)
	}
}

func (f *fn) evArith(bs *evBlockState, ev events.Event, xt, yt term, pos token.Pos) term {
	resTy := f.evValType(bs, ev.Result)
	if t := f.arithTermsType(ev.Op, resTy, xt, yt, bs.eg.fn.Pos, 10000+int(ev.Result)*64); t != "" {
		return t
	}
	id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
	f.recordKind(id, resTy)
	f.learnTypeBounds(id, resTy)
	return id
}

func (f *fn) evProj(bs *evBlockState, ev events.Event) {
	pos := ev.Pos
	if !pos.IsValid() {
		pos = bs.eg.fn.Pos
	}
	baseID := ev.OpByRole(events.RoleBase)
	baseTerm := f.evValTerm(bs, baseID)
	resTy := f.evValType(bs, ev.Result)

	switch ev.Sub {
	case events.ProjField:
		if baseTerm != "" && ev.Field != nil {
			t := baseTerm + "." + ev.Field.Name()
			f.recordKind(t, resTy)
			f.learnTypeBounds(t, resTy)
			f.learnPureDefs(resTy, t, pos)
			if bt := f.evValType(bs, baseID); bt != nil {
				fk := fieldKeyOf(typeKey(bt), ev.Field)
				f.giveFieldInvariants(fk, t, pos)
				if f.hasFieldCollInvariants(fk) {
					f.addTether(t, tether{tok: tok{name: fieldInvTok}, field: fk, owner: baseTerm})
				}
			}
			if ths := f.st.tethersOf(baseTerm); len(ths) > 0 && typeContainsConfineable(resTy) {
				f.addTethers(t, ths)
			}
			f.evSetVal(bs, ev.Result, t)
			return
		}
	case events.ProjIndex:
		idxID := ev.OpByRole(events.RoleIndex)
		idxTerm := f.evValTerm(bs, idxID)
		baseTy := f.evValType(bs, baseID)
		var maxLen term
		var constStr string
		hasConstStr := false
		if bv := bs.eg.fn.ValOf(baseID); bv != nil && bv.Kind == events.ValConst && bv.Const != nil && bv.Const.Kind() == constant.String {
			constStr = constant.StringVal(bv.Const)
			hasConstStr = true
			maxLen = constTerm(constant.MakeInt64(int64(len(constStr))))
		} else if u, ok := under(baseTy).(*types.Array); ok {
			maxLen = constTerm(constant.MakeInt64(u.Len()))
		} else if isStringType(baseTy) && baseTerm != "" {
			maxLen = "len(" + baseTerm + ")"
		}
		inB := idxTerm != "" && maxLen != "" && f.st.entails(le(zero, idxTerm, 0)) && f.st.entails(le(idxTerm, maxLen, -1))
		if !inB {
			explained := false
			if f.discoverMinLen && !hasConstStr && isStringType(baseTy) && baseTerm != "" && idxTerm != "" && f.st.entails(le(zero, idxTerm, 0)) {
				if d, okD := f.st.theory().dist(f.st.theory().norm(idxTerm), zero); okD && d >= 0 && d < maxInferredMinLen {
					if slot, minVal, okNeed := f.resolveNeedLen(baseTerm, d+1); okNeed {
						f.recordNeedMinLen(slot, minVal)
						explained = true
					}
				}
			}
			if !explained {
				idxLabel := ev.Source
				if idxLabel == "" {
					bl := f.evValLabel(bs, baseID)
					il := f.evValLabel(bs, idxID)
					if il != "" && il != "this value" {
						idxLabel = bl + "[" + il + "]"
					} else {
						idxLabel = bl
					}
				}
				f.mayPanic(pos, "indexing "+idxLabel)
			}
		}
		if idxTerm != "" {
			f.learn(le(zero, idxTerm, 0))
			if maxLen != "" {
				f.learn(le(idxTerm, maxLen, -1))
			}
		}
		if hasConstStr && len(constStr) > 0 && len(constStr) <= 4096 {
			lo, hi := constStr[0], constStr[0]
			for k := 1; k < len(constStr); k++ {
				if constStr[k] < lo {
					lo = constStr[k]
				}
				if constStr[k] > hi {
					hi = constStr[k]
				}
			}
			id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
			f.recordKind(id, types.Typ[types.Byte])
			f.learn(le(constTerm(constant.MakeInt64(int64(lo))), id, 0))
			f.learn(le(id, constTerm(constant.MakeInt64(int64(hi))), 0))
			f.evSetVal(bs, ev.Result, id)
			return
		}
	}
	id := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
	f.recordKind(id, resTy)
	f.learnTypeBounds(id, resTy)
	f.learnPureDefs(resTy, id, pos)
	if baseTerm != "" {
		if ths := f.st.tethersOf(baseTerm); len(ths) > 0 && typeContainsConfineable(resTy) {
			f.addTethers(id, ths)
		}
	}
	f.evSetVal(bs, ev.Result, id)
}

func (f *fn) evExtract(bs *evBlockState, ev events.Event) {
	pos := ev.Pos
	if !pos.IsValid() {
		pos = bs.eg.fn.Pos
	}
	baseID := ev.OpByRole(events.RoleBase)
	if tup, ok := bs.tuples[baseID]; ok && ev.FieldIndex >= 0 && ev.FieldIndex < len(tup) {
		t := tup[ev.FieldIndex]
		f.evSetVal(bs, ev.Result, t)
		if sm, ok := bs.eg.selects[baseID]; ok && ev.FieldIndex == 0 {
			sm.idxVal = ev.Result
			bs.eg.selects[baseID] = sm
		}
		return
	}
	if tvs := bs.eg.tupleVars[baseID]; ev.FieldIndex >= 0 && ev.FieldIndex < len(tvs) {
		if t := f.st.env[tvs[ev.FieldIndex]]; t != "" {
			f.evSetVal(bs, ev.Result, t)
			if sm, ok := bs.eg.selects[baseID]; ok && ev.FieldIndex == 0 {
				sm.idxVal = ev.Result
				bs.eg.selects[baseID] = sm
			}
			return
		}
	}
	id := f.evFresh(bs.eg.fn, ev.Result, ev.FieldIndex, ev.Source)
	f.recordKind(id, f.evValType(bs, ev.Result))
	f.learnTypeBounds(id, f.evValType(bs, ev.Result))
	f.evSetVal(bs, ev.Result, id)
}

func (f *fn) evSend(bs *evBlockState, ev events.Event) {
	pos := ev.Pos
	if !pos.IsValid() {
		pos = bs.eg.fn.Pos
	}
	chID := ev.OpByRole(events.RoleChan)
	valID := ev.OpByRole(events.RoleValue)
	chTerm := f.evValTerm(bs, chID)
	valTerm := f.evValTerm(bs, valID)
	chTy := f.evValType(bs, chID)
	chLabel := f.evValLabel(bs, chID)

	if valTerm != "" {
		f.checkTetherEscape("sending "+f.evValLabel(bs, valID)+" on "+chLabel, valTerm, pos)
	}
	if chTy != nil {
		if op := f.op(chTy, "send"); op != nil {
			vt := valTerm
			if vt == "" {
				vt = f.fresh(pos, 0, f.evValLabel(bs, valID))
			}
			ct := chTerm
			if ct == "" {
				ct = f.fresh(pos, 1, chLabel)
			}
			b := binding{{valuePH, vt}, {chanPH, ct}}
			for _, cl := range op.Clauses {
				for _, a := range cl.A {
					f.take(b.assert(a), pos, "sending on "+chLabel+" requires")
				}
			}
		}
	}
	// Sending on a closed channel can panic unless never-closed.
	if !f.evChanNeverClosed(bs, chID, chTy) {
		f.mayPanic(pos, "sending on a channel that may be closed")
	}
	if valTy := f.evValType(bs, valID); valTy != nil {
		if nc := f.hasNoCopy(valTy); nc != nil {
			f.report(pos, "a %s must never be copied", f.checker.str(nc))
		}
		f.copiedDefs(pos, valTy)
		f.copiedConfined(pos, valTy)
	}
}

func (f *fn) evRecv(bs *evBlockState, ev events.Event) {
	pos := ev.Pos
	if !pos.IsValid() {
		pos = bs.eg.fn.Pos
	}
	chID := ev.OpByRole(events.RoleChan)
	chTerm := f.evValTerm(bs, chID)
	chTy := f.evValType(bs, chID)

	f.learnContextDone(chTerm)

	if ev.Flags&events.FlagCommaOk != 0 {
		if chTy != nil && !f.evChanNeverClosed(bs, chID, chTy) && evTupleElem0UsedOutsideOk(bs.eg, ev.Result, f.evValType(bs, ev.Result)) {
			f.madeZero(elemOf(chTy), pos)
		}
		valT := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
		okT := f.evFresh(bs.eg.fn, ev.Result, 1, "ok")
		if chTy != nil {
			f.receive(chTy, chTerm, valT, okT, pos)
		}
		f.evSetTuple(bs, ev.Result, []term{valT, okT})
		return
	}
	if chTy != nil && !f.evChanNeverClosed(bs, chID, chTy) {
		if len(bs.eg.uses[ev.Result]) > 0 {
			f.madeZero(elemOf(chTy), pos)
		}
		f.checkZeroInvariants(elemOf(chTy), pos)
	}
	valT := f.evFresh(bs.eg.fn, ev.Result, 0, ev.Source)
	if chTy != nil {
		if op := f.op(chTy, "recv"); op != nil {
			if !slices.ContainsFunc(op.Clauses, func(cl Clause) bool { return clauseMentions(cl, okPH) }) {
				f.receive(chTy, chTerm, valT, "true", pos)
			} else if isPtr(elemOf(chTy)) {
				ok := f.evFresh(bs.eg.fn, ev.Result, 1, ev.Source+" != nil")
				f.receive(chTy, chTerm, valT, ok, pos)
				for t, h := range f.st.toks {
					if h.guard[0] == eq(ok, "true") {
						f.st.toks[t] = when(ne(valT, "nil"))
					} else if len(h.and) > 0 {
						var and []Atom
						for i, g := range h.and {
							if g == eq(ok, "true") {
								if and == nil {
									and = slices.Clone(h.and)
								}
								and[i] = ne(valT, "nil")
							}
						}
						if and != nil {
							h.and = and
							f.st.toks[t] = h
						}
					}
				}
			} else {
				f.report(pos, "use v, ok := <-%s, so that a closed channel can be told apart", f.evValLabel(bs, chID))
			}
		}
	}
	f.evSetVal(bs, ev.Result, valT)
}

func (f *fn) evSelect(bs *evBlockState, ev events.Event) {
	pos := ev.Pos
	if !pos.IsValid() {
		pos = bs.eg.fn.Pos
	}
	sm := evSelectMeta{
		cases: ev.SelectCases,
		chans: make([]term, len(ev.SelectCases)),
		sends: make([]term, len(ev.SelectCases)),
	}
	for i, sc := range ev.SelectCases {
		sm.chans[i] = f.evValTerm(bs, sc.Chan)
		if sc.Dir == events.SelectSend {
			sm.sends[i] = f.evValTerm(bs, sc.Send)
			if sm.sends[i] != "" {
				f.checkTetherEscape("sending "+f.evValLabel(bs, sc.Send)+" on "+f.evValLabel(bs, sc.Chan), sm.sends[i], sc.Pos)
			}
			if !f.evChanNeverClosed(bs, sc.Chan, f.evValType(bs, sc.Chan)) {
				f.mayPanic(sc.Pos, "sending on a channel")
			}
		}
	}
	idxT := f.evFresh(bs.eg.fn, ev.Result, 0, "select_idx")
	f.recordKind(idxT, types.Typ[types.Int])
	if ev.Blocking && len(ev.SelectCases) > 0 {
		f.learn(le(zero, idxT, 0))
		f.learn(le(idxT, intTerm(int64(len(ev.SelectCases)-1)), 0))
	} else if !ev.Blocking {
		f.learn(le(intTerm(-1), idxT, 0))
		f.learn(le(idxT, intTerm(int64(len(ev.SelectCases)-1)), 0))
	}
	okT := f.evFresh(bs.eg.fn, ev.Result, 1, "select_ok")
	tup := []term{idxT, okT}
	for i, sc := range ev.SelectCases {
		if sc.Dir == events.SelectRecv {
			tup = append(tup, f.evFresh(bs.eg.fn, ev.Result, 2+i, "select_recv"))
		}
	}
	f.evSetTuple(bs, ev.Result, tup)
	bs.eg.selects[ev.Result] = sm
}

func (f *fn) evRange(bs *evBlockState, ev events.Event) {
	pos := ev.Pos
	if !pos.IsValid() {
		pos = bs.eg.fn.Pos
	}
	baseID := ev.OpByRole(events.RoleBase)
	baseTerm := f.evValTerm(bs, baseID)
	if baseTerm != "" {
		f.evCheckTetherAccess(f.evValLabel(bs, baseID), baseTerm, pos, false)
	}
	id := f.evFresh(bs.eg.fn, ev.Result, 0, "iter")
	if baseTerm != "" {
		if ths := f.fieldMapTethers(baseTerm); len(ths) > 0 {
			f.addTethers(id, ths)
		}
	}
	f.evSetVal(bs, ev.Result, id)
}

func (f *fn) evNext(bs *evBlockState, ev events.Event) {
	pos := ev.Pos
	if !pos.IsValid() {
		pos = bs.eg.fn.Pos
	}
	okT := f.evFresh(bs.eg.fn, ev.Result, 0, "ok")
	kT := f.evFresh(bs.eg.fn, ev.Result, 1, "k")
	vT := f.evFresh(bs.eg.fn, ev.Result, 2, "v")
	if iterID := ev.OpByRole(events.RoleBase); iterID != 0 {
		if iv := bs.eg.fn.ValOf(iterID); iv != nil && iv.Kind == events.ValLocal && iv.DefBlock >= 0 {
			idef := bs.eg.fn.Blocks[iv.DefBlock].Events[iv.DefEvent]
			if idef.Kind == events.Range {
				rBaseID := idef.OpByRole(events.RoleBase)
				if baseTy := f.evValType(bs, rBaseID); baseTy != nil {
					if m, ok := under(baseTy).(*types.Map); ok {
						f.recordKind(kT, m.Key())
						f.learnTypeBounds(kT, m.Key())
						f.recordKind(vT, m.Elem())
						f.learnTypeBounds(vT, m.Elem())
						f.giveMapInvariants(typeKey(baseTy), kT, vT, []Atom{eq(okT, "true")}, pos)
						if it := f.evValTerm(bs, iterID); it != "" {
							for _, th := range f.fieldMapTethers(it) {
								f.giveFieldMapInvariants(th.field, th.owner, kT, vT, []Atom{eq(okT, "true")}, pos)
							}
						}
					}
				}
			}
		}
	}
	f.evSetTuple(bs, ev.Result, []term{okT, kT, vT})
}

func (f *fn) evIf(bs *evBlockState, ev events.Event) []*state {
	condID := ev.OpByRole(events.RoleCond)
	var a Atom
	hasAtom := false
	if at, ok := bs.atoms[condID]; ok {
		a = at
		hasAtom = true
	} else if t := f.evValTerm(bs, condID); t != "" {
		if t == "true" {
			return []*state{f.st, nil}
		}
		if t == "false" {
			return []*state{nil, f.st}
		}
		a = eq(t, "true")
		hasAtom = true
	}

	var yes, no *state
	if hasAtom {
		yes, no = f.split(a)
	} else {
		yes, no = f.st.clone(), f.st.clone()
	}

	// If this branch tests a select index (`selectIdx == i`), learn select case effects on `yes`.
	if yes != nil && !yes.dead() && hasAtom && a.Op == "==" {
		var idxValTerm term
		var idx int64
		var okIdx bool
		if n, ok := intConst(a.B); ok {
			idxValTerm, idx, okIdx = a.A, n, true
		} else if n, ok := intConst(a.A); ok {
			idxValTerm, idx, okIdx = a.B, n, true
		}
		if okIdx {
			for selID, sm := range bs.eg.selects {
				if sm.idxVal != 0 && f.evValTerm(bs, sm.idxVal) == idxValTerm && int(idx) >= 0 && int(idx) < len(sm.cases) {
					sc := sm.cases[idx]
					if sc.Dir == events.SelectRecv {
						saved := f.st
						f.st = yes
						chT := sm.chans[idx]
						if t := f.evValTerm(bs, sc.Chan); t != "" {
							chT = t
						}
						f.learnContextDone(chT)
						recvIdx := 2
						for k := 0; k < int(idx); k++ {
							if sm.cases[k].Dir == events.SelectRecv {
								recvIdx++
							}
						}
						if tup := f.evTupleOf(bs, selID); recvIdx < len(tup) {
							if chTy := f.evValType(bs, sc.Chan); chTy != nil {
								if !f.evChanNeverClosed(bs, sc.Chan, chTy) && evTupleElemUsed(bs.eg, selID, recvIdx) {
									f.madeZero(elemOf(chTy), sc.Pos)
								}
								f.receive(chTy, chT, tup[recvIdx], tup[1], sc.Pos)
							}
						}
						f.st = saved
					}
				}
			}
		}
	}

	// If this branch tests a map-lookup `ok` or type-assert `ok`, learn invariants on `yes`.
	if yes != nil && !yes.dead() {
		if cv := bs.eg.fn.ValOf(condID); cv != nil && cv.Kind == events.ValLocal && cv.DefBlock >= 0 {
			cdef := bs.eg.fn.Blocks[cv.DefBlock].Events[cv.DefEvent]
			if cdef.Kind == events.Extract && cdef.FieldIndex == 1 {
				baseID := cdef.OpByRole(events.RoleBase)
				if m, ok := bs.eg.mapLoads[baseID]; ok && (m.mapKey != "" || len(f.fieldMapTethers(m.mapTerm)) > 0) {
					keyT := m.keyTerm
					if t := f.evValTerm(bs, m.keyVal); t != "" {
						keyT = t
					}
					valT := m.valTerm
					if tup := f.evTupleOf(bs, baseID); len(tup) > 0 && tup[0] != "" {
						valT = tup[0]
					}
					saved := f.st
					f.st = yes
					if m.mapKey != "" {
						f.giveMapInvariants(m.mapKey, keyT, valT, nil, ev.Pos)
					}
					for _, th := range f.fieldMapTethers(m.mapTerm) {
						f.giveFieldMapInvariants(th.field, th.owner, keyT, valT, nil, ev.Pos)
					}
					f.st = saved
				} else if as, ok := bs.eg.asserts[baseID]; ok {
					bt := as.baseTerm
					if t := f.evValTerm(bs, as.baseVal); t != "" {
						bt = t
					}
					if bt != "" {
						saved := f.st
						f.st = yes
						f.learn(ne(bt, "nil"))
						f.st = saved
					}
				}
			}
		}
	}

	return []*state{yes, no}
}

func (f *fn) evReturn(bs *evBlockState, ev events.Event) {
	pos := ev.Pos
	if !pos.IsValid() {
		pos = bs.eg.fn.Pos
	}
	res := f.frame().sig.Results()
	vals := make([]term, res.Len())
	for _, op := range ev.Ops {
		if op.Role == events.RoleResult && op.Index >= 0 && op.Index < len(vals) {
			if vv := bs.eg.fn.ValOf(op.Val); vv != nil && vv.Kind == events.ValFunc && vv.Func != nil && vv.Func.Kind == events.FuncInstance {
				if fn := vv.Func.Target; fn != nil {
					f.evCheckZeroTypeParams(ev, fn, pos)
				}
			}
			vt := f.evValTerm(bs, op.Val)
			if vt != "" && f.names[vt] == "" {
				if lbl := f.evValLabel(bs, op.Val); lbl != "" && lbl != "this value" && lbl != "?" && lbl != "…" {
					f.names[vt] = lbl
				}
			}
			vals[op.Index] = vt
		}
	}
	f.finish(vals, pos)
}

func (f *fn) evPanic(bs *evBlockState, ev events.Event) {
	pos := ev.Pos
	if !pos.IsValid() {
		pos = bs.eg.fn.Pos
	}
	valID := ev.OpByRole(events.RoleValue)
	if vt := f.evValTerm(bs, valID); vt != "" {
		f.checkTetherEscape("panicking with "+f.evValLabel(bs, valID), vt, pos)
	}
	f.mayPanic(pos, "this call to panic")
	f.learn(eq("true", "false"))
}

func (f *fn) evChanNeverClosed(bs *evBlockState, chID events.ValID, chTy types.Type) bool {
	if chv := bs.eg.fn.ValOf(chID); chv != nil {
		if tv, ok := chv.Obj.(*types.Var); ok && f.neverClosed[tv] {
			return true
		}
		if chv.Kind == events.ValLocal && chv.DefBlock >= 0 {
			def := bs.eg.fn.Blocks[chv.DefBlock].Events[chv.DefEvent]
			if def.Kind == events.Load && def.Sub == events.LoadMem {
				slot := def.OpByRole(events.RoleAddr)
				if tv := bs.eg.slotVar[slot]; tv != nil && f.neverClosed[tv] {
					return true
				}
				if meta, ok := f.evAddrMetaOf(bs, slot); ok && meta.field != nil && f.neverClosed[meta.field] {
					return true
				}
				if av := bs.eg.fn.ValOf(slot); av != nil {
					if av.Kind == events.ValGlobal {
						if tv, ok := av.Obj.(*types.Var); ok && f.neverClosed[tv] {
							return true
						}
					} else if av.Kind == events.ValLocal && av.DefBlock >= 0 {
						adef := bs.eg.fn.Blocks[av.DefBlock].Events[av.DefEvent]
						if adef.Kind == events.Addr && adef.Sub == events.AddrField && adef.Field != nil && f.neverClosed[adef.Field] {
							return true
						}
					}
				}
			}
		}
	}
	if chTy != nil {
		if op := f.op(chTy, "close"); op != nil && op.Never {
			return true
		}
	}
	return false
}

func evArrayLitMissingElems(eg *evGraph, allocID events.ValID, arrLen int64) bool {
	inited := map[int64]bool{}
	nonConst := 0
	for _, u := range eg.uses[allocID] {
		uev := eg.fn.Blocks[u.blk].Events[u.idx]
		if uev.Kind == events.Addr && uev.Sub == events.AddrIndex && uev.OpByRole(events.RoleBase) == allocID {
			hasStore := false
			for _, su := range eg.uses[uev.Result] {
				sev := eg.fn.Blocks[su.blk].Events[su.idx]
				if sev.Kind == events.Store && sev.Sub == events.StoreMem && sev.OpByRole(events.RoleAddr) == uev.Result {
					hasStore = true
					break
				}
			}
			if !hasStore {
				continue
			}
			idxID := uev.OpByRole(events.RoleIndex)
			if iv := eg.fn.ValOf(idxID); iv != nil && iv.Kind == events.ValConst && iv.Const != nil {
				if n, ok := constant.Int64Val(iv.Const); ok {
					inited[n] = true
					continue
				}
			}
			nonConst++
		}
	}
	return int64(len(inited)+nonConst) < arrLen
}

func evTupleElem0Used(eg *evGraph, id events.ValID, resType types.Type) bool {
	if _, isTup := resType.(*types.Tuple); !isTup {
		return len(eg.uses[id]) > 0
	}
	for _, u := range eg.uses[id] {
		uev := eg.fn.Blocks[u.blk].Events[u.idx]
		if uev.Kind == events.Extract && uev.FieldIndex == 0 {
			if len(eg.uses[uev.Result]) > 0 {
				return true
			}
		}
	}
	return false
}

func evTupleElemUsed(eg *evGraph, id events.ValID, fieldIdx int) bool {
	for _, u := range eg.uses[id] {
		uev := eg.fn.Blocks[u.blk].Events[u.idx]
		if uev.Kind == events.Extract && uev.FieldIndex == fieldIdx {
			if len(eg.uses[uev.Result]) > 0 {
				return true
			}
		}
	}
	return false
}

// evTupleElem0UsedOutsideOk reports whether element 0 of a (val, ok) tuple is
// used outside the true branch of an `if ok` check (so its zero value on !ok
// can be observed).
func evTupleElem0UsedOutsideOk(eg *evGraph, id events.ValID, resType types.Type) bool {
	if !evTupleElem0Used(eg, id, resType) {
		return false
	}
	// Find ok Extract (FieldIndex == 1) and check if an If in the same block
	// branches on ok, and element 0's Extract (or all its uses) live exclusively
	// inside the true branch (not the false branch or before the If).
	v := eg.fn.ValOf(id)
	if v == nil || v.DefBlock < 0 {
		return true
	}
	defBlk := eg.fn.Blocks[v.DefBlock]
	var okVal events.ValID
	for _, u := range eg.uses[id] {
		uev := eg.fn.Blocks[u.blk].Events[u.idx]
		if uev.Kind == events.Extract && uev.FieldIndex == 1 {
			okVal = uev.Result
			break
		}
	}
	if okVal == 0 || len(defBlk.Events) == 0 {
		return true
	}
	termEv := defBlk.Events[len(defBlk.Events)-1]
	if termEv.Kind != events.If || termEv.OpByRole(events.RoleCond) != okVal {
		return true
	}
	trueBlk := termEv.TrueBlock
	for _, u := range eg.uses[id] {
		uev := eg.fn.Blocks[u.blk].Events[u.idx]
		if uev.Kind == events.Extract && uev.FieldIndex == 0 {
			if len(eg.uses[uev.Result]) == 0 {
				continue
			}
			// If Extract itself is in trueBlk (not defBlk), it only runs when ok == true.
			if u.blk == trueBlk {
				continue
			}
			// If Extract is in defBlk (e.g. rangechan), check all uses of the extracted value.
			allInTrue := true
			for _, eu := range eg.uses[uev.Result] {
				if eu.blk != trueBlk {
					allInTrue = false
					break
				}
			}
			if !allInTrue {
				return true
			}
		}
	}
	return false
}

func evUsedOnlyAsDefCallRecv(ef *events.Func, uses [][]evLoc, id events.ValID) bool {
	if len(uses[id]) == 0 {
		return false
	}
	for _, u := range uses[id] {
		ev := ef.Blocks[u.blk].Events[u.idx]
		switch ev.Kind {
		case events.Call:
			if ev.OpByRole(events.RoleRecv) == id {
				continue
			}
			if ev.Func != nil && ev.Func.Kind == events.FuncDeclared && ev.Func.Obj != nil && ev.Func.Obj.Signature().Recv() != nil {
				if len(ev.Ops) > 0 && ev.Ops[0].Val == id {
					continue
				}
			}
			return false
		case events.BinOp:
			if ev.Op == token.EQL || ev.Op == token.NEQ {
				xID := ev.OpByRole(events.RoleX)
				yID := ev.OpByRole(events.RoleY)
				other := yID
				if yID == id {
					other = xID
				}
				if ov := ef.ValOf(other); ov != nil && ov.IsNil {
					continue
				}
			}
			return false
		default:
			return false
		}
	}
	return true
}

func containsTether(list []tether, target tether) bool {
	for _, x := range list {
		if x == target {
			return true
		}
	}
	return false
}

func evAddrOnlyLoadOrStore(ef *events.Func, uses [][]evLoc, id events.ValID) bool {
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
			if ev.Sub == events.AddrField && ev.OpByRole(events.RoleBase) == id {
				continue
			}
			return false
		default:
			return false
		}
	}
	return true
}

func (f *fn) evBoundMethodOnlyNonEscapingArg(bs *evBlockState, id events.ValID) bool {
	uses := bs.eg.uses[id]
	if len(uses) != 1 {
		return false
	}
	u := uses[0]
	uev := bs.eg.fn.Blocks[u.blk].Events[u.idx]
	if uev.Kind != events.Call || uev.Sub != events.CallDirect {
		return false
	}
	fun, ct := f.evStaticCallee(uev)
	if fun == nil && ct == nil {
		return false
	}
	sig := fun.Signature()
	nParams := 0
	if sig != nil {
		nParams = sig.Params().Len()
	}
	matched := false
	for _, op := range uev.Ops {
		if op.Val != id {
			continue
		}
		if op.Role != events.RoleArg {
			return false
		}
		pIdx := op.Index
		if sig != nil && sig.Variadic() && nParams > 0 && pIdx >= nParams-1 {
			pIdx = nParams - 1
		}
		if !f.checker.funcShallowNever(fun, ct, pIdx, "store") || !f.checker.funcShallowNever(fun, ct, pIdx, "go") {
			return false
		}
		matched = true
	}
	return matched
}

func evValFromIndexLoad(eg *evGraph, id events.ValID) bool {
	v := eg.fn.ValOf(id)
	if v == nil || v.Kind != events.ValLocal || v.DefBlock < 0 {
		return false
	}
	def := eg.fn.Blocks[v.DefBlock].Events[v.DefEvent]
	if def.Kind != events.Load || def.Sub != events.LoadMem {
		return false
	}
	av := eg.fn.ValOf(def.OpByRole(events.RoleAddr))
	if av == nil || av.Kind != events.ValLocal || av.DefBlock < 0 {
		return false
	}
	adef := eg.fn.Blocks[av.DefBlock].Events[av.DefEvent]
	return adef.Kind == events.Addr && adef.Sub == events.AddrIndex
}

func evValFromVarArgs(eg *evGraph, id events.ValID) bool {
	v := eg.fn.ValOf(id)
	if v == nil || v.Kind != events.ValLocal || v.DefBlock < 0 {
		return false
	}
	def := eg.fn.Blocks[v.DefBlock].Events[v.DefEvent]
	return def.Kind == events.Alloc && def.Sub == events.AllocVarArgs
}

func evUsedOnlyAsCallOrFnArg(eg *evGraph, id events.ValID) bool {
	if len(eg.uses[id]) == 0 {
		return false
	}
	if eg.fnArgVals[id] {
		return true
	}
	for _, u := range eg.uses[id] {
		uev := eg.fn.Blocks[u.blk].Events[u.idx]
		if uev.Kind == events.Call && uev.OpByRole(events.RoleCallee) == id {
			continue
		}
		return false
	}
	return true
}

func (f *fn) evCompLitTargetFieldMeta(bs *evBlockState, compID events.ValID) (evAddrMeta, bool) {
	for _, u := range bs.eg.uses[compID] {
		uev := bs.eg.fn.Blocks[u.blk].Events[u.idx]
		if uev.Kind == events.Load && uev.Sub == events.LoadMem && uev.Flags&events.FlagWhole != 0 && uev.OpByRole(events.RoleAddr) == compID {
			for _, su := range bs.eg.uses[uev.Result] {
				sev := bs.eg.fn.Blocks[su.blk].Events[su.idx]
				if sev.Kind == events.Store && sev.Sub == events.StoreMem && sev.Flags&events.FlagInit != 0 && sev.OpByRole(events.RoleValue) == uev.Result {
					if m, ok := f.evAddrMetaOf(bs, sev.OpByRole(events.RoleAddr)); ok && m.kind == evAddrField {
						return m, true
					}
				}
			}
		}
	}
	return evAddrMeta{}, false
}

func evValFromCompLit(eg *evGraph, id events.ValID) bool {
	v := eg.fn.ValOf(id)
	if v == nil || v.Kind != events.ValLocal || v.DefBlock < 0 {
		return false
	}
	def := eg.fn.Blocks[v.DefBlock].Events[v.DefEvent]
	if def.Kind == events.Alloc && def.Sub == events.AllocCompLit {
		return true
	}
	if def.Kind == events.Load && def.Sub == events.LoadMem {
		return evValFromCompLit(eg, def.OpByRole(events.RoleAddr))
	}
	return false
}

func evValFromWholeLoad(eg *evGraph, id events.ValID) bool {
	v := eg.fn.ValOf(id)
	if v == nil || v.Kind != events.ValLocal || v.DefBlock < 0 {
		return false
	}
	def := eg.fn.Blocks[v.DefBlock].Events[v.DefEvent]
	return def.Kind == events.Load && def.Sub == events.LoadMem && def.Flags&events.FlagWhole != 0
}

func evIsNillableType(t types.Type) bool {
	if t == nil {
		return false
	}
	switch under(t).(type) {
	case *types.Pointer, *types.Slice, *types.Map, *types.Chan, *types.Signature, *types.Interface, *types.TypeParam:
		return true
	}
	return false
}

func (f *fn) evCheckAncestorAccess(bs *evBlockState, id events.ValID, pos token.Pos, write, constLeaf bool) {
	cur := id
	for depth := 0; depth < 8 && cur != 0; depth++ {
		m, ok := f.evAddrMetaOf(bs, cur)
		if !ok || m.isCompLit {
			return
		}
		if m.kind == evAddrField {
			if m.fieldKey != "" && len(f.defsOf(m.fieldKey)) > 0 {
				return
			}
			checkedKey := false
			if m.baseKey != "" && (write || (!f.consts[m.fieldKey] && !constLeaf)) {
				if f.hasAccessKey(m.baseKey) {
					checkedKey = true
				}
				f.evAccessKey(m.label, m.owner, m.baseKey, pos, write)
			}
			if m.fieldKey != "" {
				if f.hasAccessKey(m.fieldKey) {
					checkedKey = true
				}
				f.evAccessKey(m.label, m.owner, m.fieldKey, pos, write)
			}
			if !checkedKey && m.owner != "" && m.behindPtr {
				f.evCheckTetherAccess(m.label, m.owner, pos, write)
			}
			cur = m.baseVal
			continue
		}
		if m.kind == evAddrIndex {
			if m.owner != "" {
				if _, hasGuarded := f.evGuardedArrayAncestor(bs, m.baseVal); !hasGuarded {
					f.evCheckTetherAccess(m.label, m.owner, pos, write)
				}
			}
			cur = m.baseVal
			continue
		}
		return
	}
}

func (f *fn) evRootCleanLocalVar(bs *evBlockState, id events.ValID) *types.Var {
	cur := id
	for depth := 0; depth < 8 && cur != 0; depth++ {
		if tv := bs.eg.slotVar[cur]; tv != nil {
			if f.clean(tv) {
				return tv
			}
			return nil
		}
		m, ok := f.evAddrMetaOf(bs, cur)
		if !ok || m.isCompLit {
			return nil
		}
		if m.kind == evAddrField || m.kind == evAddrIndex {
			cur = m.baseVal
			continue
		}
		return nil
	}
	return nil
}

func (f *fn) evGuardedArrayAncestor(bs *evBlockState, id events.ValID) (evAddrMeta, bool) {
	cur := id
	for depth := 0; depth < 6 && cur != 0; depth++ {
		m, ok := f.evAddrMetaOf(bs, cur)
		if !ok || m.isCompLit {
			return evAddrMeta{}, false
		}
		if m.kind == evAddrField && m.baseKey != "" && m.field != nil {
			if _, isArr := under(m.field.Type()).(*types.Array); isArr {
				return m, true
			}
			cur = m.baseVal
			continue
		}
		if m.kind == evAddrIndex {
			cur = m.baseVal
			continue
		}
		return evAddrMeta{}, false
	}
	return evAddrMeta{}, false
}

func evConvertOnlyForBuiltin(eg *evGraph, id events.ValID) bool {
	if len(eg.uses[id]) == 0 {
		return false
	}
	for _, u := range eg.uses[id] {
		ev := eg.fn.Blocks[u.blk].Events[u.idx]
		if ev.Kind == events.Call && ev.CallKind == events.CallBuiltin &&
			(ev.Builtin == "SliceData" || ev.Builtin == "unsafe.SliceData" || ev.Builtin == "copy" || ev.Builtin == "append") {
			continue
		}
		return false
	}
	return true
}

func evSliceLitTargetType(eg *evGraph, allocID events.ValID) types.Type {
	for _, u := range eg.uses[allocID] {
		uev := eg.fn.Blocks[u.blk].Events[u.idx]
		if uev.Kind == events.Addr && uev.Sub == events.AddrSlice && uev.OpByRole(events.RoleBase) == allocID {
			if st := eg.fn.ValOf(uev.Result); st != nil && st.Type != nil && eg.fn.ValOf(uev.Result).Type != nil {
				for _, su := range eg.uses[uev.Result] {
					sev := eg.fn.Blocks[su.blk].Events[su.idx]
					if sev.Kind == events.Store && sev.Sub == events.StoreMem && sev.OpByRole(events.RoleValue) == uev.Result {
						if av := eg.fn.ValOf(sev.OpByRole(events.RoleAddr)); av != nil && av.Type != nil {
							if p, ok := under(av.Type).(*types.Pointer); ok {
								return p.Elem()
							}
						}
					}
					if sev.Kind == events.Convert && sev.Sub == events.ConvName && sev.Type != nil {
						return sev.Type
					}
				}
				return st.Type
			}
		}
	}
	return nil
}

func evMakeSliceTargetType(eg *evGraph, allocID events.ValID) types.Type {
	for _, u := range eg.uses[allocID] {
		uev := eg.fn.Blocks[u.blk].Events[u.idx]
		if uev.Kind == events.Addr && uev.Sub == events.AddrSlice && uev.OpByRole(events.RoleBase) == allocID {
			for _, su := range eg.uses[uev.Result] {
				sev := eg.fn.Blocks[su.blk].Events[su.idx]
				if sev.Kind == events.Convert && sev.Sub == events.ConvName && sev.Type != nil {
					return sev.Type
				}
			}
			if sv := eg.fn.ValOf(uev.Result); sv != nil {
				return sv.Type
			}
		}
	}
	return nil
}

func evAddrEscapesInvariant(ef *events.Func, uses [][]evLoc, id events.ValID, allowSlice bool) bool {
	if len(uses[id]) == 0 {
		return true
	}
	for _, u := range uses[id] {
		ev := ef.Blocks[u.blk].Events[u.idx]
		switch ev.Kind {
		case events.Load:
			if ev.Sub == events.LoadMem && ev.OpByRole(events.RoleAddr) == id {
				continue
			}
			return true
		case events.Store:
			if ev.Sub == events.StoreMem && ev.OpByRole(events.RoleAddr) == id {
				continue
			}
			return true
		case events.Addr:
			if (ev.Sub == events.AddrField || ev.Sub == events.AddrIndex) && ev.OpByRole(events.RoleBase) == id {
				continue
			}
			if allowSlice && ev.Sub == events.AddrSlice && ev.OpByRole(events.RoleBase) == id {
				continue
			}
			if ev.Sub == events.AddrSlice && ev.OpByRole(events.RoleBase) == id {
				// Handled directly by AddrSlice slicing check.
				continue
			}
			return true
		case events.Call:
			if ev.OpByRole(events.RoleRecv) == id {
				// Handled by evCheckAddrCallAccess for pointer-receiver methods.
				continue
			}
			return true
		case events.Closure:
			// Captured by a closure is checked via closure body stores/escapes.
			continue
		default:
			return true
		}
	}
	return false
}

func evAddrEscapesFieldRules(ef *events.Func, uses [][]evLoc, id events.ValID, fk string, hasDefs bool) bool {
	if len(uses[id]) == 0 {
		return true
	}
	for _, u := range uses[id] {
		ev := ef.Blocks[u.blk].Events[u.idx]
		switch ev.Kind {
		case events.Load:
			if ev.Sub == events.LoadMem && ev.OpByRole(events.RoleAddr) == id {
				continue
			}
			return true
		case events.Store:
			if ev.Sub == events.StoreMem && ev.OpByRole(events.RoleAddr) == id {
				continue
			}
			return true
		case events.Addr:
			if (ev.Sub == events.AddrField || ev.Sub == events.AddrIndex) && ev.OpByRole(events.RoleBase) == id {
				continue
			}
			return true
		case events.Closure:
			if ev.Func != nil && ev.Func.Kind == events.FuncBound {
				continue
			}
			return true
		case events.Call:
			if ev.OpByRole(events.RoleRecv) == id {
				continue
			}
			return true
		default:
			return true
		}
	}
	return false
}
