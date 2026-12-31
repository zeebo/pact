package check

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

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

func isPtr(t types.Type) bool { _, ok := under(t).(*types.Pointer); return ok }

func (f *fn) copiedDefs(pos token.Pos, t types.Type) {
	if isPtr(t) {
		return
	}
	if st, field := f.hasDefs(t); st != nil {
		f.report(pos, "copying a %s would copy its field %s, and what that stands for", f.checker.str(st), field)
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
	if dt, _ := f.hasDefs(pTo.Elem()); dt != nil {
		f.report(pos, "converting %s to %s would bypass what %s stands for", f.checker.str(from), f.checker.str(to), f.checker.str(dt))
	}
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

func funcIdent(e ast.Expr) *ast.Ident {
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		return e
	case *ast.SelectorExpr:
		return e.Sel
	}
	return nil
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

func (f *fn) arithTermsType(op token.Token, typ types.Type, tx, ty term, pos token.Pos, freshIdx int) term {
	if typ == nil {
		return ""
	}
	b, isBasic := under(typ).(*types.Basic)
	if !isBasic || b.Info()&types.IsInteger == 0 {
		return ""
	}
	mkFresh := func() term { return f.fresh(pos, freshIdx, "") }
	if op == token.AND {
		k, ok := intConst(ty)
		if !ok {
			k, ok = intConst(tx)
		}
		if ok && k >= 0 {
			id := mkFresh()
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
					id := mkFresh()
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
				id := mkFresh()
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
			id := mkFresh()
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
			id := mkFresh()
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
		id := mkFresh()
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
			id := mkFresh()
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
			id := mkFresh()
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
			id := mkFresh()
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
				id := mkFresh()
				f.intKinds[id] = b.Kind()
				f.learn(le(intTerm(resLo), id, 0))
				f.learn(le(id, intTerm(resHi), 0))
				return id
			}
		}
	}
	if op == token.SUB && f.st.entails(le(zero, ty, 0)) && f.st.entails(le(ty, tx, 0)) {
		id := mkFresh()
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
				if len(a.Args) > 0 && f.st.entails(eq(a.Args[0], "nil")) && !f.tokenHasImpliedCmp(a.Token) {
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
	f.learn(ne(id, "nil"))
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
				cond := b.atoms(cl.If)
				f.checkTokenIfCond(a, cond, pos)
				f.give(a, cond, pos)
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
	f.learn(ne(id, "nil"))
	b := binding{{valuePH, id}}
	for _, cl := range op.Clauses {
		for _, a := range cl.A {
			if a = b.assert(a); cl.Verb == "provides" {
				cond := b.atoms(cl.If)
				f.checkTokenIfCond(a, cond, pos)
				f.give(a, cond, pos)
			}
		}
	}
}

// madeReqTop checks only the requires clauses of //pact:on new for t itself.
func (f *fn) madeReqTop(t types.Type, id term, pos token.Pos) {
	if f.rechecking {
		return
	}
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
	if f.rechecking || !f.hasAnyNewReq || t == nil {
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
		f.checkZeroGuards(t, pos)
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

func (f *fn) checkZeroGuards(t types.Type, pos token.Pos) {
	f.checkZeroGuardsKey(typeKey(t), t, pos)
}

func (f *fn) checkZeroGuardsKey(tk string, t types.Type, pos token.Pos) {
	if len(f.defs) == 0 || t == nil || isPtr(t) || f.st.dead() {
		return
	}
	st, ok := t.Underlying().(*types.Struct)
	if !ok {
		return
	}
	if !f.zeroSatisfiesGuards(t, st, tk) {
		saved := f.st
		f.st = newState()
		id := f.fresh(pos, 651, f.checker.str(t)+"{}")
		f.learn(ne(id, "nil"))
		f.zeroConstFieldsKey(tk, st, id, pos)
		f.madeProvidesKey(tk, id, pos)
		for fd := range st.Fields() {
			if _, ok := fd.Type().Underlying().(*types.Struct); ok {
				f.madeProvidesKey(fieldTypeKey(tk, fd), id+"."+fd.Name(), pos)
			}
		}
		f.fillKey(tk, st, id, pos, true)
		f.st = saved
	}
	for fd := range st.Fields() {
		if _, ok := types.Unalias(fd.Type()).(*types.Struct); ok {
			f.checkZeroGuardsKey(fieldTypeKey(tk, fd), fd.Type(), pos)
		}
	}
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
				f.checkTokenIf(a, d.pos)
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
	case "turn":
		lhs, rhs, ok := strings.Cut(d.text, " into ")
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
	case "cont":
		f.report(d.pos, "//pact:cont must immediately follow another //pact: directive")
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
