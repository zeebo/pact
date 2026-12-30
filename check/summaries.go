package check

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"

	"github.com/zeebo/pact/internal/events"
	"github.com/zeebo/pact/internal/lower"
)

func (c *checker) eventsPkg() *events.Package {
	if c.evBuilt {
		return c.evPkg
	}
	c.evBuilt = true
	epkg, err := lower.Package(c.pass.Fset, c.pkg, c.files, c.info, nil)
	if err != nil {
		// Lowering error is an internal invariant failure; keep nil gracefully.
		return nil
	}
	c.evPkg = epkg
	return epkg
}

type boxConv struct {
	pos  token.Pos
	from types.Type
	to   types.Type
}

type assertSite struct {
	pos  token.Pos
	from types.Type
	to   types.Type
}

type boxSummary struct {
	conversions  []boxConv
	escaped      []types.Type
	asserts      []assertSite
	genericBoxes map[*types.Func][]types.Type
}

func topDeclPos(f *events.Func, evPos token.Pos) token.Pos {
	cur := f
	for cur != nil && cur.Parent != nil {
		cur = cur.Parent
	}
	if cur != nil && cur.Kind == events.FuncDeclared && cur.Pos.IsValid() {
		return cur.Pos
	}
	if evPos.IsValid() {
		return evPos
	}
	if cur != nil && cur.Pos.IsValid() {
		return cur.Pos
	}
	return token.NoPos
}

func enclosingOrigFunc(f *events.Func) *events.Func {
	cur := f
	for cur != nil {
		if cur.Obj != nil {
			return cur
		}
		cur = cur.Parent
	}
	return nil
}

func hasTypeParam(t types.Type) bool {
	return hasTypeParamSeen(t, map[*types.Named]bool{})
}

func hasTypeParamSeen(t types.Type, seen map[*types.Named]bool) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	switch x := t.(type) {
	case *types.TypeParam:
		return true
	case *types.Pointer:
		return hasTypeParamSeen(x.Elem(), seen)
	case *types.Slice:
		return hasTypeParamSeen(x.Elem(), seen)
	case *types.Array:
		return hasTypeParamSeen(x.Elem(), seen)
	case *types.Map:
		return hasTypeParamSeen(x.Key(), seen) || hasTypeParamSeen(x.Elem(), seen)
	case *types.Chan:
		return hasTypeParamSeen(x.Elem(), seen)
	case *types.Named:
		if seen[x] {
			return false
		}
		seen[x] = true
		for i := range x.TypeArgs().Len() {
			if hasTypeParamSeen(x.TypeArgs().At(i), seen) {
				return true
			}
		}
		return false
	case *types.Struct:
		for i := range x.NumFields() {
			if hasTypeParamSeen(x.Field(i).Type(), seen) {
				return true
			}
		}
		return false
	case *types.Signature:
		for i := range x.Params().Len() {
			if hasTypeParamSeen(x.Params().At(i).Type(), seen) {
				return true
			}
		}
		for i := range x.Results().Len() {
			if hasTypeParamSeen(x.Results().At(i).Type(), seen) {
				return true
			}
		}
		return false
	}
	return false
}

func substType(t types.Type, tparams *types.TypeParamList, targs []types.Type) types.Type {
	if t == nil || tparams == nil || tparams.Len() == 0 || len(targs) == 0 {
		return t
	}
	m := map[*types.TypeParam]types.Type{}
	for i := range min(tparams.Len(), len(targs)) {
		m[tparams.At(i)] = targs[i]
	}
	if len(m) == 0 {
		return t
	}
	return substTypeMap(t, m)
}

func substTypeMap(t types.Type, m map[*types.TypeParam]types.Type) types.Type {
	if t == nil {
		return nil
	}
	t = types.Unalias(t)
	switch x := t.(type) {
	case *types.TypeParam:
		if rep, ok := m[x]; ok {
			return rep
		}
		return x
	case *types.Pointer:
		e := substTypeMap(x.Elem(), m)
		if e == x.Elem() {
			return x
		}
		return types.NewPointer(e)
	case *types.Slice:
		e := substTypeMap(x.Elem(), m)
		if e == x.Elem() {
			return x
		}
		return types.NewSlice(e)
	case *types.Array:
		e := substTypeMap(x.Elem(), m)
		if e == x.Elem() {
			return x
		}
		return types.NewArray(e, x.Len())
	case *types.Map:
		k, v := substTypeMap(x.Key(), m), substTypeMap(x.Elem(), m)
		if k == x.Key() && v == x.Elem() {
			return x
		}
		return types.NewMap(k, v)
	case *types.Chan:
		e := substTypeMap(x.Elem(), m)
		if e == x.Elem() {
			return x
		}
		return types.NewChan(x.Dir(), e)
	case *types.Named:
		ta := x.TypeArgs()
		if ta.Len() == 0 {
			return x
		}
		args := make([]types.Type, ta.Len())
		changed := false
		for i := range ta.Len() {
			a := substTypeMap(ta.At(i), m)
			args[i] = a
			if a != ta.At(i) {
				changed = true
			}
		}
		if !changed {
			return x
		}
		inst, err := types.Instantiate(nil, x.Origin(), args, false)
		if err != nil {
			return x
		}
		return inst
	case *types.Struct:
		changed := false
		fields := make([]*types.Var, x.NumFields())
		tags := make([]string, x.NumFields())
		for i := range x.NumFields() {
			f := x.Field(i)
			ft := substTypeMap(f.Type(), m)
			if ft != f.Type() {
				changed = true
				fields[i] = types.NewField(f.Pos(), f.Pkg(), f.Name(), ft, f.Embedded())
			} else {
				fields[i] = f
			}
			tags[i] = x.Tag(i)
		}
		if !changed {
			return x
		}
		return types.NewStruct(fields, tags)
	}
	return t
}

func (c *checker) getBoxSummary() *boxSummary {
	if c.boxCache != nil {
		return c.boxCache
	}
	sum := &boxSummary{
		genericBoxes: map[*types.Func][]types.Type{},
	}
	c.boxCache = sum
	epkg := c.eventsPkg()
	if epkg == nil {
		return sum
	}

	type convKey struct {
		pos  token.Pos
		from string
		to   string
	}
	seenConv := map[convKey]bool{}
	escapedMap := map[string]types.Type{}
	noteEscaped := func(t types.Type) {
		if t == nil || types.IsInterface(t) || hasTypeParam(t) {
			return
		}
		if _, ok := t.Underlying().(*types.Basic); ok {
			return
		}
		k := canonType(t)
		if _, ok := escapedMap[k]; !ok {
			escapedMap[k] = t
		}
	}

	type genCallEdge struct {
		caller   *events.Func
		orig     *types.Func
		typeArgs []types.Type
	}
	var genEdges []genCallEdge

	// Include compile-time blank-identifier interface conversions (`var _ I = x`).
	for _, bb := range epkg.BlankBoxes {
		dp := bb.DeclPos
		if !dp.IsValid() {
			dp = bb.Pos
		}
		ck := convKey{dp, canonType(bb.From), canonType(bb.To)}
		if !seenConv[ck] {
			seenConv[ck] = true
			sum.conversions = append(sum.conversions, boxConv{pos: dp, from: bb.From, to: bb.To})
		}
	}

	// Pass 1: direct Box, Convert (iface-to-iface), Assert, and generic call sites.
	for _, f := range epkg.Funcs {
		enc := enclosingOrigFunc(f)
		isGen := enc != nil && enc.TypeParams != nil && enc.TypeParams.Len() > 0

		for _, b := range f.Blocks {
			for _, ev := range b.Events {
				switch ev.Kind {
				case events.Box:
					base := f.ValOf(ev.OpByRole(events.RoleBase))
					if base == nil || base.Type == nil || ev.Type == nil {
						continue
					}
					from, to := base.Type, ev.Type
					if _, isTP := types.Unalias(to).(*types.TypeParam); !isTP {
						dp := topDeclPos(f, ev.Pos)
						ck := convKey{dp, canonType(from), canonType(to)}
						if !seenConv[ck] {
							seenConv[ck] = true
							sum.conversions = append(sum.conversions, boxConv{pos: dp, from: from, to: to})
						}
					}
					_, isFromTP := types.Unalias(from).(*types.TypeParam)
					if isFromTP || !types.IsInterface(from) {
						if hasTypeParam(from) {
							if isGen {
								sum.genericBoxes[enc.Obj] = appendUniqueType(sum.genericBoxes[enc.Obj], from)
							}
						} else {
							noteEscaped(from)
						}
					}
				case events.Convert:
					if ev.Sub == events.ConvName && ev.Type != nil && types.IsInterface(ev.Type) {
						base := f.ValOf(ev.OpByRole(events.RoleBase))
						if base != nil && base.Type != nil {
							if _, isTP := types.Unalias(ev.Type).(*types.TypeParam); !isTP {
								dp := topDeclPos(f, ev.Pos)
								ck := convKey{dp, canonType(base.Type), canonType(ev.Type)}
								if !seenConv[ck] {
									seenConv[ck] = true
									sum.conversions = append(sum.conversions, boxConv{pos: dp, from: base.Type, to: ev.Type})
								}
							}
						}
					}
				case events.Assert:
					base := f.ValOf(ev.OpByRole(events.RoleBase))
					if base != nil && base.Type != nil && ev.Type != nil {
						sum.asserts = append(sum.asserts, assertSite{
							pos:  ev.Pos,
							from: base.Type,
							to:   ev.Type,
						})
					}
				case events.Call:
					if ev.CallKind == events.CallStatic && ev.Func != nil && ev.Func.Origin != nil && len(ev.Func.TypeArgs) > 0 {
						genEdges = append(genEdges, genCallEdge{caller: enc, orig: ev.Func.Origin, typeArgs: ev.Func.TypeArgs})
					}
				case events.Closure:
					if ev.Func != nil && ev.Func.Origin != nil && len(ev.Func.TypeArgs) > 0 {
						genEdges = append(genEdges, genCallEdge{caller: enc, orig: ev.Func.Origin, typeArgs: ev.Func.TypeArgs})
					}
				}
			}
		}
	}

	// Pass 2: propagate generic boxed types across generic call edges to fixed point.
	for range 8 {
		changed := false
		for _, e := range genEdges {
			var calleeBoxes []types.Type
			var calleeTPs *types.TypeParamList
			if localFn := epkg.ByObj[e.orig]; localFn != nil {
				calleeBoxes = sum.genericBoxes[e.orig]
				calleeTPs = localFn.TypeParams
			} else if ops := c.typeParamOps(e.orig); ops.Boxes != 0 || ops.BoxesPtr != 0 {
				for i, ta := range e.typeArgs {
					if i >= 64 {
						break
					}
					bit := uint64(1) << i
					if ops.Boxes&bit != 0 {
						calleeBoxes = append(calleeBoxes, ta)
					}
					if ops.BoxesPtr&bit != 0 {
						calleeBoxes = append(calleeBoxes, types.NewPointer(ta))
					}
				}
			}
			for _, bt := range calleeBoxes {
				inst := bt
				if calleeTPs != nil {
					inst = substType(bt, calleeTPs, e.typeArgs)
				}
				if hasTypeParam(inst) {
					if e.caller != nil && e.caller.Obj != nil && e.caller.TypeParams != nil && e.caller.TypeParams.Len() > 0 {
						prev := len(sum.genericBoxes[e.caller.Obj])
						sum.genericBoxes[e.caller.Obj] = appendUniqueType(sum.genericBoxes[e.caller.Obj], inst)
						if len(sum.genericBoxes[e.caller.Obj]) != prev {
							changed = true
						}
					}
				} else {
					noteEscaped(inst)
				}
			}
		}
		if !changed {
			break
		}
	}

	for _, k := range slices.Sorted(maps.Keys(escapedMap)) {
		sum.escaped = append(sum.escaped, escapedMap[k])
	}
	return sum
}

func appendUniqueType(list []types.Type, t types.Type) []types.Type {
	k := canonType(t)
	for _, ex := range list {
		if canonType(ex) == k {
			return list
		}
	}
	return append(list, t)
}

func (c *checker) localHiddenStrictFromEvents() []hiddenStrictMethod {
	if len(c.contracts) == 0 && len(c.defs) == 0 {
		return nil
	}
	sum := c.getBoxSummary()
	if len(sum.escaped) == 0 {
		return nil
	}
	var out []hiddenStrictMethod
	for _, cand := range sum.escaped {
		typeStr := canonType(cand)
		var pkgPath, typeName string
		var isGeneric bool
		if n := namedOf(cand); n != nil && n.Obj().Pkg() != nil {
			if _, isIface := n.Underlying().(*types.Interface); isIface {
				continue
			}
			pkgPath = n.Obj().Pkg().Path()
			// Only record TypeName if this type is actually declared at package
			// scope; function-local types may shadow an exported package-level
			// type of the same name.
			if n.Obj().Parent() == n.Obj().Pkg().Scope() {
				typeName = n.Obj().Name()
			}
			isGeneric = n.Origin().TypeParams().Len() > 0
		}
		ms := types.NewMethodSet(cand)
		for sel := range ms.Methods() {
			cm, ok := sel.Obj().(*types.Func)
			if !ok || !ast.IsExported(cm.Name()) {
				continue
			}
			sig := methodSigKey(cm.Signature())
			hiddenField := ""
			idx := sel.Index()
			for k := 1; k < len(idx); k++ {
				if field := embedded(cand, idx[:k]); len(c.defsOf(field)) > 0 {
					hiddenField = field[strings.LastIndex(field, ".")+1:]
					break
				}
			}
			if hiddenField != "" {
				out = append(out, hiddenStrictMethod{
					FuncKey:     funcKey(cm),
					PkgPath:     pkgPath,
					TypeName:    typeName,
					Generic:     isGeneric,
					Type:        typeStr,
					Method:      cm.Name(),
					Sig:         sig,
					HiddenField: hiddenField,
				})
				continue
			}
			if why := c.refines(c.effectiveMethodContract(cm), nil); why != "" {
				out = append(out, hiddenStrictMethod{
					FuncKey:  funcKey(cm),
					PkgPath:  pkgPath,
					TypeName: typeName,
					Generic:  isGeneric,
					Type:     typeStr,
					Method:   cm.Name(),
					Sig:      sig,
					Why:      why,
				})
			}
		}
	}
	return out
}
