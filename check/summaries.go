package check

import (
	"go/ast"
	"go/constant"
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
	var ghosts []lower.GhostHint
	for _, d := range c.body {
		ghosts = append(ghosts, lower.GhostHint{
			Pos:    d.pos,
			Verb:   d.verb,
			Text:   d.text,
			Assume: d.assume,
		})
	}
	for lp, ds := range c.loopInvs {
		scopePos := lp.Pos()
		if fs, ok := lp.(*ast.ForStmt); ok && fs.Body != nil {
			scopePos = fs.Body.Lbrace
		}
		for _, d := range ds {
			ghosts = append(ghosts, lower.GhostHint{
				Pos:      d.pos,
				ScopePos: scopePos,
				LoopPos:  lp.Pos(),
				EndPos:   lp.End(),
				Verb:     d.verb,
				Text:     d.text,
				Assume:   d.assume,
				IsLoop:   true,
			})
		}
	}
	epkg, err := lower.Package(c.pass.Fset, c.pkg, c.files, c.info, ghosts)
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

// inferNeverClosedFromEvents finds unexported channel variables and struct
// channel fields in this package that can never be closed or aliased out.
func (c *checker) inferNeverClosedFromEvents() {
	cand := map[*types.Var]bool{}
	fieldOwner := map[*types.Var]*types.Struct{}
	for _, obj := range c.info.Defs {
		switch o := obj.(type) {
		case *types.TypeName:
			if st, ok := o.Type().Underlying().(*types.Struct); ok && o.Pkg() == c.pkg {
				for i := range st.NumFields() {
					fv := st.Field(i)
					if !fv.Exported() {
						if _, ok := fv.Type().Underlying().(*types.Chan); ok {
							cand[fv] = true
							fieldOwner[fv] = st
						}
					}
				}
			}
		case *types.Var:
			if !o.Exported() && o.Pkg() == c.pkg && !o.IsField() && o.Parent() == c.pkg.Scope() {
				if _, ok := o.Type().Underlying().(*types.Chan); ok {
					cand[o] = true
				}
			}
		}
	}
	if len(cand) == 0 {
		return
	}

	var dropStructFields func(t types.Type, seen map[types.Type]bool)
	dropStructFields = func(t types.Type, seen map[types.Type]bool) {
		if t == nil || seen[t] {
			return
		}
		seen[t] = true
		if p, ok := under(t).(*types.Pointer); ok {
			t = p.Elem()
		}
		st, ok := under(t).(*types.Struct)
		if !ok {
			return
		}
		for i := range st.NumFields() {
			fv := st.Field(i)
			delete(cand, fv)
			dropStructFields(fv.Type(), seen)
		}
	}

	// Drop fields of any struct that has an identical unnamed struct literal type
	// in the package (matches original unnamed-struct conversion guard).
	for expr, tv := range c.info.Types {
		if _, isSt := expr.(*ast.StructType); isSt {
			if st, ok := tv.Type.(*types.Struct); ok {
				for fv, owner := range fieldOwner {
					if cand[fv] && st != owner && types.Identical(st, owner) {
						delete(cand, fv)
					}
				}
			}
		}
	}

	epkg := c.eventsPkg()
	if epkg == nil {
		c.neverClosed = cand
		return
	}

	isNilOrMakeChan := func(f *events.Func, id events.ValID) bool {
		v := f.ValOf(id)
		if v == nil {
			return false
		}
		if v.Kind == events.ValConst && v.IsNil {
			return true
		}
		if v.Kind == events.ValLocal && v.DefBlock >= 0 {
			def := f.Blocks[v.DefBlock].Events[v.DefEvent]
			return def.Kind == events.Alloc && def.Sub == events.AllocMakeChan
		}
		return false
	}

	for _, f := range epkg.Funcs {
		if len(cand) == 0 {
			break
		}
		if len(f.Blocks) == 0 {
			continue
		}
		addrOf := map[events.ValID]*types.Var{}
		loadedFrom := map[events.ValID]*types.Var{}
		for i := 1; i < len(f.Vals); i++ {
			v := f.Vals[i]
			if v.Kind == events.ValGlobal {
				if gv, ok := v.Obj.(*types.Var); ok && cand[gv] {
					addrOf[v.ID] = gv
				}
			}
		}
		// Pass 1: locate addresses of candidate fields and loads from candidate addresses.
		for _, b := range f.Blocks {
			for _, ev := range b.Events {
				switch ev.Kind {
				case events.Addr:
					if ev.Sub == events.AddrField && ev.Field != nil && cand[ev.Field] && ev.Result != 0 {
						addrOf[ev.Result] = ev.Field
					}
				case events.Load:
					if ev.Sub == events.LoadMem && ev.Result != 0 {
						if cv := addrOf[ev.OpByRole(events.RoleAddr)]; cv != nil {
							loadedFrom[ev.Result] = cv
						}
					}
				case events.Proj:
					// Reading a chan field out of a value struct copies the channel value.
					if ev.Sub == events.ProjField && ev.Field != nil && cand[ev.Field] && ev.Result != 0 {
						loadedFrom[ev.Result] = ev.Field
					}
				case events.Convert:
					if ev.Type != nil {
						base := f.ValOf(ev.OpByRole(events.RoleBase))
						if base != nil && base.Type != nil && !types.Identical(base.Type, ev.Type) {
							dropStructFields(ev.Type, map[types.Type]bool{})
						}
					}
				}
			}
		}
		if len(addrOf) == 0 && len(loadedFrom) == 0 {
			continue
		}
		// Pass 2: check every use of addrOf and loadedFrom values.
		for _, b := range f.Blocks {
			for _, ev := range b.Events {
				// Any Phi edge or SelectCase using a candidate address/value.
				for _, pe := range ev.PhiEdges {
					if cv := addrOf[pe.Val]; cv != nil {
						delete(cand, cv)
					}
					if cv := loadedFrom[pe.Val]; cv != nil {
						delete(cand, cv)
					}
				}
				for _, sc := range ev.SelectCases {
					if cv := addrOf[sc.Chan]; cv != nil {
						delete(cand, cv)
					}
					// loadedFrom[sc.Chan] is allowed in Select!
					if sc.Dir == events.SelectSend {
						if cv := addrOf[sc.Send]; cv != nil {
							delete(cand, cv)
						}
						if cv := loadedFrom[sc.Send]; cv != nil {
							delete(cand, cv)
						}
					}
				}
				for _, op := range ev.Ops {
					if cv := addrOf[op.Val]; cv != nil {
						allowed := false
						if ev.Kind == events.Load && ev.Sub == events.LoadMem && op.Role == events.RoleAddr {
							allowed = true
						} else if ev.Kind == events.Store && ev.Sub == events.StoreMem && op.Role == events.RoleAddr {
							allowed = isNilOrMakeChan(f, ev.OpByRole(events.RoleValue))
						}
						if !allowed {
							delete(cand, cv)
						}
					}
					if cv := loadedFrom[op.Val]; cv != nil {
						allowed := false
						switch ev.Kind {
						case events.Send, events.Recv:
							allowed = op.Role == events.RoleChan
						case events.BinOp:
							if ev.Op == token.EQL || ev.Op == token.NEQ {
								other := ev.OpByRole(events.RoleY)
								if op.Role == events.RoleY {
									other = ev.OpByRole(events.RoleX)
								}
								if ov := f.ValOf(other); ov != nil && ov.Kind == events.ValConst && ov.IsNil {
									allowed = true
								}
							}
						case events.Call:
							if ev.CallKind == events.CallBuiltin && (ev.Builtin == "len" || ev.Builtin == "cap") && op.Role == events.RoleArg {
								allowed = true
							}
						}
						if !allowed {
							delete(cand, cv)
						}
					}
				}
			}
		}
	}
	c.neverClosed = cand
}

// inferZeroTypeParamsFromEvents computes zeroTypeParamFact for every generic
// function and method in this package from its lowered event stream.
func (c *checker) inferZeroTypeParamsFromEvents() {
	type genEdge struct {
		callee         *types.Func
		args           []types.Type
		safeAppendArgs map[int]bool
		argParamOf     map[int]int
	}
	type genInfo struct {
		fn    *types.Func
		fd    *ast.FuncDecl
		ef    *events.Func
		sig   *types.Signature
		tpBit map[*types.TypeParam]uint
		edges []genEdge
	}

	epkg := c.eventsPkg()
	if epkg == nil {
		return
	}

	var gens []*genInfo
	byOrig := map[*types.Func]*genInfo{}
	for _, file := range c.files {
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body == nil {
				continue
			}
			fn, ok := c.info.Defs[fd.Name].(*types.Func)
			if !ok {
				continue
			}
			sig := fn.Signature()
			if sig.RecvTypeParams().Len() == 0 && sig.TypeParams().Len() == 0 {
				continue
			}
			ef := epkg.ByObj[fn]
			if ef == nil {
				continue
			}
			tpBit := map[*types.TypeParam]uint{}
			var idx uint
			for i := range sig.RecvTypeParams().Len() {
				if idx < 64 {
					tpBit[sig.RecvTypeParams().At(i)] = idx
					idx++
				}
			}
			for i := range sig.TypeParams().Len() {
				if idx < 64 {
					tpBit[sig.TypeParams().At(i)] = idx
					idx++
				}
			}
			g := &genInfo{fn: fn, fd: fd, ef: ef, sig: sig, tpBit: tpBit}
			gens = append(gens, g)
			byOrig[fn] = g
		}
	}
	if len(gens) == 0 {
		return
	}

	// Pre-pass: compute FreshRet / FreshIfNil and per-call slice safety (keyed
	// by call.Lparen) to a fixed point.
	sliceInfo := map[*types.Func]sliceSafety{}
	for range 4 {
		changed := false
		for _, g := range gens {
			ss := c.analyzeSliceSafety(g.fd, g.fd.Body, g.sig, c.typeParamOps)
			sliceInfo[g.fn] = ss
			cur := c.zeroTypeParams[g.fn]
			next := cur
			next.FreshRet = ss.freshRet
			next.FreshIfNil = ss.freshIfNil
			if !zeroOpsEqual(next, cur) {
				c.zeroTypeParams[g.fn] = next
				changed = true
			}
		}
		if !changed {
			break
		}
	}

	isLocalDirectAddr := func(f *events.Func, id events.ValID) bool {
		cur := id
		for range 16 {
			v := f.ValOf(cur)
			if v == nil || v.Kind != events.ValLocal || v.DefBlock < 0 {
				return false
			}
			def := f.Blocks[v.DefBlock].Events[v.DefEvent]
			switch def.Kind {
			case events.Alloc:
				switch def.Sub {
				case events.AllocLocalVar, events.AllocHeapVar, events.AllocCompLit,
					events.AllocSliceLit, events.AllocVarArgs, events.AllocSynthetic:
					return true
				default:
					return false
				}
			case events.Addr:
				switch def.Sub {
				case events.AddrField:
					cur = def.OpByRole(events.RoleBase)
				case events.AddrIndex:
					baseID := def.OpByRole(events.RoleBase)
					bv := f.ValOf(baseID)
					if bv == nil {
						return false
					}
					// Only indexing a pointer-to-array directly rooted in a local Alloc is direct.
					if ptr, ok := under(bv.Type).(*types.Pointer); ok {
						if _, isArr := under(ptr.Elem()).(*types.Array); isArr {
							cur = baseID
							continue
						}
					}
					return false
				default:
					return false
				}
			default:
				return false
			}
		}
		return false
	}

	isVarArgsSlice := func(f *events.Func, id events.ValID) bool {
		v := f.ValOf(id)
		if v == nil || v.Kind != events.ValLocal || v.DefBlock < 0 {
			return false
		}
		def := f.Blocks[v.DefBlock].Events[v.DefEvent]
		if def.Kind == events.Addr && def.Sub == events.AddrSlice {
			if bv := f.ValOf(def.OpByRole(events.RoleBase)); bv != nil && bv.Kind == events.ValLocal && bv.DefBlock >= 0 {
				bdef := f.Blocks[bv.DefBlock].Events[bv.DefEvent]
				return bdef.Kind == events.Alloc && bdef.Sub == events.AllocVarArgs
			}
		}
		return false
	}

	isConstZeroVal := func(f *events.Func, id events.ValID) bool {
		v := f.ValOf(id)
		if v == nil || v.Kind != events.ValConst || v.Const == nil || v.Const.Kind() != constant.Int {
			return false
		}
		n, ok := constant.Int64Val(v.Const)
		return ok && n == 0
	}

	for _, g := range gens {
		fn := g.fn
		tpBit := g.tpBit
		ss := sliceInfo[fn]

		// Index sliceSafety per-call maps by call.Lparen (which matches ev.Pos).
		safeAppendPos := map[token.Pos]bool{}
		for call := range ss.safeAppendCalls {
			safeAppendPos[call.Lparen] = true
		}
		safeCopyPos := map[token.Pos]bool{}
		for call := range ss.safeCopyCalls {
			safeCopyPos[call.Lparen] = true
		}
		appendParamPos := map[token.Pos]int{}
		for call, pi := range ss.appendParamOf {
			appendParamPos[call.Lparen] = pi
		}
		safeArgsPos := map[token.Pos]map[int]bool{}
		for call, m := range ss.safeAppendArgs {
			safeArgsPos[call.Lparen] = m
		}
		argParamPos := map[token.Pos]map[int]int{}
		for call, m := range ss.argParamOf {
			argParamPos[call.Lparen] = m
		}
		// Also include literal/nil/clipped args directly on call sites.
		ast.Inspect(g.fd.Body, func(n ast.Node) bool {
			call, ok := n.(*ast.CallExpr)
			if !ok || (len(call.Args) == 1 && isTuple(c.info, call.Args[0])) {
				return true
			}
			for i, a := range call.Args {
				if c.isSafeAppendBaseExpr(a, c.typeParamOps) {
					m := safeArgsPos[call.Lparen]
					if m == nil {
						m = map[int]bool{}
						safeArgsPos[call.Lparen] = m
					}
					m[i] = true
				}
			}
			return true
		})

		var tpValMask func(t types.Type, seen map[*types.Named]bool) uint64
		tpValMask = func(t types.Type, seen map[*types.Named]bool) uint64 {
			if t == nil {
				return 0
			}
			t = types.Unalias(t)
			if tp, ok := t.(*types.TypeParam); ok {
				if bit, ok := tpBit[tp]; ok {
					return 1 << bit
				}
				return 0
			}
			if n, ok := t.(*types.Named); ok {
				if seen[n] {
					return 0
				}
				seen[n] = true
			}
			switch u := t.Underlying().(type) {
			case *types.Struct:
				var m uint64
				for field := range u.Fields() {
					m |= tpValMask(field.Type(), seen)
				}
				return m
			case *types.Array:
				if u.Len() > 0 {
					return tpValMask(u.Elem(), seen)
				}
			}
			return 0
		}
		valMask := func(t types.Type) uint64 {
			return tpValMask(t, map[*types.Named]bool{})
		}

		ops := zeroTypeParamFact{
			FreshRet:   ss.freshRet,
			FreshIfNil: ss.freshIfNil,
		}

		// Walk g.ef and all nested anonymous function literals inside it.
		var walkFuncs []*events.Func
		var collectFns func(f *events.Func)
		collectFns = func(f *events.Func) {
			walkFuncs = append(walkFuncs, f)
			for _, a := range f.Anons {
				collectFns(a)
			}
		}
		collectFns(g.ef)

		recordRef := func(pos token.Pos, ref *events.FuncRef) {
			if ref == nil {
				return
			}
			orig := ref.Origin
			if orig == nil && ref.Target != nil {
				orig = ref.Target.Origin()
			}
			if orig == nil && ref.Obj != nil {
				orig = ref.Obj.Origin()
			}
			if orig == nil || (orig.Signature().RecvTypeParams().Len() == 0 && orig.Signature().TypeParams().Len() == 0) {
				return
			}
			args := ref.TypeArgs
			if len(args) == 0 {
				return
			}
			callSafeArgs := safeArgsPos[pos]
			callArgParams := argParamPos[pos]
			if orig.Pkg() == c.pkg {
				g.edges = append(g.edges, genEdge{callee: orig, args: args, safeAppendArgs: callSafeArgs, argParamOf: callArgParams})
			} else if cm := c.typeParamOps(orig); !cm.isZero() {
				for i, a := range args {
					if i >= 64 {
						break
					}
					bit := uint64(1) << i
					if cm.Mask&bit != 0 {
						ops.Mask |= valMask(a)
					}
					if cm.ReadsPtr&bit != 0 {
						ops.ReadsPtr |= valMask(a)
					}
					if cm.WritesPtr&bit != 0 {
						ops.WritesPtr |= valMask(a)
					}
					if cm.Copies&bit != 0 {
						ops.Copies |= valMask(a)
					}
					if cm.Addrs&bit != 0 {
						ops.Addrs |= valMask(a)
					}
					if cm.Asserts&bit != 0 {
						ops.Asserts |= valMask(a)
					}
					for _, ap := range cm.AppendParams {
						if ap.TpMask&bit == 0 || callSafeArgs[ap.Param] {
							continue
						}
						if cp, ok := callArgParams[ap.Param]; ok {
							addAppendParam(&ops.AppendParams, cp, valMask(a))
						} else {
							ops.WritesPtr |= valMask(a)
						}
					}
				}
			}
		}

		for _, f := range walkFuncs {
			// Named results and functions whose deferred calls may recover expose
			// zero-initialized results.
			if f.Sig != nil {
				recovering := c.funcMayRecoverEvents(f)
				for v := range f.Sig.Results().Variables() {
					if recovering || (v.Name() != "" && v.Name() != "_") {
						ops.Mask |= valMask(v.Type())
					}
				}
			}
			if len(f.Blocks) == 0 {
				continue
			}

			// Count uses of each ValID, detect param-init allocs, initialized
			// locals, complit init fields/elems, and address-escaping uses.
			useCount := make([]int, len(f.Vals))
			extract0Used := map[events.ValID]bool{}
			allocFirstStore := map[events.ValID]bool{}
			allocFirstUseSeen := map[events.ValID]bool{}
			allocIsParamSlot := map[events.ValID]bool{}
			compLitFieldsInit := map[events.ValID]map[int]bool{}
			compLitElemsInit := map[events.ValID]int{}
			addrEscaped := map[events.ValID]bool{}

			// Also record which ValIDs are defined by AddrField/AddrIndex so we
			// know if an Addr result is used as a pointer value (Addrs) vs only
			// dereferenced by Load/Store.
			for _, b := range f.Blocks {
				for _, ev := range b.Events {
					for _, op := range ev.Ops {
						useCount[op.Val]++
					}
					for _, pe := range ev.PhiEdges {
						useCount[pe.Val]++
					}
					for _, sc := range ev.SelectCases {
						useCount[sc.Chan]++
						if sc.Dir == events.SelectSend {
							useCount[sc.Send]++
						}
					}
				}
			}

			for _, b := range f.Blocks {
				for _, ev := range b.Events {
					if ev.Kind == events.Extract && ev.FieldIndex == 0 && useCount[ev.Result] > 0 {
						extract0Used[ev.OpByRole(events.RoleBase)] = true
					}
					// Track whether an Alloc's very first use is a whole store into it
					// (e.g. parameter copy, `x := expr`, `new(expr)`).
					for _, op := range ev.Ops {
						v := f.ValOf(op.Val)
						if v == nil || v.Kind != events.ValLocal || v.DefBlock < 0 {
							continue
						}
						def := f.Blocks[v.DefBlock].Events[v.DefEvent]
						if def.Kind == events.Alloc && !allocFirstUseSeen[op.Val] {
							allocFirstUseSeen[op.Val] = true
							if ev.Kind == events.Store && ev.Sub == events.StoreMem && op.Role == events.RoleAddr {
								valID := ev.OpByRole(events.RoleValue)
								vv := f.ValOf(valID)
								if vv != nil && vv.Kind == events.ValParam {
									allocIsParamSlot[op.Val] = true
								}
								// Only counts as non-zero init if not storing a zero constant.
								if vv == nil || vv.Kind != events.ValConst || vv.Const != nil {
									allocFirstStore[op.Val] = true
								}
							}
						}
						// Track composite literal field/element init stores.
						if ev.Kind == events.Store && ev.Sub == events.StoreMem && ev.Flags&events.FlagInit != 0 && op.Role == events.RoleAddr {
							if def.Kind == events.Addr && def.Sub == events.AddrField {
								base := def.OpByRole(events.RoleBase)
								m := compLitFieldsInit[base]
								if m == nil {
									m = map[int]bool{}
									compLitFieldsInit[base] = m
								}
								m[def.FieldIndex] = true
							} else if def.Kind == events.Addr && def.Sub == events.AddrIndex {
								base := def.OpByRole(events.RoleBase)
								compLitElemsInit[base]++
							}
						}
						// Detect address-taking (&x, &x.f, &s[i], x.PtrMethod()).
						isDirectDeref := (ev.Kind == events.Load && ev.Sub == events.LoadMem && op.Role == events.RoleAddr) ||
							(ev.Kind == events.Store && ev.Sub == events.StoreMem && op.Role == events.RoleAddr) ||
							(ev.Kind == events.Addr && (ev.Sub == events.AddrField || ev.Sub == events.AddrIndex || ev.Sub == events.AddrSlice) && op.Role == events.RoleBase)
						if !isDirectDeref {
							if def.Kind == events.Alloc || (def.Kind == events.Addr && (def.Sub == events.AddrField || def.Sub == events.AddrIndex)) {
								addrEscaped[op.Val] = true
							}
						}
					}
					for _, pe := range ev.PhiEdges {
						v := f.ValOf(pe.Val)
						if v != nil && v.Kind == events.ValLocal && v.DefBlock >= 0 {
							def := f.Blocks[v.DefBlock].Events[v.DefEvent]
							if def.Kind == events.Alloc || (def.Kind == events.Addr && (def.Sub == events.AddrField || def.Sub == events.AddrIndex)) {
								addrEscaped[pe.Val] = true
							}
						}
					}
				}
			}

			// Propagate addrEscaped down through AddrField/AddrIndex chains? No:
			// if `&x.f` escapes, `addrEscaped[fieldAddr]` is already set, and its
			// element type is `f`'s type. If `&x` escapes, `addrEscaped[allocX]` is set,
			// and its element type is `x`'s type (which covers all fields of `x`).

			for _, b := range f.Blocks {
				for _, ev := range b.Events {
					switch ev.Kind {
					case events.Alloc:
						switch ev.Sub {
						case events.AllocLocalVar, events.AllocHeapVar:
							if !allocFirstStore[ev.Result] && !allocIsParamSlot[ev.Result] && useCount[ev.Result] > 0 {
								// Named result or uninitialized local `var x T`.
								// Skip Go SSA's unnamed result temp allocs (named `tN` with Pos on return).
								v := f.ValOf(ev.Result)
								if v != nil && !strings.HasPrefix(v.Name, "t") || !allocFirstStore[ev.Result] {
									if ev.Type != nil && !allocFirstStore[ev.Result] {
										// Only count if this isn't an unnamed return slot that gets stored before return.
										if !isUnnamedReturnTemp(f, ev.Result) {
											ops.Mask |= valMask(ev.Type)
										}
									}
								}
							}
						case events.AllocNew:
							if !allocFirstStore[ev.Result] {
								ops.Mask |= valMask(ev.Type)
							}
						case events.AllocCompLit:
							switch u := under(ev.Type).(type) {
							case *types.Struct:
								initFields := compLitFieldsInit[ev.Result]
								for i := range u.NumFields() {
									if !initFields[i] {
										ops.Mask |= valMask(u.Field(i).Type())
									}
								}
							case *types.Array:
								if int64(compLitElemsInit[ev.Result]) < u.Len() {
									ops.Mask |= valMask(u.Elem())
								}
							}
						case events.AllocSliceLit:
							if arr, ok := under(ev.Type).(*types.Array); ok {
								if int64(compLitElemsInit[ev.Result]) < arr.Len() {
									ops.Mask |= valMask(arr.Elem())
								}
							}
						case events.AllocMakeSlice:
							switch u := under(ev.Type).(type) {
							case *types.Slice:
								capID := ev.OpByRole(events.RoleCap)
								if capID == 0 {
									capID = ev.OpByRole(events.RoleLen)
								}
								if !isConstZeroVal(f, capID) {
									ops.Mask |= valMask(u.Elem())
								}
							case *types.Array:
								if u.Len() > 0 {
									ops.Mask |= valMask(u.Elem())
								}
							}
						}
						if addrEscaped[ev.Result] && ev.Sub != events.AllocNew && ev.Sub != events.AllocVarArgs && ev.Sub != events.AllocSliceLit && ev.Sub != events.AllocMakeSlice && ev.Sub != events.AllocMakeMap && ev.Sub != events.AllocMakeChan {
							if ev.Type != nil {
								ops.Addrs |= valMask(ev.Type)
							}
						}

					case events.Addr:
						if addrEscaped[ev.Result] && (ev.Sub == events.AddrField || ev.Sub == events.AddrIndex) {
							if v := f.ValOf(ev.Result); v != nil {
								if p, ok := under(v.Type).(*types.Pointer); ok {
									ops.Addrs |= valMask(p.Elem())
								}
							}
						}

					case events.Load:
						switch ev.Sub {
						case events.LoadMem:
							resV := f.ValOf(ev.Result)
							if resV == nil {
								continue
							}
							addrID := ev.OpByRole(events.RoleAddr)
							m := valMask(resV.Type)
							if m != 0 {
								if !isLocalDirectAddr(f, addrID) {
									ops.ReadsPtr |= m
								}
								// Loading a value from memory copies it unless it's
								// loading a freshly constructed composite literal temporary.
								isFreshCompLit := false
								if av := f.ValOf(addrID); av != nil && av.Kind == events.ValLocal && av.DefBlock >= 0 {
									adef := f.Blocks[av.DefBlock].Events[av.DefEvent]
									if adef.Kind == events.Alloc && adef.Sub == events.AllocCompLit {
										isFreshCompLit = true
									}
								}
								if !isFreshCompLit && !isUnnamedReturnTemp(f, addrID) {
									ops.Copies |= m
								}
							}
						case events.LoadMap:
							baseV := f.ValOf(ev.OpByRole(events.RoleBase))
							if baseV != nil {
								if mp, ok := under(baseV.Type).(*types.Map); ok {
									used := useCount[ev.Result] > 0
									if ev.Flags&events.FlagCommaOk != 0 {
										used = extract0Used[ev.Result]
									}
									if used {
										m := valMask(mp.Elem())
										ops.Mask |= m
										ops.Copies |= m
									}
								}
							}
						}

					case events.Store:
						if ev.Sub == events.StoreMem {
							addrID := ev.OpByRole(events.RoleAddr)
							valID := ev.OpByRole(events.RoleValue)
							if vv := f.ValOf(valID); vv != nil {
								m := valMask(vv.Type)
								if m != 0 && !isLocalDirectAddr(f, addrID) {
									ops.WritesPtr |= m
								}
								if m != 0 && vv.Kind == events.ValConst && vv.Const == nil && !vv.IsNil {
									ops.Mask |= m
								}
							}
						}

					case events.Recv:
						if chV := f.ValOf(ev.OpByRole(events.RoleChan)); chV != nil {
							if ch, ok := under(chV.Type).(*types.Chan); ok {
								used := useCount[ev.Result] > 0
								if ev.Flags&events.FlagCommaOk != 0 {
									used = extract0Used[ev.Result]
								}
								if used {
									ops.Mask |= valMask(ch.Elem())
								}
							}
						}

					case events.Assert:
						if ev.Type != nil {
							used := useCount[ev.Result] > 0
							if ev.Flags&events.FlagCommaOk != 0 {
								used = extract0Used[ev.Result]
							}
							if used || ev.Flags&events.FlagCommaOk == 0 {
								ops.Asserts |= valMask(ev.Type)
							}
							if ev.Flags&events.FlagCommaOk != 0 && used {
								ops.Mask |= valMask(ev.Type)
							}
						}

					case events.Convert:
						baseV := f.ValOf(ev.OpByRole(events.RoleBase))
						if baseV != nil && ev.Type != nil {
							from, to := baseV.Type, ev.Type
							if tp, ok := types.Unalias(to).(*types.TypeParam); ok && from != to {
								ops.Mask |= valMask(tp)
							} else if p, ok := under(to).(*types.Pointer); ok {
								if tp, ok := types.Unalias(p.Elem()).(*types.TypeParam); ok && !(baseV.Kind == events.ValConst && baseV.IsNil) {
									if pf, ok := under(from).(*types.Pointer); !ok || types.Unalias(pf.Elem()) != tp {
										ops.Mask |= valMask(tp)
									}
								}
							}
						}

					case events.Closure:
						recordRef(ev.Pos, ev.Func)

					case events.Call:
						switch ev.CallKind {
						case events.CallStatic:
							recordRef(ev.Pos, ev.Func)
						case events.CallBuiltin:
							switch ev.Builtin {
							case "copy":
								if arg0 := ev.OpByRole(events.RoleArg); arg0 != 0 {
									if v0 := f.ValOf(arg0); v0 != nil {
										if sl, ok := under(v0.Type).(*types.Slice); ok {
											m := valMask(sl.Elem())
											if !safeCopyPos[ev.Pos] {
												ops.WritesPtr |= m
											}
											ops.Copies |= m
										}
									}
								}
								for _, op := range ev.Ops {
									if op.Role == events.RoleArg && op.Index == 1 {
										if v1 := f.ValOf(op.Val); v1 != nil {
											if sl, ok := under(v1.Type).(*types.Slice); ok {
												ops.ReadsPtr |= valMask(sl.Elem())
											}
										}
									}
								}
							case "append":
								for _, op := range ev.Ops {
									if op.Role == events.RoleArg && op.Index == 0 {
										if v0 := f.ValOf(op.Val); v0 != nil {
											if sl, ok := under(v0.Type).(*types.Slice); ok {
												m := valMask(sl.Elem())
												ops.Copies |= m
												if !safeAppendPos[ev.Pos] {
													if pi, ok := appendParamPos[ev.Pos]; ok {
														addAppendParam(&ops.AppendParams, pi, m)
													} else {
														ops.WritesPtr |= m
													}
												}
											}
										}
									} else if op.Role == events.RoleArg && op.Index == 1 {
										if !isVarArgsSlice(f, op.Val) {
											if v1 := f.ValOf(op.Val); v1 != nil {
												if sl, ok := under(v1.Type).(*types.Slice); ok {
													ops.ReadsPtr |= valMask(sl.Elem())
												}
											}
										}
									}
								}
							case "clear":
								if arg0 := ev.OpByRole(events.RoleArg); arg0 != 0 {
									if v0 := f.ValOf(arg0); v0 != nil {
										argT := v0.Type
										if sl, ok := under(argT).(*types.Slice); ok {
											m := valMask(sl.Elem())
											ops.Mask |= m
											ops.WritesPtr |= m
										} else if tp, ok := types.Unalias(argT).(*types.TypeParam); ok {
											if it, ok := tp.Constraint().Underlying().(*types.Interface); ok {
												for et := range it.EmbeddedTypes() {
													if un, ok := et.(*types.Union); ok {
														for term := range un.Terms() {
															if sl, ok := under(term.Type()).(*types.Slice); ok {
																m := valMask(sl.Elem())
																ops.Mask |= m
																ops.WritesPtr |= m
															}
														}
													} else if sl, ok := under(et).(*types.Slice); ok {
														m := valMask(sl.Elem())
														ops.Mask |= m
														ops.WritesPtr |= m
													}
												}
											}
										}
									}
								}
							}
						}
					}

					// Any zero-value constant of a type containing T (e.g. `var z T`, `return T{}`).
					for _, op := range ev.Ops {
						if ov := f.ValOf(op.Val); ov != nil && ov.Kind == events.ValConst && ov.Const == nil && !ov.IsNil {
							ops.Mask |= valMask(ov.Type)
						}
					}
					for _, pe := range ev.PhiEdges {
						if ov := f.ValOf(pe.Val); ov != nil && ov.Kind == events.ValConst && ov.Const == nil && !ov.IsNil {
							ops.Mask |= valMask(ov.Type)
						}
					}
				}
			}
		}
		c.zeroTypeParams[fn] = ops
	}

	// Fixed-point propagation over intra-package generic call edges.
	changed := true
	for changed {
		changed = false
		for _, g := range gens {
			cur := c.zeroTypeParams[g.fn]
			next := cur
			next.AppendParams = slices.Clone(cur.AppendParams)
			var tpValMask func(t types.Type, seen map[*types.Named]bool) uint64
			tpValMask = func(t types.Type, seen map[*types.Named]bool) uint64 {
				if t == nil {
					return 0
				}
				t = types.Unalias(t)
				if tp, ok := t.(*types.TypeParam); ok {
					if bit, ok := g.tpBit[tp]; ok {
						return 1 << bit
					}
					return 0
				}
				if n, ok := t.(*types.Named); ok {
					if seen[n] {
						return 0
					}
					seen[n] = true
				}
				switch u := t.Underlying().(type) {
				case *types.Struct:
					var m uint64
					for field := range u.Fields() {
						m |= tpValMask(field.Type(), seen)
					}
					return m
				case *types.Array:
					if u.Len() > 0 {
						return tpValMask(u.Elem(), seen)
					}
				}
				return 0
			}
			for _, e := range g.edges {
				cm := c.zeroTypeParams[e.callee]
				if cm.isZero() {
					continue
				}
				for i, a := range e.args {
					if i >= 64 {
						break
					}
					bit := uint64(1) << i
					if cm.Mask&bit != 0 {
						next.Mask |= tpValMask(a, map[*types.Named]bool{})
					}
					if cm.ReadsPtr&bit != 0 {
						next.ReadsPtr |= tpValMask(a, map[*types.Named]bool{})
					}
					if cm.WritesPtr&bit != 0 {
						next.WritesPtr |= tpValMask(a, map[*types.Named]bool{})
					}
					if cm.Copies&bit != 0 {
						next.Copies |= tpValMask(a, map[*types.Named]bool{})
					}
					if cm.Addrs&bit != 0 {
						next.Addrs |= tpValMask(a, map[*types.Named]bool{})
					}
					if cm.Asserts&bit != 0 {
						next.Asserts |= tpValMask(a, map[*types.Named]bool{})
					}
					for _, ap := range cm.AppendParams {
						if ap.TpMask&bit == 0 || e.safeAppendArgs[ap.Param] {
							continue
						}
						if cp, ok := e.argParamOf[ap.Param]; ok {
							addAppendParam(&next.AppendParams, cp, tpValMask(a, map[*types.Named]bool{}))
						} else {
							next.WritesPtr |= tpValMask(a, map[*types.Named]bool{})
						}
					}
				}
			}
			if !zeroOpsEqual(next, cur) {
				c.zeroTypeParams[g.fn] = next
				changed = true
			}
		}
	}

	// Exported generic boxing summary (Boxes / BoxesPtr) from lowered events.
	if sum := c.getBoxSummary(); len(sum.genericBoxes) > 0 {
		for _, g := range gens {
			btypes := sum.genericBoxes[g.fn]
			if len(btypes) == 0 {
				continue
			}
			cur := c.zeroTypeParams[g.fn]
			for _, bt := range btypes {
				u := types.Unalias(bt)
				if tp, ok := u.(*types.TypeParam); ok {
					if bit, ok := g.tpBit[tp]; ok {
						cur.Boxes |= 1 << bit
					}
				} else if p, ok := u.(*types.Pointer); ok {
					if tp, ok := types.Unalias(p.Elem()).(*types.TypeParam); ok {
						if bit, ok := g.tpBit[tp]; ok {
							cur.BoxesPtr |= 1 << bit
						}
					}
				}
			}
			c.zeroTypeParams[g.fn] = cur
		}
	}

	for _, g := range gens {
		if m := c.zeroTypeParams[g.fn]; !m.isZero() && (g.fn.Exported() || g.fn.Signature().Recv() != nil) {
			fact := m
			c.pass.ExportObjectFact(g.fn, &fact)
		}
	}
}

// isUnnamedReturnTemp reports whether id is an SSA-synthesized unnamed result
// local (allocated in the entry block, only stored before RunDefers/Return and
// loaded directly into Return).
func isUnnamedReturnTemp(f *events.Func, id events.ValID) bool {
	v := f.ValOf(id)
	if v == nil || v.Kind != events.ValLocal || v.DefBlock != 0 {
		return false
	}
	def := f.Blocks[0].Events[v.DefEvent]
	if def.Kind != events.Alloc || def.Sub != events.AllocLocalVar {
		return false
	}
	// go/ssa names unnamed return temps "tN" (whereas user vars have their Go identifier name).
	if !strings.HasPrefix(v.Name, "t") || len(v.Name) < 2 || v.Name[1] < '0' || v.Name[1] > '9' {
		return false
	}
	// Verify every load from id is only used as a Return result.
	loaded := map[events.ValID]bool{}
	for _, b := range f.Blocks {
		for _, ev := range b.Events {
			for _, op := range ev.Ops {
				if op.Val == id {
					if ev.Kind == events.Load && ev.Sub == events.LoadMem && op.Role == events.RoleAddr {
						loaded[ev.Result] = true
					} else if ev.Kind == events.Store && ev.Sub == events.StoreMem && op.Role == events.RoleAddr {
						// ok
					} else {
						return false
					}
				}
				if loaded[op.Val] && ev.Kind != events.Return {
					return false
				}
			}
		}
	}
	return len(loaded) > 0
}

// funcMayRecoverEvents reports whether any deferred call in f can execute recover().
func (c *checker) funcMayRecoverEvents(f *events.Func) bool {
	if f.RecoverBlock < 0 {
		return false
	}
	hasRecoverBuiltin := func(g *events.Func) bool {
		if g == nil {
			return false
		}
		for _, b := range g.Blocks {
			for _, ev := range b.Events {
				if ev.Kind == events.Call && ev.CallKind == events.CallBuiltin && ev.Builtin == "recover" {
					return true
				}
			}
		}
		return false
	}
	for _, b := range f.Blocks {
		for _, ev := range b.Events {
			if ev.Kind != events.Call || ev.Sub != events.CallDefer {
				continue
			}
			switch ev.CallKind {
			case events.CallBuiltin:
				if ev.Builtin == "recover" {
					return true
				}
			case events.CallStatic:
				if ev.Func == nil {
					return true
				}
				if ev.Func.Anon != nil {
					if hasRecoverBuiltin(ev.Func.Anon) {
						return true
					}
					continue
				}
				if ev.Func.Obj != nil {
					if c.recovers[funcKey(ev.Func.Obj)] {
						return true
					}
					continue
				}
				if ev.Func.Target != nil {
					if c.recovers[funcKey(ev.Func.Target)] {
						return true
					}
					continue
				}
				return true
			case events.CallIndirect:
				// Check if callee comes directly from a local Closure literal.
				calleeV := f.ValOf(ev.OpByRole(events.RoleCallee))
				if calleeV != nil && calleeV.Kind == events.ValLocal && calleeV.DefBlock >= 0 {
					def := f.Blocks[calleeV.DefBlock].Events[calleeV.DefEvent]
					if def.Kind == events.Closure && def.Func != nil && def.Func.Anon != nil {
						if hasRecoverBuiltin(def.Func.Anon) {
							return true
						}
						continue
					}
				}
				return true
			case events.CallInvoke:
				return true
			}
		}
	}
	return false
}

// checkMethodExprsFromEvents checks method expressions kept as function values
// (lowered to Closure with FuncThunk or FuncWrapper). When a promoted method
// expression traverses an embedded path with access rules (owned, guarded,
// on read/write, confined) or a lock definition (guards/guarded/where), keeping
// the method expression as a value would bypass those checks.
func (c *checker) checkMethodExprsFromEvents() {
	if len(c.ops) == 0 && len(c.defs) == 0 && len(c.confined) == 0 {
		return
	}
	epkg := c.eventsPkg()
	if epkg == nil {
		return
	}
	for _, f := range epkg.Funcs {
		for _, b := range f.Blocks {
			for _, ev := range b.Events {
				if ev.Kind != events.Closure || ev.Func == nil {
					continue
				}
				if ev.Func.Kind != events.FuncThunk && ev.Func.Kind != events.FuncWrapper {
					continue
				}
				recvTy := ev.Func.ReceiverTy
				target := ev.Func.Target
				if recvTy == nil || target == nil {
					continue
				}
				obj, idx, _ := types.LookupFieldOrMethod(recvTy, true, c.pkg, target.Name())
				if obj == nil || len(idx) <= 1 {
					continue
				}
				t := recvTy
				curKey := typeKey(t)
				for _, fi := range idx[:len(idx)-1] {
					if p, ok := t.Underlying().(*types.Pointer); ok {
						t = p.Elem()
						curKey = typeKey(t)
					}
					if c.opKey(curKey, "read") != nil || c.opKey(curKey, "write") != nil {
						c.errorf(ev.Pos, "method expression %s.%s as a value would bypass access rules on %s",
							types.TypeString(recvTy, nil), target.Name(), curKey)
						break
					}
					st, ok := t.Underlying().(*types.Struct)
					if !ok || fi < 0 || fi >= st.NumFields() {
						break
					}
					fd := st.Field(fi)
					fk := fieldKeyOf(curKey, fd)
					if len(c.defsOf(fk)) > 0 || c.confined[fk] || c.opKey(fk, "read") != nil || c.opKey(fk, "write") != nil {
						c.errorf(ev.Pos, "method expression %s.%s as a value would bypass rules on %s",
							types.TypeString(recvTy, nil), target.Name(), fd.Name())
						break
					}
					curKey = fieldTypeKey(curKey, fd)
					t = fd.Type()
				}
			}
		}
	}
}
