package check

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"
)

// hasConfined reports whether t (or a nested struct/array inside it) contains a
// //pact:confined field, returning the enclosing struct type and field name.
func (c *checker) hasConfined(t types.Type) (types.Type, string) {
	if t == nil || len(c.confined) == 0 {
		return nil, ""
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		if k := typeKey(t); k != "" {
			for _, ck := range slices.Sorted(maps.Keys(c.confined)) {
				if strings.HasPrefix(ck, k+".") || strings.HasPrefix(ck, k+"$") {
					return t, strings.ReplaceAll(ck[len(k)+1:], "$", ".")
				}
			}
		}
		for fd := range u.Fields() {
			if found, name := c.hasConfined(fd.Type()); found != nil {
				return found, fd.Name() + "." + name
			}
		}
	case *types.Array:
		return c.hasConfined(u.Elem())
	}
	return nil, ""
}

func (f *fn) copiedConfined(pos token.Pos, t types.Type) {
	if t == nil || isPtr(t) || len(f.confined) == 0 {
		return
	}
	if st, field := f.hasConfined(t); st != nil {
		f.report(pos, "copying a %s would copy its confined field %s", f.checker.str(st), field)
	}
}

func (f *fn) markFresh(t term) {
	if t == "" || t == "nil" {
		return
	}
	f.st.fresh[t] = t
}

func (f *fn) propagateFresh(dst, src term) {
	if dst == "" || dst == "nil" || src == "" {
		return
	}
	if a, ok := f.st.freshOf(src); ok {
		f.st.fresh[dst] = a
	}
}

func (f *fn) escapeFresh(t term) {
	if t == "" || len(f.st.fresh) == 0 {
		return
	}
	a, ok := f.st.freshOf(t)
	if !ok {
		return
	}
	for k, v := range f.st.fresh {
		if v == a {
			delete(f.st.fresh, k)
		}
	}
	delete(f.st.freshColls, a)
}

func (f *fn) recordFreshColl(alloc term, m *freshCollMeta) {
	if alloc == "" || m == nil {
		return
	}
	if f.st.freshColls == nil {
		f.st.freshColls = map[term]*freshCollMeta{}
	}
	f.st.freshColls[alloc] = m
}

func (f *fn) freshCollOf(t term) (*freshCollMeta, term, bool) {
	a, ok := f.st.freshOf(t)
	if !ok {
		return nil, "", false
	}
	m := f.st.freshColls[a]
	return m, a, m != nil
}

func (f *fn) fieldElemTethers(t term) []tether {
	var out []tether
	for _, th := range f.st.tethersOf(t) {
		if th.tok.name == fieldInvTok && f.hasFieldElemInvariants(th.field) {
			out = append(out, th)
		}
	}
	return out
}

func (f *fn) fieldMapTethers(t term) []tether {
	var out []tether
	for _, th := range f.st.tethersOf(t) {
		if th.tok.name == fieldInvTok && f.hasFieldMapInvariants(th.field) {
			out = append(out, th)
		}
	}
	return out
}

func (f *fn) fieldInvLabel(fk string) string {
	if i := strings.LastIndex(fk, "."); i >= 0 {
		return fk[i+1:]
	}
	return fk
}

func (f *fn) addTether(dst term, th tether) {
	if dst == "" || dst == "nil" {
		return
	}
	addTetherTo(f.st.tied, dst, th)
}

func (f *fn) addTethers(dst term, ths []tether) {
	for _, th := range ths {
		f.addTether(dst, th)
	}
}

func (f *fn) propagateTethers(dst, src term) {
	if dst == "" || dst == "nil" || src == "" {
		return
	}
	for _, th := range f.st.tethersOf(src) {
		addTetherTo(f.st.tied, dst, th)
	}
}

// expireTethers marks any live tether tied to the consumed/cleared non-Fact
// token as expired so re-acquiring the token later does not revive stale views.
func (f *fn) expireTethers(tokName string, tokArgs []term) {
	if len(f.st.tied) == 0 || tokName == "" {
		return
	}
	baseName, _ := strings.CutPrefix(tokName, readPrefix)
	if baseName == "" || f.kind(baseName) == Fact {
		return
	}
	for k, ths := range f.st.tied {
		changed := false
		for _, th := range ths {
			if th.expired || th.tok.name != baseName {
				continue
			}
			thArgs := th.tok.terms()
			if len(thArgs) != len(tokArgs) {
				continue
			}
			same := true
			for i := range tokArgs {
				if thArgs[i] != tokArgs[i] && !f.st.entails(eq(thArgs[i], tokArgs[i])) {
					same = false
					break
				}
			}
			if same {
				changed = true
				break
			}
		}
		if !changed {
			continue
		}
		rebuilt := map[term][]tether{}
		for _, th := range ths {
			if !th.expired && th.tok.name == baseName {
				thArgs := th.tok.terms()
				if len(thArgs) == len(tokArgs) {
					same := true
					for i := range tokArgs {
						if thArgs[i] != tokArgs[i] && !f.st.entails(eq(thArgs[i], tokArgs[i])) {
							same = false
							break
						}
					}
					if same {
						th.expired = true
					}
				}
			}
			addTetherTo(rebuilt, k, th)
		}
		f.st.tied[k] = rebuilt[k]
	}
}

// fieldTethers returns the tether(s) derived from the access rules on struct key
// baseKey for confined field fieldKey on owner term.
func (f *fn) fieldTethers(baseKey, fieldKey string, owner term) []tether {
	op := f.opKey(baseKey, "write")
	readOnly := false
	if op == nil {
		op = f.opKey(baseKey, "read")
		readOnly = true
	}
	if op == nil {
		return nil
	}
	if owner == "" {
		return []tether{{tok: tok{name: confinedLostTok}, field: fieldKey, readOnly: readOnly}}
	}
	b := binding{{valuePH, owner}}
	var out []tether
	for _, cl := range op.Clauses {
		for _, a := range cl.A {
			a = b.assert(a)
			if a.Token == "" {
				continue
			}
			full, wasRead := strings.CutPrefix(a.Token, readPrefix)
			th := tether{
				tok:      mkTok(full, a.Args),
				field:    fieldKey,
				owner:    owner,
				readOnly: readOnly || wasRead,
			}
			if !slices.Contains(out, th) {
				out = append(out, th)
			}
		}
	}
	return out
}

func (f *fn) tetherTokStr(th tether, read bool) string {
	if th.tok.name == confinedLostTok {
		return "its guard"
	}
	if th.tok.name == fieldInvTok {
		return "the invariant on " + f.fieldInvLabel(th.field)
	}
	name := th.tok.name
	if read && f.kind(name) != Fact {
		name = readPrefix + name
	}
	return f.str(Assert{Token: name, Args: th.tok.terms()})
}

// checkTetherEscape reports if t is tethered and invalidates any freshness on t.
func (f *fn) checkTetherEscape(action string, t term, pos token.Pos) {
	f.escapeFresh(t)
	for _, th := range f.st.tethersOf(t) {
		if th.tok.name == fieldInvTok {
			f.report(pos, "%s would escape %s", action, f.tetherTokStr(th, false))
			continue
		}
		f.report(pos, "%s would escape its guard %s", action, f.tetherTokStr(th, false))
	}
}

// checkDefPtrStore enforces unaliased ingress into a pointer/interface field
// that defines abstract tokens (//pact:where or //pact:guards).
// It returns true when a fresh non-nil allocation was transferred into the field.
func (f *fn) checkDefPtrStore(targetDesc, fieldKey string, rhs term, rhsExpr ast.Expr, pos token.Pos) bool {
	if rhs == "nil" || (rhsExpr != nil && f.info.Types[rhsExpr].IsNil()) || (rhs != "" && f.st.entails(eq(rhs, "nil"))) {
		return false
	}
	rhsLabel := "this value"
	if rhsExpr != nil {
		rhsLabel = src(rhsExpr)
	} else if rhs != "" {
		rhsLabel = f.describe(rhs)
	}
	if alloc, ok := f.st.freshOf(rhs); ok {
		var aliases []term
		for k, v := range f.st.fresh {
			if v == alloc {
				aliases = append(aliases, k)
				delete(f.st.fresh, k)
			}
		}
		th := tether{tok: tok{name: confinedLostTok}, field: fieldKey, expired: true}
		for _, k := range aliases {
			f.addTether(k, th)
		}
		f.addTether(rhs, th)
		return true
	}
	f.report(pos, "storing %s in %s would let its rules be used through another name", rhsLabel, targetDesc)
	return false
}

// checkConfinedStore enforces unaliased ingress into a //pact:confined field.
func (f *fn) checkConfinedStore(targetDesc, fieldKey, baseKey string, owner term, rhs term, rhsExpr ast.Expr, pos token.Pos) {
	if rhs == "nil" || (rhsExpr != nil && f.info.Types[rhsExpr].IsNil()) || (rhs != "" && f.st.entails(eq(rhs, "nil"))) {
		return
	}
	rhsLabel := "this value"
	if rhsExpr != nil {
		rhsLabel = src(rhsExpr)
	} else if rhs != "" {
		rhsLabel = f.describe(rhs)
	}
	// Case 1: fresh local allocation — consume freshness and tether all local aliases to this confined field.
	if alloc, ok := f.st.freshOf(rhs); ok {
		ths := f.fieldTethers(baseKey, fieldKey, owner)
		var aliases []term
		for k, v := range f.st.fresh {
			if v == alloc {
				aliases = append(aliases, k)
				delete(f.st.fresh, k)
			}
		}
		for _, k := range aliases {
			f.addTethers(k, ths)
		}
		f.addTethers(rhs, ths)
		return
	}
	// Case 2: already tethered exclusively to this exact same confined field & owner (e.g. s.mu.items = append(s.mu.items, x)).
	if ths := f.st.tethersOf(rhs); len(ths) > 0 {
		same := owner != ""
		for _, th := range ths {
			if th.tok.name == fieldInvTok {
				if th.field != fieldKey || !f.fieldCollOwnerMatches(fieldKey, th.owner, owner) {
					same = false
					break
				}
				continue
			}
			if th.expired || th.readOnly || th.field != fieldKey || th.owner == "" || !f.st.entails(eq(th.owner, owner)) {
				same = false
				break
			}
		}
		if same {
			return
		}
		for _, th := range ths {
			if th.tok.name == fieldInvTok {
				f.report(pos, "storing %s into confined field %s would escape %s", rhsLabel, targetDesc, f.tetherTokStr(th, false))
				continue
			}
			f.report(pos, "storing %s into confined field %s would escape its guard %s", rhsLabel, targetDesc, f.tetherTokStr(th, false))
		}
		return
	}
	// Case 3: non-fresh, untethered value — may be aliased outside the guard.
	f.report(pos, "storing %s into confined field %s may alias it outside its guard; pass a fresh value or clone it", rhsLabel, targetDesc)
}

// checkFieldCollStore enforces unaliased, element-checked ingress into a struct
// slice or map field carrying a context-bound element/map invariant.
func (f *fn) checkFieldCollStore(targetDesc, fk string, owner, rhs term, fieldTy types.Type, keepFresh bool, pos token.Pos) {
	if rhs == "nil" || (rhs != "" && f.st.entails(eq(rhs, "nil"))) {
		return
	}
	rhsLabel := "this value"
	if rhs != "" {
		rhsLabel = f.describe(rhs)
	}
	isSlice := f.hasFieldElemInvariants(fk)
	var elemTy types.Type
	if fieldTy != nil {
		switch u := fieldTy.Underlying().(type) {
		case *types.Slice:
			elemTy = u.Elem()
		case *types.Map:
			elemTy = u.Elem()
		}
	}
	invTh := tether{tok: tok{name: fieldInvTok}, field: fk, owner: owner}

	// Case 1: fresh local allocation — verify its elements and tether all local aliases.
	if alloc, ok := f.st.freshOf(rhs); ok {
		fm := f.st.freshColls[alloc]
		if fm == nil || fm.tainted {
			f.report(pos, "storing %s into %s may bypass its element invariant", rhsLabel, targetDesc)
		} else {
			switch fm.kind {
			case "sliceLit":
				if isSlice {
					for _, e := range fm.elems {
						f.checkFieldElemInvariants(fk, owner, e, pos, targetDesc)
					}
					if fm.hasZero {
						f.checkFieldZeroElemInvariants(fk, owner, elemTy, pos, targetDesc)
					}
				}
			case "makeSlice":
				if isSlice {
					for _, e := range fm.elems {
						f.checkFieldElemInvariants(fk, owner, e, pos, targetDesc)
					}
					if rhs == "" || !f.st.entails(eq("len("+rhs+")", zero)) {
						f.checkFieldZeroElemInvariants(fk, owner, elemTy, pos, targetDesc)
					}
				}
			case "makeMap":
				if !isSlice {
					for i, e := range fm.elems {
						var k term
						if i < len(fm.keys) {
							k = fm.keys[i]
						}
						f.checkFieldMapInvariants(fk, owner, k, e, pos, targetDesc)
					}
				}
			case "clone":
				matched := false
				if fm.cloneSrc != "" {
					for _, th := range f.st.tethersOf(fm.cloneSrc) {
						if th.tok.name == fieldInvTok && th.field == fk && f.fieldCollOwnerMatches(fk, th.owner, owner) {
							matched = true
							break
						}
					}
				}
				if !matched {
					f.report(pos, "storing %s into %s would bypass its element invariant", rhsLabel, targetDesc)
				} else if isSlice && fm.hasZero {
					f.checkFieldZeroElemInvariants(fk, owner, elemTy, pos, targetDesc)
				}
			default:
				f.report(pos, "storing %s into %s may bypass its element invariant", rhsLabel, targetDesc)
			}
		}
		var aliases []term
		for k, v := range f.st.fresh {
			if v == alloc {
				aliases = append(aliases, k)
				if !keepFresh {
					delete(f.st.fresh, k)
				}
			}
		}
		if !keepFresh {
			delete(f.st.freshColls, alloc)
		}
		for _, k := range aliases {
			f.addTether(k, invTh)
		}
		f.addTether(rhs, invTh)
		return
	}

	// Case 2: already tethered to the same field with matching const context.
	if ths := f.st.tethersOf(rhs); len(ths) > 0 {
		matched := false
		for _, th := range ths {
			if th.tok.name == fieldInvTok {
				if th.field == fk && f.fieldCollOwnerMatches(fk, th.owner, owner) {
					matched = true
				} else {
					f.report(pos, "storing %s into %s would escape %s", rhsLabel, targetDesc, f.tetherTokStr(th, false))
					return
				}
			} else if !f.confined[fk] {
				f.report(pos, "storing %s into %s would escape its guard %s", rhsLabel, targetDesc, f.tetherTokStr(th, false))
				return
			}
		}
		if matched {
			return
		}
	}

	// Case 3: non-fresh, untethered slice/map — may contain unchecked elements or be aliased.
	f.report(pos, "storing %s into %s may bypass its element invariant; use a fresh slice or map, or nil", rhsLabel, targetDesc)
}

func isShallowReadOnlyClone(fk string) bool {
	switch fk {
	case "maps.Clone", "slices.Clone", "slices.Concat", "slices.Repeat", "bytes.Clone":
		return true
	}
	return false
}

func isFreshStdlibReturn(fk string) bool {
	switch fk {
	case "maps.Clone", "slices.Clone", "slices.Concat", "slices.Repeat", "bytes.Clone",
		"strings.Split", "strings.SplitN", "strings.SplitAfter", "strings.SplitAfterN", "strings.Fields":
		return true
	}
	return false
}

func (f *fn) checkConfinedReturn(vals []term, b binding, pos token.Pos) {
	if len(f.st.tied) == 0 {
		return
	}
	matchesClause := func(i int, th tether) bool {
		if f.contract == nil || th.tok.name == confinedLostTok || th.expired {
			return false
		}
		thArgs := th.tok.terms()
		for _, cl := range f.contract.Clauses {
			if cl.Verb != "confined" || cl.Param != i || len(cl.A) != 1 {
				continue
			}
			a := b.assert(cl.A[0])
			full, wasRead := strings.CutPrefix(a.Token, readPrefix)
			clReadOnly := cl.Op == "read" || wasRead
			if th.readOnly && !clReadOnly {
				continue
			}
			if full != th.tok.name || len(a.Args) != len(thArgs) {
				continue
			}
			eqAll := true
			for j := range a.Args {
				if !f.st.entails(eq(a.Args[j], thArgs[j])) {
					eqAll = false
					break
				}
			}
			if eqAll {
				return true
			}
		}
		return false
	}
	for i, t := range vals {
		for _, th := range f.st.tethersOf(t) {
			if th.tok.name == fieldInvTok {
				f.report(pos, "returning %s would escape %s", f.describe(t), f.tetherTokStr(th, false))
				continue
			}
			if !matchesClause(i, th) {
				f.report(pos, "returning %s would escape its guard %s", f.describe(t), f.tetherTokStr(th, false))
			}
		}
	}
}
