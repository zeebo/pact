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

func (f *fn) copiedExprConfined(e ast.Expr, t types.Type) {
	if t == nil || isPtr(t) || len(f.confined) == 0 {
		return
	}
	switch ast.Unparen(e).(type) {
	case *ast.Ident, *ast.SelectorExpr, *ast.IndexExpr:
		f.copiedConfined(e.Pos(), t)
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
	name := th.tok.name
	if read && f.kind(name) != Fact {
		name = readPrefix + name
	}
	return f.str(Assert{Token: name, Args: th.tok.terms()})
}

// checkTetherAccess verifies that every tether on t allows reading or writing.
func (f *fn) checkTetherAccess(e ast.Expr, t term, pos token.Pos, write bool) {
	ths := f.st.tethersOf(t)
	if len(ths) == 0 {
		return
	}
	what := "reading"
	if write {
		what = "writing"
	}
	label := "this value"
	if e != nil {
		label = src(e)
	}
	for _, th := range ths {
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

// checkTetherEscape reports if t is tethered and invalidates any freshness on t.
func (f *fn) checkTetherEscape(action string, t term, pos token.Pos) {
	f.escapeFresh(t)
	for _, th := range f.st.tethersOf(t) {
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
			if th.expired || th.readOnly || th.field != fieldKey || th.owner == "" || !f.st.entails(eq(th.owner, owner)) {
				same = false
				break
			}
		}
		if same {
			return
		}
		for _, th := range ths {
			f.report(pos, "storing %s into confined field %s would escape its guard %s", rhsLabel, targetDesc, f.tetherTokStr(th, false))
		}
		return
	}
	// Case 3: non-fresh, untethered value — may be aliased outside the guard.
	f.report(pos, "storing %s into confined field %s may alias it outside its guard; pass a fresh value or clone it", rhsLabel, targetDesc)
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

// checkConfinedCall checks receiver and argument tethers and freshness for a call.
func (f *fn) checkConfinedCall(e *ast.CallExpr, fun *types.Func, ct *Contract, sig *types.Signature, ops []term, name string) {
	if len(f.st.tied) == 0 && len(f.st.fresh) == 0 {
		return
	}
	fk := ""
	if fun != nil {
		fk = funcKey(fun)
	}
	// Special shallow-noescape stdlib helpers whose generic signatures can't promise
	// deep never-return but never alias the container's backing storage.
	if isShallowReadOnlyClone(fk) {
		for i := 1; i < len(ops); i++ {
			if ops[i] == "" {
				continue
			}
			if len(f.st.tethersOf(ops[i])) > 0 {
				var arg ast.Expr
				if i-1 < len(e.Args) {
					arg = e.Args[i-1]
				}
				f.checkTetherAccess(arg, ops[i], e.Pos(), false)
			}
		}
		return
	}
	switch fk {
	case "slices.Clip", "slices.Grow":
		if len(ops) > 1 && ops[1] != "" {
			var arg ast.Expr
			if len(e.Args) > 0 {
				arg = e.Args[0]
			}
			f.checkTetherAccess(arg, ops[1], e.Pos(), false)
		}
		return
	case "slices.Delete":
		if len(ops) > 1 && ops[1] != "" {
			var arg ast.Expr
			if len(e.Args) > 0 {
				arg = e.Args[0]
			}
			f.checkTetherAccess(arg, ops[1], e.Pos(), true)
		}
		return
	}

	// Receiver (slot 0 -> param index -1).
	shift := 0
	if s, ok := called(f.info, e).(*ast.SelectorExpr); ok {
		if sel := f.info.Selections[s]; sel != nil && sel.Kind() == types.MethodExpr {
			shift = 1
		}
	}
	checkSlot := func(t term, paramIdx int, arg ast.Expr, pos token.Pos) {
		if t == "" {
			return
		}
		noEsc := f.checker.funcNoEscape(fun, ct, paramIdx)
		if !noEsc {
			f.escapeFresh(t)
		}
		ths := f.st.tethersOf(t)
		if len(ths) == 0 {
			return
		}
		label := f.describe(t)
		if arg != nil {
			label = src(arg)
		}
		if !noEsc {
			for _, th := range ths {
				if th.tok.name == confinedLostTok {
					f.report(pos, "passing %s to %s would escape its guard (parameter must promise noescape)", label, name)
				} else {
					f.report(pos, "passing %s to %s would escape its guard %s (parameter must promise noescape)", label, name, f.tetherTokStr(th, false))
				}
			}
			return
		}
		write := !f.checker.funcNever(fun, ct, paramIdx, "write")
		f.checkTetherAccess(arg, t, pos, write)
	}

	if len(ops) > 0 && ops[0] != "" {
		var recvArg ast.Expr
		if shift == 1 && len(e.Args) > 0 {
			recvArg = e.Args[0]
		} else if s, ok := called(f.info, e).(*ast.SelectorExpr); ok {
			recvArg = s.X
		}
		checkSlot(ops[0], -1, recvArg, e.Pos())
	}
	tupleArg := len(e.Args) == 1 && isTuple(f.info, e.Args[0])
	nParams := 0
	if sig != nil {
		nParams = sig.Params().Len()
	}
	for i := 1; i < len(ops); i++ {
		if ops[i] == "" {
			continue
		}
		pIdx := i - 1
		if sig != nil && sig.Variadic() && nParams > 0 && pIdx >= nParams-1 {
			pIdx = nParams - 1
		}
		var arg ast.Expr
		argPos := e.Pos()
		if !tupleArg && i-1+shift < len(e.Args) {
			arg = e.Args[i-1+shift]
			argPos = arg.Pos()
		}
		checkSlot(ops[i], pIdx, arg, argPos)
	}
}

// applyConfinedCallPost applies //pact:confined return clauses and stdlib
// freshness/tether propagation after a call.
func (f *fn) applyConfinedCallPost(e *ast.CallExpr, fun *types.Func, ct *Contract, b binding, places map[string][]placeCand, ops, out []term, name string) {
	if len(out) == 0 {
		return
	}
	ensureOut := func(i int) term {
		if out[i] == "" {
			out[i] = f.fresh(e.Lparen, i, name)
		}
		return out[i]
	}
	if ct != nil {
		for _, cl := range ct.Clauses {
			if cl.Verb != "confined" || cl.Param < 0 || cl.Param >= len(out) {
				continue
			}
			r := ensureOut(cl.Param)
			for _, a := range f.line(e, cl, b, places) {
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
	if fun == nil {
		return
	}
	fk := funcKey(fun)
	if isFreshStdlibReturn(fk) {
		r := ensureOut(0)
		f.markFresh(r)
		return
	}
	switch fk {
	case "slices.Clip", "slices.Grow", "slices.Delete":
		if len(ops) > 1 && ops[1] != "" {
			if len(f.st.tethersOf(ops[1])) > 0 {
				r := ensureOut(0)
				f.propagateTethers(r, ops[1])
			} else if _, ok := f.st.freshOf(ops[1]); ok {
				r := ensureOut(0)
				f.propagateFresh(r, ops[1])
			}
		}
	}
}

// checkConfinedReturn verifies that every tethered return value is covered by
// a matching //pact:confined clause on the enclosing function.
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
			if !matchesClause(i, th) {
				f.report(pos, "returning %s would escape its guard %s", f.describe(t), f.tetherTokStr(th, false))
			}
		}
	}
}

// checkClosureCaptureConfined checks free variables referenced in a closure
// literal for tethered escapes and invalidates captured fresh allocations.
func (f *fn) checkClosureCaptureConfined(lit *ast.FuncLit, isGo bool) {
	if len(f.st.tied) == 0 && len(f.st.fresh) == 0 {
		return
	}
	seen := map[*types.Var]bool{}
	ast.Inspect(lit.Body, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		v, ok := f.info.Uses[id].(*types.Var)
		if !ok || seen[v] {
			return true
		}
		// Only variables defined outside lit.
		if v.Pos() >= lit.Pos() && v.Pos() < lit.End() {
			return true
		}
		seen[v] = true
		t := f.st.env[v]
		if t == "" {
			return true
		}
		f.escapeFresh(t)
		if ths := f.st.tethersOf(t); len(ths) > 0 {
			kind := "a closure"
			if isGo {
				kind = "a goroutine"
			}
			for _, th := range ths {
				if isGo || !f.clean(v) || f.assigned[v] || th.expired || th.tok.name == confinedLostTok || f.kind(th.tok.name) != Fact {
					f.report(id.Pos(), "capturing %s in %s would escape its guard %s", v.Name(), kind, f.tetherTokStr(th, false))
				}
			}
		}
		return true
	})
}
