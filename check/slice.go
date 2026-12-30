package check

import (
	"go/ast"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/cfg"
	"golang.org/x/tools/go/types/typeutil"
)

// sliceSafety summarizes which append and copy calls inside a function body
// cannot overwrite any existing element of a slice that another reference may
// observe, plus whether the function returns a freshly allocated slice.
type sliceSafety struct {
	safeAppendCalls map[*ast.CallExpr]bool
	safeAppendArgs  map[*ast.CallExpr]map[int]bool
	safeCopyCalls   map[*ast.CallExpr]bool
	appendParamOf   map[*ast.CallExpr]int
	argParamOf      map[*ast.CallExpr]map[int]int
	freshRet        bool
	freshIfNil      uint64
}

func (c *checker) varOf(e ast.Expr) *types.Var {
	if id, ok := ast.Unparen(e).(*ast.Ident); ok {
		v, _ := c.info.ObjectOf(id).(*types.Var)
		return v
	}
	return nil
}

func isSideEffectFreeExpr(info *types.Info, e ast.Expr) bool {
	if e == nil {
		return false
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.BasicLit, *ast.Ident:
		return true
	case *ast.SelectorExpr:
		return isSideEffectFreeExpr(info, x.X)
	case *ast.UnaryExpr:
		return x.Op != token.ARROW && isSideEffectFreeExpr(info, x.X)
	case *ast.BinaryExpr:
		return isSideEffectFreeExpr(info, x.X) && isSideEffectFreeExpr(info, x.Y)
	case *ast.CallExpr:
		if info.Types[x.Fun].IsType() {
			return len(x.Args) == 1 && isSideEffectFreeExpr(info, x.Args[0])
		}
		if b, ok := typeutil.Callee(info, x).(*types.Builtin); ok && (b.Name() == "len" || b.Name() == "cap") {
			return len(x.Args) == 1 && isSideEffectFreeExpr(info, x.Args[0])
		}
		return false
	}
	return false
}

func (c *checker) isSafeAppendBaseExpr(e ast.Expr, lookupOps func(*types.Func) zeroTypeParamFact) bool {
	if e == nil {
		return false
	}
	e = ast.Unparen(e)
	if c.info.Types[e].IsNil() {
		return true
	}
	switch x := e.(type) {
	case *ast.CompositeLit:
		return true
	case *ast.SliceExpr:
		if x.Slice3 && x.High != nil && x.Max != nil && isSideEffectFreeExpr(c.info, x.High) && src(x.High) == src(x.Max) {
			return true
		}
		// x[lo:cap(x)] has len == cap (zero spare capacity), so appending any
		// element allocates a new backing array.
		if !x.Slice3 && x.High != nil && isSideEffectFreeExpr(c.info, x.X) {
			if capCall, ok := ast.Unparen(x.High).(*ast.CallExpr); ok && len(capCall.Args) == 1 {
				if b, ok := typeutil.Callee(c.info, capCall).(*types.Builtin); ok && b.Name() == "cap" && src(x.X) == src(capCall.Args[0]) {
					return true
				}
			}
		}
		return false
	case *ast.CallExpr:
		if c.info.Types[x.Fun].IsType() {
			if len(x.Args) == 1 {
				return c.isSafeAppendBaseExpr(x.Args[0], lookupOps)
			}
			return false
		}
		if b, ok := typeutil.Callee(c.info, x).(*types.Builtin); ok {
			return b.Name() == "make"
		}
		if fn := calleeFunc(c.info, x); fn != nil {
			if funcKey(fn) == "slices.Clip" {
				return true
			}
			if lookupOps != nil {
				ops := lookupOps(fn)
				if ops.FreshRet {
					return true
				}
				if ops.FreshIfNil != 0 && (len(x.Args) != 1 || !isTuple(c.info, x.Args[0])) {
					for i, a := range x.Args {
						if i < 64 && ops.FreshIfNil&(1<<i) != 0 && c.isFreshSliceExpr(a, nil, -1, nil, lookupOps) {
							return true
						}
					}
				}
			}
		}
	}
	return false
}

func (c *checker) isFreshSliceExpr(e ast.Expr, freshVars map[*types.Var]bool, nilParam int, params map[*types.Var]int, lookupOps func(*types.Func) zeroTypeParamFact) bool {
	if e == nil {
		return false
	}
	e = ast.Unparen(e)
	if c.info.Types[e].IsNil() {
		return true
	}
	switch x := e.(type) {
	case *ast.CompositeLit:
		return true
	case *ast.Ident:
		if v, ok := c.info.ObjectOf(x).(*types.Var); ok {
			if freshVars[v] {
				return true
			}
			if nilParam >= 0 {
				if pi, ok := params[v]; ok && pi == nilParam {
					return true
				}
			}
		}
		return false
	case *ast.SliceExpr:
		return c.isFreshSliceExpr(x.X, freshVars, nilParam, params, lookupOps)
	case *ast.CallExpr:
		if c.info.Types[x.Fun].IsType() {
			return len(x.Args) == 1 && c.isFreshSliceExpr(x.Args[0], freshVars, nilParam, params, lookupOps)
		}
		if b, ok := typeutil.Callee(c.info, x).(*types.Builtin); ok {
			switch b.Name() {
			case "make":
				return true
			case "append":
				return len(x.Args) >= 1 && c.isFreshSliceExpr(x.Args[0], freshVars, nilParam, params, lookupOps)
			}
			return false
		}
		if fn := calleeFunc(c.info, x); fn != nil && lookupOps != nil {
			ops := lookupOps(fn)
			if ops.FreshRet {
				return true
			}
			if ops.FreshIfNil != 0 && (len(x.Args) != 1 || !isTuple(c.info, x.Args[0])) {
				for i, a := range x.Args {
					if i < 64 && ops.FreshIfNil&(1<<i) != 0 && c.isFreshSliceExpr(a, freshVars, nilParam, params, lookupOps) {
						return true
					}
				}
			}
		}
	}
	return false
}

// analyzeSliceSafety identifies append/copy calls that write only to unaliased
// local slices (or safe-append parameters) and computes fresh-slice return info.
func (c *checker) analyzeSliceSafety(node ast.Node, body *ast.BlockStmt, sig *types.Signature, lookupOps func(*types.Func) zeroTypeParamFact) sliceSafety {
	res := sliceSafety{
		safeAppendCalls: map[*ast.CallExpr]bool{},
		safeAppendArgs:  map[*ast.CallExpr]map[int]bool{},
		safeCopyCalls:   map[*ast.CallExpr]bool{},
		appendParamOf:   map[*ast.CallExpr]int{},
		argParamOf:      map[*ast.CallExpr]map[int]int{},
	}
	if body == nil || sig == nil {
		return res
	}

	params := map[*types.Var]int{}
	for i := range sig.Params().Len() {
		v := sig.Params().At(i)
		if _, ok := under(v.Type()).(*types.Slice); ok {
			params[v] = i
		}
	}
	var recvVar *types.Var
	if sig.Recv() != nil {
		recvVar = sig.Recv()
	}
	namedResults := map[*types.Var]int{}
	for i := range sig.Results().Len() {
		v := sig.Results().At(i)
		if v.Name() != "" && v.Name() != "_" {
			namedResults[v] = i
		}
	}
	isLocalSlice := func(v *types.Var) bool {
		if v == nil || v == recvVar {
			return false
		}
		if _, isParam := params[v]; isParam {
			return false
		}
		if v.Pos() < node.Pos() || v.Pos() >= node.End() {
			return false
		}
		_, ok := under(v.Type()).(*types.Slice)
		return ok
	}
	isCandidate := func(v *types.Var) bool {
		if v == nil {
			return false
		}
		if _, isParam := params[v]; isParam {
			return true
		}
		return isLocalSlice(v)
	}

	// Quick pre-scan: find candidate calls (append, copy, or generic calls with AppendParams)
	// and check if we need freshRet / freshIfNil.
	retIsSlice := sig.Results().Len() >= 1 && func() bool {
		_, ok := under(sig.Results().At(0).Type()).(*types.Slice)
		return ok
	}()
	var appendCalls []*ast.CallExpr
	var copyCalls []*ast.CallExpr
	var paramAppendCalls []*ast.CallExpr
	hasInteresting := retIsSlice
	ast.Inspect(body, func(n ast.Node) bool {
		call, ok := n.(*ast.CallExpr)
		if !ok || c.info.Types[call.Fun].IsType() {
			return true
		}
		if b, ok := typeutil.Callee(c.info, call).(*types.Builtin); ok {
			switch b.Name() {
			case "append":
				if len(call.Args) >= 1 {
					appendCalls = append(appendCalls, call)
					hasInteresting = true
				}
			case "copy":
				if len(call.Args) >= 2 {
					copyCalls = append(copyCalls, call)
					hasInteresting = true
				}
			}
			return true
		}
		if fn := calleeFunc(c.info, call); fn != nil && lookupOps != nil {
			if ops := lookupOps(fn); len(ops.AppendParams) > 0 {
				paramAppendCalls = append(paramAppendCalls, call)
				hasInteresting = true
			}
		}
		return true
	})
	if !hasInteresting {
		return res
	}

	// Map expressions to their immediate enclosing self-assignment LHS var or ReturnStmt.
	assignLHS := map[ast.Expr]*types.Var{}
	retExpr := map[ast.Expr]bool{}
	badAssign := map[*types.Var]bool{}
	captured := map[*types.Var]bool{}
	addrTaken := map[*types.Var]bool{}
	elemAddrNodes := map[*types.Var]map[ast.Node]bool{}
	copyUseIdent := map[*ast.Ident]bool{} // slice idents used purely as copy(dst, ...) / copy(dst[lo:], ...)
	selfAppendIdent := map[*ast.Ident]*ast.CallExpr{}
	tailAppendCall := map[*ast.CallExpr]bool{}

	// Also track assignments for FreshRet / FreshIfNil (can only assign fresh exprs).
	freshOnlyVars := map[*types.Var]bool{}
	notFreshLocal := map[*types.Var]bool{}
	nonNilParamReassigned := map[int]bool{}
	var localAssigns []struct {
		v   *types.Var
		rhs ast.Expr
	}

	// Walk AST including closures to classify assignments and captures.
	var walkDecl func(n ast.Node, inLit bool)
	walkDecl = func(n ast.Node, inLit bool) {
		ast.Inspect(n, func(m ast.Node) bool {
			if m == nil {
				return false
			}
			if fl, ok := m.(*ast.FuncLit); ok && m != n {
				walkDecl(fl, true)
				return false
			}
			switch m := m.(type) {
			case *ast.Ident:
				if inLit {
					if v, ok := c.info.Uses[m].(*types.Var); ok && isCandidate(v) {
						captured[v] = true
					}
				}
			case *ast.UnaryExpr:
				if m.Op == token.AND {
					if v := c.varOf(m.X); isCandidate(v) {
						addrTaken[v] = true
					}
					if ix, ok := ast.Unparen(m.X).(*ast.IndexExpr); ok {
						if v := c.varOf(ix.X); isCandidate(v) {
							if elemAddrNodes[v] == nil {
								elemAddrNodes[v] = map[ast.Node]bool{}
							}
							elemAddrNodes[v][m] = true
						}
					}
				}
			case *ast.AssignStmt:
				if len(m.Lhs) == len(m.Rhs) {
					for i, l := range m.Lhs {
						v := c.varOf(l)
						if !isCandidate(v) {
							continue
						}
						r := ast.Unparen(m.Rhs[i])
						assignLHS[r] = v
						if isLocalSlice(v) {
							freshOnlyVars[v] = true
							localAssigns = append(localAssigns, struct {
								v   *types.Var
								rhs ast.Expr
							}{v, r})
						}
						// Check if RHS is self-append: v = append(v, ...)
						isSelfApp := false
						if call, ok := r.(*ast.CallExpr); ok && !c.info.Types[call.Fun].IsType() {
							if b, ok := typeutil.Callee(c.info, call).(*types.Builtin); ok && b.Name() == "append" && len(call.Args) >= 1 {
								if id, ok := ast.Unparen(call.Args[0]).(*ast.Ident); ok && c.info.ObjectOf(id) == v {
									isSelfApp = true
									selfAppendIdent[id] = call
								}
							} else if fn := calleeFunc(c.info, call); fn != nil && lookupOps != nil {
								if ops := lookupOps(fn); len(ops.AppendParams) == 1 {
									ap := ops.AppendParams[0]
									if ap.Param >= 0 && ap.Param < len(call.Args) {
										if id, ok := ast.Unparen(call.Args[ap.Param]).(*ast.Ident); ok && c.info.ObjectOf(id) == v {
											isSelfApp = true
											selfAppendIdent[id] = call
										}
									}
								}
							}
						}
						if isSelfApp {
							continue
						}
						if pi, isParam := params[v]; isParam {
							badAssign[v] = true
							if !c.isFreshSliceExpr(r, nil, pi, params, lookupOps) {
								nonNilParamReassigned[pi] = true
							}
						} else if !c.isFreshSliceExpr(r, nil, -1, nil, lookupOps) {
							badAssign[v] = true
							notFreshLocal[v] = true
						}
					}
				} else {
					for _, l := range m.Lhs {
						if v := c.varOf(l); isCandidate(v) {
							badAssign[v] = true
							notFreshLocal[v] = true
							if pi, ok := params[v]; ok {
								nonNilParamReassigned[pi] = true
							}
						}
					}
				}
			case *ast.ValueSpec:
				for i, id := range m.Names {
					v, ok := c.info.Defs[id].(*types.Var)
					if !ok || !isLocalSlice(v) {
						continue
					}
					freshOnlyVars[v] = true
					if len(m.Values) == 0 {
						continue
					}
					if len(m.Values) == len(m.Names) {
						r := ast.Unparen(m.Values[i])
						assignLHS[r] = v
						localAssigns = append(localAssigns, struct {
							v   *types.Var
							rhs ast.Expr
						}{v, r})
						if !c.isFreshSliceExpr(r, nil, -1, nil, lookupOps) {
							badAssign[v] = true
							notFreshLocal[v] = true
						}
					} else {
						badAssign[v] = true
						notFreshLocal[v] = true
					}
				}
			case *ast.RangeStmt:
				for _, l := range []ast.Expr{m.Key, m.Value} {
					if v := c.varOf(l); isCandidate(v) {
						badAssign[v] = true
						notFreshLocal[v] = true
						if pi, ok := params[v]; ok {
							nonNilParamReassigned[pi] = true
						}
					}
				}
			case *ast.ReturnStmt:
				if !inLit {
					for i, r := range m.Results {
						ur := ast.Unparen(r)
						retExpr[ur] = true
						if call, ok := ur.(*ast.CallExpr); ok && !c.info.Types[call.Fun].IsType() {
							if b, ok := typeutil.Callee(c.info, call).(*types.Builtin); ok && b.Name() == "append" && len(call.Args) >= 1 {
								if id, ok := ast.Unparen(call.Args[0]).(*ast.Ident); ok {
									if v, ok := c.info.ObjectOf(id).(*types.Var); ok && isCandidate(v) {
										selfAppendIdent[id] = call
										tailAppendCall[call] = true
									}
								}
							} else if fn := calleeFunc(c.info, call); fn != nil && lookupOps != nil {
								if ops := lookupOps(fn); len(ops.AppendParams) == 1 {
									ap := ops.AppendParams[0]
									if ap.Param >= 0 && ap.Param < len(call.Args) {
										if id, ok := ast.Unparen(call.Args[ap.Param]).(*ast.Ident); ok {
											if v, ok := c.info.ObjectOf(id).(*types.Var); ok && isCandidate(v) {
												selfAppendIdent[id] = call
												tailAppendCall[call] = true
											}
										}
									}
								}
							}
						}
						for v, idx := range namedResults {
							if idx == i && isLocalSlice(v) {
								if c.varOf(ur) != v && !c.isFreshSliceExpr(ur, nil, -1, nil, lookupOps) {
									badAssign[v] = true
									notFreshLocal[v] = true
								}
							}
						}
					}
				}
			}
			return true
		})
	}
	walkDecl(body, false)

	// Mark copy(v, ...) / copy(v[lo:], ...) dst idents so they don't count as aliases for copy itself.
	copyDstVar := map[*ast.CallExpr]*types.Var{}
	for _, call := range copyCalls {
		dst := ast.Unparen(call.Args[0])
		if id, ok := dst.(*ast.Ident); ok {
			if v, ok := c.info.ObjectOf(id).(*types.Var); ok && isLocalSlice(v) {
				copyUseIdent[id] = true
				copyDstVar[call] = v
			}
		} else if sl, ok := dst.(*ast.SliceExpr); ok {
			if id, ok := ast.Unparen(sl.X).(*ast.Ident); ok {
				if v, ok := c.info.ObjectOf(id).(*types.Var); ok && isLocalSlice(v) {
					copyUseIdent[id] = true
					copyDstVar[call] = v
				}
			}
		}
	}

	// Build parent map for body (outside FuncLits) to classify every *ast.Ident read of a candidate var.
	parent := map[ast.Node]ast.Node{}
	var buildParent func(n ast.Node)
	buildParent = func(n ast.Node) {
		ast.Inspect(n, func(m ast.Node) bool {
			if m == nil {
				return false
			}
			if _, isLit := m.(*ast.FuncLit); isLit && m != n {
				return false
			}
			if m != n {
				// Record parent via stack in separate recursive walk below.
			}
			return true
		})
	}
	_ = buildParent
	var stack []ast.Node
	ast.Inspect(body, func(m ast.Node) bool {
		if m == nil {
			if len(stack) > 0 {
				stack = stack[:len(stack)-1]
			}
			return false
		}
		if len(stack) > 0 {
			parent[m] = stack[len(stack)-1]
		}
		if _, isLit := m.(*ast.FuncLit); isLit {
			return false
		}
		stack = append(stack, m)
		return true
	})

	parentSkipParen := func(n ast.Node) (child, par ast.Node) {
		child = n
		par = parent[child]
		for {
			if p, ok := par.(*ast.ParenExpr); ok {
				child = p
				par = parent[p]
				continue
			}
			return child, par
		}
	}

	isNonAliasIdent := func(id *ast.Ident, v *types.Var, forCopy bool) bool {
		if c.info.Defs[id] == v {
			return true
		}
		if selfAppendIdent[id] != nil {
			return true
		}
		if forCopy && copyUseIdent[id] {
			return true
		}
		ch, par := parentSkipParen(id)
		switch p := par.(type) {
		case *ast.AssignStmt:
			for _, l := range p.Lhs {
				if l == ch {
					return true
				}
			}
		case *ast.ValueSpec:
			for _, nm := range p.Names {
				if nm == id {
					return true
				}
			}
		case *ast.RangeStmt:
			if p.X == ch || p.Key == ch || p.Value == ch {
				return true
			}
		case *ast.IndexExpr:
			if p.X == ch {
				return true
			}
		case *ast.BinaryExpr:
			if p.Op == token.EQL || p.Op == token.NEQ {
				other := p.Y
				if p.Y == ch {
					other = p.X
				}
				if c.info.Types[other].IsNil() {
					return true
				}
			}
		case *ast.CallExpr:
			if b, ok := typeutil.Callee(c.info, p).(*types.Builtin); ok && (b.Name() == "len" || b.Name() == "cap") && len(p.Args) == 1 && p.Args[0] == ch {
				return true
			}
		case *ast.SliceExpr:
			// For copy(v[n:], v[:n]): reading v[:n] as src of copy into v is not an escaping alias!
			if forCopy && p.X == ch {
				_, ppar := parentSkipParen(p)
				if call, ok := ppar.(*ast.CallExpr); ok {
					if b, ok := typeutil.Callee(c.info, call).(*types.Builtin); ok && b.Name() == "copy" {
						return true
					}
				}
			}
		}
		return false
	}

	aliasAppendNodes := map[*types.Var]map[ast.Node]bool{}
	aliasCopyNodes := map[*types.Var]map[ast.Node]bool{}
	freshRetAlias := map[*types.Var]bool{}
	isFreshRetAllowedIdent := func(id *ast.Ident, v *types.Var) bool {
		if isNonAliasIdent(id, v, true) {
			return true
		}
		ch, par := parentSkipParen(id)
		switch p := par.(type) {
		case *ast.ReturnStmt:
			if len(p.Results) >= 1 && p.Results[0] == ch {
				return true
			}
		case *ast.SliceExpr:
			// Allow slices.Grow pattern: s = append(s[:cap(s)], ...)[:len(s)]
			if p.X == ch {
				sch, spar := parentSkipParen(p)
				if call, ok := spar.(*ast.CallExpr); ok && len(call.Args) >= 1 && call.Args[0] == sch {
					if b, ok := typeutil.Callee(c.info, call).(*types.Builtin); ok && b.Name() == "append" {
						if assignLHS[call] == v {
							return true
						}
						_, cpar := parentSkipParen(call)
						if outerSl, ok := cpar.(*ast.SliceExpr); ok && outerSl.X == call && assignLHS[outerSl] == v {
							return true
						}
					}
				}
			}
		}
		return false
	}
	ast.Inspect(body, func(m ast.Node) bool {
		if _, isLit := m.(*ast.FuncLit); isLit {
			return false
		}
		id, ok := m.(*ast.Ident)
		if !ok {
			return true
		}
		v, ok := c.info.ObjectOf(id).(*types.Var)
		if !ok || !isCandidate(v) {
			return true
		}
		if !isFreshRetAllowedIdent(id, v) {
			freshRetAlias[v] = true
		}
		if badAssign[v] || captured[v] || addrTaken[v] {
			return true
		}
		if !isNonAliasIdent(id, v, false) {
			if aliasAppendNodes[v] == nil {
				aliasAppendNodes[v] = map[ast.Node]bool{}
			}
			aliasAppendNodes[v][id] = true
		}
		if isLocalSlice(v) && !isNonAliasIdent(id, v, true) {
			if aliasCopyNodes[v] == nil {
				aliasCopyNodes[v] = map[ast.Node]bool{}
			}
			aliasCopyNodes[v][id] = true
		}
		return true
	})

	// Build CFG lazily if we have any candidate local/param calls to check reachability for.
	var g *cfg.CFG
	nodeLoc := map[ast.Node]struct{ blk, idx int }{}
	ensureCFG := func() {
		if g != nil {
			return
		}
		g = cfg.New(body, func(*ast.CallExpr) bool { return true })
		for _, b := range g.Blocks {
			if !b.Live {
				continue
			}
			for i, n := range b.Nodes {
				ast.Inspect(n, func(sub ast.Node) bool {
					if sub == nil {
						return false
					}
					if _, isLit := sub.(*ast.FuncLit); isLit {
						return false
					}
					if _, exists := nodeLoc[sub]; !exists {
						nodeLoc[sub] = struct{ blk, idx int }{int(b.Index), i}
					}
					return true
				})
			}
		}
	}

	// Build predecessor lists on demand.
	var preds [][]int
	ensurePreds := func() {
		if preds != nil {
			return
		}
		ensureCFG()
		preds = make([][]int, len(g.Blocks))
		for _, b := range g.Blocks {
			if !b.Live {
				continue
			}
			for _, s := range b.Succs {
				if s.Live {
					preds[s.Index] = append(preds[s.Index], int(b.Index))
				}
			}
		}
	}

	// anyNodeReaches reports whether any node in sources can execute before target
	// on any CFG path (including loop back-edges).
	anyNodeReaches := func(sources map[ast.Node]bool, target ast.Node) bool {
		if len(sources) == 0 {
			return false
		}
		ensurePreds()
		tloc, ok := nodeLoc[target]
		if !ok {
			return true // conservative if target wasn't mapped
		}
		// Compute all blocks that can reach tloc.blk via >= 1 edge (for loops,
		// tloc.blk itself is included if it lies on a cycle).
		reachBlk := make([]bool, len(g.Blocks))
		var queue []int
		for _, p := range preds[tloc.blk] {
			if !reachBlk[p] {
				reachBlk[p] = true
				queue = append(queue, p)
			}
		}
		for len(queue) > 0 {
			cur := queue[0]
			queue = queue[1:]
			for _, p := range preds[cur] {
				if !reachBlk[p] {
					reachBlk[p] = true
					queue = append(queue, p)
				}
			}
		}
		for src := range sources {
			sloc, ok := nodeLoc[src]
			if !ok {
				return true
			}
			if sloc.blk == tloc.blk {
				if sloc.idx < tloc.idx || reachBlk[tloc.blk] {
					return true
				}
				if sloc.idx == tloc.idx && src.Pos() < target.Pos() {
					return true
				}
			} else if reachBlk[sloc.blk] {
				return true
			}
		}
		return false
	}

	// Classify append calls.
	for _, call := range appendCalls {
		base := ast.Unparen(call.Args[0])
		if c.isSafeAppendBaseExpr(base, lookupOps) {
			res.safeAppendCalls[call] = true
			continue
		}
		id, ok := base.(*ast.Ident)
		if !ok {
			continue
		}
		v, ok := c.info.ObjectOf(id).(*types.Var)
		if !ok || !isCandidate(v) || badAssign[v] || captured[v] || addrTaken[v] {
			continue
		}
		if assignLHS[call] != v && !tailAppendCall[call] {
			continue
		}
		if anyNodeReaches(aliasAppendNodes[v], call) {
			continue
		}
		if isLocalSlice(v) {
			res.safeAppendCalls[call] = true
		} else if pi, isParam := params[v]; isParam {
			res.appendParamOf[call] = pi
		}
	}

	// Classify copy calls (for fresh-local copy deduction, e.g. slices.Repeat).
	for _, call := range copyCalls {
		v := copyDstVar[call]
		if v == nil || badAssign[v] || captured[v] || addrTaken[v] {
			continue
		}
		if anyNodeReaches(aliasCopyNodes[v], call) || anyNodeReaches(elemAddrNodes[v], call) {
			continue
		}
		res.safeCopyCalls[call] = true
	}

	// Classify arguments to generic calls with AppendParams (e.g. slices.AppendSeq).
	for _, call := range paramAppendCalls {
		fn := calleeFunc(c.info, call)
		if fn == nil || lookupOps == nil {
			continue
		}
		ops := lookupOps(fn)
		if len(call.Args) == 1 && isTuple(c.info, call.Args[0]) {
			continue
		}
		for _, ap := range ops.AppendParams {
			if ap.Param < 0 || ap.Param >= len(call.Args) {
				continue
			}
			arg := ast.Unparen(call.Args[ap.Param])
			if c.isSafeAppendBaseExpr(arg, lookupOps) {
				if res.safeAppendArgs[call] == nil {
					res.safeAppendArgs[call] = map[int]bool{}
				}
				res.safeAppendArgs[call][ap.Param] = true
				continue
			}
			id, ok := arg.(*ast.Ident)
			if !ok {
				continue
			}
			v, ok := c.info.ObjectOf(id).(*types.Var)
			if !ok || !isCandidate(v) || badAssign[v] || captured[v] || addrTaken[v] {
				continue
			}
			if assignLHS[call] != v && !tailAppendCall[call] {
				continue
			}
			if anyNodeReaches(aliasAppendNodes[v], call) {
				continue
			}
			if isLocalSlice(v) {
				if res.safeAppendArgs[call] == nil {
					res.safeAppendArgs[call] = map[int]bool{}
				}
				res.safeAppendArgs[call][ap.Param] = true
			} else if pi, isParam := params[v]; isParam {
				if res.argParamOf[call] == nil {
					res.argParamOf[call] = map[int]int{}
				}
				res.argParamOf[call][ap.Param] = pi
			}
		}
	}

	// Compute freshRet and freshIfNil if result 0 is a slice.
	if retIsSlice {
		paramVarByIdx := map[int]*types.Var{}
		for v, pi := range params {
			paramVarByIdx[pi] = v
		}
		checkFreshRet := func(nilParam int) bool {
			if nilParam >= 0 {
				pv := paramVarByIdx[nilParam]
				if nonNilParamReassigned[nilParam] || freshRetAlias[pv] || len(elemAddrNodes[pv]) > 0 {
					return false
				}
			}
			// Determine which local slice vars only ever hold fresh, unaliased values (fixed point).
			freshLocs := map[*types.Var]bool{}
			for v := range freshOnlyVars {
				if !notFreshLocal[v] && !captured[v] && !addrTaken[v] && !freshRetAlias[v] && len(elemAddrNodes[v]) == 0 {
					freshLocs[v] = true
				}
			}
			// Also allow locals whose assignments are fresh given freshLocs/nilParam.
			for {
				changed := false
				for _, la := range localAssigns {
					if !freshLocs[la.v] {
						continue
					}
					if !c.isFreshSliceExpr(la.rhs, freshLocs, nilParam, params, lookupOps) {
						delete(freshLocs, la.v)
						changed = true
					}
				}
				if !changed {
					break
				}
			}
			var res0Var *types.Var
			if sig.Results().At(0).Name() != "" && sig.Results().At(0).Name() != "_" {
				res0Var = sig.Results().At(0)
			}
			okRet := true
			hasRet := false
			ast.Inspect(body, func(m ast.Node) bool {
				if _, isLit := m.(*ast.FuncLit); isLit {
					return false
				}
				ret, ok := m.(*ast.ReturnStmt)
				if !ok {
					return true
				}
				hasRet = true
				if len(ret.Results) == 0 {
					if res0Var == nil || !freshLocs[res0Var] {
						okRet = false
					}
					return true
				}
				if len(ret.Results) != sig.Results().Len() {
					okRet = false
					return true
				}
				if !c.isFreshSliceExpr(ret.Results[0], freshLocs, nilParam, params, lookupOps) {
					okRet = false
				}
				return true
			})
			return hasRet && okRet
		}
		res.freshRet = checkFreshRet(-1)
		if !res.freshRet {
			for v, pi := range params {
				if pi < 64 && !captured[v] && !addrTaken[v] && checkFreshRet(pi) {
					res.freshIfNil |= uint64(1) << pi
				}
			}
		}
	}

	return res
}
