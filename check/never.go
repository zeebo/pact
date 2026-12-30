package check

import (
	"go/ast"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/types/typeutil"
)

// This file checks "never" clauses: what a body may not do with a parameter.
//
// It is separate from the token analysis because it is about every value that
// may share memory with the parameter, on any path. A local variable that is
// ever assigned such a value is treated as the parameter itself.

type neverCheck struct {
	*checker
	name       string
	v          *types.Var
	deny       map[string]bool
	taint      map[*types.Var]int // minimum indirections from var to v's memory (0 = untainted)
	node       ast.Node
	sig        *types.Signature
	ct         *Contract // of the function being checked
	reassigned map[*types.Var]bool
	localLits  map[*types.Var]*ast.FuncLit
	probe      bool
	violated   uint8
}

var allNeverDeny = map[string]bool{
	"store":  true,
	"return": true,
	"go":     true,
	"write":  true,
	"addr":   true,
	"copy":   true,
}

func (c *checker) nevers(node ast.Node, body *ast.BlockStmt, sig *types.Signature, ct *Contract) {
	if ct == nil {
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
	reassigned := c.reassignedVars(node)
	localLits := c.computeLocalLits(node, body)
	for i := -1; i < sig.Params().Len(); i++ {
		if byParam[i] == nil {
			continue
		}
		v := sig.Recv()
		if i >= 0 {
			v = sig.Params().At(i)
		}
		n := &neverCheck{
			checker:    c,
			name:       v.Name(),
			v:          v,
			deny:       byParam[i],
			taint:      map[*types.Var]int{v: 1},
			node:       node,
			sig:        sig,
			ct:         ct,
			reassigned: reassigned,
			localLits:  localLits,
		}
		for n.spread(body) { // find every variable that may share memory with v
		}
		n.enforce(body)
	}
}

func (c *checker) computeLocalLits(node ast.Node, body *ast.BlockStmt) map[*types.Var]*ast.FuncLit {
	lits := map[*types.Var]*ast.FuncLit{}
	assigned := map[*types.Var]int{}
	addrTaken := map[*types.Var]bool{}
	isLocal := func(v *types.Var) bool {
		return v != nil && v.Pos() >= node.Pos() && v.Pos() < node.End()
	}
	noteLit := func(l, r ast.Expr) {
		v := c.varOf(l)
		if !isLocal(v) {
			return
		}
		assigned[v]++
		if lit, ok := ast.Unparen(r).(*ast.FuncLit); ok && assigned[v] == 1 {
			lits[v] = lit
		} else {
			delete(lits, v)
		}
	}
	ast.Inspect(body, func(m ast.Node) bool {
		switch m := m.(type) {
		case *ast.UnaryExpr:
			if m.Op == token.AND {
				if v := c.varOf(m.X); v != nil {
					addrTaken[v] = true
				}
			}
		case *ast.AssignStmt:
			if len(m.Lhs) == len(m.Rhs) {
				for i := range m.Lhs {
					noteLit(m.Lhs[i], m.Rhs[i])
				}
			} else {
				for _, l := range m.Lhs {
					if v := c.varOf(l); isLocal(v) {
						assigned[v] += 2
						delete(lits, v)
					}
				}
			}
		case *ast.ValueSpec:
			if len(m.Names) == len(m.Values) {
				for i := range m.Names {
					noteLit(m.Names[i], m.Values[i])
				}
			}
		}
		return true
	})
	for v := range addrTaken {
		delete(lits, v)
	}
	return lits
}

func (c *checker) inferNever(decls map[*ast.FuncDecl]*Contract, needLocalBodies bool) {
	type cand struct {
		fn         *types.Func
		fd         *ast.FuncDecl
		sig        *types.Signature
		ct         *Contract
		reassigned map[*types.Var]bool
		localLits  map[*types.Var]*ast.FuncLit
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
			cd := &cand{
				fn:  orig,
				fd:  fd,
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

	callees := map[*types.Func][]*types.Func{}
	callers := map[*types.Func][]*types.Func{}
	addEdge := func(from, to *types.Func) {
		if to == nil {
			return
		}
		orig := to.Origin()
		if orig == nil {
			orig = to
		}
		if byFn[orig] == nil {
			return
		}
		callees[from] = append(callees[from], orig)
		callers[orig] = append(callers[orig], from)
	}
	for _, cd := range all {
		seen := map[*types.Func]bool{}
		ast.Inspect(cd.fd.Body, func(m ast.Node) bool {
			switch m := m.(type) {
			case *ast.CallExpr:
				if f, ok := typeutil.Callee(c.info, m).(*types.Func); ok {
					orig := f.Origin()
					if orig == nil {
						orig = f
					}
					if !seen[orig] {
						seen[orig] = true
						addEdge(cd.fn, orig)
					}
				}
			case *ast.SelectorExpr:
				if s := c.info.Selections[m]; s != nil && (s.Kind() == types.MethodVal || s.Kind() == types.MethodExpr) {
					if f, ok := s.Obj().(*types.Func); ok {
						orig := f.Origin()
						if orig == nil {
							orig = f
						}
						if !seen[orig] {
							seen[orig] = true
							addEdge(cd.fn, orig)
						}
					}
				}
			}
			return true
		})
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
		cd.reassigned = c.reassignedVars(cd.fd)
		cd.localLits = c.computeLocalLits(cd.fd, cd.fd.Body)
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
			slot := i + 1
			if cur.Ops[slot] == 0 {
				continue
			}
			v := cd.sig.Recv()
			if i >= 0 {
				v = cd.sig.Params().At(i)
			}
			if v == nil {
				continue
			}
			nc := &neverCheck{
				checker:    c,
				name:       v.Name(),
				v:          v,
				deny:       allNeverDeny,
				taint:      map[*types.Var]int{v: 1},
				node:       cd.fd,
				sig:        cd.sig,
				ct:         cd.ct,
				reassigned: cd.reassigned,
				localLits:  cd.localLits,
				probe:      true,
			}
			for nc.spread(cd.fd.Body) {
			}
			nc.enforce(cd.fd.Body)
			viol := nc.violated
			if viol&(neverStore|neverGo) != 0 {
				viol |= neverWrite
			}
			next := cur.Ops[slot] &^ viol
			if next != cur.Ops[slot] {
				cur.Ops[slot] = next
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
		if !cd.fn.Exported() && cd.sig.Recv() == nil {
			continue
		}
		fact := c.inferredNever[cd.fn]
		anySet := false
		for _, b := range fact.Ops {
			if b != 0 {
				anySet = true
				break
			}
		}
		if anySet {
			out := neverFact{Ops: fact.Ops}
			c.pass.ExportObjectFact(cd.fn, &out)
		}
	}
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

func (c *checker) varOf(e ast.Expr) *types.Var {
	if id, ok := ast.Unparen(e).(*ast.Ident); ok {
		v, _ := c.info.ObjectOf(id).(*types.Var)
		return v
	}
	return nil
}

func (n *neverCheck) local(v *types.Var) bool {
	return v != nil && v.Pos() >= n.node.Pos() && v.Pos() < n.node.End()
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

func (n *neverCheck) selIndirs(s *types.Selection) int {
	t := s.Recv()
	k := 0
	idxs := s.Index()
	if s.Kind() != types.FieldVal && len(idxs) > 0 {
		idxs = idxs[:len(idxs)-1]
	}
	for _, idx := range idxs {
		if p, ok := under(t).(*types.Pointer); ok {
			k++
			t = p.Elem()
		}
		st, ok := under(t).(*types.Struct)
		if !ok || idx < 0 || idx >= st.NumFields() {
			return k
		}
		t = st.Field(idx).Type()
	}
	return k
}

func (n *neverCheck) indexIndirs(x ast.Expr) int {
	if _, ok := under(n.info.TypeOf(x)).(*types.Array); ok {
		return 0
	}
	return 1
}

// valDepth returns the minimum indirections needed on the value of e to reach
// the parameter's memory, or 0 if e cannot share memory with the parameter.
func (n *neverCheck) valDepth(e ast.Expr) int {
	e = ast.Unparen(e)
	tv := n.info.Types[e]
	if tv.IsType() || tv.Value != nil {
		return 0
	}
	if v := n.varOf(e); v != nil {
		if d := n.taint[v]; d > 0 && (shares(v.Type()) || v == n.v) {
			return d
		}
		return 0
	}
	if !shares(tv.Type) {
		return 0
	}
	switch e := e.(type) {
	case *ast.SliceExpr:
		if _, ok := under(n.info.TypeOf(e.X)).(*types.Array); ok {
			if rem, ok := n.lvalRemDepth(e.X); ok {
				return max(rem, 0) + 1
			}
			return 0
		}
		return n.valDepth(e.X)
	case *ast.SelectorExpr:
		if s := n.info.Selections[e]; s != nil {
			if d := n.valDepth(e.X); d > 0 {
				return max(1, d-n.selIndirs(s))
			}
		} else if v, ok := n.info.ObjectOf(e.Sel).(*types.Var); ok {
			if d := n.taint[v]; d > 0 && shares(v.Type()) {
				return d
			}
		}
		return 0
	case *ast.IndexExpr:
		if d := n.valDepth(e.X); d > 0 {
			return max(1, d-n.indexIndirs(e.X))
		}
		return 0
	case *ast.StarExpr:
		if d := n.valDepth(e.X); d > 0 {
			return max(1, d-1)
		}
		return 0
	case *ast.TypeAssertExpr:
		return n.valDepth(e.X)
	case *ast.UnaryExpr:
		switch e.Op {
		case token.AND:
			if rem, ok := n.lvalRemDepth(e.X); ok {
				return max(rem, 0) + 1
			}
		case token.ARROW:
			if d := n.valDepth(e.X); d > 0 {
				return max(1, d-1)
			}
		}
		return 0
	case *ast.CompositeLit:
		add := 0
		switch under(tv.Type).(type) {
		case *types.Slice, *types.Map:
			add = 1
		}
		best := 0
		for _, el := range e.Elts {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				if _, isStruct := under(tv.Type).(*types.Struct); !isStruct {
					best = minDepth(best, n.valDepth(kv.Key))
				}
				el = kv.Value
			}
			best = minDepth(best, n.valDepth(el))
		}
		if best > 0 {
			return best + add
		}
		return 0
	case *ast.FuncLit:
		if n.mentions(e.Body) {
			return 1
		}
		return 0
	case *ast.CallExpr:
		if n.info.Types[e.Fun].IsType() {
			from := n.info.TypeOf(e.Args[0])
			if b, ok := under(tv.Type).(*types.Slice); ok && under(from) != nil {
				if s, ok := under(from).(*types.Basic); ok && s.Info()&types.IsString != 0 {
					_ = b
					return 0 // converting a string copies it
				}
			}
			return n.valDepth(e.Args[0])
		}
		if b, ok := typeutil.Callee(n.info, e).(*types.Builtin); ok {
			switch b.Name() {
			case "min", "max":
				best := 0
				for _, a := range e.Args {
					best = minDepth(best, n.valDepth(a))
				}
				return best
			case "new":
				if len(e.Args) == 1 && !n.info.Types[e.Args[0]].IsType() {
					if d := n.valDepth(e.Args[0]); d > 0 {
						return d + 1
					}
				}
				return 0
			case "Add", "Slice", "SliceData":
				if len(e.Args) >= 1 {
					return n.valDepth(e.Args[0])
				}
				return 0
			case "append":
				best := n.valDepth(e.Args[0])
				for _, a := range e.Args[1:] {
					d := n.valDepth(a)
					if d == 0 {
						continue
					}
					if e.Ellipsis.IsValid() { // the elements are copied
						if s, ok := under(n.info.TypeOf(a)).(*types.Slice); ok && !shares(s.Elem()) {
							continue
						}
						best = minDepth(best, max(1, d-1)+1)
					} else {
						best = minDepth(best, d+1)
					}
				}
				return best
			}
			return 0
		}
		// A result may share memory with an argument unless the callee says not.
		found := false
		if lit := n.calledLocalLit(e); lit != nil {
			if n.mentions(lit.Body) {
				found = true
			}
		} else {
			n.args(e, func(i int, a ast.Expr, fn *types.Func, ct *Contract) {
				if n.holds(a) && !n.funcNever(fn, ct, i, "return") {
					found = true
				}
			})
		}
		if found {
			return 1
		}
		return 0
	}
	return 0
}

// holds reports whether the value of e may share memory with the parameter.
func (n *neverCheck) holds(e ast.Expr) bool {
	return n.valDepth(e) > 0
}

// lvalRemDepth returns the remaining indirections from the location designated
// by e to reach the parameter's memory (<= 0 means e is inside that memory).
func (n *neverCheck) lvalRemDepth(e ast.Expr) (int, bool) {
	k := 0
	for {
		e = ast.Unparen(e)
		if v := n.varOf(e); v != nil {
			if d := n.taint[v]; d > 0 {
				return d - k, true
			}
			return 0, false
		}
		switch x := e.(type) {
		case *ast.SelectorExpr:
			if s := n.info.Selections[x]; s != nil {
				k += n.selIndirs(s)
				e = x.X
			} else if v, ok := n.info.ObjectOf(x.Sel).(*types.Var); ok {
				if d := n.taint[v]; d > 0 {
					return d - k, true
				}
				return 0, false
			} else {
				return 0, false
			}
		case *ast.IndexExpr:
			k += n.indexIndirs(x.X)
			e = x.X
		case *ast.StarExpr:
			k++
			e = x.X
		case *ast.SliceExpr:
			if _, ok := under(n.info.TypeOf(x.X)).(*types.Array); ok {
				k--
			}
			e = x.X
		default:
			if d := n.valDepth(e); d > 0 {
				return d - k, true
			}
			return 0, false
		}
	}
}

// writesMem reports whether writing to location e modifies memory owned by the parameter.
func (n *neverCheck) writesMem(e ast.Expr) bool {
	rem, ok := n.lvalRemDepth(e)
	return ok && rem <= 0
}

// insideAddr reports whether taking the address of e addresses memory inside
// the parameter, or the parameter variable itself.
func (n *neverCheck) insideAddr(e ast.Expr) bool {
	if n.writesMem(e) {
		return true
	}
	for {
		e = ast.Unparen(e)
		if v := n.varOf(e); v != nil {
			return v == n.v
		}
		switch x := e.(type) {
		case *ast.SelectorExpr:
			if n.info.Selections[x] == nil {
				return false
			}
			e = x.X
		case *ast.IndexExpr:
			e = x.X
		case *ast.StarExpr:
			e = x.X
		case *ast.SliceExpr:
			e = x.X
		default:
			return false
		}
	}
}

func (n *neverCheck) mentions(b ast.Node) bool {
	found := false
	ast.Inspect(b, func(m ast.Node) bool {
		if id, ok := m.(*ast.Ident); ok {
			if v, ok := n.info.Uses[id].(*types.Var); ok && n.taint[v] > 0 {
				found = true
			}
		}
		return !found
	})
	return found
}

func (n *neverCheck) calledLocalLit(e *ast.CallExpr) *ast.FuncLit {
	if lit, ok := ast.Unparen(e.Fun).(*ast.FuncLit); ok {
		return lit
	}
	if v := n.varOf(e.Fun); v != nil {
		return n.localLits[v]
	}
	return nil
}

// args visits the receiver and arguments of a call with their indexes, callee,
// and the contract that covers them.
func (n *neverCheck) args(e *ast.CallExpr, visit func(i int, a ast.Expr, fn *types.Func, ct *Contract)) {
	fn, _ := typeutil.Callee(n.info, e).(*types.Func)
	ct := n.contract(fn)
	if v := n.varOf(e.Fun); v != nil { // one of our own parameters, with fn lines
		for i := range n.sig.Params().Len() {
			if n.sig.Params().At(i) == v && !n.reassigned[v] {
				ct = n.ct.fn(i)
			}
		}
	}
	shift := 0
	if sel, ok := called(n.info, e).(*ast.SelectorExpr); ok {
		if s := n.info.Selections[sel]; s != nil {
			switch s.Kind() {
			case types.MethodVal:
				visit(-1, sel.X, fn, ct)
			case types.MethodExpr:
				shift = -1
			case types.FieldVal:
				visit(noParam, sel.X, nil, nil)
			}
		}
	}
	var sig *types.Signature
	if fn != nil {
		sig = fn.Signature()
	} else {
		sig, _ = under(n.info.TypeOf(e.Fun)).(*types.Signature)
	}
	last := -1
	if sig != nil {
		last = sig.Params().Len() - 1
	}
	if len(e.Args) == 1 && isTuple(n.info, e.Args[0]) {
		tup := n.info.TypeOf(e.Args[0]).(*types.Tuple)
		if sig != nil {
			for k := range tup.Len() {
				if shares(tup.At(k).Type()) {
					i := k + shift
					if sig.Variadic() && i > last {
						i = last
					}
					visit(i, e.Args[0], fn, ct)
				}
			}
		}
		return
	}
	for i, a := range e.Args {
		i += shift
		if sig != nil && sig.Variadic() && i > last {
			i = last
		}
		visit(i, a, fn, ct)
	}
}

// spread marks the variables that receive a shared value, with the minimum
// indirections needed to reach the parameter's memory.
func (n *neverCheck) spread(body ast.Node) bool {
	changed := false
	set := func(v *types.Var, d int) {
		if v != nil && d > 0 && (n.taint[v] == 0 || d < n.taint[v]) {
			n.taint[v] = d
			changed = true
		}
	}
	mark := func(l ast.Expr, d int) {
		if d == 0 {
			return
		}
		for {
			l = ast.Unparen(l)
			if v := n.varOf(l); v != nil {
				set(v, d)
				return
			}
			switch x := l.(type) { // storing in part of a variable
			case *ast.SelectorExpr:
				s := n.info.Selections[x]
				if s == nil {
					if v, ok := n.info.ObjectOf(x.Sel).(*types.Var); ok {
						set(v, d)
					}
					return
				}
				k := n.selIndirs(s)
				if !n.probe && n.deny["store"] && k > 0 {
					return // reported as a store, so the pointer's owner stays clean
				}
				d += k
				l = x.X
			case *ast.IndexExpr:
				d += n.indexIndirs(x.X)
				l = x.X
			case *ast.SliceExpr:
				if _, ok := under(n.info.TypeOf(x.X)).(*types.Array); ok {
					d = max(1, d-1)
				}
				l = x.X
			case *ast.StarExpr:
				if !n.probe && n.deny["store"] {
					return
				}
				d++
				l = x.X
			default:
				return
			}
		}
	}
	var reverseMark func(r ast.Expr, d int)
	reverseMark = func(r ast.Expr, d int) {
		if d < 2 {
			return
		}
		r = ast.Unparen(r)
		switch x := r.(type) {
		case *ast.UnaryExpr:
			switch x.Op {
			case token.AND:
				if _, lit := ast.Unparen(x.X).(*ast.CompositeLit); lit {
					reverseMark(x.X, d-1)
				} else {
					mark(x.X, d-1)
				}
			case token.ARROW:
				mark(x.X, d+1)
			}
		case *ast.TypeAssertExpr:
			reverseMark(x.X, d)
		case *ast.SliceExpr:
			if _, ok := under(n.info.TypeOf(x.X)).(*types.Array); ok {
				mark(x.X, d-1)
			} else {
				mark(x.X, d)
			}
		case *ast.CompositeLit:
			add := 0
			switch under(n.info.TypeOf(x)).(type) {
			case *types.Slice, *types.Map:
				add = 1
			}
			if d-add >= 2 {
				for _, el := range x.Elts {
					if kv, ok := el.(*ast.KeyValueExpr); ok {
						if _, isStruct := under(n.info.TypeOf(x)).(*types.Struct); !isStruct {
							reverseMark(kv.Key, d-add)
						}
						el = kv.Value
					}
					reverseMark(el, d-add)
				}
			}
		case *ast.CallExpr:
			if b, ok := typeutil.Callee(n.info, x).(*types.Builtin); ok {
				switch b.Name() {
				case "append":
					if len(x.Args) >= 1 {
						mark(x.Args[0], d)
					}
				case "Add", "Slice", "SliceData":
					if len(x.Args) >= 1 {
						reverseMark(x.Args[0], d)
					}
				}
				break
			}
			if n.info.Types[x.Fun].IsType() {
				if len(x.Args) == 1 {
					reverseMark(x.Args[0], d)
				}
				break
			}
			if fn, ok := typeutil.Callee(n.info, x).(*types.Func); ok && isShallowReadOnlyClone(funcKey(fn)) && d == 2 {
				// Shallow clones allocate fresh outer slots, so storing into an outer
				// slot of the clone cannot mutate the source container.
				break
			}
			n.args(x, func(i int, a ast.Expr, fn *types.Func, ct *Contract) {
				if shares(n.info.TypeOf(a)) && !n.funcNever(fn, ct, i, "return") {
					reverseMark(a, d)
				}
			})
		default:
			if shares(n.info.TypeOf(r)) {
				mark(r, d)
			}
		}
	}
	markMapKey := func(l ast.Expr) {
		if ix, ok := ast.Unparen(l).(*ast.IndexExpr); ok {
			if _, isMap := under(n.info.TypeOf(ix.X)).(*types.Map); isMap {
				if d := n.valDepth(ix.Index); d > 0 {
					mark(ix.X, d+1)
				}
			}
		}
	}
	ast.Inspect(body, func(m ast.Node) bool {
		switch m := m.(type) {
		case *ast.AssignStmt:
			for i, l := range m.Lhs {
				markMapKey(l)
				r := m.Rhs[0]
				if len(m.Rhs) == len(m.Lhs) {
					r = m.Rhs[i]
				}
				if d := n.valDepth(r); d > 0 && shares(n.info.TypeOf(l)) {
					mark(l, d)
				}
				if len(m.Rhs) == len(m.Lhs) {
					if ld := n.valDepth(l); ld >= 2 {
						reverseMark(r, ld)
					}
				}
			}
		case *ast.IncDecStmt:
			markMapKey(m.X)
		case *ast.ValueSpec:
			for i, id := range m.Names {
				if len(m.Values) == 0 {
					break
				}
				r := m.Values[0]
				if len(m.Values) == len(m.Names) {
					r = m.Values[i]
				}
				if d := n.valDepth(r); d > 0 && shares(n.info.TypeOf(id)) {
					mark(id, d)
				}
				if len(m.Values) == len(m.Names) {
					if ld := n.valDepth(id); ld >= 2 {
						reverseMark(r, ld)
					}
				}
			}
		case *ast.RangeStmt:
			if d := n.valDepth(m.X); d > 0 {
				ed := d
				if _, ok := under(n.info.TypeOf(m.X)).(*types.Array); !ok {
					ed = max(1, d-1)
				}
				for _, e := range []ast.Expr{m.Key, m.Value} {
					if e != nil && shares(n.info.TypeOf(e)) {
						mark(e, ed)
					}
				}
			}
			for _, e := range []ast.Expr{m.Key, m.Value} {
				if e != nil {
					markMapKey(e)
					if v := n.varOf(e); v != nil && n.taint[v] >= 2 && shares(v.Type()) {
						vd := n.taint[v]
						if _, ok := under(n.info.TypeOf(m.X)).(*types.Array); !ok {
							vd++
						}
						reverseMark(m.X, vd)
					}
				}
			}
		case *ast.TypeSwitchStmt:
			as, ok := m.Assign.(*ast.AssignStmt)
			if ok {
				if d := n.valDepth(as.Rhs[0].(*ast.TypeAssertExpr).X); d > 0 {
					for _, cc := range m.Body.List {
						if v, ok := n.info.Implicits[cc].(*types.Var); ok {
							set(v, d)
						}
					}
				}
			}
		case *ast.SendStmt:
			if d := n.valDepth(m.Value); d > 0 {
				mark(m.Chan, d+1)
			}
			if cd := n.valDepth(m.Chan); cd >= 3 {
				reverseMark(m.Value, cd-1)
			}
		case *ast.CallExpr:
			if b, ok := typeutil.Callee(n.info, m).(*types.Builtin); ok {
				if b.Name() == "append" {
					best := 0
					for _, a := range m.Args[1:] {
						d := n.valDepth(a)
						if d == 0 {
							continue
						}
						if m.Ellipsis.IsValid() {
							if s, ok := under(n.info.TypeOf(a)).(*types.Slice); ok && !shares(s.Elem()) {
								continue
							}
							best = minDepth(best, max(1, d-1)+1)
						} else {
							best = minDepth(best, d+1)
						}
					}
					if best > 0 {
						mark(m.Args[0], best)
					}
					break
				}
				if b.Name() == "copy" && len(m.Args) >= 2 {
					if d := n.valDepth(m.Args[1]); d > 0 {
						if s, ok := under(n.info.TypeOf(m.Args[0])).(*types.Slice); ok && shares(s.Elem()) {
							mark(m.Args[0], max(1, d-1)+1)
						}
					}
					break
				}
			}
			if lit := n.calledLocalLit(m); lit != nil {
				var params []*types.Var
				if lit.Type.Params != nil {
					for _, fl := range lit.Type.Params.List {
						if len(fl.Names) == 0 {
							params = append(params, nil)
							continue
						}
						for _, id := range fl.Names {
							v, _ := n.info.Defs[id].(*types.Var)
							params = append(params, v)
						}
					}
				}
				sig, _ := under(n.info.TypeOf(lit)).(*types.Signature)
				variadic := sig != nil && sig.Variadic()
				taintParam := func(idx, d int) {
					if variadic && idx >= len(params) {
						idx = len(params) - 1
					}
					if idx >= 0 && idx < len(params) {
						if v := params[idx]; v != nil && shares(v.Type()) {
							set(v, d)
						}
					}
				}
				if len(m.Args) == 1 && isTuple(n.info, m.Args[0]) {
					if d := n.valDepth(m.Args[0]); d > 0 {
						tup := n.info.TypeOf(m.Args[0]).(*types.Tuple)
						for k := range tup.Len() {
							if shares(tup.At(k).Type()) {
								taintParam(k, d)
							}
						}
					}
				} else {
					for i, a := range m.Args {
						if d := n.valDepth(a); d > 0 {
							taintParam(i, d)
						}
						idx := i
						if variadic && idx >= len(params) {
							idx = len(params) - 1
						}
						if idx >= 0 && idx < len(params) {
							if v := params[idx]; v != nil && n.taint[v] >= 2 {
								reverseMark(a, n.taint[v])
							}
						}
					}
				}
			}
		}
		return true
	})
	return changed
}

func (n *neverCheck) bad(op string, pos token.Pos, how string) {
	if n.probe {
		n.violated |= neverOpBit(op)
		return
	}
	if n.deny[op] {
		n.errorf(pos, "%s is never to be %s, but this %s", n.name, map[string]string{
			"store": "stored", "return": "returned", "go": "used by a goroutine", "addr": "addressed", "copy": "copied", "write": "written to",
		}[op], how)
	}
}

func (n *neverCheck) checkStoreTarget(l, r ast.Expr) {
	if isBlank(l) {
		return
	}
	for {
		l = ast.Unparen(l)
		if v := n.varOf(l); v != nil {
			if !n.local(v) {
				n.bad("store", r.Pos(), "stores it in "+v.Name())
			}
			return
		}
		switch x := l.(type) {
		case *ast.SelectorExpr:
			if s := n.info.Selections[x]; s == nil || s.Indirect() {
				n.bad("store", r.Pos(), "stores it in "+src(l))
				return
			}
			l = x.X
		case *ast.IndexExpr:
			if _, ok := under(n.info.TypeOf(x.X)).(*types.Array); !ok {
				n.bad("store", r.Pos(), "stores it in "+src(l))
				return
			}
			l = x.X
		default:
			n.bad("store", r.Pos(), "stores it in "+src(l))
			return
		}
	}
}

func (n *neverCheck) isParam(v *types.Var) bool {
	if n.sig.Recv() == v {
		return true
	}
	for i := range n.sig.Params().Len() {
		if n.sig.Params().At(i) == v {
			return true
		}
	}
	return false
}

func (n *neverCheck) freshSlice(e ast.Expr) bool {
	e = ast.Unparen(e)
	if n.info.Types[e].IsNil() {
		return true
	}
	switch x := e.(type) {
	case *ast.CompositeLit:
		return true
	case *ast.CallExpr:
		if n.info.Types[x.Fun].IsType() {
			return len(x.Args) == 1 && n.info.Types[x.Args[0]].IsNil()
		}
		if b, ok := typeutil.Callee(n.info, x).(*types.Builtin); ok {
			return b.Name() == "make"
		}
	}
	return false
}

func (n *neverCheck) enforce(body *ast.BlockStmt) {
	// An assignment to anything but a local variable stores.
	store := func(l, r ast.Expr) {
		if isBlank(l) {
			return
		}
		if n.v == n.varOf(r) {
			n.bad("copy", r.Pos(), "copies it")
		}
		if !n.holds(r) {
			return
		}
		n.checkStoreTarget(l, r)
	}
	written := func(l ast.Expr) {
		if v := n.varOf(l); v == nil && n.writesMem(l) {
			n.bad("write", l.Pos(), "writes to "+src(l))
		}
	}
	storeMapKey := func(l ast.Expr) {
		if ix, ok := ast.Unparen(l).(*ast.IndexExpr); ok {
			if _, isMap := under(n.info.TypeOf(ix.X)).(*types.Map); isMap {
				if n.v == n.varOf(ix.Index) {
					n.bad("copy", ix.Index.Pos(), "copies it")
				}
				if n.holds(ix.Index) {
					n.bad("store", ix.Index.Pos(), "stores it as a map key in "+src(ix.X))
				}
			}
		}
	}
	callees := map[*ast.SelectorExpr]bool{}
	var walk func(node ast.Node, lit bool)
	walk = func(node ast.Node, lit bool) {
		ast.Inspect(node, func(m ast.Node) bool {
			switch m := m.(type) {
			case *ast.FuncLit:
				if m != node {
					walk(m, true)
					return false
				}
			case *ast.AssignStmt:
				for i, l := range m.Lhs {
					written(l)
					storeMapKey(l)
					if len(m.Rhs) == len(m.Lhs) {
						store(l, m.Rhs[i])
					} else {
						store(l, m.Rhs[0])
					}
				}
			case *ast.ValueSpec:
				if len(m.Values) == 0 {
					break
				}
				for i, id := range m.Names {
					r := m.Values[0]
					if len(m.Values) == len(m.Names) {
						r = m.Values[i]
					}
					store(id, r)
				}
			case *ast.IncDecStmt:
				written(m.X)
				storeMapKey(m.X)
			case *ast.RangeStmt:
				for _, e := range []ast.Expr{m.Key, m.Value} {
					if e != nil {
						written(e)
						storeMapKey(e)
						if n.holds(m.X) && shares(n.info.TypeOf(e)) {
							n.checkStoreTarget(e, m.X)
						}
					}
				}
			case *ast.SendStmt:
				if n.v == n.varOf(m.Value) {
					n.bad("copy", m.Value.Pos(), "copies it")
				}
				if n.holds(m.Value) {
					n.bad("store", m.Value.Pos(), "sends it on a channel")
				}
			case *ast.CompositeLit:
				t := under(n.info.TypeOf(m))
				if p, ok := t.(*types.Pointer); ok {
					t = under(p.Elem())
				}
				_, isStruct := t.(*types.Struct)
				for _, el := range m.Elts {
					if kv, ok := el.(*ast.KeyValueExpr); ok {
						if !isStruct && n.v == n.varOf(kv.Key) {
							n.bad("copy", kv.Key.Pos(), "copies it")
						}
						el = kv.Value
					}
					if n.v == n.varOf(el) {
						n.bad("copy", el.Pos(), "copies it")
					}
				}
			case *ast.ReturnStmt:
				for _, r := range m.Results {
					if n.v == n.varOf(r) {
						n.bad("copy", r.Pos(), "copies it")
					}
					if n.holds(r) {
						n.bad("return", r.Pos(), "returns it")
					}
				}
				if !lit {
					for v := range n.taint {
						if v != n.v && n.isResult(v) {
							n.bad("return", m.Pos(), "returns it as "+v.Name())
						}
					}
				}
			case *ast.GoStmt:
				if n.mentions(m.Call) {
					n.bad("go", m.Pos(), "starts a goroutine with it")
				}
			case *ast.UnaryExpr:
				if m.Op == token.AND && n.insideAddr(m.X) {
					if _, isLit := ast.Unparen(m.X).(*ast.CompositeLit); !isLit {
						n.bad("addr", m.Pos(), "takes the address of "+src(m.X))
					}
				}
			case *ast.SliceExpr:
				if _, ok := under(n.info.TypeOf(m.X)).(*types.Array); ok && n.insideAddr(m.X) {
					n.bad("addr", m.Pos(), "takes the address of "+src(m.X))
				}
			case *ast.CallExpr:
				if sel, ok := called(n.info, m).(*ast.SelectorExpr); ok {
					callees[sel] = true
				}
				n.passed(m)
			case *ast.SelectorExpr:
				if !callees[m] {
					if s := n.info.Selections[m]; s != nil && s.Kind() == types.MethodVal {
						fn := s.Obj().(*types.Func)
						ct := n.contract(fn)
						recvType := fn.Signature().Recv().Type()
						if n.v == n.varOf(m.X) && !isPtr(recvType) && !n.funcNever(fn, ct, -1, "copy") {
							n.bad("copy", m.Pos(), "copies it in method value "+src(m))
						}
						addrTaken := false
						if isPtr(recvType) && !isPtr(s.Recv()) && n.insideAddr(m.X) {
							n.bad("addr", m.Pos(), "takes the address of "+src(m.X))
							addrTaken = true
						}
						held := n.holds(m.X) || (n.writesMem(m.X) && shares(types.NewPointer(n.info.TypeOf(m.X))))
						if held {
							for _, op := range []string{"store", "go", "write", "addr"} {
								if op == "addr" && addrTaken {
									continue
								}
								if n.deny[op] && !n.funcNever(fn, ct, -1, op) {
									n.bad(op, m.Pos(), "captures it in method value "+src(m)+", which doesn't promise the same")
									if !n.probe {
										break
									}
								}
							}
						}
					}
				}
			}
			return true
		})
	}
	walk(body, false)
}

func (n *neverCheck) isResult(v *types.Var) bool {
	switch d := n.node.(type) {
	case *ast.FuncDecl:
		return d.Type.Results != nil && v.Pos() >= d.Type.Results.Pos() && v.Pos() < d.Type.Results.End()
	case *ast.FuncLit:
		return d.Type.Results != nil && v.Pos() >= d.Type.Results.Pos() && v.Pos() < d.Type.Results.End()
	}
	return false
}

// passed checks handing the parameter on to a call, which must promise at
// least as much.
func (n *neverCheck) passed(e *ast.CallExpr) {
	if n.info.Types[e.Fun].IsType() {
		return
	}
	if b, ok := typeutil.Callee(n.info, e).(*types.Builtin); ok {
		switch b.Name() {
		case "copy", "append":
			if n.valDepth(e.Args[0]) == 1 {
				n.bad("write", e.Pos(), "may write to it with "+b.Name())
			}
			if b.Name() == "copy" && n.holds(e.Args[1]) {
				if s, ok := under(n.info.TypeOf(e.Args[1])).(*types.Slice); ok && shares(s.Elem()) {
					n.bad("store", e.Pos(), "copies what it points to elsewhere")
				}
			}
			if b.Name() == "append" {
				for _, a := range e.Args[1:] {
					if n.v == n.varOf(a) && !e.Ellipsis.IsValid() {
						n.bad("copy", a.Pos(), "copies it")
					}
					if !n.holds(a) {
						continue
					}
					if e.Ellipsis.IsValid() {
						if s, ok := under(n.info.TypeOf(a)).(*types.Slice); ok && !shares(s.Elem()) {
							continue
						}
					}
					if !n.freshSlice(e.Args[0]) {
						if v := n.varOf(e.Args[0]); v != nil && n.isParam(v) {
							n.bad("store", a.Pos(), "stores it in "+v.Name())
						} else {
							n.checkStoreTarget(e.Args[0], a)
						}
					}
				}
			}
		case "new":
			if len(e.Args) == 1 && !n.info.Types[e.Args[0]].IsType() && n.v == n.varOf(e.Args[0]) {
				n.bad("copy", e.Args[0].Pos(), "copies it")
			}
		case "clear":
			if n.valDepth(e.Args[0]) == 1 {
				n.bad("write", e.Pos(), "clears it")
			}
		case "delete":
			if n.valDepth(e.Args[0]) == 1 {
				n.bad("write", e.Pos(), "deletes from it")
			}
		case "panic":
			if n.holds(e.Args[0]) {
				n.bad("store", e.Pos(), "panics with it")
			}
		}
		return
	}
	if n.calledLocalLit(e) != nil {
		for _, a := range e.Args {
			if n.v == n.varOf(a) {
				n.bad("copy", a.Pos(), "passes a copy to a function literal")
			}
		}
		return
	}
	var s *types.Selection
	if sel, ok := called(n.info, e).(*ast.SelectorExpr); ok {
		s = n.info.Selections[sel]
	}
	n.args(e, func(i int, a ast.Expr, fn *types.Func, ct *Contract) {
		if n.v == n.varOf(a) && !n.funcNever(fn, ct, i, "copy") {
			if i >= 0 || (i == -1 && fn != nil && fn.Signature().Recv() != nil && !isPtr(fn.Signature().Recv().Type())) {
				n.bad("copy", a.Pos(), "passes a copy to "+src(e.Fun))
			}
		}
		addrTaken := false
		if i == -1 && s != nil && s.Kind() == types.MethodVal && fn != nil && fn.Signature().Recv() != nil {
			if isPtr(fn.Signature().Recv().Type()) && !isPtr(s.Recv()) && n.insideAddr(a) {
				n.bad("addr", a.Pos(), "takes the address of "+src(a))
				addrTaken = true
			}
		}
		held := n.holds(a)
		if !held && i == -1 { // a pointer method on something inside the parameter
			held = n.writesMem(a) && shares(types.NewPointer(n.info.TypeOf(a)))
		}
		if !held {
			return
		}
		for _, op := range []string{"store", "go", "write", "addr"} {
			if op == "addr" && addrTaken {
				continue
			}
			if n.deny[op] && !n.funcNever(fn, ct, i, op) {
				n.bad(op, a.Pos(), "passes it to "+src(e.Fun)+", which doesn't promise the same")
				if !n.probe {
					return
				}
			}
		}
	})
}

func (c *checker) reassignedVars(node ast.Node) map[*types.Var]bool {
	out := map[*types.Var]bool{}
	ast.Inspect(node, func(m ast.Node) bool {
		switch m := m.(type) {
		case *ast.AssignStmt:
			for _, l := range m.Lhs {
				if v := c.varOf(l); v != nil {
					out[v] = true
				}
			}
		case *ast.RangeStmt:
			for _, e := range []ast.Expr{m.Key, m.Value} {
				if e != nil {
					if v := c.varOf(e); v != nil {
						out[v] = true
					}
				}
			}
		case *ast.UnaryExpr:
			if m.Op == token.AND {
				if v := c.varOf(m.X); v != nil {
					out[v] = true
				}
			}
		}
		return true
	})
	return out
}
