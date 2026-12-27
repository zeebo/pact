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
	name  string
	v     *types.Var
	deny  map[string]bool
	taint map[*types.Var]bool
	node  ast.Node
	sig   *types.Signature
	ct    *Contract // of the function being checked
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
	for i := -1; i < sig.Params().Len(); i++ {
		if byParam[i] == nil {
			continue
		}
		v := sig.Recv()
		if i >= 0 {
			v = sig.Params().At(i)
		}
		n := &neverCheck{c, v.Name(), v, byParam[i], map[*types.Var]bool{v: true}, node, sig, ct}
		for { // find every variable that may share memory with v
			before := len(n.taint)
			n.spread(body)
			if len(n.taint) == before {
				break
			}
		}
		n.enforce(body)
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

func (n *neverCheck) varOf(e ast.Expr) *types.Var {
	if id, ok := ast.Unparen(e).(*ast.Ident); ok {
		v, _ := n.info.ObjectOf(id).(*types.Var)
		return v
	}
	return nil
}

func (n *neverCheck) local(v *types.Var) bool {
	return v != nil && v.Pos() >= n.node.Pos() && v.Pos() < n.node.End()
}

// holds reports whether the value of e may share memory with the parameter.
func (n *neverCheck) holds(e ast.Expr) bool {
	e = ast.Unparen(e)
	tv := n.info.Types[e]
	if tv.IsType() || tv.Value != nil {
		return false
	}
	if v := n.varOf(e); v != nil {
		return n.taint[v] && (shares(v.Type()) || v == n.v)
	}
	if !shares(tv.Type) {
		return false
	}
	switch e := e.(type) {
	case *ast.SliceExpr:
		return n.holds(e.X)
	case *ast.SelectorExpr:
		return n.info.Selections[e] != nil && n.holds(e.X)
	case *ast.IndexExpr:
		return n.holds(e.X)
	case *ast.StarExpr:
		return n.holds(e.X)
	case *ast.TypeAssertExpr:
		return n.holds(e.X)
	case *ast.UnaryExpr:
		if e.Op == token.AND {
			return n.inside(e.X)
		}
	case *ast.CompositeLit:
		for _, el := range e.Elts {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				if _, isStruct := under(tv.Type).(*types.Struct); !isStruct && n.holds(kv.Key) {
					return true
				}
				el = kv.Value
			}
			if n.holds(el) {
				return true
			}
		}
	case *ast.FuncLit:
		return n.mentions(e.Body)
	case *ast.CallExpr:
		if n.info.Types[e.Fun].IsType() {
			from := n.info.TypeOf(e.Args[0])
			if b, ok := under(tv.Type).(*types.Slice); ok && under(from) != nil {
				if s, ok := under(from).(*types.Basic); ok && s.Info()&types.IsString != 0 {
					_ = b
					return false // converting a string copies it
				}
			}
			return n.holds(e.Args[0])
		}
		if b, ok := typeutil.Callee(n.info, e).(*types.Builtin); ok {
			if b.Name() != "append" {
				return b.Name() == "min" || b.Name() == "max"
			}
			if n.holds(e.Args[0]) {
				return true
			}
			for _, a := range e.Args[1:] {
				if !n.holds(a) {
					continue
				}
				if e.Ellipsis.IsValid() { // the elements are copied
					if s, ok := under(n.info.TypeOf(a)).(*types.Slice); ok && !shares(s.Elem()) {
						continue
					}
				}
				return true
			}
			return false
		}
		// A result may share memory with an argument unless the callee says not.
		found := false
		n.args(e, func(i int, a ast.Expr, ct *Contract) {
			if n.holds(a) && !ct.never(i, "return") {
				found = true
			}
		})
		if lit, ok := ast.Unparen(e.Fun).(*ast.FuncLit); ok && n.mentions(lit.Body) {
			found = true
		}
		return found
	}
	return false
}

// inside reports whether e is memory reached through the parameter, or the
// parameter itself.
func (n *neverCheck) inside(e ast.Expr) bool {
	for {
		e = ast.Unparen(e)
		if v := n.varOf(e); v != nil {
			return n.taint[v]
		}
		switch x := e.(type) {
		case *ast.SelectorExpr:
			e = x.X
		case *ast.IndexExpr:
			e = x.X
		case *ast.StarExpr:
			e = x.X
		case *ast.SliceExpr:
			e = x.X
		default:
			return n.holds(e)
		}
	}
}

func (n *neverCheck) mentions(b ast.Node) bool {
	found := false
	ast.Inspect(b, func(m ast.Node) bool {
		if id, ok := m.(*ast.Ident); ok {
			if v, ok := n.info.Uses[id].(*types.Var); ok && n.taint[v] {
				found = true
			}
		}
		return !found
	})
	return found
}

// args visits the receiver and arguments of a call with their indexes and the
// contract that covers them.
func (n *neverCheck) args(e *ast.CallExpr, visit func(i int, a ast.Expr, ct *Contract)) {
	fn, _ := typeutil.Callee(n.info, e).(*types.Func)
	ct := n.contract(fn)
	if v := n.varOf(e.Fun); v != nil { // one of our own parameters, with fn lines
		for i := range n.sig.Params().Len() {
			if n.sig.Params().At(i) == v && !n.reassigned(v) {
				ct = n.ct.fn(i)
			}
		}
	}
	shift := 0
	if sel, ok := ast.Unparen(e.Fun).(*ast.SelectorExpr); ok {
		if s := n.info.Selections[sel]; s != nil {
			switch s.Kind() {
			case types.MethodVal:
				visit(-1, sel.X, ct)
			case types.MethodExpr:
				shift = -1
			case types.FieldVal:
				visit(noParam, sel.X, nil)
			}
		}
	}
	last := -1
	if fn != nil {
		last = fn.Signature().Params().Len() - 1
	}
	for i, a := range e.Args {
		i += shift
		if fn != nil && fn.Signature().Variadic() && i > last {
			i = last
		}
		visit(i, a, ct)
	}
}

// spread marks the local variables that receive a shared value.
func (n *neverCheck) spread(body ast.Node) {
	mark := func(l ast.Expr) {
		for {
			l = ast.Unparen(l)
			if v := n.varOf(l); v != nil {
				if n.local(v) {
					n.taint[v] = true
				}
				return
			}
			switch x := l.(type) { // storing in part of a local variable
			case *ast.SelectorExpr:
				if s := n.info.Selections[x]; n.deny["store"] && (s == nil || s.Indirect()) {
					return // reported as a store, so the pointer's owner stays clean
				}
				l = x.X
			case *ast.IndexExpr:
				l = x.X
			default:
				return
			}
		}
	}
	ast.Inspect(body, func(m ast.Node) bool {
		switch m := m.(type) {
		case *ast.AssignStmt:
			for i, l := range m.Lhs {
				r := m.Rhs[0]
				if len(m.Rhs) == len(m.Lhs) {
					r = m.Rhs[i]
				}
				if n.holds(r) && shares(n.info.TypeOf(l)) {
					mark(l)
				}
			}
		case *ast.ValueSpec:
			for i, id := range m.Names {
				if len(m.Values) == 0 {
					break
				}
				r := m.Values[0]
				if len(m.Values) == len(m.Names) {
					r = m.Values[i]
				}
				if n.holds(r) && shares(n.info.TypeOf(id)) {
					mark(id)
				}
			}
		case *ast.RangeStmt:
			if n.holds(m.X) {
				for _, e := range []ast.Expr{m.Key, m.Value} {
					if e != nil && shares(n.info.TypeOf(e)) {
						mark(e)
					}
				}
			}
		case *ast.TypeSwitchStmt:
			as, ok := m.Assign.(*ast.AssignStmt)
			if ok && n.holds(as.Rhs[0].(*ast.TypeAssertExpr).X) {
				for _, cc := range m.Body.List {
					if v, ok := n.info.Implicits[cc].(*types.Var); ok {
						n.taint[v] = true
					}
				}
			}
		}
		return true
	})
}

func (n *neverCheck) bad(op string, pos token.Pos, how string) {
	if n.deny[op] {
		n.errorf(pos, "%s is never to be %s, but this %s", n.name, map[string]string{
			"store": "stored", "return": "returned", "go": "used by a goroutine", "addr": "addressed", "copy": "copied", "write": "written to",
		}[op], how)
	}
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
	written := func(l ast.Expr) {
		if v := n.varOf(l); v == nil && n.inside(l) {
			n.bad("write", l.Pos(), "writes to "+src(l))
		}
	}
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
					if len(m.Rhs) == len(m.Lhs) {
						store(l, m.Rhs[i])
					} else {
						store(l, m.Rhs[0])
					}
				}
			case *ast.ValueSpec:
				for i, id := range m.Names {
					if len(m.Values) == len(m.Names) {
						store(id, m.Values[i])
					}
				}
			case *ast.IncDecStmt:
				written(m.X)
			case *ast.RangeStmt:
				for _, e := range []ast.Expr{m.Key, m.Value} {
					if e != nil {
						written(e)
					}
				}
			case *ast.SendStmt:
				if n.holds(m.Value) {
					n.bad("store", m.Value.Pos(), "sends it on a channel")
				}
			case *ast.ReturnStmt:
				for _, r := range m.Results {
					if n.holds(r) {
						n.bad("return", r.Pos(), "returns it")
					}
				}
				if len(m.Results) == 0 && !lit {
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
				if m.Op == token.AND && n.inside(m.X) {
					if _, isLit := ast.Unparen(m.X).(*ast.CompositeLit); !isLit {
						n.bad("addr", m.Pos(), "takes the address of "+src(m.X))
					}
				}
			case *ast.CallExpr:
				n.passed(m)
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
			if n.holds(e.Args[0]) {
				n.bad("write", e.Pos(), "may write to it with "+b.Name())
			}
			if b.Name() == "copy" && n.holds(e.Args[1]) {
				if s, ok := under(n.info.TypeOf(e.Args[1])).(*types.Slice); ok && shares(s.Elem()) {
					n.bad("store", e.Pos(), "copies what it points to elsewhere")
				}
			}
		case "clear":
			if n.holds(e.Args[0]) {
				n.bad("write", e.Pos(), "clears it")
			}
		case "delete":
			if n.holds(e.Args[0]) {
				n.bad("write", e.Pos(), "deletes from it")
			}
		case "panic":
			if n.holds(e.Args[0]) {
				n.bad("store", e.Pos(), "panics with it")
			}
		}
		return
	}
	if _, ok := ast.Unparen(e.Fun).(*ast.FuncLit); ok {
		for _, a := range e.Args {
			if n.holds(a) {
				n.bad("store", a.Pos(), "passes it to a function literal, which can't be checked yet")
			}
		}
		return
	}
	n.args(e, func(i int, a ast.Expr, ct *Contract) {
		if n.v == n.varOf(a) && i >= 0 && !ct.never(i, "copy") {
			n.bad("copy", a.Pos(), "passes a copy to "+src(e.Fun))
		}
		held := n.holds(a)
		if !held && i == -1 { // a pointer method on something inside the parameter
			held = n.inside(a) && shares(types.NewPointer(n.info.TypeOf(a)))
		}
		if !held {
			return
		}
		for _, op := range []string{"store", "go", "write", "addr"} {
			if n.deny[op] && !ct.never(i, op) {
				n.bad(op, a.Pos(), "passes it to "+src(e.Fun)+", which doesn't promise the same")
				return
			}
		}
	})
}

func (n *neverCheck) reassigned(v *types.Var) bool {
	found := false
	ast.Inspect(n.node, func(m ast.Node) bool {
		switch m := m.(type) {
		case *ast.AssignStmt:
			for _, l := range m.Lhs {
				found = found || n.varOf(l) == v
			}
		case *ast.RangeStmt:
			found = found || m.Key != nil && n.varOf(m.Key) == v || m.Value != nil && n.varOf(m.Value) == v
		case *ast.UnaryExpr:
			found = found || m.Op == token.AND && n.varOf(m.X) == v
		}
		return !found
	})
	return found
}
