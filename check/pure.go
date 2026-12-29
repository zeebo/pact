package check

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/types/typeutil"
)

// invariant compiles one //pact:invariant directive on field v of struct stKey.
func (c *checker) invariant(stKey string, v *types.Var, d directive) {
	fk := fieldKeyOf(stKey, v)
	if fk == "" {
		c.errorf(d.pos, "invariant on field %s needs a package-level struct type", v.Name())
		return
	}
	inv, ok := c.compileInvariant(fk, d, func(name string) (symbol, error) {
		if name == v.Name() {
			return symbol{t: valuePH, typ: v.Type()}, nil
		}
		return symbol{}, fmt.Errorf("unknown name %s (an invariant on %s can only name %s)", name, v.Name(), v.Name())
	})
	if !ok {
		return
	}
	c.addInvariant(inv)
	if c.reading != "" {
		c.sideInvariants[fk] = true
	}
}

// typeInvariant compiles one //pact:invariant directive on a named struct,
// slice, or map type n.
func (c *checker) typeInvariant(n *types.Named, d directive) {
	tk := typeKey(n)
	switch u := n.Underlying().(type) {
	case *types.Slice:
		if tk == "" {
			c.errorf(d.pos, "invariant on type %s needs a package-level slice type", n.Obj().Name())
			return
		}
		inv, ok := c.compileInvariant(tk, d, func(name string) (symbol, error) {
			if name == "v" {
				return symbol{t: valuePH, typ: u.Elem()}, nil
			}
			return symbol{}, fmt.Errorf("unknown name %s (an element invariant on %s can only name v)", name, n.Obj().Name())
		})
		if !ok {
			return
		}
		c.addElemInvariant(inv)
		if c.reading != "" {
			c.sideElemInvariants[tk] = true
		}
	case *types.Map:
		if tk == "" {
			c.errorf(d.pos, "invariant on type %s needs a package-level map type", n.Obj().Name())
			return
		}
		inv, ok := c.compileInvariant(tk, d, func(name string) (symbol, error) {
			switch name {
			case "k":
				return symbol{t: keyPH, typ: u.Key()}, nil
			case "v":
				return symbol{t: valuePH, typ: u.Elem()}, nil
			}
			return symbol{}, fmt.Errorf("unknown name %s (a map invariant on %s can only name k or v)", name, n.Obj().Name())
		})
		if !ok {
			return
		}
		c.addMapInvariant(inv)
		if c.reading != "" {
			c.sideMapInvariants[tk] = true
		}
	case *types.Struct:
		if tk == "" {
			c.errorf(d.pos, "invariant on type %s needs a package-level struct type", n.Obj().Name())
			return
		}
		var fields []*types.Var
		seenField := map[*types.Var]bool{}
		inv, ok := c.compileInvariant(tk, d, func(name string) (symbol, error) {
			for i := range u.NumFields() {
				fd := u.Field(i)
				if fd.Name() == name {
					if !seenField[fd] {
						seenField[fd] = true
						fields = append(fields, fd)
					}
					return symbol{t: valuePH + "." + fd.Name(), typ: fd.Type()}, nil
				}
			}
			return symbol{}, fmt.Errorf("unknown name %s (an invariant on %s can only name a field of %s)", name, n.Obj().Name(), n.Obj().Name())
		})
		if !ok {
			return
		}
		if len(fields) == 0 {
			c.errorf(d.pos, "invariant on %s must name a field of %s", n.Obj().Name(), n.Obj().Name())
			return
		}
		if len(fields) == 1 {
			fd := fields[0]
			fk := fieldKey(n, fd)
			single, ok := c.compileInvariant(fk, d, func(name string) (symbol, error) {
				if name == fd.Name() {
					return symbol{t: valuePH, typ: fd.Type()}, nil
				}
				return symbol{}, fmt.Errorf("unknown name %s", name)
			})
			if !ok {
				return
			}
			c.addInvariant(single)
			if c.reading != "" {
				c.sideInvariants[fk] = true
			}
			return
		}
		for _, fd := range fields {
			if !c.consts[fieldKey(n, fd)] {
				c.errorf(d.pos, "invariant on %s names multiple fields, so %s must be marked //pact:const", n.Obj().Name(), fd.Name())
				return
			}
		}
		c.addStructInvariant(inv)
		if c.reading != "" {
			c.sideStructInvariants[tk] = true
		}
	default:
		c.errorf(d.pos, "invariant on a type is only for struct, slice, or map types")
	}
}

// varInvariant compiles one //pact:invariant directive on a local variable v.
func (c *checker) varInvariant(v *types.Var, d directive) {
	inv, ok := c.compileInvariant("", d, func(name string) (symbol, error) {
		if name == v.Name() {
			return symbol{t: valuePH, typ: v.Type()}, nil
		}
		return symbol{}, fmt.Errorf("unknown name %s (an invariant on %s can only name %s)", name, v.Name(), v.Name())
	})
	if !ok {
		return
	}
	if !slices.ContainsFunc(c.varInvariants[v], func(o Invariant) bool { return invariantEqual(o, inv) }) {
		c.varInvariants[v] = append(c.varInvariants[v], inv)
	}
}

// collectBodyDecls attaches //pact:invariant directives inside function bodies
// to single-variable var or := declarations, and contract directives to
// function literals (either above v := func(...) / var v = func(...) or at the
// top of a literal body).
func (c *checker) collectBodyDecls() {
	var bodyDirs []directive
	for _, d := range c.body {
		if d.verb == "assume" {
			if v, _ := cutWord(d.text); v == "invariant" {
				c.used[d.pos] = true
				delete(c.body, d.pos)
				c.errorf(d.pos, "invariant can't be assumed")
				continue
			}
		}
		if d.verb == "invariant" || slices.Contains(contractVerbs, d.verb) {
			bodyDirs = append(bodyDirs, d)
		}
	}
	if len(bodyDirs) == 0 {
		return
	}
	slices.SortFunc(bodyDirs, func(a, b directive) int { return int(a.pos - b.pos) })
	handled := map[token.Pos]bool{}
	lineOf := func(p token.Pos) int {
		return c.pass.Fset.Position(p).Line
	}

	markDone := func(d directive) {
		handled[d.pos] = true
		c.used[d.pos] = true
		delete(c.body, d.pos)
	}

	badPos := func(d directive) {
		markDone(d)
		if d.verb == "invariant" {
			c.errorf(d.pos, "invariant inside a function must be on a single-variable var, := declaration, or for loop")
		} else if d.verb == "nopanic" && d.assume {
			c.errorf(d.pos, "//pact:assume nopanic inside a function must be on a statement, block, or function literal")
		} else {
			c.errorf(d.pos, "//pact:%s inside a function must be on a function literal", d.verb)
		}
	}

	attachNoPanicSpan := func(from, to token.Pos, d directive) {
		markDone(d)
		if strings.TrimSpace(d.text) != "" {
			c.errorf(d.pos, "nopanic takes nothing after it")
			return
		}
		c.noPanicSpans = append(c.noPanicSpans, [2]token.Pos{from, to})
	}

	loopStmt := func(s ast.Stmt) ast.Stmt {
		for {
			if ls, ok := s.(*ast.LabeledStmt); ok {
				s = ls.Stmt
				continue
			}
			break
		}
		switch s.(type) {
		case *ast.ForStmt, *ast.RangeStmt:
			return s
		}
		return nil
	}

	attachInvToLoop := func(lp ast.Stmt, d directive) {
		markDone(d)
		if d.assume {
			c.errorf(d.pos, "invariant can't be assumed")
			return
		}
		c.loopInvs[lp] = append(c.loopInvs[lp], d)
	}

	attachInvToVar := func(v *types.Var, d directive) {
		markDone(d)
		if d.assume {
			c.errorf(d.pos, "invariant can't be assumed")
			return
		}
		c.varInvariant(v, d)
	}

	attachLitDir := func(lit *ast.FuncLit, d directive) {
		markDone(d)
		c.litDirs[lit] = append(c.litDirs[lit], d)
	}

	specVar := func(spec *ast.ValueSpec) (*types.Var, *ast.FuncLit) {
		if len(spec.Names) != 1 || spec.Names[0].Name == "_" {
			return nil, nil
		}
		v, ok := c.info.Defs[spec.Names[0]].(*types.Var)
		if !ok || v == nil {
			return nil, nil
		}
		var lit *ast.FuncLit
		if len(spec.Values) == 1 {
			lit, _ = ast.Unparen(spec.Values[0]).(*ast.FuncLit)
		}
		return v, lit
	}

	stmtVar := func(s ast.Stmt) (*types.Var, *ast.FuncLit) {
		switch s := s.(type) {
		case *ast.DeclStmt:
			gd, ok := s.Decl.(*ast.GenDecl)
			if !ok || gd.Tok != token.VAR || len(gd.Specs) != 1 {
				return nil, nil
			}
			return specVar(gd.Specs[0].(*ast.ValueSpec))
		case *ast.AssignStmt:
			if s.Tok != token.DEFINE || len(s.Lhs) != 1 {
				return nil, nil
			}
			id, ok := ast.Unparen(s.Lhs[0]).(*ast.Ident)
			if !ok || id.Name == "_" {
				return nil, nil
			}
			v, ok := c.info.Defs[id].(*types.Var)
			if !ok || v == nil {
				return nil, nil
			}
			var lit *ast.FuncLit
			if len(s.Rhs) == 1 {
				lit, _ = ast.Unparen(s.Rhs[0]).(*ast.FuncLit)
			}
			return v, lit
		}
		return nil, nil
	}

	attachToSpec := func(spec *ast.ValueSpec, d directive) {
		v, lit := specVar(spec)
		if d.verb == "invariant" {
			if v == nil {
				badPos(d)
				return
			}
			attachInvToVar(v, d)
			return
		}
		if v == nil || lit == nil {
			if d.verb == "nopanic" && d.assume {
				attachNoPanicSpan(spec.Pos(), spec.End(), d)
				return
			}
			badPos(d)
			return
		}
		c.litVar[lit] = v
		attachLitDir(lit, d)
	}

	attachToStmt := func(s ast.Stmt, d directive) {
		if d.verb == "invariant" {
			if lp := loopStmt(s); lp != nil {
				attachInvToLoop(lp, d)
				return
			}
		}
		v, lit := stmtVar(s)
		if d.verb == "invariant" {
			if v == nil {
				badPos(d)
				return
			}
			attachInvToVar(v, d)
			return
		}
		if v == nil || lit == nil {
			if d.verb == "nopanic" && d.assume {
				attachNoPanicSpan(s.Pos(), s.End(), d)
				return
			}
			badPos(d)
			return
		}
		c.litVar[lit] = v
		attachLitDir(lit, d)
	}

	scanList := func(list []ast.Stmt, from, to token.Pos) {
		lo, _ := slices.BinarySearchFunc(bodyDirs, from+1, func(d directive, p token.Pos) int {
			return int(d.pos - p)
		})
		for idx := lo; idx < len(bodyDirs) && bodyDirs[idx].pos < to; idx++ {
			d := bodyDirs[idx]
			if handled[d.pos] {
				continue
			}
			inside := false
			var prev, next ast.Stmt
			for _, s := range list {
				if d.pos > s.Pos() && d.pos < s.End() {
					inside = true
					break
				}
				if s.End() <= d.pos {
					prev = s
				} else if s.Pos() > d.pos && next == nil {
					next = s
				}
			}
			if inside {
				continue
			}
			if prev != nil && lineOf(d.pos) == lineOf(prev.End()) {
				attachToStmt(prev, d)
				continue
			}
			if next != nil {
				attachToStmt(next, d)
			} else {
				badPos(d)
			}
		}
	}

	inlineLits := map[*ast.FuncLit]bool{}
	for _, file := range c.files {
		goCalls := map[*ast.CallExpr]bool{}
		ast.Inspect(file, func(n ast.Node) bool {
			if g, ok := n.(*ast.GoStmt); ok {
				goCalls[g.Call] = true
			}
			return true
		})
		ast.Inspect(file, func(n ast.Node) bool {
			if call, ok := n.(*ast.CallExpr); ok && !goCalls[call] {
				if lit, ok := ast.Unparen(call.Fun).(*ast.FuncLit); ok {
					inlineLits[lit] = true
				}
			}
			return true
		})
	}

	for _, file := range c.files {
		ast.Inspect(file, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.FuncLit:
				first := n.Body.Rbrace
				if len(n.Body.List) > 0 {
					first = n.Body.List[0].Pos()
				}
				lo, _ := slices.BinarySearchFunc(bodyDirs, n.Body.Lbrace+1, func(d directive, p token.Pos) int {
					return int(d.pos - p)
				})
				hi := lo
				for hi < len(bodyDirs) && bodyDirs[hi].pos < first {
					hi++
				}
				if len(n.Body.List) > 0 {
					if _, lit0 := stmtVar(n.Body.List[0]); lit0 != nil {
						nextLine := lineOf(first)
						for hi > lo && nextLine-lineOf(bodyDirs[hi-1].pos) <= 1 {
							nextLine = lineOf(bodyDirs[hi-1].pos)
							hi--
						}
					}
				}
				for idx := lo; idx < hi; idx++ {
					d := bodyDirs[idx]
					if handled[d.pos] || d.verb == "invariant" || (inlineLits[n] && d.verb == "nopanic" && d.assume) {
						continue
					}
					attachLitDir(n, d)
				}
			case *ast.LabeledStmt:
				if lp := loopStmt(n.Stmt); lp != nil {
					lo, _ := slices.BinarySearchFunc(bodyDirs, n.Colon+1, func(d directive, p token.Pos) int {
						return int(d.pos - p)
					})
					for idx := lo; idx < len(bodyDirs) && bodyDirs[idx].pos < n.Stmt.Pos(); idx++ {
						d := bodyDirs[idx]
						if !handled[d.pos] && d.verb == "invariant" {
							attachInvToLoop(lp, d)
						}
					}
				}
			case *ast.AssignStmt:
				if v, lit := stmtVar(n); v != nil && lit != nil {
					c.litVar[lit] = v
				}
			case *ast.BlockStmt:
				isClauses := len(n.List) > 0
				for _, s := range n.List {
					switch s.(type) {
					case *ast.CaseClause, *ast.CommClause:
					default:
						isClauses = false
					}
				}
				if isClauses {
					for i, s := range n.List {
						end := n.Rbrace
						if i+1 < len(n.List) {
							end = n.List[i+1].Pos()
						}
						switch cc := s.(type) {
						case *ast.CaseClause:
							scanList(cc.Body, cc.Colon, end)
						case *ast.CommClause:
							scanList(cc.Body, cc.Colon, end)
						}
					}
				} else {
					scanList(n.List, n.Lbrace, n.Rbrace)
				}
			case *ast.DeclStmt:
				if gd, ok := n.Decl.(*ast.GenDecl); ok && gd.Tok == token.VAR {
					for _, sp := range gd.Specs {
						vs := sp.(*ast.ValueSpec)
						if v, lit := specVar(vs); v != nil && lit != nil {
							c.litVar[lit] = v
						}
						if gd.Lparen.IsValid() {
							for _, d := range parseDirectives(vs.Doc, vs.Comment) {
								if !handled[d.pos] && (d.verb == "invariant" || slices.Contains(contractVerbs, d.verb)) {
									attachToSpec(vs, d)
								}
							}
						}
					}
				}
			}
			return true
		})
	}
	for _, d := range bodyDirs {
		if !handled[d.pos] {
			badPos(d)
		}
	}
	for _, ds := range c.litDirs {
		slices.SortFunc(ds, func(a, b directive) int { return int(a.pos - b.pos) })
	}
	for _, ds := range c.loopInvs {
		slices.SortFunc(ds, func(a, b directive) int { return int(a.pos - b.pos) })
	}
}

func (c *checker) compileInvariant(key string, d directive, lookup func(string) (symbol, error)) (Invariant, bool) {
	if strings.TrimSpace(d.text) == "" {
		c.errorf(d.pos, "invariant needs something after it")
		return Invariant{}, false
	}
	k := &compiler{c: c, pos: d.pos, lookup: lookup}
	text := d.text
	var cond []Atom
	if body, condText, ok := splitKeyword(text, "if", true); ok {
		as, err := k.asserts(condText)
		if err != nil {
			c.errorf(d.pos, "invariant: %v", err)
			return Invariant{}, false
		}
		for _, a := range as {
			if len(a.Cmp) != 1 {
				c.errorf(d.pos, "invariant: conditions are comparisons joined by &&")
				return Invariant{}, false
			}
			cond = append(cond, a.Cmp[0])
		}
		slices.SortFunc(cond, cmpAtom)
		text = body
	}
	as, err := k.asserts(text)
	if err != nil {
		c.errorf(d.pos, "invariant: %v", err)
		return Invariant{}, false
	}
	bad := false
	for _, a := range as {
		if len(a.Or) > 0 {
			c.errorf(d.pos, "an invariant can't offer a choice")
			bad = true
		}
		if a.Token != "" && c.kind(a.Token) != Fact {
			c.errorf(d.pos, "an invariant can only hold facts and comparisons, not the %s %s", c.kind(a.Token), c.show(a))
			bad = true
		}
	}
	if bad {
		return Invariant{}, false
	}
	return Invariant{Field: key, A: as, If: cond}, true
}

// analyzePure verifies every non-assumed //pact:pure method body in this
// package, records intra-package defining equations for single-return pure
// getters, and evaluates pure methods on zero receivers.
func (c *checker) analyzePure(decls map[*ast.FuncDecl]*Contract) {
	type pureMethod struct {
		fd   *ast.FuncDecl
		fn   *types.Func
		recv *types.Var
		key  string
	}
	var methods []pureMethod
	for _, file := range c.files {
		for _, decl := range file.Decls {
			fd, ok := decl.(*ast.FuncDecl)
			if !ok || fd.Body == nil {
				continue
			}
			fn, ok := c.info.Defs[fd.Name].(*types.Func)
			if !ok {
				continue
			}
			ct := decls[fd]
			if ct == nil || !ct.has("pure") {
				continue
			}
			if validatePureSig(fn.Signature()) != nil {
				continue
			}
			key := funcKey(fn)
			if key == "" {
				continue
			}
			if ct.proves("pure") {
				if !c.checkPureBody(fd, fn) {
					continue
				}
			}
			var recvVar *types.Var
			if fd.Recv != nil && len(fd.Recv.List) == 1 && len(fd.Recv.List[0].Names) == 1 {
				recvVar, _ = c.info.Defs[fd.Recv.List[0].Names[0]].(*types.Var)
			}
			methods = append(methods, pureMethod{fd: fd, fn: fn, recv: recvVar, key: key})
			if pd, ok := c.extractPureDef(fd, fn, recvVar); ok {
				tk := typeKey(fn.Signature().Recv().Type())
				if tk != "" {
					c.pureDefs[tk] = append(c.pureDefs[tk], pd)
				}
			}
		}
	}
	// Fixed-point evaluation of pure methods on the zero value of their receiver.
	for range len(methods) + 1 {
		changed := false
		for _, m := range methods {
			if _, have := c.pureZero[m.key]; have {
				continue
			}
			if val, ok := c.evalZeroPure(m.fd, m.fn, m.recv); ok {
				c.pureZero[m.key] = val
				changed = true
			}
		}
		if !changed {
			break
		}
	}
}

func isUnsafeType(t types.Type) bool {
	if t == nil {
		return false
	}
	if b, ok := types.Unalias(t).(*types.Basic); ok && b.Kind() == types.UnsafePointer {
		return true
	}
	if n := namedOf(t); n != nil && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "unsafe" {
		return true
	}
	return false
}

func isByteSlice(t types.Type) bool {
	sl, ok := under(t).(*types.Slice)
	if !ok {
		return false
	}
	b, ok := under(sl.Elem()).(*types.Basic)
	return ok && b.Kind() == types.Byte
}

func isByteOrRuneSlice(t types.Type) bool {
	sl, ok := under(t).(*types.Slice)
	if !ok {
		return false
	}
	b, ok := under(sl.Elem()).(*types.Basic)
	return ok && (b.Kind() == types.Byte || b.Kind() == types.Rune)
}

func isStringType(t types.Type) bool {
	b, ok := under(t).(*types.Basic)
	return ok && b.Info()&types.IsString != 0
}

// checkPureBody verifies that a //pact:pure method is a deterministic function
// of its receiver value: no pointer derefs, no mutable globals/slices/maps/chans,
// no allocations of reference types, no side effects, and only calls to pure
// methods or pure builtins.
func (c *checker) checkPureBody(fd *ast.FuncDecl, fn *types.Func) bool {
	ok := true
	bad := func(pos token.Pos, format string, args ...any) {
		ok = false
		c.errorf(pos, "pure method %s "+format, append([]any{fn.Name()}, args...)...)
	}
	var walkExpr func(e ast.Expr)
	var walkStmt func(s ast.Stmt)

	selHasPtr := func(s *types.Selection, limit int) bool {
		cur := s.Recv()
		for _, k := range s.Index()[:limit] {
			if isPtr(cur) {
				return true
			}
			st, isSt := cur.Underlying().(*types.Struct)
			if !isSt {
				return true
			}
			cur = st.Field(k).Type()
		}
		return isPtr(cur)
	}

	walkExpr = func(e ast.Expr) {
		if e == nil {
			return
		}
		if tv := c.info.Types[e]; tv.IsType() {
			return
		}
		switch e := e.(type) {
		case *ast.ParenExpr:
			walkExpr(e.X)
		case *ast.BasicLit:
		case *ast.Ident:
			if obj := c.info.Uses[e]; obj != nil {
				switch obj := obj.(type) {
				case *types.Var:
					if !obj.IsField() && (obj.Pos() < fd.Pos() || obj.Pos() >= fd.End()) {
						bad(e.Pos(), "can't read variable %s", e.Name)
					}
				case *types.Func:
					bad(e.Pos(), "can't reference function %s", e.Name)
				}
			}
		case *ast.UnaryExpr:
			switch e.Op {
			case token.AND:
				bad(e.Pos(), "can't take address %s", src(e))
			case token.ARROW:
				bad(e.Pos(), "can't receive from channel %s", src(e))
			default:
				walkExpr(e.X)
			}
		case *ast.BinaryExpr:
			walkExpr(e.X)
			walkExpr(e.Y)
		case *ast.StarExpr:
			bad(e.Pos(), "can't dereference pointer %s", src(e))
		case *ast.SelectorExpr:
			s := c.info.Selections[e]
			if s == nil {
				if id, isID := e.X.(*ast.Ident); isID {
					if pn, isPkg := c.info.Uses[id].(*types.PkgName); isPkg && pn.Imported().Path() == "unsafe" {
						bad(e.Pos(), "can't use package unsafe")
						return
					}
				}
				switch c.info.Uses[e.Sel].(type) {
				case *types.Const, *types.TypeName, nil:
				case *types.Var:
					bad(e.Pos(), "can't read package variable %s", src(e))
				default:
					bad(e.Pos(), "can't reference %s", src(e))
				}
				return
			}
			if s.Kind() != types.FieldVal {
				bad(e.Pos(), "can't create method value %s", src(e))
				return
			}
			// Walk field selection: reject if any step dereferences a pointer.
			cur := s.Recv()
			for _, k := range s.Index() {
				if isPtr(cur) {
					bad(e.Pos(), "can't dereference pointer in %s", src(e))
					return
				}
				st, isSt := cur.Underlying().(*types.Struct)
				if !isSt {
					bad(e.Pos(), "can't select %s", src(e))
					return
				}
				cur = st.Field(k).Type()
			}
			walkExpr(e.X)
		case *ast.IndexExpr:
			u := under(c.info.TypeOf(e.X))
			if _, isArr := u.(*types.Array); !isArr && !isStringType(u) {
				bad(e.Pos(), "can't index %s", src(e.X))
			}
			walkExpr(e.X)
			walkExpr(e.Index)
		case *ast.IndexListExpr:
			// Generic instantiation only appears inside CallExpr.Fun; reject standalone.
			bad(e.Pos(), "can't reference %s", src(e))
		case *ast.SliceExpr:
			if !isStringType(c.info.TypeOf(e.X)) {
				bad(e.Pos(), "can't slice %s", src(e.X))
			}
			walkExpr(e.X)
			walkExpr(e.Low)
			walkExpr(e.High)
			walkExpr(e.Max)
		case *ast.TypeAssertExpr:
			walkExpr(e.X)
		case *ast.CompositeLit:
			switch under(c.info.TypeOf(e)).(type) {
			case *types.Struct:
				for _, el := range e.Elts {
					if kv, isKV := el.(*ast.KeyValueExpr); isKV {
						walkExpr(kv.Value)
					} else {
						walkExpr(el)
					}
				}
			case *types.Array:
				for _, el := range e.Elts {
					if kv, isKV := el.(*ast.KeyValueExpr); isKV {
						walkExpr(kv.Key)
						walkExpr(kv.Value)
					} else {
						walkExpr(el)
					}
				}
			default:
				bad(e.Pos(), "can't allocate %s", src(e))
			}
		case *ast.FuncLit:
			bad(e.Pos(), "can't contain a function literal")
		case *ast.CallExpr:
			if tv := c.info.Types[e.Fun]; tv.IsType() {
				to := tv.Type
				from := c.info.TypeOf(e.Args[0])
				if isUnsafeType(to) || isUnsafeType(from) {
					bad(e.Pos(), "can't convert with unsafe.Pointer")
				} else if isStringType(to) && isByteOrRuneSlice(from) || isByteOrRuneSlice(to) && isStringType(from) {
					bad(e.Pos(), "can't convert between %s and %s", from, to)
				}
				walkExpr(e.Args[0])
				return
			}
			callee := typeutil.Callee(c.info, e)
			if b, isB := callee.(*types.Builtin); isB {
				switch b.Name() {
				case "len":
					if len(e.Args) == 1 && !fixedLen(c.info.TypeOf(e.Args[0])) {
						bad(e.Pos(), "can't call len on mutable %s", src(e.Args[0]))
					}
				case "cap":
					if len(e.Args) == 1 {
						switch under(c.info.TypeOf(e.Args[0])).(type) {
						case *types.Slice, *types.Array:
						default:
							bad(e.Pos(), "can't call cap on %s", src(e.Args[0]))
						}
					}
				case "min", "max", "complex", "real", "imag", "panic":
				default:
					bad(e.Pos(), "can't call builtin %s", b.Name())
				}
				for _, a := range e.Args {
					walkExpr(a)
				}
				return
			}
			cf := calleeFunc(c.info, e)
			if cf != nil && c.isPure(cf) {
				if sel, isSel := called(c.info, e).(*ast.SelectorExpr); isSel {
					if s := c.info.Selections[sel]; s != nil {
						if s.Kind() == types.MethodVal {
							if selHasPtr(s, len(s.Index())-1) {
								bad(e.Pos(), "can't call %s through a pointer", src(e))
							}
							walkExpr(sel.X)
							return
						}
						if s.Kind() == types.MethodExpr && len(e.Args) == 1 {
							if selHasPtr(s, len(s.Index())-1) {
								bad(e.Pos(), "can't call %s through a pointer", src(e))
							}
							walkExpr(e.Args[0])
							return
						}
					}
				}
			}
			bad(e.Pos(), "can't call non-pure %s", src(e.Fun))
		}
	}

	walkStmt = func(s ast.Stmt) {
		if s == nil {
			return
		}
		switch s := s.(type) {
		case *ast.BlockStmt:
			for _, st := range s.List {
				walkStmt(st)
			}
		case *ast.EmptyStmt, *ast.BranchStmt:
		case *ast.LabeledStmt:
			walkStmt(s.Stmt)
		case *ast.ExprStmt:
			walkExpr(s.X)
		case *ast.ReturnStmt:
			for _, r := range s.Results {
				walkExpr(r)
			}
		case *ast.AssignStmt:
			for _, l := range s.Lhs {
				walkExpr(l)
			}
			for _, r := range s.Rhs {
				walkExpr(r)
			}
		case *ast.IncDecStmt:
			walkExpr(s.X)
		case *ast.DeclStmt:
			if gd, ok := s.Decl.(*ast.GenDecl); ok && gd.Tok == token.VAR {
				for _, sp := range gd.Specs {
					for _, v := range sp.(*ast.ValueSpec).Values {
						walkExpr(v)
					}
				}
			}
		case *ast.IfStmt:
			walkStmt(s.Init)
			walkExpr(s.Cond)
			walkStmt(s.Body)
			walkStmt(s.Else)
		case *ast.ForStmt:
			walkStmt(s.Init)
			walkExpr(s.Cond)
			walkStmt(s.Post)
			walkStmt(s.Body)
		case *ast.RangeStmt:
			u := under(c.info.TypeOf(s.X))
			isInt := false
			if b, ok := u.(*types.Basic); ok && b.Info()&types.IsInteger != 0 {
				isInt = true
			}
			if _, isArr := u.(*types.Array); !isArr && !isStringType(u) && !isInt {
				bad(s.Pos(), "can't range over %s", src(s.X))
			}
			walkExpr(s.X)
			walkStmt(s.Body)
		case *ast.SwitchStmt:
			walkStmt(s.Init)
			walkExpr(s.Tag)
			for _, cc := range s.Body.List {
				cl := cc.(*ast.CaseClause)
				for _, e := range cl.List {
					walkExpr(e)
				}
				for _, st := range cl.Body {
					walkStmt(st)
				}
			}
		case *ast.TypeSwitchStmt:
			walkStmt(s.Init)
			walkStmt(s.Assign)
			for _, cc := range s.Body.List {
				for _, st := range cc.(*ast.CaseClause).Body {
					walkStmt(st)
				}
			}
		case *ast.GoStmt:
			bad(s.Pos(), "can't start a goroutine")
		case *ast.DeferStmt:
			bad(s.Pos(), "can't use defer")
		case *ast.SendStmt:
			bad(s.Pos(), "can't send on a channel")
		case *ast.SelectStmt:
			bad(s.Pos(), "can't use select")
		}
	}

	walkStmt(fd.Body)
	return ok
}

// extractPureDef extracts a defining term equation from a trivial single-return
// pure method body (e.g. "return m.ok", "return !m.ok", "return m.t",
// "return r.resp.IsLeft()").
func (c *checker) extractPureDef(fd *ast.FuncDecl, fn *types.Func, recv *types.Var) (pureDef, bool) {
	if fd.Body == nil || len(fd.Body.List) != 1 {
		return pureDef{}, false
	}
	ret, ok := fd.Body.List[0].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		return pureDef{}, false
	}
	var toTerm func(e ast.Expr) (term, bool)
	toTerm = func(e ast.Expr) (term, bool) {
		e = ast.Unparen(e)
		if tv := c.info.Types[e]; tv.Value != nil {
			return constTerm(tv.Value), true
		} else if tv.IsNil() {
			return "nil", true
		}
		switch e := e.(type) {
		case *ast.Ident:
			if recv != nil && c.info.Uses[e] == recv {
				return recvPH, true
			}
		case *ast.SelectorExpr:
			s := c.info.Selections[e]
			if s == nil || s.Kind() != types.FieldVal {
				return "", false
			}
			base, ok := toTerm(e.X)
			if !ok {
				return "", false
			}
			cur := s.Recv()
			t := base
			for _, k := range s.Index() {
				if isPtr(cur) {
					return "", false
				}
				st, isSt := cur.Underlying().(*types.Struct)
				if !isSt {
					return "", false
				}
				fd := st.Field(k)
				t += "." + fd.Name()
				cur = fd.Type()
			}
			return t, true
		case *ast.CallExpr:
			if b, ok := typeutil.Callee(c.info, e).(*types.Builtin); ok && b.Name() == "len" && len(e.Args) == 1 && fixedLen(c.info.TypeOf(e.Args[0])) {
				if a, ok := toTerm(e.Args[0]); ok {
					return "len(" + a + ")", true
				}
			}
			if cf := calleeFunc(c.info, e); cf != nil && c.isPure(cf) {
				if sel, isSel := called(c.info, e).(*ast.SelectorExpr); isSel {
					if s := c.info.Selections[sel]; s != nil && s.Kind() == types.MethodVal {
						base, ok := toTerm(sel.X)
						if !ok {
							return "", false
						}
						cur := s.Recv()
						t := base
						for _, k := range s.Index()[:len(s.Index())-1] {
							if isPtr(cur) {
								return "", false
							}
							st, isSt := cur.Underlying().(*types.Struct)
							if !isSt {
								return "", false
							}
							fd := st.Field(k)
							t += "." + fd.Name()
							cur = fd.Type()
						}
						if isPtr(cur) {
							return "", false
						}
						return t + "." + cf.Name() + "()", true
					}
				}
			}
		}
		return "", false
	}
	simpleType := func(t types.Type) bool {
		switch t := under(t).(type) {
		case *types.Basic:
			return t.Info()&(types.IsInteger|types.IsString|types.IsBoolean) != 0
		case *types.Pointer, *types.Chan:
			return true
		}
		return false
	}
	simplePair := func(x, y ast.Expr) bool {
		if c.info.Types[x].IsNil() || c.info.Types[y].IsNil() {
			return true
		}
		return simpleType(c.info.TypeOf(x)) && simpleType(c.info.TypeOf(y))
	}
	var toBoolAtom func(e ast.Expr) (Atom, bool)
	toBoolAtom = func(e ast.Expr) (Atom, bool) {
		e = ast.Unparen(e)
		if u, ok := e.(*ast.UnaryExpr); ok && u.Op == token.NOT {
			if a, ok := toBoolAtom(u.X); ok {
				return a.not(), true
			}
			return Atom{}, false
		}
		if bin, ok := e.(*ast.BinaryExpr); ok {
			switch bin.Op {
			case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
				if !simplePair(bin.X, bin.Y) {
					return Atom{}, false
				}
				x, okx := toTerm(bin.X)
				y, oky := toTerm(bin.Y)
				if !okx || !oky {
					return Atom{}, false
				}
				switch bin.Op {
				case token.EQL:
					return eq(x, y), true
				case token.NEQ:
					return ne(x, y), true
				case token.LSS, token.LEQ, token.GTR, token.GEQ:
					b, ok := under(c.info.TypeOf(bin.X)).(*types.Basic)
					if !ok || b.Info()&types.IsInteger == 0 {
						return Atom{}, false
					}
					switch bin.Op {
					case token.LSS:
						return le(x, y, -1), true
					case token.LEQ:
						return le(x, y, 0), true
					case token.GTR:
						return le(y, x, -1), true
					case token.GEQ:
						return le(y, x, 0), true
					}
				}
			}
			return Atom{}, false
		}
		if rhs, ok := toTerm(e); ok {
			if b, ok := under(c.info.TypeOf(e)).(*types.Basic); ok && b.Info()&types.IsBoolean != 0 {
				return eq(rhs, "true"), true
			}
		}
		return Atom{}, false
	}
	var collectChain func(e ast.Expr, op token.Token) ([]Atom, bool)
	collectChain = func(e ast.Expr, op token.Token) ([]Atom, bool) {
		e = ast.Unparen(e)
		if bin, ok := e.(*ast.BinaryExpr); ok && bin.Op == op {
			l, okl := collectChain(bin.X, op)
			r, okr := collectChain(bin.Y, op)
			if !okl || !okr || len(l)+len(r) > len(hold{}.and) {
				return nil, false
			}
			return append(l, r...), true
		}
		a, ok := toBoolAtom(e)
		if !ok {
			return nil, false
		}
		return []Atom{a}, true
	}
	res := ast.Unparen(ret.Results[0])
	if bin, ok := res.(*ast.BinaryExpr); ok && (bin.Op == token.LAND || bin.Op == token.LOR) {
		if atoms, ok := collectChain(bin, bin.Op); ok {
			if bin.Op == token.LAND {
				return pureDef{method: fn.Name(), conj: atoms}, true
			}
			return pureDef{method: fn.Name(), disj: atoms}, true
		}
		return pureDef{}, false
	}
	if u, ok := res.(*ast.UnaryExpr); ok && u.Op == token.NOT {
		if bin, ok := ast.Unparen(u.X).(*ast.BinaryExpr); ok && (bin.Op == token.LAND || bin.Op == token.LOR) {
			if atoms, ok := collectChain(bin, bin.Op); ok {
				for i, a := range atoms {
					atoms[i] = a.not()
				}
				if bin.Op == token.LOR {
					return pureDef{method: fn.Name(), conj: atoms}, true
				}
				return pureDef{method: fn.Name(), disj: atoms}, true
			}
		}
	}
	if rhs, ok := toTerm(res); ok {
		return pureDef{method: fn.Name(), rhs: rhs}, true
	}
	if cmp, ok := toBoolAtom(res); ok {
		return pureDef{method: fn.Name(), cmp: cmp}, true
	}
	return pureDef{}, false
}

const zeroSentinel = "‹zero›"

func zeroConstOf(t types.Type) (term, bool) {
	if t == nil {
		return "", false
	}
	if _, tp := types.Unalias(t).(*types.TypeParam); tp {
		return "", false
	}
	switch u := t.Underlying().(type) {
	case *types.Basic:
		switch {
		case u.Info()&types.IsBoolean != 0:
			return "false", true
		case u.Info()&types.IsInteger != 0:
			return zero, true
		case u.Info()&types.IsString != 0:
			return constTerm(constant.MakeString("")), true
		}
	case *types.Pointer, *types.Slice, *types.Map, *types.Chan, *types.Signature, *types.Interface:
		return "nil", true
	case *types.Struct, *types.Array:
		return zeroSentinel, true
	}
	return "", false
}

// evalZeroPure evaluates a single-return pure method on the zero value of its
// receiver type, returning a constant term if determinable.
func (c *checker) evalZeroPure(fd *ast.FuncDecl, fn *types.Func, recv *types.Var) (term, bool) {
	if fd.Body == nil || len(fd.Body.List) != 1 {
		return "", false
	}
	ret, ok := fd.Body.List[0].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		return "", false
	}
	var eval func(e ast.Expr) (term, bool)
	eval = func(e ast.Expr) (term, bool) {
		e = ast.Unparen(e)
		if tv := c.info.Types[e]; tv.Value != nil {
			return constTerm(tv.Value), true
		} else if tv.IsNil() {
			return "nil", true
		}
		switch e := e.(type) {
		case *ast.Ident:
			if recv != nil && c.info.Uses[e] == recv {
				return zeroConstOf(recv.Type())
			}
		case *ast.SelectorExpr:
			s := c.info.Selections[e]
			if s == nil || s.Kind() != types.FieldVal {
				return "", false
			}
			v, ok := eval(e.X)
			if !ok || v != zeroSentinel {
				return "", false
			}
			cur := s.Recv()
			for _, k := range s.Index() {
				if isPtr(cur) {
					return "", false
				}
				st, isSt := cur.Underlying().(*types.Struct)
				if !isSt {
					return "", false
				}
				cur = st.Field(k).Type()
			}
			return zeroConstOf(cur)
		case *ast.UnaryExpr:
			v, ok := eval(e.X)
			if !ok || !isConst(v) {
				return "", false
			}
			switch e.Op {
			case token.NOT:
				if v == "true" {
					return "false", true
				}
				if v == "false" {
					return "true", true
				}
			case token.SUB:
				if n, ok := intConst(v); ok {
					return intTerm(-n), true
				}
			}
		case *ast.BinaryExpr:
			switch e.Op {
			case token.LAND:
				x, ok := eval(e.X)
				if !ok {
					return "", false
				}
				if x == "false" {
					return "false", true
				}
				if x == "true" {
					return eval(e.Y)
				}
			case token.LOR:
				x, ok := eval(e.X)
				if !ok {
					return "", false
				}
				if x == "true" {
					return "true", true
				}
				if x == "false" {
					return eval(e.Y)
				}
			case token.EQL, token.NEQ:
				x, ok1 := eval(e.X)
				y, ok2 := eval(e.Y)
				if ok1 && ok2 && isConst(x) && isConst(y) {
					same := x == y
					if e.Op == token.NEQ {
						same = !same
					}
					if same {
						return "true", true
					}
					return "false", true
				}
			case token.LSS, token.LEQ, token.GTR, token.GEQ:
				x, ok1 := eval(e.X)
				y, ok2 := eval(e.Y)
				if ok1 && ok2 {
					nx, okx := intConst(x)
					ny, oky := intConst(y)
					if okx && oky {
						var res bool
						switch e.Op {
						case token.LSS:
							res = nx < ny
						case token.LEQ:
							res = nx <= ny
						case token.GTR:
							res = nx > ny
						case token.GEQ:
							res = nx >= ny
						}
						if res {
							return "true", true
						}
						return "false", true
					}
				}
			}
		case *ast.CallExpr:
			if b, ok := typeutil.Callee(c.info, e).(*types.Builtin); ok && b.Name() == "len" && len(e.Args) == 1 {
				v, ok := eval(e.Args[0])
				if !ok {
					return "", false
				}
				switch u := under(c.info.TypeOf(e.Args[0])).(type) {
				case *types.Slice:
					if v == "nil" {
						return zero, true
					}
				case *types.Basic:
					if u.Info()&types.IsString != 0 && v == constTerm(constant.MakeString("")) {
						return zero, true
					}
				case *types.Array:
					return intTerm(u.Len()), true
				}
			}
			if cf := calleeFunc(c.info, e); cf != nil && c.isPure(cf) {
				if sel, isSel := called(c.info, e).(*ast.SelectorExpr); isSel {
					if s := c.info.Selections[sel]; s != nil && s.Kind() == types.MethodVal {
						v, ok := eval(sel.X)
						if !ok || v != zeroSentinel {
							return "", false
						}
						if pz, ok := c.pureZero[funcKey(cf)]; ok {
							return pz, true
						}
					}
				}
			}
		}
		return "", false
	}
	val, ok := eval(ret.Results[0])
	if !ok || !isConst(val) {
		return "", false
	}
	return val, true
}

// computeZeroUnsafeInvariants checks every struct and named slice type declared
// in this package that has invariants and marks those whose zero value fails an
// invariant.
func (c *checker) computeZeroUnsafeInvariants() {
	if len(c.invariants) == 0 && len(c.structInvariants) == 0 && len(c.elemInvariants) == 0 {
		return
	}
	for _, file := range c.files {
		for _, decl := range file.Decls {
			gd, ok := decl.(*ast.GenDecl)
			if !ok || gd.Tok != token.TYPE {
				continue
			}
			for _, spec := range gd.Specs {
				ts := spec.(*ast.TypeSpec)
				obj := c.info.Defs[ts.Name]
				if obj == nil {
					continue
				}
				n, _ := types.Unalias(obj.Type()).(*types.Named)
				if n == nil {
					continue
				}
				tk := typeKey(n)
				if tk == "" {
					continue
				}
				switch u := n.Underlying().(type) {
				case *types.Struct:
					var checkStructZero func(st *types.Struct, curKey string) bool
					checkStructZero = func(st *types.Struct, curKey string) bool {
						unsafe := false
						for fd := range st.Fields() {
							fk := fieldKeyOf(curKey, fd)
							for _, inv := range c.invariants[fk] {
								if !c.zeroSatisfiesInvariant(fd.Type(), inv) {
									c.zeroUnsafeInv[curKey] = true
									if c.reading != "" {
										c.sideZeroUnsafeInv[curKey] = true
									}
									unsafe = true
								}
							}
							if fst, ok := types.Unalias(fd.Type()).(*types.Struct); ok {
								if ak := fieldTypeKey(curKey, fd); ak != "" && checkStructZero(fst, ak) {
									unsafe = true
								}
							}
						}
						return unsafe
					}
					if checkStructZero(u, tk) {
						c.zeroUnsafeInv[tk] = true
						if c.reading != "" {
							c.sideZeroUnsafeInv[tk] = true
						}
					}
					for _, inv := range c.structInvariants[tk] {
						if !c.zeroSatisfiesInvariant(n, inv) {
							c.zeroUnsafeInv[tk] = true
							if c.reading != "" {
								c.sideZeroUnsafeInv[tk] = true
							}
						}
					}
				case *types.Slice:
					for _, inv := range c.elemInvariants[tk] {
						if !c.zeroSatisfiesInvariant(u.Elem(), inv) {
							c.zeroUnsafeElem[tk] = true
							if c.reading != "" {
								c.sideZeroUnsafeElem[tk] = true
							}
						}
					}
				}
			}
		}
	}
}

func (c *checker) populateZeroState(st *state, t types.Type, id term, depth int) {
	if t == nil || id == "" || depth > 4 {
		return
	}
	if _, tp := types.Unalias(t).(*types.TypeParam); tp {
		return
	}
	if tk := typeKey(t); tk != "" && !isPtr(t) {
		prefix := tk + "."
		for _, k := range slices.Sorted(maps.Keys(c.pureZero)) {
			if rest, ok := strings.CutPrefix(k, prefix); ok && !strings.Contains(rest, ".") {
				st.learn(eq(id+"."+rest+"()", c.pureZero[k]))
			}
		}
	}
	switch u := t.Underlying().(type) {
	case *types.Basic:
		switch {
		case u.Info()&types.IsBoolean != 0:
			st.learn(eq(id, "false"))
		case u.Info()&types.IsInteger != 0:
			st.learn(eq(id, zero))
		case u.Info()&types.IsString != 0:
			st.learn(eq(id, constTerm(constant.MakeString(""))))
			st.learn(eq("len("+id+")", zero))
		}
	case *types.Pointer, *types.Map, *types.Chan, *types.Signature, *types.Interface:
		st.learn(eq(id, "nil"))
	case *types.Slice:
		st.learn(eq(id, "nil"))
		st.learn(eq("len("+id+")", zero))
	case *types.Array:
		st.learn(eq("len("+id+")", intTerm(u.Len())))
	case *types.Struct:
		for fd := range u.Fields() {
			c.populateZeroState(st, fd.Type(), id+"."+fd.Name(), depth+1)
		}
	}
}

func (c *checker) zeroSatisfiesInvariant(fieldType types.Type, inv Invariant) bool {
	st := newState()
	z := idOpen + "z" + idClose
	c.populateZeroState(st, fieldType, z, 0)
	b := binding{{valuePH, z}}
	for _, cond := range b.atoms(inv.If) {
		if st.entails(cond.not()) {
			return true
		}
	}
	for _, a := range inv.A {
		a = b.assert(a)
		if len(a.Cmp) != 1 || !st.entails(a.Cmp[0]) {
			return false
		}
	}
	return true
}

func (c *checker) typeHasInvariants(t types.Type) bool {
	if (len(c.invariants) == 0 && len(c.structInvariants) == 0) || t == nil || isPtr(t) {
		return false
	}
	st, ok := t.Underlying().(*types.Struct)
	if !ok {
		return false
	}
	return c.structKeyHasInvariants(st, typeKey(t))
}

func (c *checker) structKeyHasInvariants(st *types.Struct, tk string) bool {
	if tk != "" && len(c.structInvariants[tk]) > 0 {
		return true
	}
	for fd := range st.Fields() {
		if len(c.invariants[fieldKeyOf(tk, fd)]) > 0 {
			return true
		}
		if fst, ok := types.Unalias(fd.Type()).(*types.Struct); ok {
			if ak := fieldTypeKey(tk, fd); ak != "" && c.structKeyHasInvariants(fst, ak) {
				return true
			}
		}
	}
	return false
}

func (f *fn) learnPureDefs(t types.Type, id term, pos token.Pos) {
	if len(f.pureDefs) == 0 || t == nil || id == "" || isConst(id) || isPtr(t) {
		return
	}
	f.learnPureDefsDepth(t, id, pos, 0)
}

func (f *fn) learnPureDefsDepth(t types.Type, id term, pos token.Pos, depth int) {
	if t == nil || id == "" || isPtr(t) || depth > 4 {
		return
	}
	if tk := typeKey(t); tk != "" {
		for _, pd := range f.pureDefs[tk] {
			lhs := id + "." + pd.method + "()"
			switch {
			case len(pd.conj) >= 2:
				atoms := make([]Atom, len(pd.conj))
				for i, c := range pd.conj {
					atoms[i] = c.replace(recvPH, id)
				}
				f.give(Assert{Cmp: []Atom{eq(lhs, "true")}}, atoms, pos)
				for i, a := range atoms {
					f.give(Assert{Cmp: []Atom{eq(lhs, "false")}}, []Atom{a.not()}, pos)
					f.give(Assert{Cmp: []Atom{a}}, []Atom{eq(lhs, "true")}, pos)
					cond := make([]Atom, 0, len(atoms))
					cond = append(cond, eq(lhs, "false"))
					for j, b := range atoms {
						if j != i {
							cond = append(cond, b)
						}
					}
					f.give(Assert{Cmp: []Atom{a.not()}}, cond, pos)
				}
			case len(pd.disj) >= 2:
				atoms := make([]Atom, len(pd.disj))
				notAtoms := make([]Atom, len(pd.disj))
				for i, c := range pd.disj {
					atoms[i] = c.replace(recvPH, id)
					notAtoms[i] = atoms[i].not()
				}
				f.give(Assert{Cmp: []Atom{eq(lhs, "false")}}, notAtoms, pos)
				for i, a := range atoms {
					f.give(Assert{Cmp: []Atom{eq(lhs, "true")}}, []Atom{a}, pos)
					f.give(Assert{Cmp: []Atom{a.not()}}, []Atom{eq(lhs, "false")}, pos)
					cond := make([]Atom, 0, len(atoms))
					cond = append(cond, eq(lhs, "true"))
					for j, nb := range notAtoms {
						if j != i {
							cond = append(cond, nb)
						}
					}
					f.give(Assert{Cmp: []Atom{a}}, cond, pos)
				}
			case pd.cmp != (Atom{}):
				a := pd.cmp.replace(recvPH, id)
				f.give(Assert{Cmp: []Atom{a}}, []Atom{eq(lhs, "true")}, pos)
				f.give(Assert{Cmp: []Atom{a.not()}}, []Atom{eq(lhs, "false")}, pos)
				f.give(Assert{Cmp: []Atom{eq(lhs, "true")}}, []Atom{a}, pos)
				f.give(Assert{Cmp: []Atom{eq(lhs, "false")}}, []Atom{a.not()}, pos)
			default:
				rhs := replaceInTerm(pd.rhs, recvPH, id)
				f.learn(eq(lhs, rhs))
			}
		}
	}
	if st, ok := t.Underlying().(*types.Struct); ok {
		for fd := range st.Fields() {
			if !isPtr(fd.Type()) {
				f.learnPureDefsDepth(fd.Type(), id+"."+fd.Name(), pos, depth+1)
			}
		}
	}
}

func (f *fn) learnZeroFacts(t types.Type, id term, pos token.Pos) {
	if t == nil || id == "" {
		return
	}
	if id == "nil" {
		if _, ok := under(t).(*types.Slice); ok {
			f.learn(eq("len(nil)", zero))
		}
		return
	}
	if isConst(id) {
		return
	}
	f.learnZeroFactsDepth(t, id, pos, 0)
	f.learnPureDefs(t, id, pos)
}

func (f *fn) learnZeroFactsDepth(t types.Type, id term, pos token.Pos, depth int) {
	if t == nil || id == "" || depth > 4 {
		return
	}
	if _, tp := types.Unalias(t).(*types.TypeParam); tp {
		return
	}
	if tk := typeKey(t); tk != "" && !isPtr(t) {
		prefix := tk + "."
		for _, k := range slices.Sorted(maps.Keys(f.pureZero)) {
			if rest, ok := strings.CutPrefix(k, prefix); ok && !strings.Contains(rest, ".") {
				f.learn(eq(id+"."+rest+"()", f.pureZero[k]))
			}
		}
	}
	switch u := t.Underlying().(type) {
	case *types.Basic:
		switch {
		case u.Info()&types.IsBoolean != 0:
			f.learn(eq(id, "false"))
		case u.Info()&types.IsInteger != 0:
			f.learn(eq(id, zero))
		case u.Info()&types.IsString != 0:
			f.learn(eq(id, constTerm(constant.MakeString(""))))
			f.learn(eq("len("+id+")", zero))
		}
	case *types.Pointer, *types.Map, *types.Chan, *types.Signature, *types.Interface:
		f.learn(eq(id, "nil"))
	case *types.Slice:
		f.learn(eq(id, "nil"))
		f.learn(eq("len("+id+")", zero))
	case *types.Array:
		f.learn(eq("len("+id+")", intTerm(u.Len())))
	case *types.Struct:
		for fd := range u.Fields() {
			f.learnZeroFactsDepth(fd.Type(), id+"."+fd.Name(), pos, depth+1)
		}
	}
}

func (f *fn) giveFieldInvariants(fk string, val term, pos token.Pos) {
	f.giveInvariants(f.invariants[fk], val, pos)
}

func (f *fn) giveElemInvariants(tk string, val term, pos token.Pos) {
	f.giveInvariants(f.elemInvariants[tk], val, pos)
}

func (f *fn) giveVarInvariants(v *types.Var, val term, pos token.Pos) {
	f.giveInvariants(f.varInvariants[v], val, pos)
}

func (f *fn) giveStructInvariants(t types.Type, val term, pos token.Pos) {
	if len(f.structInvariants) == 0 || t == nil || val == "" {
		return
	}
	if p, ok := t.Underlying().(*types.Pointer); ok {
		invs := f.structInvariants[typeKey(p.Elem())]
		if len(invs) == 0 {
			return
		}
		f.giveBoundInvariants(invs, binding{{valuePH, val}}, []Atom{ne(val, "nil")}, pos)
		return
	}
	f.giveInvariants(f.structInvariants[typeKey(t)], val, pos)
}

func (f *fn) giveMapInvariants(tk string, key, val term, guard []Atom, pos token.Pos) {
	invs := f.mapInvariants[tk]
	if len(invs) == 0 {
		return
	}
	b := binding{}
	if key != "" {
		b = append(b, [2]string{keyPH, key})
	}
	if val != "" {
		b = append(b, [2]string{valuePH, val})
	}
	for _, inv := range invs {
		cond := append(slices.Clone(guard), b.atoms(inv.If)...)
		if slices.ContainsFunc(cond, func(a Atom) bool { return strings.Contains(a.A+a.B, keyPH) || strings.Contains(a.A+a.B, valuePH) }) {
			continue
		}
		for _, a := range inv.A {
			ba := b.assert(a)
			if strings.Contains(assertCondKey(ba, nil), keyPH) || strings.Contains(assertCondKey(ba, nil), valuePH) {
				continue
			}
			f.give(ba, cond, pos)
		}
	}
}

func (f *fn) giveInvariants(invs []Invariant, val term, pos token.Pos) {
	if len(invs) == 0 || val == "" {
		return
	}
	f.giveBoundInvariants(invs, binding{{valuePH, val}}, nil, pos)
}

func (f *fn) giveBoundInvariants(invs []Invariant, b binding, guard []Atom, pos token.Pos) {
	for _, inv := range invs {
		cond := append(slices.Clone(guard), b.atoms(inv.If)...)
		for _, a := range inv.A {
			f.give(b.assert(a), cond, pos)
		}
	}
}

func (f *fn) checkFieldInvariants(fk string, val term, pos token.Pos, label string) bool {
	return f.checkInvariants(f.invariants[fk], val, pos, "invariant", label)
}

func (f *fn) checkStructInvariants(tk string, val term, pos token.Pos, label string) bool {
	return f.checkInvariants(f.structInvariants[tk], val, pos, "invariant", label)
}

func (f *fn) checkElemInvariants(tk string, val term, pos token.Pos, label string) {
	f.checkInvariants(f.elemInvariants[tk], val, pos, "element invariant", label)
}

func (f *fn) checkMapInvariants(tk string, key, val term, pos token.Pos, label string) {
	invs := f.mapInvariants[tk]
	if len(invs) == 0 {
		return
	}
	if key == "" {
		key = f.fresh(pos, 611, label+" key")
	}
	if val == "" {
		val = f.fresh(pos, 610, label)
	}
	f.checkBoundInvariants(invs, binding{{keyPH, key}, {valuePH, val}}, pos, "map invariant", label)
}

func (f *fn) checkVarInvariants(v *types.Var, val term, pos token.Pos) bool {
	return f.checkInvariants(f.varInvariants[v], val, pos, "invariant", v.Name())
}

func (f *fn) checkInvariants(invs []Invariant, val term, pos token.Pos, kind, label string) bool {
	if len(invs) == 0 {
		return true
	}
	if val == "" {
		val = f.fresh(pos, 610, label)
	}
	return f.checkBoundInvariants(invs, binding{{valuePH, val}}, pos, kind, label)
}

func (f *fn) checkBoundInvariants(invs []Invariant, b binding, pos token.Pos, kind, label string) bool {
	if len(invs) == 0 {
		return true
	}
	ok := true
	for _, inv := range invs {
		conds := b.atoms(inv.If)
		skip := false
		for _, c := range conds {
			if f.entails(c.not()) {
				skip = true
				break
			}
		}
		if skip {
			continue
		}
		st := f.st
		f.st = st.clone()
		for _, c := range conds {
			f.learn(c)
		}
		if !f.st.dead() {
			who := kind + " requires"
			if label != "" {
				who = kind + " on " + label + " requires"
			}
			if len(inv.If) > 0 {
				var parts []string
				for _, c := range inv.If {
					parts = append(parts, showAtom(c, func(t term) string {
						if label != "" {
							t = strings.ReplaceAll(t, valuePH, label)
							t = strings.ReplaceAll(t, keyPH, "k")
							return plainTerm(t)
						}
						return f.describe(t)
					}))
				}
				who = "when " + strings.Join(parts, " && ") + ", " + who
			}
			for _, a := range inv.A {
				if _, taken := f.take(b.assert(a), pos, who); !taken {
					ok = false
				}
			}
		}
		f.st = st
	}
	return ok
}

func (f *fn) checkZeroElemInvariants(t types.Type, pos token.Pos) {
	if len(f.elemInvariants) == 0 || t == nil {
		return
	}
	tk := typeKey(t)
	if len(f.elemInvariants[tk]) == 0 {
		return
	}
	sl, ok := t.Underlying().(*types.Slice)
	if !ok {
		return
	}
	saved := f.st
	f.st = saved.clone()
	v := f.zeroTypeValue(sl.Elem(), pos, 400, f.checker.str(sl.Elem())+"{}")
	f.learnZeroFacts(sl.Elem(), v, pos)
	f.checkElemInvariants(tk, v, pos, f.checker.str(t))
	f.st = saved
}

func (f *fn) hasElemInvariants(t types.Type) bool {
	if len(f.elemInvariants) == 0 || t == nil || isPtr(t) {
		return false
	}
	_, ok := t.Underlying().(*types.Slice)
	return ok && len(f.elemInvariants[typeKey(t)]) > 0
}

func (f *fn) hasMapInvariants(t types.Type) bool {
	if len(f.mapInvariants) == 0 || t == nil || isPtr(t) {
		return false
	}
	_, ok := t.Underlying().(*types.Map)
	return ok && len(f.mapInvariants[typeKey(t)]) > 0
}

func (f *fn) checkZeroInvariants(t types.Type, pos token.Pos) {
	f.checkZeroInvariantsKey(typeKey(t), t, pos)
}

func (f *fn) checkZeroInvariantsKey(tk string, t types.Type, pos token.Pos) {
	if (len(f.invariants) == 0 && len(f.structInvariants) == 0) || t == nil || isPtr(t) {
		return
	}
	st, ok := t.Underlying().(*types.Struct)
	if !ok {
		return
	}
	for i := range st.NumFields() {
		fd := st.Field(i)
		fk := fieldKeyOf(tk, fd)
		if len(f.invariants[fk]) == 0 {
			continue
		}
		v := f.zeroFieldPos(pos, i, fd)
		saved := f.st
		f.st = saved.clone()
		f.learnZeroFacts(fd.Type(), v, pos)
		f.checkFieldInvariants(fk, v, pos, f.checker.str(t)+"."+fd.Name())
		f.st = saved
	}
	if len(f.structInvariants[tk]) > 0 {
		saved := f.st
		f.st = saved.clone()
		v := f.zeroTypeValue(t, pos, 450, f.checker.str(t)+"{}")
		f.learnZeroFacts(t, v, pos)
		f.checkStructInvariants(tk, v, pos, f.checker.str(t))
		f.st = saved
	}
}

func (f *fn) checkConvertedInvariants(t types.Type, val term, pos token.Pos) {
	if (len(f.invariants) == 0 && len(f.structInvariants) == 0) || t == nil || isPtr(t) {
		return
	}
	st, ok := t.Underlying().(*types.Struct)
	if !ok {
		return
	}
	for i := range st.NumFields() {
		fd := st.Field(i)
		fk := fieldKey(t, fd)
		if len(f.invariants[fk]) == 0 {
			continue
		}
		fv := term("")
		if val != "" {
			fv = val + "." + fd.Name()
		}
		f.checkFieldInvariants(fk, fv, pos, f.checker.str(t)+"."+fd.Name())
	}
	if tk := typeKey(t); len(f.structInvariants[tk]) > 0 {
		f.checkStructInvariants(tk, val, pos, f.checker.str(t))
	}
}

type invOwner struct {
	kind  string // "invariant" or "element invariant"
	name  string // field/var/struct name or slice type name
	whole string // "assign <whole> as a whole"
}

// invariantOnPath reports whether e refers to (or is a by-value subfield /
// array element of) a variable, struct field, struct const invariant, or slice
// element with an invariant.
func (f *fn) invariantOnPath(e ast.Expr) (invOwner, bool) {
	if e == nil || (len(f.invariants) == 0 && len(f.structInvariants) == 0 && len(f.elemInvariants) == 0 && len(f.varInvariants) == 0) {
		return invOwner{}, false
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		if v, ok := f.info.ObjectOf(x).(*types.Var); ok && len(f.varInvariants[v]) > 0 {
			return invOwner{"invariant", v.Name(), v.Name()}, true
		}
	case *ast.IndexExpr:
		xt := f.info.TypeOf(x.X)
		if xt == nil {
			return invOwner{}, false
		}
		if _, ok := under(xt).(*types.Slice); ok && !isPtr(xt) && len(f.elemInvariants[typeKey(xt)]) > 0 {
			s := f.checker.str(xt)
			return invOwner{"element invariant", s, "the element"}, true
		}
		if _, ok := under(xt).(*types.Array); ok {
			return f.invariantOnPath(x.X)
		}
	case *ast.SelectorExpr:
		s := f.info.Selections[x]
		if s == nil || s.Kind() != types.FieldVal {
			return invOwner{}, false
		}
		baseExpr, recv, idx := f.flattenSelector(x, s)
		cur := recv
		curKey := typeKey(recv)
		for i, k := range idx {
			if p, ok := cur.Underlying().(*types.Pointer); ok {
				cur = p.Elem()
				curKey = typeKey(cur)
			}
			st, ok := cur.Underlying().(*types.Struct)
			if !ok {
				break
			}
			fd := st.Field(k)
			last := i == len(idx)-1
			_, isInline := fd.Type().Underlying().(*types.Struct)
			if len(f.invariants[fieldKeyOf(curKey, fd)]) > 0 && (last || isInline) {
				return invOwner{"invariant", fd.Name(), fd.Name()}, true
			}
			if len(f.structInvariants[curKey]) > 0 && f.consts[fieldKeyOf(curKey, fd)] && (last || isInline) {
				sn := f.checker.str(cur)
				return invOwner{"invariant", sn, sn}, true
			}
			curKey = fieldTypeKey(curKey, fd)
			cur = fd.Type()
		}
		if !isPtr(recv) {
			return f.invariantOnPath(baseExpr)
		}
	}
	return invOwner{}, false
}
