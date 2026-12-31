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

	"github.com/zeebo/pact/internal/events"
)

// directiveTopIdents returns the set of top-level (non-selector) identifiers in text.
func directiveTopIdents(text string) map[string]bool {
	toks := lexDirective(text)
	out := map[string]bool{}
	for i, t := range toks {
		if t.tok == token.IDENT && (i == 0 || toks[i-1].tok != token.PERIOD) {
			out[t.lit] = true
		}
	}
	return out
}

// invariant compiles one //pact:invariant directive on field v of struct stKey.
func (c *checker) invariant(stType types.Type, stKey string, v *types.Var, d directive) {
	fk := fieldKeyOf(stKey, v)
	if fk == "" {
		c.errorf(d.pos, "invariant on field %s needs a package-level struct type", v.Name())
		return
	}
	var st *types.Struct
	if stType != nil {
		st, _ = stType.Underlying().(*types.Struct)
	}
	lookupSibling := func(name string) (*types.Var, bool) {
		if st == nil {
			return nil, false
		}
		for i := range st.NumFields() {
			sf := st.Field(i)
			if sf != v && sf.Name() == name {
				return sf, true
			}
		}
		return nil, false
	}
	if u, isSlice := v.Type().Underlying().(*types.Slice); isSlice {
		names := directiveTopIdents(d.text)
		if v.Name() != "v" && names["v"] {
			inv, ok := c.compileInvariant(fk, d, func(name string) (symbol, error) {
				if name == "v" {
					return symbol{t: valuePH, typ: u.Elem()}, nil
				}
				if sf, found := lookupSibling(name); found {
					if !c.consts[fieldKeyOf(stKey, sf)] {
						return symbol{}, fmt.Errorf("invariant on %s mentions sibling field %s, which must be marked //pact:const", v.Name(), sf.Name())
					}
					return symbol{t: ownerPH + "." + sf.Name(), typ: sf.Type()}, nil
				}
				return symbol{}, fmt.Errorf("unknown name %s (an element invariant on %s can name v and //pact:const sibling fields)", name, v.Name())
			})
			if !ok {
				return
			}
			c.addFieldElemInvariant(inv)
			if c.reading != "" {
				c.sideFieldElemInvariants[fk] = true
			}
			return
		}
	} else if u, isMap := v.Type().Underlying().(*types.Map); isMap {
		names := directiveTopIdents(d.text)
		if (v.Name() != "v" && names["v"]) || (v.Name() != "k" && names["k"]) {
			inv, ok := c.compileInvariant(fk, d, func(name string) (symbol, error) {
				switch name {
				case "k":
					return symbol{t: keyPH, typ: u.Key()}, nil
				case "v":
					return symbol{t: valuePH, typ: u.Elem()}, nil
				}
				if sf, found := lookupSibling(name); found {
					if !c.consts[fieldKeyOf(stKey, sf)] {
						return symbol{}, fmt.Errorf("invariant on %s mentions sibling field %s, which must be marked //pact:const", v.Name(), sf.Name())
					}
					return symbol{t: ownerPH + "." + sf.Name(), typ: sf.Type()}, nil
				}
				return symbol{}, fmt.Errorf("unknown name %s (a map invariant on %s can name k, v, and //pact:const sibling fields)", name, v.Name())
			})
			if !ok {
				return
			}
			c.addFieldMapInvariant(inv)
			if c.reading != "" {
				c.sideFieldMapInvariants[fk] = true
			}
			return
		}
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
			c.errorf(d.pos, "an invariant can only hold facts and comparisons, not the %s %s", kindLabel(c.kind(a.Token)), c.show(a))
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
				if !c.checkPureBodyFromEvents(fd, fn) {
					continue
				}
			}
			var recvVar *types.Var
			if fd.Recv != nil && len(fd.Recv.List) == 1 && len(fd.Recv.List[0].Names) == 1 {
				recvVar, _ = c.info.Defs[fd.Recv.List[0].Names[0]].(*types.Var)
			}
			var paramVars []*types.Var
			if fd.Type.Params != nil {
				for _, field := range fd.Type.Params.List {
					if len(field.Names) == 0 {
						paramVars = append(paramVars, nil)
						continue
					}
					for _, nm := range field.Names {
						v, _ := c.info.Defs[nm].(*types.Var)
						paramVars = append(paramVars, v)
					}
				}
			}
			sig := fn.Signature()
			if sig.Recv() != nil && sig.Params().Len() == 0 {
				methods = append(methods, pureMethod{fd: fd, fn: fn, recv: recvVar, key: key})
			}
			if pd, ok := c.extractPureDef(fd, fn, recvVar, paramVars); ok {
				c.pureCallDefs[key] = pd
				if sig.Recv() != nil && sig.Params().Len() == 0 {
					if tk := typeKey(sig.Recv().Type()); tk != "" {
						c.pureDefs[tk] = append(c.pureDefs[tk], pd)
					}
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

// checkPureBodyFromEvents verifies from lowered events that a //pact:pure method
// is a deterministic function of its receiver value: no pointer derefs, no mutable
// globals/slices/maps/chans, no allocations of reference types, no side effects,
// and only calls to pure methods or pure builtins.
func (c *checker) checkPureBodyFromEvents(fd *ast.FuncDecl, fn *types.Func) bool {
	ef := c.evFuncForNode(fd)
	if ef == nil {
		return false
	}
	ok := true
	kind := "function"
	if fn.Signature().Recv() != nil {
		kind = "method"
	}
	bad := func(pos token.Pos, format string, args ...any) {
		ok = false
		if !pos.IsValid() {
			pos = ef.Pos
		}
		c.errorf(pos, "pure %s %s "+format, append([]any{kind, fn.Name()}, args...)...)
	}

	if len(ef.Anons) > 0 {
		bad(ef.Anons[0].Pos, "can't contain a function literal")
	}

	// Build def/use tables over ef.
	type useSite struct {
		blk int
		idx int
	}
	defs := make(map[events.ValID]events.Event, len(ef.Vals))
	uses := make(map[events.ValID][]useSite, len(ef.Vals))
	for bi, b := range ef.Blocks {
		for ei, ev := range b.Events {
			if ev.Result != 0 {
				defs[ev.Result] = ev
			}
			for _, op := range ev.Ops {
				if op.Val != 0 {
					uses[op.Val] = append(uses[op.Val], useSite{bi, ei})
				}
			}
			for _, pe := range ev.PhiEdges {
				if pe.Val != 0 {
					uses[pe.Val] = append(uses[pe.Val], useSite{bi, ei})
				}
			}
			for _, sc := range ev.SelectCases {
				if sc.Chan != 0 {
					uses[sc.Chan] = append(uses[sc.Chan], useSite{bi, ei})
				}
				if sc.Send != 0 {
					uses[sc.Send] = append(uses[sc.Send], useSite{bi, ei})
				}
			}
		}
	}

	// Determine which address ValIDs are safe local/composite-literal value addresses
	// (no pointer dereference along the chain).
	localAddr := map[events.ValID]bool{}
	for _, b := range ef.Blocks {
		for _, ev := range b.Events {
			switch ev.Kind {
			case events.Alloc:
				if ev.Sub == events.AllocLocalVar || ev.Sub == events.AllocHeapVar || ev.Sub == events.AllocSynthetic {
					localAddr[ev.Result] = true
				} else if ev.Sub == events.AllocCompLit {
					if v := ef.ValOf(ev.Result); v != nil && v.Type != nil {
						et := v.Type
						if p, isP := under(et).(*types.Pointer); isP {
							et = p.Elem()
						}
						switch under(et).(type) {
						case *types.Struct, *types.Array:
							localAddr[ev.Result] = true
						}
					}
				}
			case events.Addr:
				if ev.Sub == events.AddrField || ev.Sub == events.AddrIndex {
					base := ev.OpByRole(events.RoleBase)
					if localAddr[base] {
						if ev.Sub == events.AddrField {
							localAddr[ev.Result] = true
						} else if bv := ef.ValOf(base); bv != nil && bv.Type != nil {
							bt := bv.Type
							if p, isP := under(bt).(*types.Pointer); isP {
								bt = p.Elem()
							}
							if _, isArr := under(bt).(*types.Array); isArr {
								localAddr[ev.Result] = true
							}
						}
					}
				}
			}
		}
	}

	// Helper to identify a LoadMem that feeds only a CallStatic to a pure method
	// (so we report "can't call X through a pointer" instead of "can't dereference pointer").
	pureCallRecvLoad := map[events.ValID]bool{}
	for _, b := range ef.Blocks {
		for _, ev := range b.Events {
			if ev.Kind == events.Call && ev.Sub == events.CallDirect && ev.CallKind == events.CallStatic {
				cf := evCallFunc(ev)
				if cf != nil && c.isPure(cf) {
					if rid := ev.OpByRole(events.RoleRecv); rid != 0 {
						if def, has := defs[rid]; has && def.Kind == events.Load && def.Sub == events.LoadMem {
							if !localAddr[def.OpByRole(events.RoleAddr)] {
								pureCallRecvLoad[rid] = true
							}
						}
					}
				}
			}
		}
	}

	valLabel := func(id events.ValID) string {
		if l := evStaticValLabel(ef, id); l != "" {
			return l
		}
		return "value"
	}

	// Check if a CallBuiltin("len") on a slice is lowered from `for range slice`.
	isSliceRangeLen := func(resID events.ValID) bool {
		for _, u := range uses[resID] {
			if ef.Blocks[u.blk].Comment == "rangeindex.loop" {
				return true
			}
		}
		return false
	}

	reportedAddr := map[events.ValID]bool{}

	for _, b := range ef.Blocks {
		for _, ev := range b.Events {
			pos := ev.Pos
			if !pos.IsValid() {
				pos = ef.Pos
			}

			// Reject any reference to a package-level global variable.
			for _, op := range ev.Ops {
				if v := ef.ValOf(op.Val); v != nil && v.Kind == events.ValGlobal {
					lbl := v.Name
					if lbl == "" {
						lbl = valLabel(op.Val)
					}
					if ev.Kind == events.Load || ev.Kind == events.Store || ev.Kind == events.Addr {
						bad(pos, "can't read variable %s", lbl)
					} else {
						bad(pos, "can't reference %s", lbl)
					}
				}
			}

			switch ev.Kind {
			case events.Alloc:
				switch ev.Sub {
				case events.AllocLocalVar, events.AllocHeapVar, events.AllocSynthetic:
				case events.AllocCompLit:
					if !localAddr[ev.Result] {
						bad(pos, "can't allocate %s", valLabel(ev.Result))
						reportedAddr[ev.Result] = true
					}
				case events.AllocMakeSlice, events.AllocMakeMap, events.AllocMakeChan:
					bad(pos, "can't call builtin make")
					reportedAddr[ev.Result] = true
				case events.AllocNew:
					bad(pos, "can't call builtin new")
					reportedAddr[ev.Result] = true
				case events.AllocSliceLit:
					bad(pos, "can't allocate %s", valLabel(ev.Result))
					reportedAddr[ev.Result] = true
				}

			case events.Addr:
				switch ev.Sub {
				case events.AddrLocal:
					bad(pos, "can't take address %s", valLabel(ev.OpByRole(events.RoleBase)))
				case events.AddrField:
					base := ev.OpByRole(events.RoleBase)
					if bv := ef.ValOf(base); bv != nil && bv.Kind == events.ValGlobal {
						// already reported global read
						continue
					}
					if !localAddr[base] {
						// Check if only used by a pureCallRecvLoad LoadMem.
						onlyPureRecv := len(uses[ev.Result]) > 0
						for _, u := range uses[ev.Result] {
							uev := ef.Blocks[u.blk].Events[u.idx]
							if uev.Kind != events.Load || !pureCallRecvLoad[uev.Result] {
								onlyPureRecv = false
								break
							}
						}
						if !onlyPureRecv {
							bad(pos, "can't dereference pointer in %s", valLabel(ev.Result))
							reportedAddr[ev.Result] = true
						}
						continue
					}
					// Check if the field address escapes (explicit &s.f).
					for _, u := range uses[ev.Result] {
						uev := ef.Blocks[u.blk].Events[u.idx]
						if uev.Kind != events.Load && uev.Kind != events.Store && uev.Kind != events.Addr {
							bad(pos, "can't take address %s", valLabel(ev.Result))
							break
						}
					}
				case events.AddrIndex:
					base := ev.OpByRole(events.RoleBase)
					if bv := ef.ValOf(base); bv != nil && bv.Kind == events.ValGlobal {
						continue
					}
					if !localAddr[ev.Result] {
						bad(pos, "can't index %s", valLabel(base))
						reportedAddr[ev.Result] = true
						continue
					}
					for _, u := range uses[ev.Result] {
						uev := ef.Blocks[u.blk].Events[u.idx]
						if uev.Kind != events.Load && uev.Kind != events.Store && uev.Kind != events.Addr {
							bad(pos, "can't take address %s", valLabel(ev.Result))
							break
						}
					}
				case events.AddrSlice:
					base := ev.OpByRole(events.RoleBase)
					if reportedAddr[base] {
						continue
					}
					var bt types.Type
					if bv := ef.ValOf(base); bv != nil {
						bt = bv.Type
					}
					if !isStringType(bt) {
						bad(pos, "can't slice %s", valLabel(base))
					}
				case events.AddrSliceToArrayPtr:
					bad(pos, "can't convert slice to array pointer")
				}

			case events.Load:
				switch ev.Sub {
				case events.LoadMap:
					bad(pos, "can't index %s", valLabel(ev.OpByRole(events.RoleBase)))
				case events.LoadMem:
					addr := ev.OpByRole(events.RoleAddr)
					if reportedAddr[addr] {
						continue
					}
					if av := ef.ValOf(addr); av != nil && av.Kind == events.ValGlobal {
						continue
					}
					if !localAddr[addr] && !pureCallRecvLoad[ev.Result] {
						bad(pos, "can't dereference pointer %s", valLabel(addr))
					}
				}

			case events.Store:
				switch ev.Sub {
				case events.StoreMap:
					bad(pos, "can't index %s", valLabel(ev.OpByRole(events.RoleBase)))
				case events.StoreMem:
					addr := ev.OpByRole(events.RoleAddr)
					if reportedAddr[addr] {
						continue
					}
					if av := ef.ValOf(addr); av != nil && av.Kind == events.ValGlobal {
						continue
					}
					if !localAddr[addr] {
						bad(pos, "can't dereference pointer %s", valLabel(addr))
					}
				}

			case events.Proj:
				if ev.Sub == events.ProjIndex {
					base := ev.OpByRole(events.RoleBase)
					var bt types.Type
					if bv := ef.ValOf(base); bv != nil {
						bt = bv.Type
					}
					u := under(bt)
					if _, isArr := u.(*types.Array); !isArr && !isStringType(u) {
						bad(pos, "can't index %s", valLabel(base))
					}
				}

			case events.Convert:
				base := ev.OpByRole(events.RoleBase)
				var from types.Type
				if bv := ef.ValOf(base); bv != nil {
					from = bv.Type
				}
				to := ev.Type
				if to == nil {
					if rv := ef.ValOf(ev.Result); rv != nil {
						to = rv.Type
					}
				}
				if isUnsafeType(to) || isUnsafeType(from) {
					bad(pos, "can't convert with unsafe.Pointer")
				} else if (isStringType(to) && isByteOrRuneSlice(from)) || (isByteOrRuneSlice(to) && isStringType(from)) {
					bad(pos, "can't convert between %s and %s", from, to)
				}

			case events.Closure:
				if ev.Func != nil {
					switch ev.Func.Kind {
					case events.FuncLiteral:
						bad(pos, "can't contain a function literal")
					case events.FuncBound:
						bad(pos, "can't create method value %s", ev.Func.Name)
					default:
						bad(pos, "can't reference function %s", ev.Func.Name)
					}
				} else {
					bad(pos, "can't reference function")
				}

			case events.Call:
				switch ev.Sub {
				case events.CallGo:
					bad(pos, "can't start a goroutine")
				case events.CallDefer:
					bad(pos, "can't use defer")
				case events.CallDirect:
					switch ev.CallKind {
					case events.CallBuiltin:
						switch ev.Builtin {
						case "len":
							arg := ev.OpByRole(events.RoleArg)
							var at types.Type
							if av := ef.ValOf(arg); av != nil {
								at = av.Type
							}
							if !fixedLen(at) {
								bad(pos, "can't call len on mutable %s", valLabel(arg))
							} else if _, isSl := under(at).(*types.Slice); isSl && isSliceRangeLen(ev.Result) {
								rpos := pos
								if !ev.Pos.IsValid() {
									if def, has := defs[arg]; has && def.Pos.IsValid() {
										rpos = def.Pos
									}
								}
								bad(rpos, "can't range over %s", valLabel(arg))
							}
						case "cap":
							arg := ev.OpByRole(events.RoleArg)
							var at types.Type
							if av := ef.ValOf(arg); av != nil {
								at = av.Type
							}
							switch under(at).(type) {
							case *types.Slice, *types.Array:
							default:
								bad(pos, "can't call cap on %s", valLabel(arg))
							}
						case "min", "max", "complex", "real", "imag", "panic":
						default:
							bname := ev.Builtin
							if strings.HasPrefix(bname, "unsafe.") {
								bad(pos, "can't use package unsafe")
							} else {
								bad(pos, "can't call builtin %s", bname)
							}
						}
					case events.CallStatic:
						cf := evCallFunc(ev)
						if cf != nil && c.isPure(cf) {
							if rid := ev.OpByRole(events.RoleRecv); rid != 0 {
								if pureCallRecvLoad[rid] || (ev.Func != nil && (ev.Func.Kind == events.FuncWrapper || ev.Func.Kind == events.FuncThunk) && isPtr(ef.ValOf(rid).Type)) {
									callLbl := cf.Name() + "()"
									if rl := valLabel(rid); rl != "" && rl != "value" {
										callLbl = rl + "." + cf.Name() + "()"
									}
									bad(pos, "can't call %s through a pointer", callLbl)
								}
							}
						} else {
							cname := ""
							if cf != nil {
								cname = cf.Name()
							} else if ev.Func != nil {
								cname = ev.Func.Name
							}
							bad(pos, "can't call non-pure %s", cname)
						}
					default:
						cname := ""
						if ev.Method != nil {
							cname = ev.Method.Name()
						}
						bad(pos, "can't call non-pure %s", cname)
					}
				}

			case events.Send:
				bad(pos, "can't send on a channel")
			case events.Recv:
				bad(pos, "can't receive from channel %s", valLabel(ev.OpByRole(events.RoleChan)))
			case events.Select:
				bad(pos, "can't use select")
			case events.Range:
				base := ev.OpByRole(events.RoleBase)
				var bt types.Type
				if bv := ef.ValOf(base); bv != nil {
					bt = bv.Type
				}
				u := under(bt)
				isInt := false
				if b, ok := u.(*types.Basic); ok && b.Info()&types.IsInteger != 0 {
					isInt = true
				}
				if _, isArr := u.(*types.Array); !isArr && !isStringType(u) && !isInt {
					bad(pos, "can't range over %s", valLabel(base))
				}
			}
		}
	}
	return ok
}

// extractPureDef extracts a defining term equation from a trivial single-return
// pure function or method body (e.g. "return m.ok", "return !m.ok", "return m.t",
// "return r.Start <= k && k < r.End").
func (c *checker) extractPureDef(fd *ast.FuncDecl, fn *types.Func, recv *types.Var, params []*types.Var) (pureDef, bool) {
	if fd.Body == nil || len(fd.Body.List) != 1 {
		return pureDef{}, false
	}
	ret, ok := fd.Body.List[0].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		return pureDef{}, false
	}
	sig := fn.Signature()
	hasRecv := sig.Recv() != nil
	nParams := sig.Params().Len()
	paramIdx := make(map[*types.Var]int, len(params))
	for i, pv := range params {
		if pv != nil {
			paramIdx[pv] = i
		}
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
			u := c.info.Uses[e]
			if recv != nil && u == recv {
				return recvPH, true
			}
			if pv, ok := u.(*types.Var); ok {
				if idx, found := paramIdx[pv]; found {
					return ph("p", idx), true
				}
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
				argTerms := make([]term, len(e.Args))
				for i, arg := range e.Args {
					at, ok := toTerm(arg)
					if !ok {
						return "", false
					}
					argTerms[i] = at
				}
				if cf.Signature().Recv() == nil {
					if fk := funcKey(cf); fk != "" {
						return "fn:" + fk + "(" + strings.Join(argTerms, ",") + ")", true
					}
					return "", false
				}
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
						return t + "." + cf.Name() + "(" + strings.Join(argTerms, ",") + ")", true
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
					if !ok || (b.Info()&types.IsInteger == 0 && b.Info()&types.IsString == 0) {
						return Atom{}, false
					}
					mk := le
					if b.Info()&types.IsString != 0 {
						mk = sle
					}
					switch bin.Op {
					case token.LSS:
						return mk(x, y, -1), true
					case token.LEQ:
						return mk(x, y, 0), true
					case token.GTR:
						return mk(y, x, -1), true
					case token.GEQ:
						return mk(y, x, 0), true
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
			if !okl || !okr || len(l)+len(r) > 32 {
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
				return pureDef{method: fn.Name(), hasRecv: hasRecv, nParams: nParams, conj: atoms}, true
			}
			return pureDef{method: fn.Name(), hasRecv: hasRecv, nParams: nParams, disj: atoms}, true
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
					return pureDef{method: fn.Name(), hasRecv: hasRecv, nParams: nParams, conj: atoms}, true
				}
				return pureDef{method: fn.Name(), hasRecv: hasRecv, nParams: nParams, disj: atoms}, true
			}
		}
	}
	if rhs, ok := toTerm(res); ok {
		return pureDef{method: fn.Name(), hasRecv: hasRecv, nParams: nParams, rhs: rhs}, true
	}
	if cmp, ok := toBoolAtom(res); ok {
		return pureDef{method: fn.Name(), hasRecv: hasRecv, nParams: nParams, cmp: cmp}, true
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
					sx, oksx := strConst(x)
					sy, oksy := strConst(y)
					if oksx && oksy {
						var res bool
						switch e.Op {
						case token.LSS:
							res = sx < sy
						case token.LEQ:
							res = sx <= sy
						case token.GTR:
							res = sx > sy
						case token.GEQ:
							res = sx >= sy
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
	if len(c.invariants) == 0 && len(c.structInvariants) == 0 && len(c.elemInvariants) == 0 && len(c.defs) == 0 {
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
					var checkStructZero func(typ types.Type, st *types.Struct, curKey string) bool
					checkStructZero = func(typ types.Type, st *types.Struct, curKey string) bool {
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
								if ak := fieldTypeKey(curKey, fd); ak != "" && checkStructZero(fd.Type(), fst, ak) {
									unsafe = true
								}
							}
						}
						if !c.zeroSatisfiesGuards(typ, st, curKey) {
							c.zeroUnsafeInv[curKey] = true
							if c.reading != "" {
								c.sideZeroUnsafeInv[curKey] = true
							}
							unsafe = true
						}
						return unsafe
					}
					if checkStructZero(n, u, tk) {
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

// zeroSatisfiesGuards reports whether constructing a zero value of struct st
// satisfies all //pact:guards and //pact:where definitions on its fields using
// only the tokens produced by //pact:on new of st (and its nested struct fields).
func (c *checker) zeroSatisfiesGuards(typ types.Type, st *types.Struct, curKey string) bool {
	if len(c.defs) == 0 || st == nil || curKey == "" {
		return true
	}
	hasAny := false
	for fd := range st.Fields() {
		if len(c.defsOf(fieldKeyOf(curKey, fd))) > 0 {
			hasAny = true
			break
		}
	}
	if !hasAny {
		return true
	}
	stState := newState()
	z := idOpen + "z" + idClose
	stState.learn(ne(z, "nil"))
	c.populateZeroState(stState, typ, z, 0)
	addNewProvides := func(tk string, id term) {
		op := c.opKey(tk, "new")
		if op == nil {
			return
		}
		b := binding{{valuePH, id}}
		for _, cl := range op.Clauses {
			if cl.Verb != "provides" {
				continue
			}
			for _, a := range cl.A {
				a = b.assert(a)
				if a.Token != "" {
					stState.toks[mkTok(a.Token, a.Args)] = hold{}
				}
			}
		}
	}
	addNewProvides(curKey, z)
	for fd := range st.Fields() {
		if _, ok := fd.Type().Underlying().(*types.Struct); ok {
			addNewProvides(fieldTypeKey(curKey, fd), z+"."+fd.Name())
		}
	}
	for fd := range st.Fields() {
		for _, d := range c.defsOf(fieldKeyOf(curKey, fd)) {
			for _, a := range d.A {
				a = a.replace(recvPH, z)
				if len(a.Args) > 0 && stState.entails(eq(a.Args[0], "nil")) && !c.tokenHasImpliedCmp(a.Token) {
					continue
				}
				if a.Token == "" {
					continue
				}
				want := mkTok(a.Token, a.Args)
				found := false
				for t := range stState.toks {
					if t == want {
						if c.kind(a.Token) != Fact {
							delete(stState.toks, t)
						}
						found = true
						break
					}
				}
				if !found {
					return false
				}
			}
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

func (f *fn) applyPureDef(lhs term, pd pureDef, b binding, pos token.Pos, depth int) {
	r := b.replacer()
	switch {
	case len(pd.conj) >= 2:
		atoms := make([]Atom, len(pd.conj))
		for i, c := range pd.conj {
			atoms[i] = b.applyAtom(c, r)
		}
		f.giveProp(Assert{Cmp: []Atom{eq(lhs, "true")}}, atoms, pos, depth)
		for i, a := range atoms {
			f.giveProp(Assert{Cmp: []Atom{eq(lhs, "false")}}, []Atom{a.not()}, pos, depth)
			f.giveProp(Assert{Cmp: []Atom{a}}, []Atom{eq(lhs, "true")}, pos, depth)
			cond := make([]Atom, 0, len(atoms))
			cond = append(cond, eq(lhs, "false"))
			for j, ob := range atoms {
				if j != i {
					cond = append(cond, ob)
				}
			}
			f.giveProp(Assert{Cmp: []Atom{a.not()}}, cond, pos, depth)
		}
	case len(pd.disj) >= 2:
		atoms := make([]Atom, len(pd.disj))
		notAtoms := make([]Atom, len(pd.disj))
		for i, c := range pd.disj {
			atoms[i] = b.applyAtom(c, r)
			notAtoms[i] = atoms[i].not()
		}
		f.giveProp(Assert{Cmp: []Atom{eq(lhs, "false")}}, notAtoms, pos, depth)
		for i, a := range atoms {
			f.giveProp(Assert{Cmp: []Atom{eq(lhs, "true")}}, []Atom{a}, pos, depth)
			f.giveProp(Assert{Cmp: []Atom{a.not()}}, []Atom{eq(lhs, "false")}, pos, depth)
			cond := make([]Atom, 0, len(atoms))
			cond = append(cond, eq(lhs, "true"))
			for j, nb := range notAtoms {
				if j != i {
					cond = append(cond, nb)
				}
			}
			f.giveProp(Assert{Cmp: []Atom{a}}, cond, pos, depth)
		}
	case pd.cmp != (Atom{}):
		a := b.applyAtom(pd.cmp, r)
		f.giveProp(Assert{Cmp: []Atom{a}}, []Atom{eq(lhs, "true")}, pos, depth)
		f.giveProp(Assert{Cmp: []Atom{a.not()}}, []Atom{eq(lhs, "false")}, pos, depth)
		f.giveProp(Assert{Cmp: []Atom{eq(lhs, "true")}}, []Atom{a}, pos, depth)
		f.giveProp(Assert{Cmp: []Atom{eq(lhs, "false")}}, []Atom{a.not()}, pos, depth)
	default:
		rhs := b.term(pd.rhs, r)
		f.learn(eq(lhs, rhs))
	}
}

func (f *fn) learnPureCallDefsInTerm(t term, pos token.Pos, depth int) {
	if len(f.pureCallDefs) == 0 || t == "" || isConst(t) || depth > 2 {
		return
	}
	if head, args, ok := parseCallTerm(t); ok {
		for _, a := range args {
			f.learnPureCallDefsInTerm(a, pos, depth+1)
		}
		if head == "len" {
			return
		}
		if fk, isFn := strings.CutPrefix(head, "fn:"); isFn {
			if pd, ok := f.pureCallDefs[fk]; ok && !pd.hasRecv && len(args) == pd.nParams {
				b := make(binding, len(args))
				for i, a := range args {
					b[i] = [2]string{ph("p", i), a}
				}
				f.applyPureDef(t, pd, b, pos, depth+1)
			}
			return
		}
		if recv, meth, ok2 := splitTopField(head); ok2 {
			f.learnPureCallDefsInTerm(recv, pos, depth+1)
			if bt := f.typeOfTerm(recv); bt != nil && !isPtr(bt) {
				if obj, _, _ := types.LookupFieldOrMethod(bt, false, f.pkg, meth); obj != nil {
					if cf, ok := obj.(*types.Func); ok {
						if pd, ok := f.pureCallDefs[funcKey(cf)]; ok && pd.hasRecv && len(args) == pd.nParams {
							b := make(binding, 1+len(args))
							b[0] = [2]string{recvPH, recv}
							for i, a := range args {
								b[i+1] = [2]string{ph("p", i), a}
							}
							f.applyPureDef(t, pd, b, pos, depth+1)
						}
					}
				}
			}
		}
		return
	}
	if base, _, ok := splitTopField(t); ok {
		f.learnPureCallDefsInTerm(base, pos, depth+1)
	}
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
			f.applyPureDef(lhs, pd, binding{{recvPH, id}}, pos, 1)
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
							t = strings.ReplaceAll(t, ownerPH+".", "")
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

func (f *fn) hasFieldElemInvariants(fk string) bool {
	return fk != "" && len(f.fieldElemInvariants[fk]) > 0
}

func (f *fn) hasFieldMapInvariants(fk string) bool {
	return fk != "" && len(f.fieldMapInvariants[fk]) > 0
}

func (f *fn) hasFieldCollInvariants(fk string) bool {
	return f.hasFieldElemInvariants(fk) || f.hasFieldMapInvariants(fk)
}

func fieldCollConstFields(invs []Invariant) []string {
	var out []string
	seen := map[string]bool{}
	scanTerm := func(t term) {
		prefix := ownerPH + "."
		for {
			i := strings.Index(t, prefix)
			if i < 0 {
				return
			}
			rest := t[i+len(prefix):]
			end := 0
			for end < len(rest) && (rest[end] == '_' || (rest[end] >= 'a' && rest[end] <= 'z') || (rest[end] >= 'A' && rest[end] <= 'Z') || (rest[end] >= '0' && rest[end] <= '9')) {
				end++
			}
			if end > 0 {
				name := rest[:end]
				if !seen[name] {
					seen[name] = true
					out = append(out, name)
				}
			}
			t = rest[end:]
		}
	}
	var scanAssert func(a Assert)
	scanAssert = func(a Assert) {
		for _, arg := range a.Args {
			scanTerm(arg)
		}
		for _, cmp := range a.Cmp {
			scanTerm(cmp.A)
			scanTerm(cmp.B)
		}
		for _, o := range a.Or {
			scanAssert(o)
		}
	}
	for _, inv := range invs {
		for _, a := range inv.A {
			scanAssert(a)
		}
		for _, c := range inv.If {
			scanTerm(c.A)
			scanTerm(c.B)
		}
	}
	return out
}

func (f *fn) fieldCollOwnerMatches(fk string, a, b term) bool {
	if a == "" || b == "" {
		return false
	}
	if a == b || f.st.entails(eq(a, b)) {
		return true
	}
	invs := f.fieldElemInvariants[fk]
	if len(invs) == 0 {
		invs = f.fieldMapInvariants[fk]
	}
	fields := fieldCollConstFields(invs)
	if len(fields) == 0 {
		return true
	}
	for _, sf := range fields {
		if !f.st.entails(eq(a+"."+sf, b+"."+sf)) {
			return false
		}
	}
	return true
}

func (f *fn) giveFieldElemInvariants(fk string, owner, val term, pos token.Pos) {
	invs := f.fieldElemInvariants[fk]
	if len(invs) == 0 || val == "" {
		return
	}
	b := binding{{valuePH, val}}
	if owner != "" {
		b = append(b, [2]string{ownerPH, owner})
	}
	for _, inv := range invs {
		cond := b.atoms(inv.If)
		if slices.ContainsFunc(cond, func(a Atom) bool { return strings.Contains(a.A+a.B, ownerPH) }) {
			continue
		}
		for _, a := range inv.A {
			ba := b.assert(a)
			if strings.Contains(assertCondKey(ba, nil), ownerPH) {
				continue
			}
			f.give(ba, cond, pos)
		}
	}
}

func (f *fn) giveFieldMapInvariants(fk string, owner, key, val term, guard []Atom, pos token.Pos) {
	invs := f.fieldMapInvariants[fk]
	if len(invs) == 0 {
		return
	}
	b := binding{}
	if owner != "" {
		b = append(b, [2]string{ownerPH, owner})
	}
	if key != "" {
		b = append(b, [2]string{keyPH, key})
	}
	if val != "" {
		b = append(b, [2]string{valuePH, val})
	}
	for _, inv := range invs {
		cond := append(slices.Clone(guard), b.atoms(inv.If)...)
		if slices.ContainsFunc(cond, func(a Atom) bool {
			return strings.Contains(a.A+a.B, ownerPH) || strings.Contains(a.A+a.B, keyPH) || strings.Contains(a.A+a.B, valuePH)
		}) {
			continue
		}
		for _, a := range inv.A {
			ba := b.assert(a)
			k := assertCondKey(ba, nil)
			if strings.Contains(k, ownerPH) || strings.Contains(k, keyPH) || strings.Contains(k, valuePH) {
				continue
			}
			f.give(ba, cond, pos)
		}
	}
}

func (f *fn) checkFieldElemInvariants(fk string, owner, val term, pos token.Pos, label string) {
	invs := f.fieldElemInvariants[fk]
	if len(invs) == 0 {
		return
	}
	if owner == "" {
		owner = f.fresh(pos, 612, label+" owner")
	}
	if val == "" {
		val = f.fresh(pos, 610, label)
	}
	f.checkBoundInvariants(invs, binding{{ownerPH, owner}, {valuePH, val}}, pos, "element invariant", label)
}

func (f *fn) checkFieldMapInvariants(fk string, owner, key, val term, pos token.Pos, label string) {
	invs := f.fieldMapInvariants[fk]
	if len(invs) == 0 {
		return
	}
	if owner == "" {
		owner = f.fresh(pos, 612, label+" owner")
	}
	if key == "" {
		key = f.fresh(pos, 611, label+" key")
	}
	if val == "" {
		val = f.fresh(pos, 610, label)
	}
	f.checkBoundInvariants(invs, binding{{ownerPH, owner}, {keyPH, key}, {valuePH, val}}, pos, "map invariant", label)
}

func (f *fn) checkFieldZeroElemInvariants(fk string, owner term, elemTy types.Type, pos token.Pos, label string) {
	if len(f.fieldElemInvariants[fk]) == 0 || elemTy == nil {
		return
	}
	saved := f.st
	f.st = saved.clone()
	v := f.zeroTypeValue(elemTy, pos, 400, f.checker.str(elemTy)+"{}")
	f.learnZeroFacts(elemTy, v, pos)
	f.checkFieldElemInvariants(fk, owner, v, pos, label)
	f.st = saved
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
