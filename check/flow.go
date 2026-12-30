package check

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"go/version"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/cfg"
	"golang.org/x/tools/go/types/typeutil"
)

// fn analyzes one function, together with the function literals that run in
// place: those it calls directly or defers.
type fn struct {
	*checker
	node      ast.Node
	fnBody    *ast.BlockStmt
	name      string
	sig       *types.Signature
	contract  *Contract // never nil
	bind      binding   // placeholders to entry values
	captured  map[*types.Var]bool
	sliceSafe *sliceSafety

	assigned        map[*types.Var]bool
	dirty           map[*types.Var]string
	nonEscapingAddr map[*types.Var]bool
	callMutates     map[*ast.CallExpr][]callMut
	outerFns        map[*types.Var]*Contract
	localFns        map[*types.Var]*Contract
	inlined         map[*ast.FuncLit]bool
	noAddr          map[*types.Var]bool

	st              *state
	frames          []*frame
	graphs          map[*ast.BlockStmt]*graph
	resVars         map[*ast.FuncLit][]*types.Var
	rangeVars       map[*ast.RangeStmt]*types.Var
	rangeIdxVars    map[*ast.RangeStmt]*types.Var
	switchVars      map[*ast.SwitchStmt]*types.Var
	typeSwitchVars  map[*ast.TypeSwitchStmt]*types.Var
	selectVars      map[ast.Stmt][2]*types.Var
	intKinds        map[term]types.BasicKind
	intHeadroom     map[term]int64
	termTypes       map[term]types.Type
	dataOf          map[term]term     // unsafe.SliceData/StringData term -> backing slice/string term
	doneOf          map[term]term     // ctx.Done() channel term -> ctx term
	names           map[string]string // ids to source text
	loopInvReported map[token.Pos]bool
	reporting       bool
	tooBig          bool
	quiet           bool // evaluating something whose value is unreachable
	midExprMut      int  // incremented when a call or inlined closure mutates a clean local var
	allowDefPtr     ast.Expr // selector allowed to read a pointer/interface defsOf field (method recv or nil cmp)
	probe           bool            // inferring nopanic; suppress reports and record panics
	panicked        bool            // set during probe when a panic or error is possible
	probeNonNil     uint64          // receiver/parameter non-nil assumptions during probe
	probeFnNoPanic  uint64          // receiver/parameter nopanic function assumptions during probe
	probeMinLen     []minLenReq     // receiver/parameter min-len assumptions during probe
	discoverMinLen  bool            // record constant min-len needs instead of panicking
	needMinLen      map[int]int64   // slot -> required min len discovered during probe
	lenParams       []lenParamSlot  // entry slice/string slots for min-len discovery
	trackRet        bool            // record integer return bounds and non-nil results during probe
	retBounds       []retBoundState // per-result return bounds collected across returns
	retNonNilInit   bool            // whether retNonNil has seen at least one reachable return
	retNonNil       uint64          // bit i = result i proven != nil on every reachable return
}

type callMut struct {
	v        *types.Var
	readOnly bool
}

type lenParamSlot struct {
	slot int
	id   term
}

type retBoundState struct {
	init  bool
	hasLo bool
	lo    int64
	hasHi bool
	hi    int64
}

type probeResult struct {
	panicked   bool
	needMinLen map[int]int64
	bounds     []retBound
	retNonNil  uint64
}

// A graph is a control-flow graph and what the analysis needs to know of it.
type graph struct {
	*cfg.CFG
	reach       [][]bool          // reach[b][s]: s can run after b
	site        map[string]int    // the block that creates each id
	conds       map[ast.Expr]bool // nodes that branch on their value
	switchTag        map[ast.Expr]*ast.SwitchStmt
	switchCase       map[ast.Expr]*ast.SwitchStmt
	typeSwitchAssign map[*ast.AssignStmt]*ast.TypeSwitchStmt
	typeSwitchCase   map[*ast.CaseClause]*ast.TypeSwitchStmt
	selectComm       map[ast.Stmt]*ast.CommClause
	rangeFunc   map[*ast.RangeStmt]bool
	inRangeFunc map[*ast.ReturnStmt]*ast.RangeStmt
	skip        map[ast.Node]bool // nodes handled elsewhere
	marks       map[ast.Node]directive
	exitingSub  map[int][]*cfg.Block // block index -> exiting subgraph for disjunctive if-bodies
}

// A frame is the outermost function or an inlined literal being run.
type frame struct {
	g     *graph
	block int
	lit   *ast.FuncLit // nil for the outermost
	sig   *types.Signature
	exits []*state
}

func newFn(c *checker, node ast.Node, body *ast.BlockStmt, sig *types.Signature, ct *Contract, name string) *fn {
	return newFnWithOuter(c, node, body, sig, ct, name, nil)
}

func newFnWithOuter(c *checker, node ast.Node, body *ast.BlockStmt, sig *types.Signature, ct *Contract, name string, outerFns map[*types.Var]*Contract) *fn {
	if ct == nil {
		ct = new(Contract)
	}
	f := &fn{
		checker: c, node: node, fnBody: body, name: name, sig: sig, contract: ct,
		captured: map[*types.Var]bool{}, assigned: map[*types.Var]bool{}, dirty: map[*types.Var]string{},
		nonEscapingAddr: map[*types.Var]bool{}, callMutates: map[*ast.CallExpr][]callMut{}, outerFns: outerFns, localFns: map[*types.Var]*Contract{},
		noAddr:  map[*types.Var]bool{},
		inlined: map[*ast.FuncLit]bool{}, graphs: map[*ast.BlockStmt]*graph{}, resVars: map[*ast.FuncLit][]*types.Var{},
		rangeVars: map[*ast.RangeStmt]*types.Var{}, rangeIdxVars: map[*ast.RangeStmt]*types.Var{}, switchVars: map[*ast.SwitchStmt]*types.Var{},
		typeSwitchVars: map[*ast.TypeSwitchStmt]*types.Var{},
		selectVars: map[ast.Stmt][2]*types.Var{}, intKinds: map[term]types.BasicKind{}, intHeadroom: map[term]int64{}, termTypes: map[term]types.Type{}, dataOf: map[term]term{}, doneOf: map[term]term{}, names: map[string]string{}, loopInvReported: map[token.Pos]bool{},
	}
	var root ast.Node = node
	if body != nil {
		root = body
	}
	f.scan(root)
	return f
}

func (f *fn) getSliceSafety() *sliceSafety {
	if f.sliceSafe == nil {
		ss := f.checker.analyzeSliceSafetyFromEvents(f.checker.evFuncForNode(f.node), f.checker.typeParamOps)
		f.sliceSafe = &ss
	}
	return f.sliceSafe
}

// scan finds the variables whose value could change behind the analysis.
func (f *fn) scan(root ast.Node) {
	spawned := map[*ast.CallExpr]bool{}
	deferred := map[*ast.CallExpr]bool{}
	type argSite struct {
		call *ast.CallExpr
		slot int
	}
	directArgAddr := map[*ast.UnaryExpr]argSite{}
	ast.Inspect(root, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.GoStmt:
			spawned[n.Call] = true
		case *ast.DeferStmt:
			deferred[n.Call] = true
		case *ast.CallExpr:
			if lit, ok := ast.Unparen(n.Fun).(*ast.FuncLit); ok && !spawned[n] {
				f.inlined[lit] = true
			}
			if !spawned[n] && !deferred[n] && !n.Ellipsis.IsValid() && !f.info.Types[n.Fun].IsType() {
				if !(len(n.Args) == 1 && isTuple(f.info, n.Args[0])) {
					shift := 0
					if sel, ok := called(f.info, n).(*ast.SelectorExpr); ok {
						if s := f.info.Selections[sel]; s != nil && s.Kind() == types.MethodExpr {
							shift = 1
						}
					}
					for i, arg := range n.Args {
						if u, ok := ast.Unparen(arg).(*ast.UnaryExpr); ok && u.Op == token.AND {
							slot := i
							if shift == 1 {
								slot = i - 1
							}
							directArgAddr[u] = argSite{call: n, slot: slot}
						}
					}
				}
			}
		}
		return true
	})
	type addrCand struct {
		call *ast.CallExpr
		slot int
		v    *types.Var
	}
	var cands []addrCand
	candVars := map[*types.Var]bool{}
	captured := map[*types.Var]bool{}
	oldLoops := false
	for _, file := range f.files {
		if file.FileStart <= root.Pos() && root.Pos() < file.FileEnd {
			v := f.info.FileVersions[file]
			oldLoops = v != "" && version.Compare(v, "go1.22") < 0
		}
	}
	var walk func(n ast.Node, lits []*ast.FuncLit)
	walk = func(root ast.Node, lits []*ast.FuncLit) {
		ast.Inspect(root, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.FuncLit:
				if n != root {
					for _, list := range []*ast.FieldList{n.Type.Params, n.Type.Results} {
						if list != nil {
							for _, field := range list.List {
								for _, id := range field.Names {
									f.loopVar(id)
								}
							}
						}
					}
					walk(n, append(slices.Clone(lits), n))
					return false
				}
			case *ast.ForStmt:
				if init, ok := n.Init.(*ast.AssignStmt); ok && init.Tok == token.DEFINE {
					for _, l := range init.Lhs {
						f.loopVar(l)
					}
				}
			case *ast.TypeSwitchStmt:
				for _, cc := range n.Body.List {
					if v, ok := f.info.Implicits[cc].(*types.Var); ok {
						f.noAddr[v] = true
					}
				}
			case *ast.Ident:
				if v, ok := f.info.Uses[n].(*types.Var); ok && !v.IsField() {
					for _, l := range lits {
						if !f.inlined[l] && (v.Pos() < l.Pos() || v.Pos() >= l.End()) {
							captured[v] = true
						}
					}
				}
			case *ast.UnaryExpr:
				if n.Op == token.AND {
					if v := f.root(n.X); v != nil {
						if a, ok := directArgAddr[n]; ok && len(lits) == 0 {
							cands = append(cands, addrCand{call: a.call, slot: a.slot, v: v})
							candVars[v] = true
						} else {
							f.dirty[v] = "has its address taken"
						}
					}
				}
			case *ast.SliceExpr:
				if _, ok := under(f.info.TypeOf(n.X)).(*types.Array); ok {
					if v := f.root(n.X); v != nil {
						f.dirty[v] = "has its address taken"
					}
				}
			case *ast.CallExpr:
				// Calling a pointer method on a variable takes its address.
				if sel, ok := called(f.info, n).(*ast.SelectorExpr); ok {
					if v := f.implicitAddrVar(sel); v != nil {
						if !spawned[n] && !deferred[n] && len(lits) == 0 {
							cands = append(cands, addrCand{call: n, slot: -1, v: v})
							candVars[v] = true
						} else {
							f.dirty[v] = "has its address taken"
						}
					}
				}
			case *ast.AssignStmt:
				for _, l := range n.Lhs {
					f.markAssigned(l, n.Tok == token.DEFINE)
				}
			case *ast.IncDecStmt:
				f.markAssigned(n.X, false)
			case *ast.RangeStmt:
				for _, e := range []ast.Expr{n.Key, n.Value} {
					if e != nil {
						f.markAssigned(e, n.Tok == token.DEFINE && !oldLoops)
						if n.Tok == token.DEFINE {
							f.loopVar(e)
						}
					}
				}
			}
			return true
		})
	}
	walk(root, nil)
	calleeContract := func(call *ast.CallExpr) (*types.Func, *Contract) {
		if fun, ok := typeutil.Callee(f.info, call).(*types.Func); ok {
			return fun, f.checker.contract(fun)
		}
		if id, ok := ast.Unparen(call.Fun).(*ast.Ident); ok {
			if pv, ok := f.info.Uses[id].(*types.Var); ok {
				if f.sig != nil && !f.assigned[pv] && f.dirty[pv] == "" && !candVars[pv] {
					for i := range f.sig.Params().Len() {
						if f.sig.Params().At(i) == pv {
							return nil, f.contract.fn(i)
						}
					}
				}
				if fc := f.outerFns[pv]; fc != nil && !f.assigned[pv] && f.dirty[pv] == "" && !candVars[pv] {
					return nil, fc
				}
			}
		}
		return nil, nil
	}
	for _, cand := range cands {
		if spawned[cand.call] || deferred[cand.call] {
			f.dirty[cand.v] = "has its address taken"
			continue
		}
		fun, ct := calleeContract(cand.call)
		if f.checker.funcNoEscape(fun, ct, cand.slot) {
			ro := f.checker.funcNever(fun, ct, cand.slot, "write")
			f.nonEscapingAddr[cand.v] = true
			if !ro {
				f.assigned[cand.v] = true
			}
			f.callMutates[cand.call] = append(f.callMutates[cand.call], callMut{v: cand.v, readOnly: ro})
		} else {
			f.dirty[cand.v] = "has its address taken"
		}
	}
	for v := range f.sig.Results().Variables() {
		f.assigned[v] = true
	}
	for v := range captured {
		if f.assigned[v] && f.dirty[v] == "" {
			f.dirty[v] = "is captured by a closure and reassigned"
		}
	}
}

func (f *fn) implicitAddrVar(sel *ast.SelectorExpr) *types.Var {
	s := f.info.Selections[sel]
	if s == nil || s.Kind() != types.MethodVal {
		return nil
	}
	recv := s.Obj().(*types.Func).Signature().Recv()
	if _, ptr := types.Unalias(recv.Type()).(*types.Pointer); !ptr {
		return nil
	}
	if _, ptr := s.Recv().Underlying().(*types.Pointer); ptr {
		return nil
	}
	return f.root(sel.X)
}

func (f *fn) markAssigned(e ast.Expr, define bool) {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if ok && define && f.info.Defs[id] != nil {
		return
	}
	if v := f.root(e); v != nil {
		f.assigned[v] = true
	}
}

// root returns the variable whose own memory e is part of, or nil.
func (f *fn) root(e ast.Expr) *types.Var {
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.Ident:
			v, _ := f.info.ObjectOf(x).(*types.Var)
			return v
		case *ast.SelectorExpr:
			s := f.info.Selections[x]
			if s == nil {
				return nil // pkg.Var
			}
			if s.Indirect() {
				return nil
			}
			e = x.X
		case *ast.IndexExpr:
			if _, ok := under(f.info.TypeOf(x.X)).(*types.Array); !ok {
				return nil
			}
			e = x.X
		default:
			return nil
		}
	}
}

// clean reports whether v changes only through this function's own statements.
func (f *fn) clean(v *types.Var) bool {
	if v == nil || f.dirty[v] != "" {
		return false
	}
	return f.captured[v] || v.Pos() >= f.node.Pos() && v.Pos() < f.node.End()
}

func (f *fn) loopVar(e ast.Expr) {
	if id, ok := ast.Unparen(e).(*ast.Ident); ok {
		if v, ok := f.info.Defs[id].(*types.Var); ok {
			f.noAddr[v] = true
		}
	}
}

const addrIndex = 600

func (f *fn) addrOf(v *types.Var) term {
	if v == nil || v.IsField() || f.noAddr[v] || v.Pkg() != f.pass.Pkg || !v.Pos().IsValid() {
		return ""
	}
	pv := f.addrs[v]
	if pv == nil {
		pv = types.NewVar(v.Pos(), v.Pkg(), "&"+v.Name(), types.NewPointer(v.Type()))
		f.addrs[v] = pv
	}
	if t, ok := f.st.env[pv]; ok {
		return t
	}
	id := fmt.Sprintf("%s%d.%d%s", idOpen, v.Pos(), addrIndex, idClose)
	f.names[id] = pv.Name()
	return id
}

func (f *fn) addr(e ast.Expr) term {
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		v, _ := f.info.ObjectOf(x).(*types.Var)
		return f.addrOf(v)
	case *ast.SelectorExpr:
		s := f.info.Selections[x]
		if s == nil || s.Kind() != types.FieldVal {
			return ""
		}
		baseExpr, recv, idx := f.flattenSelector(x, s)
		var base term
		if !isPtr(recv) {
			base = f.addr(baseExpr)
		} else if id, ok := ast.Unparen(baseExpr).(*ast.Ident); ok {
			if v, ok := f.info.ObjectOf(id).(*types.Var); ok {
				base = f.variable(v)
			}
		}
		if base == "" {
			return ""
		}
		t := base
		cur := recv
		for n, k := range idx {
			if p, ok := cur.Underlying().(*types.Pointer); ok {
				if n > 0 {
					return ""
				}
				cur = p.Elem()
			}
			st, ok := cur.Underlying().(*types.Struct)
			if !ok {
				return ""
			}
			fd := st.Field(k)
			t += "." + fd.Name()
			cur = fd.Type()
		}
		return t
	}
	return ""
}

func typeIntBounds(typ types.Type) (lo, hi int64, hasLo, hasHi bool) {
	if typ == nil {
		return 0, 0, false, false
	}
	b, ok := under(typ).(*types.Basic)
	if !ok || b.Info()&types.IsInteger == 0 {
		return 0, 0, false, false
	}
	switch b.Kind() {
	case types.Uint8:
		return 0, 255, true, true
	case types.Uint16:
		return 0, 65535, true, true
	case types.Int8:
		return -128, 127, true, true
	case types.Int16:
		return -32768, 32767, true, true
	case types.Uint32, types.Uint, types.Uint64, types.Uintptr:
		return 0, 0, true, false
	}
	return 0, 0, false, false
}

func (f *fn) learnTypeBounds(t term, typ types.Type) {
	if t == "" || isConst(t) {
		return
	}
	lo, hi, hasLo, hasHi := typeIntBounds(typ)
	if hasLo {
		f.learn(le(constTerm(constant.MakeInt64(lo)), t, 0))
	}
	if hasHi {
		f.learn(le(t, constTerm(constant.MakeInt64(hi)), 0))
	}
}

func addTypeBounds(s *state, t term, typ types.Type) {
	if t == "" || isConst(t) {
		return
	}
	lo, hi, hasLo, hasHi := typeIntBounds(typ)
	if hasLo {
		s.atoms[le(constTerm(constant.MakeInt64(lo)), t, 0)] = true
		s.th = nil
	}
	if hasHi {
		s.atoms[le(t, constTerm(constant.MakeInt64(hi)), 0)] = true
		s.th = nil
	}
}

const maxInferredMinLen = 1 << 16

func (f *fn) resolveNeedLen(x term, minVal int64) (int, int64, bool) {
	if !f.discoverMinLen || x == "" || minVal < 1 || minVal > maxInferredMinLen || len(f.lenParams) == 0 {
		return 0, 0, false
	}
	th := f.st.theory()
	nx := th.norm("len(" + x + ")")
	for _, lp := range f.lenParams {
		if th.norm("len("+lp.id+")") == nx {
			return lp.slot, minVal, true
		}
	}
	for _, lp := range f.lenParams {
		np := th.norm("len(" + lp.id + ")")
		if off, ok := th.dist(np, nx); ok {
			if off2, ok2 := th.dist(nx, np); ok2 && off2 == -off {
				need := minVal + off
				if need >= 1 && need <= maxInferredMinLen {
					return lp.slot, need, true
				}
			}
		}
	}
	return 0, 0, false
}

func (f *fn) recordNeedMinLen(slot int, minVal int64) {
	if f.needMinLen == nil {
		f.needMinLen = map[int]int64{}
	}
	if minVal > f.needMinLen[slot] {
		f.needMinLen[slot] = minVal
	}
}

func (f *fn) recordRetBounds(vals []term) {
	res := f.sig.Results()
	if res.Len() == 0 {
		return
	}
	if len(f.retBounds) == 0 {
		f.retBounds = make([]retBoundState, res.Len())
	}
	th := f.st.theory()
	for i := range min(len(vals), res.Len()) {
		t := vals[i]
		if i < 64 && canBeNil(res.At(i).Type()) {
			nonNil := t != "" && f.st.entails(ne(t, "nil"))
			if !f.retNonNilInit {
				if nonNil {
					f.retNonNil |= 1 << i
				}
			} else if !nonNil {
				f.retNonNil &^= 1 << i
			}
		}
		b, ok := under(res.At(i).Type()).(*types.Basic)
		if !ok || b.Info()&types.IsInteger == 0 {
			continue
		}
		var lo, hi int64
		var hasLo, hasHi bool
		if t != "" {
			nt := th.norm(t)
			if d, ok := th.dist(zero, nt); ok && -d > -1<<40 && -d < 1<<40 {
				lo, hasLo = -d, true
			}
			if d, ok := th.dist(nt, zero); ok && d > -1<<40 && d < 1<<40 {
				hi, hasHi = d, true
			}
		}
		rb := &f.retBounds[i]
		if !rb.init {
			*rb = retBoundState{init: true, hasLo: hasLo, lo: lo, hasHi: hasHi, hi: hi}
		} else {
			rb.hasLo = rb.hasLo && hasLo
			if rb.hasLo && lo < rb.lo {
				rb.lo = lo
			}
			rb.hasHi = rb.hasHi && hasHi
			if rb.hasHi && hi > rb.hi {
				rb.hi = hi
			}
		}
	}
	f.retNonNilInit = true
}

func (f *fn) extractedRetBounds() []retBound {
	res := f.sig.Results()
	var out []retBound
	for i, rb := range f.retBounds {
		if !rb.init || (!rb.hasLo && !rb.hasHi) {
			continue
		}
		tLo, tHi, tHasLo, tHasHi := typeIntBounds(res.At(i).Type())
		if (!rb.hasLo || (tHasLo && rb.lo <= tLo)) && (!rb.hasHi || (tHasHi && rb.hi >= tHi)) {
			continue
		}
		out = append(out, retBound{
			Result: i,
			HasLo:  rb.hasLo,
			Lo:     rb.lo,
			HasHi:  rb.hasHi,
			Hi:     rb.hi,
		})
	}
	return out
}

func (f *fn) recordKind(t term, typ types.Type) {
	if t == "" || isConst(t) || typ == nil {
		return
	}
	if _, exists := f.termTypes[t]; !exists {
		f.termTypes[t] = typ
	}
	if b, ok := under(typ).(*types.Basic); ok && b.Info()&types.IsInteger != 0 {
		if _, exists := f.intKinds[t]; !exists {
			f.intKinds[t] = b.Kind()
		}
	}
}

func (f *fn) typeOfTerm(t term) types.Type {
	return f.typeOfTermDepth(t, 0)
}

func (f *fn) typeOfTermDepth(t term, depth int) types.Type {
	if t == "" || isConst(t) || depth > 8 {
		return nil
	}
	if typ := f.termTypes[t]; typ != nil {
		return typ
	}
	if strings.HasSuffix(t, "()") {
		if dot := strings.LastIndex(t, "."); dot > 0 {
			base := t[:dot]
			name := t[dot+1 : len(t)-2]
			if bt := f.typeOfTermDepth(base, depth+1); bt != nil {
				if obj, _, _ := types.LookupFieldOrMethod(bt, false, f.pkg, name); obj != nil {
					if fn, ok := obj.(*types.Func); ok && fn.Signature().Results().Len() == 1 {
						return fn.Signature().Results().At(0).Type()
					}
				}
			}
		}
	} else if dot := strings.LastIndex(t, "."); dot > 0 && !strings.HasSuffix(t, idClose) {
		base := t[:dot]
		name := t[dot+1:]
		if bt := f.typeOfTermDepth(base, depth+1); bt != nil {
			if obj, _, _ := types.LookupFieldOrMethod(bt, true, f.pkg, name); obj != nil {
				if v, ok := obj.(*types.Var); ok && v.IsField() {
					return v.Type()
				}
			}
		}
	}
	for v, vt := range f.st.env {
		if vt == t {
			return v.Type()
		}
	}
	if nt := f.st.theory().norm(t); nt != t {
		return f.typeOfTermDepth(nt, depth+1)
	}
	return nil
}

func (f *fn) termKind(t term) types.BasicKind {
	if strings.HasPrefix(t, "len(") {
		return types.Int
	}
	return f.intKinds[t]
}

func (f *fn) declare(e ast.Expr, zeroInit bool) {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok || id.Name == "_" {
		return
	}
	v, ok := f.info.Defs[id].(*types.Var)
	if !ok {
		return
	}
	if (f.dirty[v] == "" && !f.nonEscapingAddr[v]) || f.addrOf(v) == "" {
		if zeroInit {
			f.madeZero(v.Type(), id.Pos())
		}
		return
	}
	t := f.fresh(v.Pos(), addrIndex, "&"+v.Name())
	f.st.env[f.addrs[v]] = t
	f.learn(ne(t, "nil"))
	if st, ok := v.Type().Underlying().(*types.Struct); ok {
		if zeroInit {
			f.zeroConstFields(v.Type(), st, t, id.Pos())
			f.made(v.Type(), t, id.Pos())
			f.checkZeroInvariants(v.Type(), id.Pos())
			f.fill(v.Type(), st, t, id.Pos(), true)
			f.fillNested(v.Type(), st, t, id.Pos())
		} else {
			f.madeProvides(v.Type(), t, id.Pos())
			f.fill(v.Type(), st, t, id.Pos(), true)
			f.fillNestedProvides(v.Type(), st, t, id.Pos())
		}
	} else if zeroInit {
		f.madeZero(v.Type(), id.Pos())
	}
}

func (f *fn) report(pos token.Pos, format string, args ...any) {
	if f.reporting && !f.st.dead() {
		if f.probe {
			f.panicked = true
			return
		}
		f.errorf(pos, format, args...)
	}
}

// ---- naming ----

// fresh returns a new id for the value made at pos.
func (f *fn) fresh(pos token.Pos, i int, text string) term {
	id := fmt.Sprintf("%s%d.%d%s", idOpen, pos, i, idClose)
	if f.st.mentions(id) { // made again: what we knew was about the old value
		old := "‹old" + strings.TrimPrefix(id, idOpen)
		for v, t := range f.st.env {
			if strings.Contains(t, old) {
				delete(f.st.env, v)
			}
		}
		for a := range f.st.atoms {
			if a.mentions(old) {
				delete(f.st.atoms, a)
			}
		}
		hasOldMust := false
		for t := range f.st.toks {
			if strings.Contains(t.args, old) {
				if f.kind(t.name) != Must {
					delete(f.st.toks, t)
				} else {
					hasOldMust = true
				}
			}
		}
		if hasOldMust {
			// Preserve previously unreachable Must tokens so renaming id -> old cannot overwrite them.
			prev := "‹old_" + strings.TrimPrefix(old, "‹old")
			for f.st.mentions(prev) {
				prev = "‹old_" + strings.TrimPrefix(prev, "‹old")
			}
			f.st.rename(old, prev)
		}
		f.st.rename(id, old)
	}
	for _, fr := range f.frames {
		fr.g.site[id] = fr.block
	}
	if text != "" {
		f.names[id] = text
	}
	return id
}

// describe renders a term using the variables that hold it now.
func (f *fn) describe(t term) string {
	if t == "" {
		return "?"
	}
	if isConst(t) { // not the variable that happens to hold it
		return plainTerm(t)
	}
	for _, v := range slices.SortedFunc(maps.Keys(f.st.env), byPos) {
		if f.st.env[v] == t && v.Name() != "" && v.Name() != "_" && !strings.HasPrefix(v.Name(), "‹") {
			return v.Name()
		}
	}
	if s, ok := strings.CutPrefix(t, "len("); ok {
		return "len(" + f.describe(strings.TrimSuffix(s, ")")) + ")"
	}
	if i := strings.LastIndex(t, "."); i > strings.LastIndex(t, idClose) && !isConst(t) {
		return f.describe(t[:i]) + t[i:]
	}
	if s := f.names[t]; s != "" {
		return s
	}
	for _, b := range f.bind {
		if b[1] == t {
			return plainTerm(b[0])
		}
	}
	return "…"
}

// declared renders a term of the function's own contract with the names in its
// signature.
func (f *fn) declared(t term) string {
	for i, v := range slices.Collect(f.sig.Params().Variables()) {
		if hasName(v) {
			t = strings.ReplaceAll(t, ph("p", i), v.Name())
		}
	}
	for i, v := range slices.Collect(f.sig.Results().Variables()) {
		if hasName(v) {
			t = strings.ReplaceAll(t, ph("r", i), v.Name())
		}
	}
	if r := f.sig.Recv(); r != nil && hasName(r) {
		t = strings.ReplaceAll(t, recvPH, r.Name())
	}
	return plainTerm(t)
}

func (f *fn) tokStr(t tok) string {
	var s []string
	for _, x := range t.terms() {
		s = append(s, f.describe(x))
	}
	return f.short(t.name) + "(" + strings.Join(s, ", ") + ")"
}

func (f *fn) str(a Assert) string {
	switch {
	case len(a.Or) > 0:
		return f.str(a.Or[0]) + " or " + f.str(a.Or[1])
	case len(a.Cmp) > 0:
		return showAtom(a.Cmp[0], f.describe)
	}
	return f.tokStr(mkTok(a.Token, a.Args))
}

// ---- tokens ----

// add gives the function a token.
func (f *fn) add(t tok, h hold, pos token.Pos) {
	if f.kind(t.name) != Fact {
		if u, ok := f.st.find(t); ok {
			f.report(pos, "%s is already held, and there can only be one", f.tokStr(u))
			delete(f.st.toks, u)
			f.expireTethers(u.name, u.terms())
		}
		// Nobody can have the full permit while someone has a share of it.
		other := t
		if full, read := strings.CutPrefix(t.name, readPrefix); read {
			other.name = full
		} else {
			other.name = readPrefix + t.name
		}
		if u, ok := f.st.find(other); ok {
			f.report(pos, "%s is already held, so there can be no %s", f.tokStr(u), f.tokStr(t))
			delete(f.st.toks, u)
			f.expireTethers(u.name, u.terms())
		}
	} else if u, ok := f.st.find(t); ok && f.st.toks[u].certain() {
		return
	}
	f.st.toks[t] = h
}

const implied = "‹if›" // a pseudo token: a comparison that holds if its guard does

const ctxDoneTok = "‹ctx.Done›"    // a fact token: ctx.Done() has returned
const noRecoverTok = "‹norecover›" // a fact token: function value does not directly call recover()

func (f *fn) learnContextDone(ch term) {
	if ch == "" || len(f.doneOf) == 0 {
		return
	}
	ctx := f.doneOf[ch]
	if ctx == "" {
		th := f.st.theory()
		nc := th.norm(ch)
		for k, v := range f.doneOf {
			if th.norm(k) == nc {
				ctx = v
				break
			}
		}
	}
	if ctx != "" {
		f.st.toks[mkTok(ctxDoneTok, []term{ctx})] = hold{}
	}
}

// clearTok deletes any held permit (full or read) matching a, without error if absent.
func (f *fn) clearTok(a Assert) {
	if a.Token == "" {
		return
	}
	for _, name := range []string{a.Token, readPrefix + a.Token} {
		t := mkTok(name, a.Args)
		for u, ok := f.st.find(t); ok; u, ok = f.st.find(t) {
			delete(f.st.toks, u)
		}
	}
	f.expireTethers(a.Token, a.Args)
}

func (f *fn) give(a Assert, cond []Atom, pos token.Pos) {
	var open []Atom
	for _, c := range cond {
		if f.st.entails(c.not()) {
			return
		}
		if !f.st.entails(c) {
			open = append(open, c)
		}
	}
	h := whenAll(open)
	if len(a.Cmp) > 0 {
		if h.certain() {
			f.learn(a.Cmp[0])
		} else if !h.unknown {
			x := a.Cmp[0]
			op := fmt.Sprintf("c:%s:%d", x.Op, x.K)
			base := mkTok(implied, []term{x.A, x.B, op})
			if cur, ok := f.st.toks[base]; !ok || cur == h {
				f.st.toks[base] = h
			} else {
				for i := 1; i <= 4; i++ {
					k := mkTok(implied, []term{x.A, x.B, op, fmt.Sprintf("c:%d", i)})
					if cur, ok := f.st.toks[k]; !ok || cur == h {
						f.st.toks[k] = h
						break
					}
				}
			}
		}
		return
	}
	if h.unknown && f.kind(a.Token) != Must {
		return
	}
	f.add(mkTok(a.Token, a.Args), h, pos)
}

// learn records a fact about values, and anything it implies.
func (f *fn) learn(a Atom) {
	if f.quiet {
		return
	}
	f.st.learn(a)
	for {
		again := false
		for t, h := range f.st.toks {
			if t.name == implied && h.certain() {
				delete(f.st.toks, t)
				x := t.terms()
				var b Atom
				b.A, b.B = x[0], x[1]
				p := strings.Split(x[2], ":")
				b.Op = p[1]
				fmt.Sscan(p[2], &b.K)
				f.st.learn(b)
				again = true
				break
			}
		}
		if !again {
			return
		}
	}
}

// meaning binds asserts of the function's own contract to its entry values,
// and replaces abstract tokens by what they stand for.
func (f *fn) meaning(as []Assert) (out []Assert) {
	for _, a := range as {
		out = append(out, f.stands(f.bind.assert(a))...)
	}
	return out
}

// stands returns what a stands for, or a itself if it isn't defined here.
func (f *fn) stands(a Assert) []Assert {
	if out, ok := f.expand(a); ok {
		return out
	}
	return []Assert{a}
}

// expand replaces an abstract token by its definition for the field that its
// argument is. It fails if there is none.
func (f *fn) expand(a Assert) ([]Assert, bool) {
	if a.Token == "" || !f.abstract(a.Token) {
		return []Assert{a}, true
	}
	key := strings.TrimPrefix(a.Token, readPrefix)
	d := f.defs[key+"@"+a.Place]
	if d == nil {
		return nil, false
	}
	base, ok := strings.CutSuffix(a.Args[0], d.Field[strings.LastIndex(d.Field, "."):])
	if !ok {
		return nil, false
	}
	var out []Assert
	for _, x := range d.A {
		x = x.replace(recvPH, base)
		if key != a.Token && !strings.HasPrefix(x.Token, readPrefix) {
			x.Token = readPrefix + x.Token
		}
		out = append(out, x)
	}
	return out, true
}

// check finds a held token, or explains why it isn't available. Facts may also
// follow from rules.
func (f *fn) check(a Assert) (tok, string) {
	t := mkTok(a.Token, a.Args)
	u, ok := f.st.find(t)
	if !ok || !f.st.toks[u].certain() {
		if f.kind(a.Token) == Fact && f.derive(a, 0) {
			return t, ""
		}
	}
	if !ok {
		return t, "isn't established here"
	}
	h := f.st.toks[u]
	if h.unknown {
		return u, "is held on only some of the paths here"
	}
	if strings.Contains(h.guard[0].A+h.guard[0].B, ".path"+idClose) {
		return u, "is held on only some of the paths here"
	}
	if !h.certain() {
		if shown := h.show(f.describe); !strings.Contains(shown, "…") {
			return u, "holds only if " + shown
		}
		return u, "is held on only some of the paths here"
	}
	return u, ""
}

// lendable is like check, but a read permit may also come from the full permit
// or from a rule, since the borrower gives it back.
func (f *fn) lendable(a Assert) (tok, string) {
	t, why := f.check(a)
	full, read := strings.CutPrefix(a.Token, readPrefix)
	if why == "" || !read {
		return t, why
	}
	if _, w := f.check(Assert{Token: full, Args: a.Args}); w == "" {
		return tok{}, ""
	}
	if f.derive(a, 0) {
		return tok{}, ""
	}
	return t, why
}

const patVar = idOpen + "x_"

func (f *fn) deriveInState(s *state, a Assert) bool {
	saved := f.st
	f.st = s
	ok := f.derive(a, 0)
	f.st = saved
	return ok
}

// derive tries to prove a from rules.
func (f *fn) derive(a Assert, depth int) bool {
	return f.deriveRec(a, depth, nil)
}

func (f *fn) deriveRec(a Assert, depth int, seen []tok) bool {
	if depth > 3 {
		return false
	}
	goal := mkTok(a.Token, a.Args)
	if slices.Contains(seen, goal) {
		return false
	}
	seen = append(seen, goal)
	for _, r := range *f.rules {
		if r.Becomes || r.Then.Token == "" || r.Then.Token != a.Token {
			continue
		}
		for _, sub := range f.unifyAll(r.Then.Args, a.Args, nil) {
			if f.ruleVarsMatch(r, sub, true) && f.hyps(r, r.If, sub, depth, seen) {
				return true
			}
		}
	}
	return false
}

// entails reports whether a follows from known comparisons or comparison rules.
func (f *fn) entails(a Atom) bool {
	return f.st.entails(a) || f.deriveCmp(a, 0)
}

func (f *fn) deriveCmp(want Atom, depth int) bool {
	if depth > 3 {
		return false
	}
	for _, r := range *f.rules {
		if r.Becomes || r.Then.Token != "" || len(r.Then.Cmp) != 1 {
			continue
		}
		pat := r.Then.Cmp[0]
		if pat.Op != want.Op || pat.K != want.K {
			continue
		}
		for _, sub := range f.unifyAll([]term{pat.A, pat.B}, []term{want.A, want.B}, nil) {
			if f.ruleVarsMatch(r, sub, true) && f.hyps(r, r.If, sub, depth, nil) {
				return true
			}
		}
		if pat.Op != "le" {
			for _, sub := range f.unifyAll([]term{pat.A, pat.B}, []term{want.B, want.A}, nil) {
				if f.ruleVarsMatch(r, sub, true) && f.hyps(r, r.If, sub, depth, nil) {
					return true
				}
			}
		}
	}
	return false
}

func (f *fn) ruleVarsMatch(r Rule, sub binding, partial bool) bool {
	for _, vt := range r.Vars {
		if vt[1] == "" {
			continue
		}
		var val term
		for _, s := range sub {
			if s[0] == vt[0] {
				val = s[1]
				break
			}
		}
		if val == "" {
			if partial {
				continue
			}
			return false
		}
		got := f.typeOfTerm(val)
		if got == nil || canonType(got) != vt[1] {
			return false
		}
	}
	return true
}

// equivTerms returns terms known equal to t in the current state, including
// compound terms oriented away by th.sub and raw equalities in st.atoms.
func (f *fn) equivTerms(t term) []term {
	th := f.st.theory()
	want := th.norm(t)
	seen := map[term]bool{}
	var out []term
	add := func(x term) {
		if x != "" && !seen[x] {
			seen[x] = true
			out = append(out, x)
		}
	}
	add(t)
	add(want)
	for _, s := range th.sub {
		if th.norm(s[1]) == want {
			add(s[0])
		} else if !isConst(s[1]) {
			if r := replaceTerm(want, s[1], s[0]); r != want && th.norm(r) == want {
				add(r)
			}
		}
	}
	for a := range f.st.atoms {
		if a.Op == "==" && th.norm(a.A) == want {
			add(a.A)
			add(a.B)
		}
	}
	if len(out) > 2 {
		slices.Sort(out[2:])
	}
	return out
}

// unifyAll returns all bindings matching pattern terms against real ones.
func (f *fn) unifyAll(pat, args []term, sub binding) []binding {
	subs := []binding{slices.Clone(sub)}
	for i, p0 := range pat {
		var next []binding
		for _, cur := range subs {
			p := p0
			for _, s := range cur {
				p = strings.ReplaceAll(p, s[0], s[1])
			}
			if !strings.Contains(p, patVar) {
				if f.st.entails(eq(p, args[i])) {
					next = append(next, cur)
				}
				continue
			}
			if strings.HasPrefix(p, patVar) && atomicID(p) {
				b := append(slices.Clone(cur), [2]string{p, args[i]})
				next = append(next, b)
				continue
			}
			idx := strings.Index(p, patVar)
			end := strings.Index(p[idx:], idClose)
			if end < 0 {
				continue
			}
			pv := p[idx : idx+end+len(idClose)]
			if strings.Contains(p[idx+len(pv):], patVar) {
				continue
			}
			prefix, suffix := p[:idx], p[idx+len(pv):]
			seenVal := map[term]bool{}
			for _, cand := range f.equivTerms(args[i]) {
				if strings.HasPrefix(cand, prefix) && strings.HasSuffix(cand, suffix) && len(cand) > len(prefix)+len(suffix) {
					val := cand[len(prefix) : len(cand)-len(suffix)]
					if !seenVal[val] {
						seenVal[val] = true
						b := append(slices.Clone(cur), [2]string{pv, val})
						next = append(next, b)
						if len(next) >= 16 {
							break
						}
					}
				}
			}
		}
		if len(next) == 0 {
			return nil
		}
		subs = next
	}
	return subs
}

// hyps proves the premises of a rule, tokens before comparisons, trying each
// held fact for variables that aren't settled yet.
func (f *fn) hyps(r Rule, as []Assert, sub binding, depth int, seen []tok) bool {
	for i, a := range as {
		if a.Token == "" {
			continue
		}
		rest := append(slices.Clone(as[:i]), as[i+1:]...)
		b := sub.assert(a)
		if !strings.Contains(strings.Join(b.Args, ""), patVar) {
			u, ok := f.st.find(mkTok(b.Token, b.Args))
			return (ok && f.st.toks[u].certain() || f.deriveRec(b, depth+1, seen)) && f.hyps(r, rest, sub, depth, seen)
		}
		for _, t := range sortedKeys(f.st.toks, func(t tok) string { return t.name + t.args }) {
			if t.name != a.Token || !f.st.toks[t].certain() {
				continue
			}
			for _, s2 := range f.unifyAll(b.Args, t.terms(), sub) {
				if f.hyps(r, rest, s2, depth, seen) {
					return true
				}
			}
		}
		if depth < 2 {
			for _, derived := range f.groundDerived(a.Token) {
				if slices.Contains(seen, derived) {
					continue
				}
				for _, s2 := range f.unifyAll(b.Args, derived.terms(), sub) {
					if f.hyps(r, rest, s2, depth+1, append(seen, derived)) {
						return true
					}
				}
			}
		}
		return false
	}
	if !f.ruleVarsMatch(r, sub, false) {
		return false
	}
	for _, a := range as {
		x := sub.assert(a).Cmp[0]
		if strings.Contains(x.A+x.B, patVar) || !(f.st.entails(x) || f.deriveCmp(x, depth+1)) {
			return false
		}
	}
	return true
}

// groundDerived returns concrete facts with token name tk derivable in one step
// from held tokens in f.st.toks.
func (f *fn) groundDerived(tk string) []tok {
	var out []tok
	seen := map[tok]bool{}
	var match func(r Rule, as []Assert, sub binding)
	match = func(r Rule, as []Assert, sub binding) {
		if len(out) >= 32 {
			return
		}
		for i, a := range as {
			if a.Token == "" {
				continue
			}
			rest := append(slices.Clone(as[:i]), as[i+1:]...)
			b := sub.assert(a)
			for _, t := range sortedKeys(f.st.toks, func(t tok) string { return t.name + t.args }) {
				if t.name != a.Token || !f.st.toks[t].certain() {
					continue
				}
				for _, s2 := range f.unifyAll(b.Args, t.terms(), sub) {
					match(r, rest, s2)
				}
			}
			return
		}
		if !f.ruleVarsMatch(r, sub, false) {
			return
		}
		for _, a := range as {
			x := sub.assert(a).Cmp[0]
			if strings.Contains(x.A+x.B, patVar) || !f.st.entails(x) {
				return
			}
		}
		then := sub.assert(r.Then)
		if strings.Contains(strings.Join(then.Args, ""), patVar) {
			return
		}
		d := mkTok(then.Token, then.Args)
		if !seen[d] {
			seen[d] = true
			out = append(out, d)
		}
	}
	for _, r := range *f.rules {
		if r.Becomes || r.Then.Token != tk {
			continue
		}
		match(r, r.If, nil)
	}
	return out
}

// become applies a declared conversion.
func (f *fn) become(from, to Assert, pos token.Pos) {
	for _, r := range *f.rules {
		if !r.Becomes || r.If[0].Token != from.Token || r.Then.Token != to.Token {
			continue
		}
		for _, sub := range f.unifyAll(r.If[0].Args, from.Args, nil) {
			if len(f.unifyAll(r.Then.Args, to.Args, sub)) > 0 {
				if _, ok := f.take(from, pos, "this needs"); ok {
					f.give(to, nil, pos)
				}
				return
			}
		}
	}
	f.report(pos, "no rule says that %s becomes %s", f.str(from), f.str(to))
}

// take checks a and uses it up if it is a permit. It returns the token taken.
func (f *fn) take(a Assert, pos token.Pos, who string) (tok, bool) {
	return f.takeOpt(a, pos, who, true)
}

func (f *fn) takeNoExpire(a Assert, pos token.Pos, who string) (tok, bool) {
	return f.takeOpt(a, pos, who, false)
}

func (f *fn) takeOpt(a Assert, pos token.Pos, who string, expire bool) (tok, bool) {
	switch {
	case len(a.Or) > 0:
		return tok{}, f.takeEither(a, pos, who)
	case len(a.Cmp) > 0:
		if !f.entails(a.Cmp[0]) {
			f.report(pos, "%s %s, which isn't proven here", who, f.str(a))
			return tok{}, false
		}
		return tok{}, true
	}
	t, why := f.check(a)
	if why != "" {
		f.report(pos, "%s %s, which %s", who, f.str(a), why)
		if f.kind(a.Token) != Fact {
			delete(f.st.toks, t) // consumed on any path where it was held
			if expire {
				f.expireTethers(a.Token, a.Args)
			}
		}
		return t, false
	}
	if f.kind(t.name) != Fact {
		delete(f.st.toks, t)
		if expire {
			f.expireTethers(t.name, t.terms())
		}
	}
	return t, true
}

func (f *fn) takeEither(a Assert, pos token.Pos, who string) bool {
	ok := func(x Assert) (certain bool, guard Atom, t tok) {
		if len(x.Cmp) > 0 {
			return f.entails(x.Cmp[0]), Atom{}, tok{}
		}
		u, held := f.st.find(mkTok(x.Token, x.Args))
		if !held || f.st.toks[u].unknown || f.st.toks[u].and[0] != (Atom{}) {
			return false, Atom{}, u
		}
		return f.st.toks[u].certain(), f.st.toks[u].guard[0], u
	}
	c0, g0, t0 := ok(a.Or[0])
	c1, g1, t1 := ok(a.Or[1])
	use := func(t tok) {
		if t.name != "" && f.kind(t.name) != Fact {
			delete(f.st.toks, t)
			f.expireTethers(t.name, t.terms())
		}
	}
	switch {
	case c0:
		use(t0)
	case c1:
		use(t1)
	case g0 != Atom{} && g1 != Atom{} && g0.not() == g1:
		use(t0)
		use(t1)
	default:
		f.report(pos, "%s %s, and neither is established here", who, f.str(a))
		return false
	}
	return true
}

// leaks reports must tokens that nobody will give up.
func (f *fn) leaks(pos token.Pos, when string) {
	if f.st.dead() {
		return
	}
	for _, t := range sortedKeys(f.st.toks, func(t tok) string { return t.name + t.args }) {
		if f.kind(t.name) == Must {
			some := ""
			if h := f.st.toks[t]; h.unknown || strings.Contains(h.guard[0].A+h.guard[0].B, ".path"+idClose) {
				some = " on some paths"
			} else if !h.certain() {
				if shown := h.show(f.describe); strings.Contains(shown, "…") {
					some = " on some paths"
				} else {
					some = " when " + shown
				}
			}
			f.report(pos, "%s is still held%s %s", f.tokStr(t), some, when)
		}
	}
}

// ---- running a function ----

func (c *checker) function(node ast.Node, body *ast.BlockStmt, sig *types.Signature, ct *Contract, name string) {
	c.neversFromEvents(node, sig, ct)
	if ct == nil && !c.relevant(node) {
		return
	}
	f := newFn(c, node, body, sig, ct, name)
	f.st = newState()
	f.start(body, nil, nil)
}

func (c *checker) probeNoPanic(node ast.Node, body *ast.BlockStmt, sig *types.Signature, ct *Contract, name string, nonNil, fnNoPanic uint64, minLen []minLenReq, discover, trackRet bool) probeResult {
	f := newFn(c, node, body, sig, ct, name)
	f.probe = true
	f.probeNonNil = nonNil
	f.probeFnNoPanic = fnNoPanic
	f.probeMinLen = minLen
	f.discoverMinLen = discover
	f.trackRet = trackRet
	f.st = newState()
	f.start(body, nil, nil)
	res := probeResult{panicked: f.panicked, needMinLen: f.needMinLen}
	if trackRet && !f.panicked {
		res.bounds = f.extractedRetBounds()
		if f.retNonNilInit {
			res.retNonNil = f.retNonNil
		}
	}
	return res
}

// start runs the whole function from f.st. Asserts in given are held at entry.
func (f *fn) start(body *ast.BlockStmt, given []Assert, args []term) {
	f.reporting = true
	g := f.graph(body)
	f.frames = []*frame{{g: g, sig: f.sig}}
	param := func(v *types.Var, place string, slot int) term {
		if v == nil {
			return ""
		}
		id := f.fresh(f.node.Pos(), 1000+len(f.bind), v.Name())
		f.recordKind(id, v.Type())
		f.learnTypeBounds(id, v.Type())
		f.learnPureDefs(v.Type(), id, f.node.Pos())
		f.giveStructInvariants(v.Type(), id, f.node.Pos())
		if f.probe && hasLenForNoPanic(v.Type()) {
			f.lenParams = append(f.lenParams, lenParamSlot{slot: slot, id: id})
		}
		if f.probe {
			for _, req := range f.probeMinLen {
				if req.Slot == slot {
					f.learn(le(constTerm(constant.MakeInt64(req.Min)), "len("+id+")", 0))
				}
			}
		}
		f.bind = append(f.bind, [2]string{place, id})
		if f.clean(v) {
			f.st.env[v] = id
		}
		if g := f.graphs[body]; g != nil {
			delete(g.site, id) // exists before the body starts
		}
		return id
	}
	if id := param(f.sig.Recv(), recvPH, 0); id != "" && f.probeNonNil&1 != 0 {
		f.learn(ne(id, "nil"))
	}
	for i := range f.sig.Params().Len() {
		id := param(f.sig.Params().At(i), ph("p", i), i+1)
		if id != "" && i < 63 && f.probeNonNil&(1<<(i+1)) != 0 {
			f.learn(ne(id, "nil"))
		}
		if id != "" && i < len(args) && args[i] != "" {
			f.learn(eq(id, args[i]))
		}
	}
	for v := range f.sig.Results().Variables() {
		if v.Name() != "" && f.clean(v) {
			f.st.env[v] = f.zeroValue(v)
		}
	}
	for _, a := range given {
		f.give(a, nil, f.node.Pos())
	}
	alts := 0
	for _, cl := range f.contract.Clauses {
		if cl.Verb != "requires" && cl.Verb != "borrows" {
			continue
		}
		cond := f.bind.atoms(cl.If)
		for _, a := range f.meaning(cl.A) {
			if len(a.Or) == 0 {
				f.give(a, cond, f.node.Pos())
				continue
			}
			alts++
			alt := f.fresh(f.node.Pos(), 5000+alts, "the first choice")
			delete(g.site, alt)
			if a.Or[0].Token != "" {
				f.st.toks[mkTok(a.Or[0].Token, a.Or[0].Args)] = when(eq(alt, "true"))
			}
			if a.Or[1].Token != "" {
				f.st.toks[mkTok(a.Or[1].Token, a.Or[1].Args)] = when(eq(alt, "false"))
			}
		}
	}
	for v := range f.sig.Results().Variables() {
		if v.Name() != "" && v.Name() != "_" {
			f.madeZero(v.Type(), v.Pos())
		}
	}
	f.run(g, f.st)
}

func (f *fn) zeroValue(v *types.Var) term {
	return f.zeroTypeValue(v.Type(), v.Pos(), 0, v.Name())
}

func (f *fn) zeroTypeValue(typ types.Type, pos token.Pos, idx int, name string) term {
	switch t := typ.Underlying().(type) {
	case *types.Basic:
		switch {
		case t.Info()&types.IsInteger != 0:
			return zero
		case t.Info()&types.IsBoolean != 0:
			return "false"
		}
	case *types.Pointer, *types.Slice, *types.Map, *types.Chan, *types.Signature:
		return "nil"
	case *types.Interface:
		if _, tp := types.Unalias(typ).(*types.TypeParam); !tp {
			return "nil"
		}
	}
	id := f.fresh(pos, idx, name)
	f.recordKind(id, typ)
	f.learnZeroFacts(typ, id, pos)
	return id
}

// graph builds the control-flow graph of body, with the directives in it
// turned into statements.
func (f *fn) graph(body *ast.BlockStmt) *graph {
	if g := f.graphs[body]; g != nil {
		return g
	}
	g := &graph{
		site: map[string]int{}, conds: map[ast.Expr]bool{},
		switchTag: map[ast.Expr]*ast.SwitchStmt{}, switchCase: map[ast.Expr]*ast.SwitchStmt{},
		typeSwitchAssign: map[*ast.AssignStmt]*ast.TypeSwitchStmt{}, typeSwitchCase: map[*ast.CaseClause]*ast.TypeSwitchStmt{},
		selectComm: map[ast.Stmt]*ast.CommClause{}, rangeFunc: map[*ast.RangeStmt]bool{}, inRangeFunc: map[*ast.ReturnStmt]*ast.RangeStmt{},
		skip: map[ast.Node]bool{}, marks: map[ast.Node]directive{},
	}
	var undo []func()
	var ds []directive
	for _, d := range f.body {
		if d.pos > body.Lbrace && d.pos < body.Rbrace {
			ds = append(ds, d)
		}
	}
	slices.SortFunc(ds, func(a, b directive) int { return int(a.pos - b.pos) })
	insert := func(list *[]ast.Stmt, from, to token.Pos) {
		var out []ast.Stmt
		old := *list
		i := 0
		put := func(limit token.Pos) {
			for ; i < len(ds) && ds[i].pos < limit; i++ {
				if ds[i].pos > from {
					m := &ast.EmptyStmt{Semicolon: ds[i].pos}
					g.marks[m] = ds[i]
					if !f.probe {
						f.used[ds[i].pos] = true
					}
					out = append(out, m)
				}
			}
		}
		for _, s := range old {
			put(s.Pos())
			for i < len(ds) && ds[i].pos < s.End() {
				i++ // belongs to a nested block
			}
			out = append(out, s)
		}
		put(to)
		if len(out) != len(old) {
			*list = out
			undo = append(undo, func() { *list = old })
		}
	}
	clauses := func(b *ast.BlockStmt) {
		for i, s := range b.List {
			end := b.Rbrace
			if i+1 < len(b.List) {
				end = b.List[i+1].Pos()
			}
			switch s := s.(type) {
			case *ast.CaseClause:
				insert(&s.Body, s.Colon, end)
			case *ast.CommClause:
				insert(&s.Body, s.Colon, end)
			}
		}
	}
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.SwitchStmt:
			clauses(n.Body)
			if n.Tag == nil {
				for _, cc := range n.Body.List {
					for _, e := range cc.(*ast.CaseClause).List {
						g.conds[e] = true
					}
				}
			} else {
				g.switchTag[n.Tag] = n
				for _, cc := range n.Body.List {
					for _, e := range cc.(*ast.CaseClause).List {
						g.switchCase[e] = n
					}
				}
			}
		case *ast.TypeSwitchStmt:
			clauses(n.Body)
			if as, ok := n.Assign.(*ast.AssignStmt); ok {
				g.typeSwitchAssign[as] = n
				for _, cc := range n.Body.List {
					g.typeSwitchCase[cc.(*ast.CaseClause)] = n
				}
			}
		case *ast.SelectStmt:
			clauses(n.Body)
			for _, cc := range n.Body.List {
				clause := cc.(*ast.CommClause)
				if clause.Comm == nil {
					continue
				}
				g.selectComm[clause.Comm] = clause
				if as, ok := clause.Comm.(*ast.AssignStmt); ok {
					g.skip[as.Lhs[0]] = true
				}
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
			if !isClauses {
				insert(&n.List, n.Lbrace, n.Rbrace)
			}
		case *ast.IfStmt:
			g.conds[n.Cond] = true
		case *ast.ForStmt:
			if n.Cond != nil {
				g.conds[n.Cond] = true
			}
		case *ast.RangeStmt:
			g.skip[n.X] = true
			if n.Key != nil {
				g.skip[n.Key] = true
			}
			if n.Value != nil {
				g.skip[n.Value] = true
			}
			if typ := f.info.TypeOf(n.X); typ != nil {
				switch typ.Underlying().(type) {
				case *types.Signature, *types.Interface:
					g.rangeFunc[n] = true
					ast.Inspect(n.Body, func(m ast.Node) bool {
						if _, ok := m.(*ast.FuncLit); ok {
							return false
						}
						if ret, ok := m.(*ast.ReturnStmt); ok {
							g.inRangeFunc[ret] = n
						}
						return true
					})
				}
			}
		}
		return true
	})
	// Evaluate a range operand through its statement's own mark.
	g.CFG = cfg.New(body, func(call *ast.CallExpr) bool { return !f.neverReturns(call) })
	for _, u := range undo {
		u()
	}
	n := len(g.Blocks)
	g.reach = make([][]bool, n)
	for i := range g.reach {
		g.reach[i] = make([]bool, n)
		work := slices.Clone(g.Blocks[i].Succs)
		for len(work) > 0 {
			b := work[len(work)-1]
			work = work[:len(work)-1]
			if !g.reach[i][b.Index] {
				g.reach[i][b.Index] = true
				work = append(work, b.Succs...)
			}
		}
	}
	preds := make([][]int, n)
	for _, b := range g.Blocks {
		for _, s := range b.Succs {
			preds[s.Index] = append(preds[s.Index], int(b.Index))
		}
	}
	g.exitingSub = map[int][]*cfg.Block{}
	for _, b := range g.Blocks {
		if len(b.Nodes) == 0 || len(b.Succs) != 2 {
			continue
		}
		e, ok := b.Nodes[len(b.Nodes)-1].(ast.Expr)
		if !ok || !g.conds[e] || !isDisjCond(e) {
			continue
		}
		head := int(b.Succs[0].Index)
		if len(preds[head]) != 1 || preds[head][0] != int(b.Index) {
			continue
		}
		subSet := map[int]bool{head: true}
		for u := range n {
			if g.reach[head][u] {
				subSet[u] = true
			}
		}
		if len(subSet) > 8 || subSet[int(b.Index)] || subSet[int(b.Succs[1].Index)] {
			continue
		}
		valid := true
		for u := range subSet {
			if g.reach[u][u] {
				valid = false
				break
			}
			if u != head {
				for _, p := range preds[u] {
					if !subSet[p] {
						valid = false
						break
					}
				}
			}
			if !valid {
				break
			}
		}
		if !valid {
			continue
		}
		inDeg := map[int]int{}
		for u := range subSet {
			if u == head {
				inDeg[u] = 0
			} else {
				inDeg[u] = len(preds[u])
			}
		}
		q := []int{head}
		var order []*cfg.Block
		for len(q) > 0 {
			u := q[0]
			q = q[1:]
			order = append(order, g.Blocks[u])
			for _, s := range g.Blocks[u].Succs {
				si := int(s.Index)
				inDeg[si]--
				if inDeg[si] == 0 {
					q = append(q, si)
				}
			}
		}
		if len(order) == len(subSet) {
			g.exitingSub[int(b.Index)] = order
		}
	}
	f.graphs[body] = g
	return g
}

// neverReturns recognizes panic, and functions that say they never return. A
// panic or goexit is checked as an exit when it is evaluated. Process death
// isn't one.
func (f *fn) neverReturns(call *ast.CallExpr) bool {
	switch obj := typeutil.Callee(f.info, call).(type) {
	case *types.Builtin:
		return obj.Name() == "panic"
	case *types.Func:
		ct := f.checker.contract(obj)
		return ct.has("noreturn") || ct.has("goexit")
	}
	if id, ok := ast.Unparen(call.Fun).(*ast.Ident); ok {
		if v, ok := f.info.Uses[id].(*types.Var); ok {
			if i := f.paramIndex(v); i >= 0 {
				ct := f.contract.fn(i)
				return ct.has("noreturn") || ct.has("goexit")
			}
		}
	}
	return false
}

func (f *fn) frame() *frame { return f.frames[len(f.frames)-1] }

func (f *fn) loopHeaderStmt(b *cfg.Block) ast.Stmt {
	if len(f.loopInvs) == 0 || b == nil || b.Stmt == nil {
		return nil
	}
	switch s := b.Stmt.(type) {
	case *ast.ForStmt:
		if (s.Cond != nil && b.Kind == cfg.KindForLoop || s.Cond == nil && b.Kind == cfg.KindForBody) && len(f.loopInvs[s]) > 0 {
			return s
		}
	case *ast.RangeStmt:
		if b.Kind == cfg.KindRangeLoop && len(f.loopInvs[s]) > 0 {
			return s
		}
	}
	return nil
}

func isLoopBackEdge(g *graph, lp ast.Stmt, head, from int) bool {
	pb := g.Blocks[from]
	if pb.Stmt == lp && pb.Kind == cfg.KindForPost {
		return true
	}
	var body *ast.BlockStmt
	switch s := lp.(type) {
	case *ast.ForStmt:
		body = s.Body
	case *ast.RangeStmt:
		body = s.Body
	}
	if body != nil {
		if pb.Stmt != nil && pb.Stmt.Pos() >= body.Lbrace && pb.Stmt.End() <= body.Rbrace {
			return true
		}
		if len(pb.Nodes) > 0 {
			p := pb.Nodes[len(pb.Nodes)-1].Pos()
			if p >= body.Lbrace && p <= body.Rbrace {
				return true
			}
		}
		return false
	}
	return g.reach[head][from]
}

func (f *fn) compileLoopInv(lp ast.Stmt, d directive) (Invariant, bool) {
	fail := func(format string, args ...any) {
		if f.reporting && !f.loopInvReported[d.pos] {
			f.loopInvReported[d.pos] = true
			f.report(d.pos, format, args...)
		}
	}
	if strings.TrimSpace(d.text) == "" {
		fail("invariant needs something after it")
		return Invariant{}, false
	}
	scopePos := lp.Pos()
	if fs, ok := lp.(*ast.ForStmt); ok && fs.Body != nil {
		scopePos = fs.Body.Lbrace
	}
	k := f.compiler(scopePos)
	text := d.text
	var cond []Atom
	if body, condText, ok := splitKeyword(text, "if", true); ok {
		as, err := k.asserts(condText)
		if err != nil {
			fail("invariant: %v", err)
			return Invariant{}, false
		}
		for _, a := range as {
			if len(a.Cmp) != 1 {
				fail("invariant: conditions are comparisons joined by &&")
				return Invariant{}, false
			}
			cond = append(cond, a.Cmp[0])
		}
		slices.SortFunc(cond, cmpAtom)
		text = body
	}
	as, err := k.asserts(text)
	if err != nil {
		fail("invariant: %v", err)
		return Invariant{}, false
	}
	bad := false
	for _, a := range as {
		if len(a.Or) > 0 {
			fail("an invariant can't offer a choice")
			bad = true
		}
		if a.Token != "" && f.kind(a.Token) != Fact {
			fail("an invariant can only hold facts and comparisons, not the %s %s", f.kind(a.Token), f.show(a))
			bad = true
		}
	}
	if bad {
		return Invariant{}, false
	}
	return Invariant{A: as, If: cond}, true
}

func (f *fn) checkLoopInvs(lp ast.Stmt, s *state, backEdge bool) {
	if s == nil || s.dead() {
		return
	}
	saved := f.st
	f.st = s.clone()
	where := "on loop entry"
	if backEdge {
		where = "after loop iteration"
	}
	for _, d := range f.loopInvs[lp] {
		inv, ok := f.compileLoopInv(lp, d)
		if !ok {
			continue
		}
		f.checkBoundInvariants([]Invariant{inv}, nil, d.pos, "loop invariant "+where, "")
	}
	f.st = saved
}

func (f *fn) assumeLoopInvs(lp ast.Stmt, out *state) {
	if out == nil || out.dead() {
		return
	}
	saved := f.st
	f.st = out
	for _, d := range f.loopInvs[lp] {
		inv, ok := f.compileLoopInv(lp, d)
		if !ok {
			continue
		}
		trial := out.clone()
		f.st = trial
		f.giveBoundInvariants([]Invariant{inv}, nil, nil, d.pos)
		if !trial.dead() {
			*out = *trial
		}
		f.st = out
	}
	f.st = saved
}

// run executes g from entry until nothing changes, then once more to report.
func (f *fn) run(g *graph, entry *state) {
	type edge struct{ from, i int }
	outs := map[edge]*state{}
	preds := make([][]edge, len(g.Blocks))
	for _, b := range g.Blocks {
		for i, s := range b.Succs {
			preds[s.Index] = append(preds[s.Index], edge{int(b.Index), i})
		}
	}
	prev := make([]*state, len(g.Blocks))
	in := func(b int, report bool) *state {
		type incoming struct {
			s        *state
			backEdge bool
		}
		var ss []*state
		var incomings []incoming
		lp := f.loopHeaderStmt(g.Blocks[b])
		if b == 0 {
			ss = append(ss, entry)
			incomings = append(incomings, incoming{s: entry, backEdge: false})
		}
		for _, e := range preds[b] {
			if s := outs[e]; s != nil {
				ss = append(ss, s)
				incomings = append(incomings, incoming{s: s, backEdge: lp != nil && isLoopBackEdge(g, lp, b, e.from)})
			}
		}
		if len(ss) == 0 {
			return nil
		}
		if lp != nil && report {
			for _, inc := range incomings {
				f.checkLoopInvs(lp, inc.s, inc.backEdge)
			}
		}
		var out *state
		if len(ss) == 1 && (b != 0 && len(preds[b]) == 1 || !g.reach[b][b]) {
			out = ss[0].clone()
		} else {
			j := joiner{c: f.checker, at: fmt.Sprintf("%d_%d", g.Blocks[0].Stmt.Pos(), b), loop: g.reach[b][b], prev: prev[b], derive: f.deriveInState}
			j.kill = func(id string) bool {
				s, ok := g.site[id]
				return ok && g.reach[b][s]
			}
			j.lost = func(s *state, t tok) {
				if report {
					f.st = s
					pos := f.node.Pos()
					if s := g.Blocks[b].Stmt; s != nil {
						pos = s.Pos()
					}
					f.report(pos, "%s is still held when its value goes out of reach here", f.tokStr(t))
				}
			}
			out = j.join(ss)
			for v, t := range out.env {
				f.recordKind(t, v.Type())
				addTypeBounds(out, t, v.Type())
			}
			for _, id := range out.allIDs() {
				if strings.HasPrefix(id, idOpen+"φ"+j.at+".") {
					g.site[id] = b
				}
			}
		}
		if lp != nil {
			f.assumeLoopInvs(lp, out)
		}
		return out
	}

	reporting := f.reporting
	f.reporting = false
	seen := make([]string, len(g.Blocks))
	visits := make([]int, len(g.Blocks))
	budget := 500 + 20*len(g.Blocks)
	work := []int{0}
	queued := map[int]bool{0: true}
	for len(work) > 0 {
		slices.Sort(work)
		b := work[0]
		work = work[1:]
		queued[b] = false
		s := in(b, false)
		if s == nil {
			continue
		}
		k := s.key() + "."
		if seen[b] == k {
			continue
		}
		seen[b] = k
		if g.reach[b][b] {
			prev[b] = s.clone()
		}
		if visits[b]++; visits[b] > 60 || budget == 0 {
			f.tooBig = true
			break
		}
		budget--
		f.st = s
		for i, o := range f.block(g, g.Blocks[b]) {
			if f.panicked {
				f.reporting = reporting
				return
			}
			outs[edge{b, i}] = o
			if t := int(g.Blocks[b].Succs[i].Index); o != nil && !queued[t] {
				queued[t] = true
				work = append(work, t)
			}
		}
		if f.panicked {
			f.reporting = reporting
			return
		}
	}
	f.reporting = reporting
	if f.tooBig {
		f.st = entry
		f.report(f.node.Pos(), "%s is too complicated for the analysis to settle", f.name)
		return
	}
	f.frame().exits = nil
	for _, b := range g.Blocks {
		if f.panicked {
			return
		}
		if s := in(int(b.Index), true); s != nil {
			f.st = s
			f.block(g, b)
		}
	}
}

func (f *fn) runSubgraph(g *graph, sub []*cfg.Block, entry *state) {
	type edge struct{ from, i int }
	outs := map[edge]*state{}
	head := int(sub[0].Index)
	preds := map[int][]edge{}
	for _, b := range sub {
		for i, s := range b.Succs {
			preds[int(s.Index)] = append(preds[int(s.Index)], edge{int(b.Index), i})
		}
	}
	for _, b := range sub {
		if f.panicked {
			return
		}
		idx := int(b.Index)
		var ss []*state
		if idx == head {
			ss = append(ss, entry.clone())
		} else {
			for _, e := range preds[idx] {
				if s := outs[e]; s != nil {
					ss = append(ss, s)
				}
			}
		}
		if len(ss) == 0 {
			continue
		}
		if len(ss) == 1 {
			f.st = ss[0].clone()
		} else {
			j := joiner{c: f.checker, at: fmt.Sprintf("%d_%d", g.Blocks[0].Stmt.Pos(), idx), derive: f.deriveInState}
			j.kill = func(string) bool { return false }
			j.lost = func(s *state, t tok) {
				if f.reporting {
					f.st = s
					pos := f.node.Pos()
					if st := b.Stmt; st != nil {
						pos = st.Pos()
					}
					f.report(pos, "%s is still held when its value goes out of reach here", f.tokStr(t))
				}
			}
			f.st = j.join(ss)
			for v, t := range f.st.env {
				f.recordKind(t, v.Type())
				addTypeBounds(f.st, t, v.Type())
			}
		}
		for i, o := range f.block(g, b) {
			outs[edge{idx, i}] = o
		}
	}
}

func (f *fn) block(g *graph, b *cfg.Block) []*state {
	if f.panicked {
		return nil
	}
	f.frame().block = int(b.Index)
	if b.Kind == cfg.KindRangeDone {
		if r, ok := b.Stmt.(*ast.RangeStmt); ok {
			if iv := f.rangeIdxVars[r]; iv != nil {
				delete(f.st.env, iv)
			}
			if g.rangeFunc[r] {
				f.mayPanic(r.X.Pos(), "ranging over a function")
				if f.holdsAny() {
					f.report(r.Pos(), "ranging over a function isn't supported while permits are held")
				}
			}
		}
	}
	if cc, ok := b.Stmt.(*ast.CommClause); ok && b.Kind == cfg.KindSelectCaseBody && cc.Comm != nil {
		f.selectCase(cc.Comm)
	}
	if cc, ok := b.Stmt.(*ast.CaseClause); ok && b.Kind == cfg.KindSwitchCaseBody {
		if v, ok := f.info.Implicits[cc].(*types.Var); ok {
			if !isPtr(v.Type()) {
				if nc := f.hasNoCopy(v.Type()); nc != nil {
					f.report(cc.Pos(), "a %s must never be copied", f.checker.str(nc))
				}
				f.copiedDefs(cc.Pos(), v.Type())
				f.copiedConfined(cc.Pos(), v.Type())
			}
			if ts := g.typeSwitchCase[cc]; ts != nil {
				if x := f.st.env[f.typeSwitchVars[ts]]; x != "" && typeContainsConfineable(v.Type()) {
					if !f.clean(v) {
						f.checkTetherEscape("storing into "+v.Name(), x, cc.Pos())
					} else {
						_, isFresh := f.st.freshOf(x)
						if len(f.st.tethersOf(x)) > 0 || isFresh {
							nt := f.fresh(cc.Pos(), 0, v.Name())
							f.recordKind(nt, v.Type())
							f.st.env[v] = nt
							f.propagateTethers(nt, x)
							f.propagateFresh(nt, x)
						}
					}
				}
			}
		}
	}
	for i, n := range b.Nodes {
		if f.panicked {
			return nil
		}
		if d, ok := g.marks[n]; ok {
			f.directive(d)
			continue
		}
		if g.skip[n] {
			if e, ok := n.(ast.Expr); ok {
				f.rangeOperand(e, b)
			}
			continue
		}
		if st, ok := n.(ast.Stmt); ok && g.selectComm[st] != nil {
			f.selectPrep(st)
			continue
		}
		if e, ok := n.(ast.Expr); ok {
			if i == len(b.Nodes)-1 && g.conds[e] && len(b.Succs) == 2 {
				if sub := g.exitingSub[int(b.Index)]; len(sub) > 0 {
					ys, no := f.condDisj(e)
					var live []*state
					for _, y := range ys {
						if !y.dead() {
							live = append(live, y)
						}
					}
					if len(live) <= 4 {
						savedBlock := f.frame().block
						for _, y := range live {
							f.runSubgraph(g, sub, y)
							if f.panicked {
								f.frame().block = savedBlock
								return nil
							}
						}
						f.frame().block = savedBlock
						return []*state{nil, no}
					}
					return []*state{f.merge(e, live...), no}
				}
				t, e := f.cond(e)
				return []*state{t, e}
			}
			if sw := g.switchCase[e]; sw != nil && i == len(b.Nodes)-1 && len(b.Succs) == 2 {
				v := f.expr(e)
				f.comparePanics(sw.Tag, e)
				tag := f.st.env[f.switchVars[sw]]
				if tag != "" && v != "" && f.simple(sw.Tag, e) {
					t, fl := f.split(eq(tag, v))
					return []*state{t, fl}
				}
				return []*state{f.st.clone(), f.st.clone()}
			}
			if sw := g.switchTag[e]; sw != nil {
				t := f.named(f.expr(e), e, 0)
				v := f.switchVars[sw]
				if v == nil {
					v = types.NewVar(sw.Pos(), f.pkg, "‹switch›", f.info.TypeOf(e))
					f.switchVars[sw] = v
				}
				f.st.env[v] = t
				continue
			}
			f.expr(e)
			f.comparePanics(e, nil)
			continue
		}
		f.stmt(n)
	}
	out := make([]*state, len(b.Succs))
	for i := range out {
		out[i] = f.st
	}
	if b.Kind == cfg.KindRangeLoop && len(out) == 2 {
		r := b.Stmt.(*ast.RangeStmt)
		done := f.st.clone()
		f.rangeStep(r)
		body := f.st
		f.st = done
		f.rangeDone(r)
		f.st = body
		out[0], out[1] = body, done
	}
	return out
}

// rangeOperand evaluates X of a range statement and remembers its value.
func (f *fn) rangeOperand(e ast.Expr, b *cfg.Block) {
	for _, s := range b.Succs {
		r, ok := s.Stmt.(*ast.RangeStmt)
		if !ok || s.Kind != cfg.KindRangeLoop || r.X != e {
			continue
		}
		t := f.named(f.expr(e), e, 0)
		v := f.rangeVars[r]
		if v == nil {
			v = types.NewVar(r.Pos(), f.pkg, "‹range›", f.info.TypeOf(e))
			f.rangeVars[r] = v
		}
		f.st.env[v] = t
		if typ := f.info.TypeOf(r.X); typ != nil {
			if _, isMap := typ.Underlying().(*types.Map); isMap {
				f.checkTetherAccess(r.X, t, r.Pos(), false)
			}
			var idxTyp types.Type
			switch u := typ.Underlying().(type) {
			case *types.Slice, *types.Array:
				idxTyp = types.Typ[types.Int]
			case *types.Basic:
				if u.Info()&types.IsInteger != 0 {
					idxTyp = typ
				} else if u.Info()&types.IsString != 0 {
					idxTyp = types.Typ[types.Int]
				}
			}
			if idxTyp != nil {
				iv := f.rangeIdxVars[r]
				if iv == nil {
					iv = types.NewVar(r.Pos()+1, f.pkg, "‹rangei›", idxTyp)
					f.rangeIdxVars[r] = iv
				}
				f.st.env[iv] = zero
			}
		}
	}
}

func (f *fn) rangeDone(s *ast.RangeStmt) {
	iv := f.rangeIdxVars[s]
	if iv == nil {
		return
	}
	idx := f.st.env[iv]
	if idx == "" {
		return
	}
	x := f.st.env[f.rangeVars[s]]
	typ := f.info.TypeOf(s.X)
	if typ == nil {
		return
	}
	switch t := typ.Underlying().(type) {
	case *types.Slice:
		if x != "" {
			f.learn(eq(idx, "len("+x+")"))
		}
	case *types.Array:
		n := constTerm(constant.MakeInt64(t.Len()))
		f.learn(eq(idx, n))
		if x != "" {
			f.learn(eq(idx, "len("+x+")"))
		}
	case *types.Basic:
		if t.Info()&types.IsInteger != 0 && x != "" {
			f.learn(le(x, idx, 0))
		}
	}
}

func (f *fn) rangeStep(s *ast.RangeStmt) {
	x := f.st.env[f.rangeVars[s]]
	typ := f.info.TypeOf(s.X)
	var key, value term
	stepIdx := func(n term, isKey bool) {
		iv := f.rangeIdxVars[s]
		idx := term("")
		if iv != nil {
			idx = f.st.env[iv]
		}
		if idx == "" {
			idx = f.fresh(s.Pos(), 1, "")
			if iv != nil {
				f.recordKind(idx, iv.Type())
			}
		}
		f.learn(le(zero, idx, 0))
		if n != "" {
			f.learn(le(idx, n, -1))
		}
		if isKey {
			key = idx
		} else {
			key = f.fresh(s.Pos(), 4, "")
			f.recordKind(key, types.Typ[types.Int])
			f.learn(le(idx, key, 0))
			if n != "" {
				f.learn(le(key, n, -1))
			}
		}
		if iv != nil {
			if n != "" {
				next := f.fresh(s.Pos(), 2, "")
				f.recordKind(next, iv.Type())
				f.learn(le(next, idx, 1))
				f.learn(le(idx, next, -1))
				f.learn(le(next, n, 0))
				f.st.env[iv] = next
			} else {
				delete(f.st.env, iv)
			}
		}
	}
	var srcKeyTyp, srcValTyp types.Type
	switch t := typ.Underlying().(type) {
	case *types.Slice:
		srcKeyTyp, srcValTyp = types.Typ[types.Int], t.Elem()
		if s.Value != nil && !isBlank(s.Value) {
			f.checkTetherAccess(s.X, x, s.Pos(), false)
		}
		if x != "" {
			stepIdx("len("+x+")", true)
		}
		if s.Value != nil && !isBlank(s.Value) && (f.hasElemInvariants(typ) || len(f.structInvariants[typeKey(t.Elem())]) > 0) {
			value = f.fresh(s.Pos(), 3, "")
			f.recordKind(value, t.Elem())
			f.learnTypeBounds(value, t.Elem())
			f.learnPureDefs(t.Elem(), value, s.Pos())
			f.giveElemInvariants(typeKey(typ), value, s.Pos())
			f.giveStructInvariants(t.Elem(), value, s.Pos())
		}
	case *types.Array:
		srcKeyTyp, srcValTyp = types.Typ[types.Int], t.Elem()
		n := constTerm(constant.MakeInt64(t.Len()))
		stepIdx(n, true)
		if x != "" && key != "" {
			f.learn(le(key, "len("+x+")", -1))
		}
		hasTeth := len(f.st.tethersOf(x)) > 0 && typeContainsConfineable(t.Elem())
		if s.Value != nil && !isBlank(s.Value) && (hasTeth || len(f.structInvariants[typeKey(t.Elem())]) > 0) {
			value = f.fresh(s.Pos(), 3, "")
			f.recordKind(value, t.Elem())
			f.learnTypeBounds(value, t.Elem())
			f.learnPureDefs(t.Elem(), value, s.Pos())
			f.giveStructInvariants(t.Elem(), value, s.Pos())
			if hasTeth {
				f.propagateTethers(value, x)
			}
		}
	case *types.Map:
		f.checkTetherAccess(s.X, x, s.Pos(), false)
		srcKeyTyp, srcValTyp = t.Key(), t.Elem()
		needMap := f.hasMapInvariants(typ)
		if needMap || (s.Key != nil && !isBlank(s.Key) && len(f.structInvariants[typeKey(t.Key())]) > 0) {
			key = f.fresh(s.Pos(), 1, "")
			f.recordKind(key, t.Key())
			f.learnTypeBounds(key, t.Key())
			f.learnPureDefs(t.Key(), key, s.Pos())
			f.giveStructInvariants(t.Key(), key, s.Pos())
		}
		if needMap || (s.Value != nil && !isBlank(s.Value) && len(f.structInvariants[typeKey(t.Elem())]) > 0) {
			value = f.fresh(s.Pos(), 3, "")
			f.recordKind(value, t.Elem())
			f.learnTypeBounds(value, t.Elem())
			f.learnPureDefs(t.Elem(), value, s.Pos())
			f.giveStructInvariants(t.Elem(), value, s.Pos())
		}
		if needMap {
			f.giveMapInvariants(typeKey(typ), key, value, nil, s.Pos())
		}
	case *types.Basic:
		if t.Info()&types.IsInteger != 0 {
			srcKeyTyp = typ
			stepIdx(x, true)
		} else if x != "" {
			srcKeyTyp, srcValTyp = types.Typ[types.Int], types.Typ[types.Rune]
			stepIdx("len("+x+")", false)
		}
	case *types.Pointer:
		if arr, ok := under(t.Elem()).(*types.Array); ok {
			srcKeyTyp, srcValTyp = types.Typ[types.Int], arr.Elem()
		}
		if s.Value != nil {
			f.checkTetherAccess(s.X, x, s.Pos(), false)
			f.mayPanic(s.X.Pos(), "ranging over an array pointer that may be nil")
		}
	case *types.Chan:
		srcKeyTyp = t.Elem()
		key = f.fresh(s.Pos(), 1, "")
		f.receive(typ, x, key, "true", s.Pos())
	case *types.Signature, *types.Interface:
		f.mayPanic(s.X.Pos(), "ranging over a function")
		if f.holdsAny() {
			f.report(s.Pos(), "ranging over a function isn't supported while permits are held")
		}
	}
	if s.Key != nil {
		if !isBlank(s.Key) && srcKeyTyp != nil {
			key = f.coerceType(key, s.Key.Pos(), 0, srcKeyTyp, f.info.TypeOf(s.Key), nil)
		}
		f.assign(s.Key, key, nil, s.Key.Pos())
	}
	if s.Value != nil {
		valCopyTyp := srcValTyp
		if valCopyTyp == nil {
			valCopyTyp = f.info.TypeOf(s.Value)
		}
		if nc := f.hasNoCopy(valCopyTyp); nc != nil {
			f.report(s.Value.Pos(), "a %s must never be copied", f.checker.str(nc))
		}
		f.copiedDefs(s.Value.Pos(), valCopyTyp)
		f.copiedConfined(s.Value.Pos(), valCopyTyp)
		if !isBlank(s.Value) && srcValTyp != nil {
			value = f.coerceType(value, s.Value.Pos(), 1, srcValTyp, f.info.TypeOf(s.Value), nil)
		}
		f.assign(s.Value, value, nil, s.Value.Pos())
	}
}

func (f *fn) holdsAny() bool {
	for t := range f.st.toks {
		if f.kind(t.name) != Fact {
			return true
		}
	}
	return false
}

func (f *fn) stmt(n ast.Node) {
	switch n := n.(type) {
	case *ast.ExprStmt:
		if ta, ok := ast.Unparen(n.X).(*ast.TypeAssertExpr); ok && ta.Type == nil {
			f.expr(ta.X)
			return
		}
		if u, ok := ast.Unparen(n.X).(*ast.UnaryExpr); ok && u.Op == token.ARROW {
			f.recvUnary(u, f.expr(u.X), true)
			return
		}
		f.multi(n.X)

	case *ast.AssignStmt:
		if len(n.Rhs) == 1 {
			if ta, ok := ast.Unparen(n.Rhs[0]).(*ast.TypeAssertExpr); ok && ta.Type == nil {
				x := f.expr(ta.X)
				if ts := f.frame().g.typeSwitchAssign[n]; ts != nil && x != "" {
					v := f.typeSwitchVars[ts]
					if v == nil {
						v = types.NewVar(ts.Pos(), f.pkg, "‹tsw›", f.info.TypeOf(ta.X))
						f.typeSwitchVars[ts] = v
					}
					f.st.env[v] = x
				}
				return
			}
		}
		if n.Tok != token.ASSIGN && n.Tok != token.DEFINE {
			op := token.Token(int(n.Tok) + int(token.ADD) - int(token.ADD_ASSIGN))
			f.compoundAssign(n.Lhs[0], op, n.Rhs[0], n.Pos(), n.TokPos)
			return
		}
		f.assignAll(n.Lhs, n.Rhs, n.Pos())
		if n.Tok == token.DEFINE {
			for _, l := range n.Lhs {
				f.declare(l, false)
			}
		}

	case *ast.ValueSpec:
		lhs := make([]ast.Expr, len(n.Names))
		for i, id := range n.Names {
			lhs[i] = id
		}
		if len(n.Values) == 0 {
			for _, id := range n.Names {
				if v, ok := f.info.Defs[id].(*types.Var); ok {
					zv := f.zeroValue(v)
					if len(f.varInvariants[v]) > 0 && !f.checkVarInvariants(v, zv, id.Pos()) {
						zv = f.fresh(id.Pos(), 0, id.Name)
					} else if f.zeroUnsafeInv[typeKey(v.Type())] {
						zv = f.fresh(id.Pos(), 1, id.Name)
					}
					if f.clean(v) {
						delete(f.st.env, v)
						f.st.env[v] = zv
					}
				}
			}
		} else {
			f.assignAll(lhs, n.Values, n.Pos())
		}
		for _, id := range n.Names {
			f.declare(id, len(n.Values) == 0)
		}

	case *ast.IncDecStmt:
		op := token.ADD
		if n.Tok == token.DEC {
			op = token.SUB
		}
		f.compoundAssign(n.X, op, nil, n.Pos(), n.TokPos)

	case *ast.SendStmt:
		ch := f.expr(n.Chan)
		ct := f.info.TypeOf(n.Chan)
		v := f.named(f.coerce(f.expr(n.Value), n.Value, elemOf(ct)), n.Value, 0)
		f.checkTetherEscape("sending "+src(n.Value)+" on "+src(n.Chan), v, n.Pos())
		if op := f.op(ct, "send"); op != nil {
			b := binding{{valuePH, v}, {chanPH, f.named(ch, n.Chan, 1)}}
			for _, cl := range op.Clauses {
				for _, a := range cl.A {
					f.take(b.assert(a), n.Pos(), "sending on "+src(n.Chan)+" requires")
				}
			}
		}
		if !f.chanNeverClosed(n.Chan) {
			f.mayPanic(n.Pos(), "sending on a channel that may be closed")
		}

	case *ast.DeferStmt:
		f.deferCall(n.Call)
	case *ast.GoStmt:
		f.goCall(n.Call)
	case *ast.TypeSwitchStmt:
	case *ast.ReturnStmt:
		if r := f.frame().g.inRangeFunc[n]; r != nil {
			f.mayPanic(r.X.Pos(), "ranging over a function")
			if f.holdsAny() {
				f.report(r.Pos(), "ranging over a function isn't supported while permits are held")
			}
		}
		f.ret(n)
	case *ast.EmptyStmt:
	default:
		f.report(n.Pos(), "unsupported statement %T", n)
	}
}

func elemOf(t types.Type) types.Type {
	if c, ok := under(t).(*types.Chan); ok {
		return c.Elem()
	}
	return nil
}

func src(e ast.Expr) string {
	s := types.ExprString(e)
	if len(s) > 40 {
		s = s[:37] + "..."
	}
	return s
}

func isBlank(e ast.Expr) bool {
	id, ok := ast.Unparen(e).(*ast.Ident)
	return ok && id.Name == "_"
}

func (f *fn) selectVar(st ast.Stmt) [2]*types.Var {
	vs := f.selectVars[st]
	if vs[0] == nil {
		var chTyp, valTyp types.Type
		switch s := st.(type) {
		case *ast.SendStmt:
			chTyp = f.info.TypeOf(s.Chan)
			valTyp = elemOf(chTyp)
		case *ast.AssignStmt:
			if len(s.Rhs) == 1 {
				if u, ok := ast.Unparen(s.Rhs[0]).(*ast.UnaryExpr); ok && u.Op == token.ARROW {
					chTyp = f.info.TypeOf(u.X)
					valTyp = elemOf(chTyp)
				}
			}
		case *ast.ExprStmt:
			if u, ok := ast.Unparen(s.X).(*ast.UnaryExpr); ok && u.Op == token.ARROW {
				chTyp = f.info.TypeOf(u.X)
				valTyp = elemOf(chTyp)
			}
		}
		vs[0] = types.NewVar(st.Pos(), f.pkg, "‹selch›", chTyp)
		vs[1] = types.NewVar(st.Pos()+1, f.pkg, "‹selval›", valTyp)
		f.selectVars[st] = vs
	}
	return vs
}

func (f *fn) selectPrep(st ast.Stmt) {
	vs := f.selectVar(st)
	switch s := st.(type) {
	case *ast.SendStmt:
		ch := f.named(f.expr(s.Chan), s.Chan, 1)
		ct := f.info.TypeOf(s.Chan)
		v := f.named(f.coerce(f.expr(s.Value), s.Value, elemOf(ct)), s.Value, 0)
		f.st.env[vs[0]] = ch
		f.st.env[vs[1]] = v
	case *ast.AssignStmt:
		if len(s.Rhs) == 1 {
			if u, ok := ast.Unparen(s.Rhs[0]).(*ast.UnaryExpr); ok && u.Op == token.ARROW {
				ch := f.named(f.expr(u.X), u.X, 1)
				f.st.env[vs[0]] = ch
			}
		}
	case *ast.ExprStmt:
		if u, ok := ast.Unparen(s.X).(*ast.UnaryExpr); ok && u.Op == token.ARROW {
			ch := f.named(f.expr(u.X), u.X, 1)
			f.st.env[vs[0]] = ch
		}
	}
}

func (f *fn) selectCase(st ast.Stmt) {
	vs := f.selectVar(st)
	switch s := st.(type) {
	case *ast.SendStmt:
		ch := f.st.env[vs[0]]
		v := f.st.env[vs[1]]
		ct := f.info.TypeOf(s.Chan)
		f.checkTetherEscape("sending "+src(s.Value)+" on "+src(s.Chan), v, s.Pos())
		if op := f.op(ct, "send"); op != nil {
			b := binding{{valuePH, v}, {chanPH, ch}}
			for _, cl := range op.Clauses {
				for _, a := range cl.A {
					f.take(b.assert(a), s.Pos(), "sending on "+src(s.Chan)+" requires")
				}
			}
		}
		if !f.chanNeverClosed(s.Chan) {
			f.mayPanic(s.Pos(), "sending on a channel that may be closed")
		}
	case *ast.AssignStmt:
		if len(s.Rhs) == 1 {
			if u, ok := ast.Unparen(s.Rhs[0]).(*ast.UnaryExpr); ok && u.Op == token.ARROW {
				ch := f.st.env[vs[0]]
				ct := f.info.TypeOf(u.X)
				if len(s.Lhs) == 2 {
					if !isBlank(s.Lhs[0]) && !f.chanNeverClosed(u.X) {
						f.madeZero(elemOf(ct), u.Pos())
					}
					v, okTerm := f.fresh(u.Pos(), 0, src(u)), f.fresh(u.Pos(), 1, "ok")
					f.learnContextDone(ch)
					f.receive(ct, ch, v, okTerm, u.Pos())
					vals := []term{v, okTerm}
					if !isBlank(s.Lhs[0]) {
						vals[0] = f.coerceType(vals[0], u.Pos(), 0, elemOf(ct), f.info.TypeOf(s.Lhs[0]), nil)
					}
					if !isBlank(s.Lhs[1]) {
						vals[1] = f.coerceType(vals[1], u.Pos(), 1, types.Typ[types.Bool], f.info.TypeOf(s.Lhs[1]), nil)
					}
					for i, l := range s.Lhs {
						f.assign(l, vals[i], nil, s.Pos())
					}
				} else {
					v := f.recvUnary(u, ch, isBlank(s.Lhs[0]))
					if !isBlank(s.Lhs[0]) {
						v = f.coerceType(v, u.Pos(), 0, elemOf(ct), f.info.TypeOf(s.Lhs[0]), nil)
					}
					f.assign(s.Lhs[0], v, nil, s.Pos())
				}
				if s.Tok == token.DEFINE {
					for _, l := range s.Lhs {
						f.declare(l, false)
					}
				}
				return
			}
		}
		f.stmt(s)
	case *ast.ExprStmt:
		if u, ok := ast.Unparen(s.X).(*ast.UnaryExpr); ok && u.Op == token.ARROW {
			f.recvUnary(u, f.st.env[vs[0]], true)
			return
		}
		f.stmt(s)
	default:
		f.stmt(st)
	}
}

func (f *fn) noteVarMutated(v *types.Var) {
	if v == nil || len(f.frames) <= 1 {
		return
	}
	if lit := f.frame().lit; lit != nil && (v.Pos() < lit.Pos() || v.Pos() >= lit.End()) {
		f.midExprMut++
	}
}

func (f *fn) assignAll(lhs, rhs []ast.Expr, pos token.Pos) {
	var vals []term
	var from []ast.Expr
	if len(rhs) == 1 && len(lhs) > 1 {
		vals = f.tuple(rhs[0], len(lhs), isBlank(lhs[0]))
		from = make([]ast.Expr, len(lhs))
		if tup, ok := f.info.TypeOf(rhs[0]).(*types.Tuple); ok {
			for i := range min(len(lhs), tup.Len()) {
				if !isBlank(lhs[i]) {
					vals[i] = f.coerceType(vals[i], rhs[0].Pos(), i, tup.At(i).Type(), f.info.TypeOf(lhs[i]), nil)
				}
			}
		}
	} else {
		raw := make([]term, len(rhs))
		for i, r := range rhs {
			m := f.midExprMut
			raw[i] = f.expr(r)
			if f.midExprMut != m {
				for j := range i {
					raw[j] = ""
				}
			}
		}
		for i, r := range rhs {
			t := raw[i]
			if isBlank(lhs[i]) {
				f.copied(r, f.info.TypeOf(r))
				f.copiedDefs(r.Pos(), f.info.TypeOf(r))
				f.copiedConfined(r.Pos(), f.info.TypeOf(r))
			} else {
				t = f.coerce(t, r, f.info.TypeOf(lhs[i]))
			}
			vals = append(vals, t)
		}
		from = rhs
	}
	if len(lhs) > 1 {
		// Go evaluates all LHS index/indirection operands before committing any assignments.
		for i, l := range lhs {
			if isBlank(l) {
				continue
			}
			ul := ast.Unparen(l)
			if _, ok := ul.(*ast.Ident); !ok {
				f.evalAssignTarget(ul, vals[i], from[i])
			}
		}
		for i, l := range lhs {
			if isBlank(l) {
				continue
			}
			ul := ast.Unparen(l)
			if _, ok := ul.(*ast.Ident); ok {
				f.assign(ul, vals[i], from[i], pos)
			} else {
				f.commitAssignTarget(ul, pos)
			}
		}
		return
	}
	for i, l := range lhs {
		f.assign(l, vals[i], from[i], pos)
	}
}

func (f *fn) compoundAssign(l ast.Expr, op token.Token, rhs ast.Expr, pos, opPos token.Pos) {
	l = ast.Unparen(l)
	evalRHS := func() term {
		if rhs == nil {
			return "c:1"
		}
		ty := f.expr(rhs)
		f.arithPanics(op, l, rhs, ty)
		return ty
	}
	if _, ok := l.(*ast.Ident); ok {
		tx := f.expr(l)
		m := f.midExprMut
		ty := evalRHS()
		if f.midExprMut != m {
			tx = ""
		}
		f.assign(l, f.arithTerms(op, l, tx, ty, opPos), nil, pos)
		return
	}
	switch l := l.(type) {
	case *ast.SelectorExpr:
		if s := f.info.Selections[l]; s != nil {
			baseExpr, recv, idx := f.flattenSelector(l, s)
			var base term
			if !isPtr(recv) {
				base = f.evalWriteBase(baseExpr, false)
			} else {
				base = f.expr(baseExpr)
			}
			tx := f.pathSteps(l, baseExpr, recv, idx, base, false, false)
			m := f.midExprMut
			ty := evalRHS()
			if f.midExprMut != m {
				tx = ""
			}
			next := f.arithTerms(op, l, tx, ty, opPos)
			f.pathSteps(l, baseExpr, recv, idx, base, true, false)
			if key, _, _, _, _ := f.lastFieldExpr(l, s); key != "" {
				f.checkFieldInvariants(key, next, l.Pos(), src(l))
			}
		} else {
			tx := f.expr(l)
			m := f.midExprMut
			ty := evalRHS()
			if f.midExprMut != m {
				tx = ""
			}
			f.arithTerms(op, l, tx, ty, opPos)
		}
	case *ast.IndexExpr:
		xt := f.info.TypeOf(l.X)
		var x term
		if xt != nil {
			if _, isArr := under(xt).(*types.Array); isArr {
				x = f.evalWriteBase(l.X, false)
			} else {
				x = f.expr(l.X)
			}
		} else {
			x = f.expr(l.X)
		}
		mi := f.midExprMut
		i := f.expr(l.Index)
		if f.midExprMut != mi {
			x = ""
		}
		f.checkTetherAccess(l.X, x, l.Pos(), true)
		f.indexPanics(l, x, i, true)
		if m, ok := under(xt).(*types.Map); ok {
			f.implicitNew(l.Index, m.Key(), i)
			f.checkTetherEscape("storing key "+src(l.Index)+" in "+src(l.X), i, l.Index.Pos())
		}
		if _, isArr := under(xt).(*types.Array); isArr {
			if o, ok := f.invariantOnPath(l.X); ok {
				f.report(l.Pos(), "can't modify an element of %s directly because %s has an %s; assign %s as a whole", src(l.X), o.name, o.kind, o.whole)
			}
		}
		tx := term("")
		if sl, ok := under(xt).(*types.Slice); ok && f.hasElemInvariants(xt) {
			tx = f.fresh(l.Lbrack, 0, src(l))
			f.recordKind(tx, sl.Elem())
			f.learnTypeBounds(tx, sl.Elem())
			f.learnPureDefs(sl.Elem(), tx, l.Pos())
			f.giveElemInvariants(typeKey(xt), tx, l.Pos())
		}
		mr := f.midExprMut
		ty := evalRHS()
		if f.midExprMut != mr {
			i = ""
		}
		next := f.arithTerms(op, l, tx, ty, opPos)
		if f.hasElemInvariants(xt) {
			f.checkElemInvariants(typeKey(xt), next, l.Pos(), src(l))
		}
		if f.hasMapInvariants(xt) {
			f.checkMapInvariants(typeKey(xt), i, next, l.Pos(), src(l))
		}
	case *ast.StarExpr:
		x := f.expr(l.X)
		f.deref(l.X, x)
		f.checkTetherAccess(l.X, x, l.Pos(), true)
		f.access(l.X, x, f.info.TypeOf(l.X), l.Pos(), false)
		ty := evalRHS()
		f.arithTerms(op, l, "", ty, opPos)
		f.access(l.X, x, f.info.TypeOf(l.X), l.Pos(), true)
	default:
		tx := f.expr(l)
		m := f.midExprMut
		ty := evalRHS()
		if f.midExprMut != m {
			tx = ""
		}
		f.arithTerms(op, l, tx, ty, opPos)
	}
	f.commitAssignTarget(l, pos)
}

func (f *fn) evalAssignTarget(l ast.Expr, t term, from ast.Expr) {
	switch l := l.(type) {
	case *ast.SelectorExpr:
		if s := f.info.Selections[l]; s != nil {
			_, owner, _ := f.pathFull(l, s, true, false)
			if key, baseKey, ft, _, _ := f.lastFieldExpr(l, s); key != "" {
				f.checkFieldInvariants(key, t, l.Pos(), src(l))
				if f.confined[key] {
					f.checkConfinedStore(src(l), key, baseKey, owner, t, from, l.Pos())
				} else if ft != nil && (isPtr(ft) || types.IsInterface(ft)) && len(f.defsOf(key)) > 0 {
					f.checkDefPtrStore(src(l), key, t, from, l.Pos())
				} else {
					f.checkTetherEscape("storing into "+src(l), t, l.Pos())
				}
			} else {
				f.checkTetherEscape("storing into "+src(l), t, l.Pos())
			}
		} else {
			f.checkTetherEscape("storing into "+src(l), t, l.Pos())
		}
	case *ast.IndexExpr:
		xt := f.info.TypeOf(l.X)
		var x term
		if xt != nil {
			if _, isArr := under(xt).(*types.Array); isArr {
				x = f.evalWriteBase(l.X, false)
			} else {
				x = f.expr(l.X)
			}
		} else {
			x = f.expr(l.X)
		}
		mi := f.midExprMut
		i := f.expr(l.Index)
		if f.midExprMut != mi {
			x = ""
		}
		f.checkTetherAccess(l.X, x, l.Pos(), true)
		f.indexPanics(l, x, i, true)
		if m, ok := under(xt).(*types.Map); ok {
			f.implicitNew(l.Index, m.Key(), i)
			f.checkTetherEscape("storing key "+src(l.Index)+" in "+src(l.X), i, l.Index.Pos())
		}
		if _, isArr := under(xt).(*types.Array); isArr {
			if o, ok := f.invariantOnPath(l.X); ok {
				f.report(l.Pos(), "can't modify an element of %s directly because %s has an %s; assign %s as a whole", src(l.X), o.name, o.kind, o.whole)
			}
		}
		if f.hasElemInvariants(xt) {
			f.checkElemInvariants(typeKey(xt), t, l.Pos(), src(l))
		}
		if f.hasMapInvariants(xt) {
			f.checkMapInvariants(typeKey(xt), i, t, l.Pos(), src(l))
		}
		f.checkTetherEscape("storing into "+src(l), t, l.Pos())
	case *ast.StarExpr:
		x := f.expr(l.X)
		f.deref(l.X, x)
		f.checkTetherAccess(l.X, x, l.Pos(), true)
		f.access(l.X, x, f.info.TypeOf(l.X), l.Pos(), true)
		f.checkTetherEscape("storing into "+src(l), t, l.Pos())
	}
}

func (f *fn) commitAssignTarget(l ast.Expr, pos token.Pos) {
	if v := f.root(l); f.clean(v) { // part of a local variable
		f.noteVarMutated(v)
		oldTerm := f.st.env[v]
		delete(f.st.env, v)
		nt := f.fresh(exprPos(l), 700, v.Name())
		f.st.env[v] = nt
		f.propagateTethers(nt, oldTerm)
		return
	}
	f.overwrite(l, pos)
}

// assign stores the value named t, which may be "" for unknown.
func (f *fn) assign(l ast.Expr, t term, from ast.Expr, pos token.Pos) {
	if isBlank(l) {
		return
	}
	l = ast.Unparen(l)
	if id, ok := l.(*ast.Ident); ok {
		v, _ := f.info.ObjectOf(id).(*types.Var)
		if v != nil && len(f.varInvariants[v]) > 0 && !f.checkVarInvariants(v, t, id.Pos()) {
			t = ""
		}
		if !f.clean(v) {
			f.checkTetherEscape("storing into "+id.Name, t, id.Pos())
			if f.info.Defs[id] == nil {
				f.overwrite(l, pos)
			}
			return
		}
		f.noteVarMutated(v)
		if t == "" {
			delete(f.st.env, v)
			t = f.fresh(id.Pos(), 0, id.Name)
		}
		f.recordKind(t, v.Type())
		f.st.env[v] = t
		return
	}
	f.evalAssignTarget(l, t, from)
	f.commitAssignTarget(l, pos)
}

func (c *checker) hasNoCopy(t types.Type) types.Type {
	return c.hasNoCopyWalk(t, map[*types.Named]bool{})
}

func (c *checker) hasNoCopyWalk(t types.Type, seen map[*types.Named]bool) types.Type {
	if t == nil || isPtr(t) {
		return nil
	}
	if op := c.op(t, "copy"); op != nil && op.Never {
		return t
	}
	t = types.Unalias(t)
	if n, ok := t.(*types.Named); ok {
		if seen[n] {
			return nil
		}
		seen[n] = true
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for fd := range u.Fields() {
			if found := c.hasNoCopyWalk(fd.Type(), seen); found != nil {
				return found
			}
		}
	case *types.Array:
		if u.Len() > 0 {
			return c.hasNoCopyWalk(u.Elem(), seen)
		}
	}
	return nil
}

func (c *checker) hasNoAddr(t types.Type) types.Type {
	return c.hasNoAddrWalk(t, map[*types.Named]bool{})
}

func (c *checker) hasNoAddrWalk(t types.Type, seen map[*types.Named]bool) types.Type {
	if t == nil || isPtr(t) {
		return nil
	}
	if op := c.op(t, "addr"); op != nil && op.Never {
		return t
	}
	t = types.Unalias(t)
	if n, ok := t.(*types.Named); ok {
		if seen[n] {
			return nil
		}
		seen[n] = true
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for fd := range u.Fields() {
			if found := c.hasNoAddrWalk(fd.Type(), seen); found != nil {
				return found
			}
		}
	case *types.Array:
		if u.Len() > 0 {
			return c.hasNoAddrWalk(u.Elem(), seen)
		}
	}
	return nil
}

func (c *checker) hasAccessType(t types.Type) types.Type {
	return c.hasAccessTypeWalk(t, "", map[*types.Named]bool{})
}

func (c *checker) hasAccessTypeWalk(t types.Type, curKey string, seen map[*types.Named]bool) types.Type {
	if t == nil || isPtr(t) {
		return nil
	}
	if curKey == "" {
		curKey = typeKey(t)
	}
	if c.hasAccessKey(curKey) {
		return t
	}
	t = types.Unalias(t)
	if n, ok := t.(*types.Named); ok {
		if seen[n] {
			return nil
		}
		seen[n] = true
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for fd := range u.Fields() {
			if found := c.hasAccessTypeWalk(fd.Type(), fieldTypeKey(curKey, fd), seen); found != nil {
				return found
			}
		}
	case *types.Array:
		if u.Len() > 0 {
			return c.hasAccessTypeWalk(u.Elem(), "", seen)
		}
	}
	return nil
}

func (c *checker) hasOwnedType(t types.Type) types.Type {
	return c.hasOwnedTypeWalk(t, map[*types.Named]bool{})
}

func (c *checker) hasOwnedTypeWalk(t types.Type, seen map[*types.Named]bool) types.Type {
	if t == nil || isPtr(t) {
		return nil
	}
	if c.owned[typeKey(t)] {
		return t
	}
	t = types.Unalias(t)
	if n, ok := t.(*types.Named); ok {
		if seen[n] {
			return nil
		}
		seen[n] = true
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for fd := range u.Fields() {
			if found := c.hasOwnedTypeWalk(fd.Type(), seen); found != nil {
				return found
			}
		}
	case *types.Array:
		if u.Len() > 0 {
			return c.hasOwnedTypeWalk(u.Elem(), seen)
		}
	}
	return nil
}

func (c *checker) hasConst(t types.Type) types.Type {
	if t == nil {
		return nil
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		if k := typeKey(t); k != "" {
			prefix := k + "."
			anonPrefix := k + "$"
			for ck := range c.consts {
				if strings.HasPrefix(ck, prefix) || strings.HasPrefix(ck, anonPrefix) {
					return t
				}
			}
		}
		for fd := range u.Fields() {
			if found := c.hasConst(fd.Type()); found != nil {
				return found
			}
		}
	case *types.Array:
		return c.hasConst(u.Elem())
	}
	return nil
}

func (c *checker) hasDefs(t types.Type) (types.Type, string) {
	if t == nil || len(c.defs) == 0 {
		return nil, ""
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		if k := typeKey(t); k != "" {
			for _, d := range c.defs {
				if strings.HasPrefix(d.Field, k+".") || strings.HasPrefix(d.Field, k+"$") {
					return t, strings.ReplaceAll(d.Field[len(k)+1:], "$", ".")
				}
			}
		}
		for fd := range u.Fields() {
			if st, field := c.hasDefs(fd.Type()); st != nil {
				return st, field
			}
		}
	case *types.Array:
		return c.hasDefs(u.Elem())
	}
	return nil, ""
}

// overwrite rejects replacing a whole struct in shared memory if some of its
// fields are supposed to be const.
func (f *fn) overwrite(l ast.Expr, pos token.Pos) {
	t := f.info.TypeOf(l)
	if t == nil {
		return
	}
	if ix, ok := l.(*ast.IndexExpr); ok {
		if _, ok := under(f.info.TypeOf(ix.X)).(*types.Map); ok {
			return
		}
	}
	if ct := f.hasConst(t); ct != nil {
		f.report(pos, "overwriting a whole %s would change its const fields", f.checker.str(ct))
	}
}

func (f *fn) ret(n *ast.ReturnStmt) {
	fr := f.frame()
	res := fr.sig.Results()
	var vals []term
	switch {
	case len(n.Results) == 0:
		for v := range res.Variables() {
			t := ""
			if f.clean(v) {
				t = f.variable(v)
			}
			vals = append(vals, t)
		}
	case len(n.Results) == 1 && res.Len() > 1:
		vals = f.tuple(n.Results[0], res.Len(), false)
		if tup, ok := f.info.TypeOf(n.Results[0]).(*types.Tuple); ok {
			for i := range min(res.Len(), tup.Len()) {
				vals[i] = f.coerceType(vals[i], n.Results[0].Pos(), i, tup.At(i).Type(), res.At(i).Type(), nil)
			}
		}
	default:
		for i, r := range n.Results {
			vals = append(vals, f.coerce(f.expr(r), r, res.At(i).Type()))
		}
	}
	for i := range vals {
		if vals[i] == "" {
			vals[i] = f.fresh(n.Pos(), i, "")
		}
		// Deferred literals can see and change named results.
		if v := res.At(i); v.Name() != "" && v.Name() != "_" && f.clean(v) {
			f.st.env[v] = vals[i]
		}
	}
	f.runDefers(len(f.frames) - 1)
	f.finish(vals, n.Pos())
}

// finish ends the current frame normally, after its deferred calls have run.
func (f *fn) finish(vals []term, pos token.Pos) {
	fr := f.frame()
	res := fr.sig.Results()
	for i := range vals {
		if v := res.At(i); v.Name() != "" && v.Name() != "_" {
			vals[i] = ""
			if f.clean(v) {
				vals[i] = f.variable(v)
			}
		}
		if vals[i] == "" {
			vals[i] = f.fresh(pos, 100+i, "")
		}
	}
	if fr.lit != nil {
		for i, v := range f.results(fr.lit, fr.sig) {
			f.st.env[v] = vals[i]
		}
		fr.exits = append(fr.exits, f.st)
		return
	}
	if f.trackRet && !f.st.dead() {
		f.recordRetBounds(vals)
	}
	if f.contract.proves("goexit") {
		f.report(pos, "%s says goexit, so it must not return normally", f.name)
	}
	b := slices.Clone(f.bind)
	for i, t := range vals {
		b = append(b, [2]string{ph("r", i), t})
		if t != "nil" && f.names[t] == "" {
			if v := res.At(i); v.Name() != "" {
				f.names[t] = v.Name()
			}
		}
	}
	f.checkConfinedReturn(vals, b, pos)
	f.returnBorrows(pos, "at this return")
	var todo []Clause
	for _, cl := range f.contract.Clauses {
		if cl.Verb == "provides" || cl.Verb == "always" {
			todo = append(todo, cl)
		}
	}
	splits := 256
	f.settle(todo, b, pos, &splits)
}

// settle checks what the function provides, splitting into cases where a
// condition isn't decided yet.
func (f *fn) settle(todo []Clause, b binding, pos token.Pos, splits *int) {
	if f.st.dead() {
		return
	}
	if len(todo) == 0 {
		f.leaks(pos, "at this return")
		return
	}
	cl := todo[0]
	conds := b.atoms(cl.If)
	for _, c := range conds {
		if f.entails(c.not()) {
			f.settle(todo[1:], b, pos, splits)
			return
		}
	}
	st := f.st
	yes := st.clone()
	f.st = yes
	for _, c := range conds {
		if f.entails(c) {
			f.learn(c)
			continue
		}
		if *splits <= 0 {
			f.tooBig = true
			f.report(pos, "%s is too complicated for the analysis to settle", f.name)
			return
		}
		*splits--
		no := f.st.clone()
		f.st = no
		f.learn(c.not())
		f.settle(todo[1:], b, pos, splits)
		f.st = yes
		f.learn(c)
		if f.st.dead() {
			return
		}
	}
	if f.st.dead() {
		return
	}
	var as []Assert
	for _, a := range cl.A {
		as = append(as, f.stands(b.assert(a))...)
	}
	for _, a := range as {
		if cl.Assumed {
			if a.Token != "" && f.kind(a.Token) != Fact {
				if t, ok := f.st.find(mkTok(a.Token, a.Args)); ok {
					delete(f.st.toks, t)
				}
			}
			continue
		}
		who := f.name + " provides"
		if len(cl.If) > 0 {
			var parts []string
			for _, c := range cl.If {
				parts = append(parts, showAtom(c, f.declared))
			}
			who = "when " + strings.Join(parts, " && ") + ", " + who
		}
		f.take(a, pos, who)
	}
	f.settle(todo[1:], b, pos, splits)
}

// returnBorrows checks that what was lent to the function is still there.
func (f *fn) returnBorrows(pos token.Pos, when string) {
	for _, cl := range f.contract.Clauses {
		if cl.Verb != "borrows" {
			continue
		}
		for _, a := range f.meaning(cl.A) {
			if cl.Assumed {
				if t, ok := f.st.find(mkTok(a.Token, a.Args)); ok && a.Token != "" && f.kind(a.Token) != Fact {
					delete(f.st.toks, t)
				}
				continue
			}
			if a.Token == "" {
				continue // comparisons can't stop being true
			}
			if strings.HasPrefix(a.Token, readPrefix) {
				if t, why := f.lendable(a); why != "" {
					f.report(pos, "%s was only borrowed and %s %s", f.str(a), strings.Replace(why, "isn't established here", "isn't held any more", 1), when)
					delete(f.st.toks, t)
				} else if t.name != "" {
					delete(f.st.toks, t)
				}
				continue
			}
			if t, why := f.check(a); why != "" {
				f.report(pos, "%s was only borrowed and %s %s", f.str(a), strings.Replace(why, "isn't established here", "isn't held any more", 1), when)
				delete(f.st.toks, t)
			} else if f.kind(t.name) != Fact {
				delete(f.st.toks, t)
			}
		}
	}
}

// ---- deferred calls and panics ----

func (f *fn) deferCall(e *ast.CallExpr) {
	c, fnTerm := f.prepareWithFun(e)
	noRec := false
	nonNilFn := false
	if fnTerm != "" {
		if u, ok := f.st.find(mkTok(noRecoverTok, []term{fnTerm})); ok && f.st.toks[u].certain() {
			noRec = true
		}
		nonNilFn = f.st.entails(ne(fnTerm, "nil"))
	}
	d := deferred{call: e, args: strings.Join(c, "\x00"), noRec: noRec, nonNilFn: nonNilFn}
	lvl := len(f.frames) - 1
	f.st.defers[lvl] = append(f.st.defers[lvl], d)
}

func (f *fn) runDefers(lvl int) {
	for len(f.st.defers[lvl]) > 0 {
		ds := f.st.defers[lvl]
		d := ds[len(ds)-1]
		f.st.defers[lvl] = ds[: len(ds)-1 : len(ds)-1]
		if d.when != (Atom{}) {
			if f.st.entails(d.when.not()) {
				continue
			}
			if f.st.entails(d.when) {
				d.when = Atom{}
			}
		}
		before := f.st.clone()
		if d.when != (Atom{}) {
			f.learn(d.when)
		}
		args := strings.Split(d.args, "\x00")
		f.performCall(d.call, args, "", d.nonNilFn, "defer")
		if d.multi {
			once := f.st.clone()
			f.performCall(d.call, args, "", d.nonNilFn, "defer")
			j := joiner{c: f.checker, at: fmt.Sprintf("d%d", d.call.Pos()), kill: func(string) bool { return false }, lost: func(s *state, t tok) {
				old := f.st
				f.st = s
				f.report(d.call.Pos(), "%s is still held when its value goes out of reach here", f.tokStr(t))
				f.st = old
			}}
			f.st = j.join([]*state{before, once, f.st})
			continue
		}
		if d.when != (Atom{}) {
			after := f.st
			f.st = before
			f.learn(d.when.not())
			before, f.st = f.st, after
		}
		if d.may || d.when != (Atom{}) {
			j := joiner{c: f.checker, at: fmt.Sprintf("d%d", d.call.Pos()), kill: func(string) bool { return false }, lost: func(s *state, t tok) {
				old := f.st
				f.st = s
				f.report(d.call.Pos(), "%s is still held when its value goes out of reach here", f.tokStr(t))
				f.st = old
			}}
			f.st = j.join([]*state{before, f.st})
		}
	}
}

func (f *fn) mayRecover(call *ast.CallExpr) bool {
	if lit, ok := ast.Unparen(call.Fun).(*ast.FuncLit); ok {
		return recovers(f.info, lit.Body)
	}
	switch o := typeutil.Callee(f.info, call).(type) {
	case *types.Func:
		if types.IsInterface(recvType(o)) {
			return true
		}
		return f.recovers[funcKey(o)]
	case *types.Builtin:
		return o.Name() == "recover"
	default:
		if !f.info.Types[call.Fun].IsType() {
			return true
		}
	}
	return false
}

func (f *fn) mustRecover(d deferred) bool {
	if d.may || d.multi || d.when != (Atom{}) {
		return false
	}
	if b, ok := typeutil.Callee(f.info, d.call).(*types.Builtin); ok && b.Name() == "recover" {
		return true
	}
	lit, ok := ast.Unparen(d.call.Fun).(*ast.FuncLit)
	if !ok {
		return false
	}
	return alwaysRecovers(f.info, lit.Body)
}

func isDirectRecoverCall(info *types.Info, e ast.Expr) bool {
	call, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return false
	}
	b, ok := typeutil.Callee(info, call).(*types.Builtin)
	return ok && b.Name() == "recover"
}

func alwaysRecovers(info *types.Info, body *ast.BlockStmt) bool {
	if len(body.List) == 0 {
		return false
	}
	switch s := body.List[0].(type) {
	case *ast.ExprStmt:
		return isDirectRecoverCall(info, s.X)
	case *ast.AssignStmt:
		if len(s.Lhs) == 1 && len(s.Rhs) == 1 {
			if _, ok := ast.Unparen(s.Lhs[0]).(*ast.Ident); ok {
				return isDirectRecoverCall(info, s.Rhs[0])
			}
		}
	case *ast.IfStmt:
		if s.Init != nil {
			if as, ok := s.Init.(*ast.AssignStmt); ok && len(as.Lhs) == 1 && len(as.Rhs) == 1 {
				if _, ok := ast.Unparen(as.Lhs[0]).(*ast.Ident); ok {
					return isDirectRecoverCall(info, as.Rhs[0])
				}
			}
			return false
		}
		if b, ok := ast.Unparen(s.Cond).(*ast.BinaryExpr); ok && (b.Op == token.EQL || b.Op == token.NEQ) {
			if isDirectRecoverCall(info, b.X) && info.Types[b.Y].IsNil() {
				return true
			}
			if isDirectRecoverCall(info, b.Y) && info.Types[b.X].IsNil() {
				return true
			}
		}
	}
	return false
}

func (c *checker) posInNoPanicSpan(pos token.Pos) bool {
	for _, sp := range c.noPanicSpans {
		if pos >= sp[0] && pos < sp[1] {
			return true
		}
	}
	return false
}

func (f *fn) inNoPanicSpan(pos token.Pos) bool {
	for _, sp := range f.noPanicSpans {
		if pos >= sp[0] && pos < sp[1] && sp[0] >= f.node.Pos() && sp[1] <= f.node.End() {
			return true
		}
	}
	return false
}

// mayPanic checks the path on which the operation at pos panics.
func (f *fn) mayPanic(pos token.Pos, why string) {
	f.mayPanicKind(pos, why, true, false)
}

func (f *fn) mayPanicKind(pos token.Pos, why string, recoverable, exits bool) {
	if f.st.dead() {
		return
	}
	if !exits && f.inNoPanicSpan(pos) {
		return
	}
	if f.probe {
		f.panicked = true
		return
	}
	if f.contract.proves("nopanic") {
		if exits {
			f.report(pos, "%s is nopanic, but %s exits", f.name, why)
		} else {
			f.report(pos, "%s is nopanic, but %s may panic", f.name, why)
		}
	}
	st, frames := f.st, f.frames
	defer func() { f.st, f.frames = st, frames }()
	f.st = st.clone()
	for lvl := len(f.frames) - 1; lvl >= 0; lvl-- {
		f.frames = frames[:lvl+1]
		mayRec := recoverable && slices.ContainsFunc(f.st.defers[lvl], func(d deferred) bool {
			if d.noRec {
				return false
			}
			if d.when != (Atom{}) && f.st.entails(d.when.not()) {
				return false
			}
			return f.mayRecover(d.call)
		})
		mustRec := recoverable && slices.ContainsFunc(f.st.defers[lvl], f.mustRecover)
		f.runDefers(lvl)
		if mayRec {
			saved := f.st.clone()
			fr := f.frame()
			res := fr.sig.Results()
			vals := make([]term, res.Len())
			for i := range vals {
				v := res.At(i)
				if v.Name() == "" || v.Name() == "_" {
					f.madeZero(v.Type(), pos)
					vals[i] = f.zeroTypeValue(v.Type(), pos, 100+i, "")
				}
			}
			f.finish(vals, pos)
			if mustRec {
				return
			}
			f.st = saved
		}
		if lvl > 0 {
			f.st.defers = f.st.defers[:lvl]
		}
	}
	when := "if " + why + " panics"
	if exits {
		when = "if " + why + " exits"
	}
	f.returnBorrows(pos, when)
	for _, cl := range f.contract.Clauses {
		if cl.Verb == "always" && !cl.Assumed {
			for _, a := range f.meaning(cl.A) {
				f.take(a, pos, when+", "+f.name+" still provides")
			}
		}
	}
	f.leaks(pos, when)
}

// inline runs a literal in place.
func (f *fn) inline(lit *ast.FuncLit, args []term) []term {
	sig := f.info.TypeOf(lit).(*types.Signature)
	g := f.graph(lit.Body)
	for i := range sig.Params().Len() {
		if v := sig.Params().At(i); f.clean(v) {
			t := ""
			if i < len(args) && !sig.Variadic() {
				t = args[i]
			}
			if t == "" {
				t = f.fresh(v.Pos(), 0, v.Name())
			}
			f.st.env[v] = t
		}
	}
	for v := range sig.Results().Variables() {
		if v.Name() != "" && v.Name() != "_" {
			f.madeZero(v.Type(), v.Pos())
			if f.clean(v) {
				f.st.env[v] = f.zeroValue(v)
			}
		}
	}
	entry := f.st.clone()
	entry.defers = append(entry.defers, nil)
	fr := &frame{g: g, lit: lit, sig: sig}
	outer := f.frames
	f.frames = append(slices.Clone(outer), fr)
	f.run(g, entry)
	f.frames = outer
	depth := len(outer)
	var exits []*state
	for _, s := range fr.exits {
		s = s.clone()
		s.defers = s.defers[:depth]
		exits = append(exits, s)
	}
	if len(exits) == 0 { // never returns (unless analysis gave up)
		f.st = entry
		f.st.defers = f.st.defers[:depth]
		if !f.tooBig {
			f.st.atoms = map[Atom]bool{eq("true", "false"): true}
			f.st.th = nil
		}
		return make([]term, sig.Results().Len())
	}
	at := fmt.Sprintf("x%d", lit.Pos())
	j := joiner{c: f.checker, at: at, kill: func(string) bool { return false }, derive: f.deriveInState, lost: func(s *state, t tok) {
		old := f.st
		f.st = s
		f.report(lit.Pos(), "%s is still held when its value goes out of reach here", f.tokStr(t))
		f.st = old
	}}
	if len(exits) == 1 {
		f.st = exits[0]
	} else {
		f.st = j.join(exits)
	}
	for _, id := range f.st.allIDs() {
		if strings.HasPrefix(id, idOpen+"φ"+at+".") {
			for _, o := range outer {
				o.g.site[id] = o.block
			}
		}
	}
	var out []term
	for _, v := range f.results(lit, sig) {
		out = append(out, f.st.env[v])
	}
	return out
}

// results returns pseudo variables that carry a literal's results.
func (f *fn) results(lit *ast.FuncLit, sig *types.Signature) []*types.Var {
	if vs, ok := f.resVars[lit]; ok {
		return vs
	}
	var vs []*types.Var
	for i := range sig.Results().Len() {
		vs = append(vs, types.NewVar(lit.Pos()+token.Pos(i), f.pkg, "‹result›", sig.Results().At(i).Type()))
	}
	f.resVars[lit] = vs
	return vs
}

// closure checks a literal that will run at some other time. It knows the
// facts true now, and holds only the asserts in given.
func (f *fn) localFnContract(v *types.Var) *Contract {
	if v == nil || f.assigned[v] || f.dirty[v] != "" {
		return nil
	}
	return f.localFns[v]
}

func stripNoPanic(ct *Contract) *Contract {
	if ct == nil {
		return nil
	}
	out := &Contract{Fns: ct.Fns}
	for _, cl := range ct.Clauses {
		if cl.Verb != "nopanic" {
			out.Clauses = append(out.Clauses, cl)
		}
	}
	return out
}

func (f *fn) closure(lit *ast.FuncLit, ct *Contract, given []Assert, args []term, name string) {
	if !f.reporting {
		return
	}
	if !f.probe {
		f.checker.neversFromEvents(lit, f.info.TypeOf(lit).(*types.Signature), ct)
	}
	outerFns := map[*types.Var]*Contract{}
	localFns := map[*types.Var]*Contract{}
	for v, fc := range f.outerFns {
		if f.clean(v) && !f.assigned[v] {
			outerFns[v] = fc
		}
	}
	for v, fc := range f.localFns {
		if f.clean(v) && !f.assigned[v] {
			outerFns[v] = fc
			localFns[v] = fc
		}
	}
	if f.sig != nil {
		for i := range f.sig.Params().Len() {
			v := f.sig.Params().At(i)
			if f.clean(v) && !f.assigned[v] {
				if fc := f.contract.fn(i); fc != nil {
					outerFns[v] = fc
				}
			}
		}
	}
	in := newFnWithOuter(f.checker, lit, lit.Body, f.info.TypeOf(lit).(*types.Signature), ct, name, outerFns)
	maps.Copy(in.localFns, localFns)
	in.probe = f.probe
	in.st = newState()
	for v, t := range f.st.env {
		if f.clean(v) && !f.assigned[v] {
			in.captured[v] = true
			in.st.env[v] = t
			for _, th := range f.st.tethersOf(t) {
				if !th.expired && th.tok.name != confinedLostTok && f.kind(th.tok.name) == Fact {
					addTetherTo(in.st.tied, t, th)
				}
			}
		}
	}
	for a := range f.st.atoms {
		in.st.atoms[a] = true
	}
	for t, h := range f.st.toks {
		if f.kind(t.name) == Fact && t.name != implied {
			in.st.toks[t] = h
		}
	}
	maps.Copy(in.names, f.names)
	maps.Copy(in.intKinds, f.intKinds)
	maps.Copy(in.intHeadroom, f.intHeadroom)
	maps.Copy(in.termTypes, f.termTypes)
	maps.Copy(in.doneOf, f.doneOf)
	in.start(lit.Body, given, args)
	if in.panicked {
		f.panicked = true
	}
}

func (f *fn) chanNeverClosed(e ast.Expr) bool {
	e = ast.Unparen(e)
	if ct := f.info.TypeOf(e); ct != nil {
		if op := f.op(ct, "close"); op != nil && op.Never {
			return true
		}
	}
	switch x := e.(type) {
	case *ast.Ident:
		if v, ok := f.info.Uses[x].(*types.Var); ok && f.neverClosed[v] {
			return true
		}
	case *ast.SelectorExpr:
		if sel := f.info.Selections[x]; sel != nil && sel.Kind() == types.FieldVal {
			if v, ok := sel.Obj().(*types.Var); ok && f.neverClosed[v] {
				return true
			}
		}
	}
	return false
}

func (f *fn) paramSlotIfEntry(v *types.Var) (int, bool) {
	if v == nil || !f.clean(v) {
		return 0, false
	}
	slot := -1
	place := ""
	if v == f.sig.Recv() {
		slot = 0
		place = recvPH
	} else if i := f.paramIndex(v); i >= 0 {
		slot = i + 1
		place = ph("p", i)
	}
	if slot < 0 {
		return 0, false
	}
	cur := f.variable(v)
	if cur == "" {
		return 0, false
	}
	for _, b := range f.bind {
		if b[0] == place && f.st.entails(eq(cur, b[1])) {
			return slot, true
		}
	}
	return 0, false
}

func (f *fn) probeLitNoPanic(lit *ast.FuncLit, ct *Contract) bool {
	sig, ok := f.info.TypeOf(lit).(*types.Signature)
	if !ok {
		return false
	}
	in := newFn(f.checker, lit, lit.Body, sig, ct, "function literal")
	for v, fc := range f.localFns {
		if f.clean(v) && !f.assigned[v] {
			in.localFns[v] = fc
		}
	}
	in.probe = true
	in.st = newState()
	for v, t := range f.st.env {
		if f.clean(v) && !f.assigned[v] {
			in.captured[v] = true
			in.st.env[v] = t
			for _, th := range f.st.tethersOf(t) {
				if !th.expired && th.tok.name != confinedLostTok && f.kind(th.tok.name) == Fact {
					addTetherTo(in.st.tied, t, th)
				}
			}
		}
	}
	for a := range f.st.atoms {
		in.st.atoms[a] = true
	}
	for t, h := range f.st.toks {
		if f.kind(t.name) == Fact && t.name != implied {
			in.st.toks[t] = h
		}
	}
	maps.Copy(in.names, f.names)
	maps.Copy(in.intKinds, f.intKinds)
	maps.Copy(in.intHeadroom, f.intHeadroom)
	maps.Copy(in.termTypes, f.termTypes)
	maps.Copy(in.doneOf, f.doneOf)
	maps.Copy(in.dataOf, f.dataOf)
	in.start(lit.Body, nil, nil)
	return !in.panicked
}

func (f *fn) argIsNoPanic(arg ast.Expr) bool {
	if arg == nil {
		return false
	}
	if lit, ok := arg.(*ast.FuncLit); ok {
		return f.probeLitNoPanic(lit, nil)
	}
	if fn := f.funcRef(arg); fn != nil {
		if fn.Signature().Recv() == nil {
			return f.checker.effectiveContract(fn).has("nopanic")
		}
		if sel, ok := arg.(*ast.SelectorExpr); ok {
			if s := f.info.Selections[sel]; s != nil && s.Kind() == types.MethodVal {
				recvNonNil := func() bool {
					if !isPtr(s.Recv()) && len(s.Index()) == 1 {
						return true
					}
					if id, ok := ast.Unparen(sel.X).(*ast.Ident); ok {
						if v, ok := f.info.ObjectOf(id).(*types.Var); ok && f.clean(v) {
							if t := f.variable(v); t != "" && f.st.entails(ne(t, "nil")) {
								return true
							}
						}
					}
					return false
				}
				if ct := f.checker.effectiveContract(fn); ct.has("nopanic") {
					if types.IsInterface(recvType(fn)) || isPtr(recvType(fn)) && slices.ContainsFunc(ct.Clauses, func(cl Clause) bool {
						return cl.Verb == "nopanic" && cl.From == preludePath
					}) {
						return recvNonNil()
					}
					return true
				}
				if info, ok := f.checker.inferredNoPanicInfo(fn); ok && info.FnNoPanic == 0 && len(info.MinLen) == 0 {
					if info.NonNil == 0 {
						return true
					}
					if info.NonNil == 1 {
						return recvNonNil()
					}
				}
			}
		}
		return false
	}
	if id, ok := arg.(*ast.Ident); ok {
		if v, ok := f.info.Uses[id].(*types.Var); ok {
			if lc := f.localFnContract(v); lc.has("nopanic") {
				return true
			}
			if slot, ok := f.paramSlotIfEntry(v); ok {
				if slot > 0 && f.contract.fn(slot-1).has("nopanic") {
					return true
				}
				if f.probe && slot < 64 && f.probeFnNoPanic&(1<<slot) != 0 {
					return true
				}
			}
		}
	}
	return false
}

// relevant reports whether anything in root could involve a contract. If not,
// there is nothing to track and nothing to report.
func (c *checker) relevant(root ast.Node) bool {
	for pos := range c.body {
		if pos >= root.Pos() && pos < root.End() {
			return true
		}
	}
	for lp := range c.loopInvs {
		if lp.Pos() >= root.Pos() && lp.End() <= root.End() {
			return true
		}
	}
	for _, sp := range c.noPanicSpans {
		if sp[0] >= root.Pos() && sp[1] <= root.End() {
			return true
		}
	}
	found := false
	ast.Inspect(root, func(n ast.Node) bool {
		if found {
			return false
		}
		switch n := n.(type) {
		case *ast.FuncLit:
			if len(c.litDirs[n]) > 0 {
				found = true
			}
		case *ast.Ident:
			if fn, ok := c.info.Uses[n].(*types.Func); ok && c.matters(c.contract(fn)) {
				found = true
			}
			if v, ok := c.info.ObjectOf(n).(*types.Var); ok && len(c.varInvariants[v]) > 0 {
				found = true
			}
		}
		if e, ok := n.(ast.Expr); ok {
			if t := c.info.TypeOf(e); t != nil && (c.isSpecialType(t) || (c.hasAnyNewReq && c.typeContainsNewReq(t))) {
				found = true
			}
		}
		return !found
	})
	return found
}
