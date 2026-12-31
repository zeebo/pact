// Package lower translates Go packages into pact's syntax-independent event IR
// using golang.org/x/tools/go/ssa in naive form with debug refs.
//
// This package knows Go syntax and go/ssa builder conventions, and nothing
// about pact tokens, contracts, or checking rules.
package lower

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/printer"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"github.com/zeebo/pact/internal/events"
	"golang.org/x/tools/go/ssa"
)

// GhostHint is an uninterpreted body directive passed by the caller so lower
// can place a Ghost event at the matching point in the lowered CFG.
type GhostHint struct {
	Pos      token.Pos
	ScopePos token.Pos // lexical scope position (defaults to Pos; e.g. forStmt.Body.Lbrace)
	LoopPos  token.Pos // start of enclosing loop statement when IsLoop
	EndPos   token.Pos // optional end of span (e.g. loop or block)
	Verb     string
	Text     string
	Assume   bool
	IsLoop   bool
}

// BuildSSA builds naive-form SSA with debug refs for one Go package.
func BuildSSA(fset *token.FileSet, pkg *types.Package, files []*ast.File, info *types.Info) (*ssa.Program, *ssa.Package) {
	prog := ssa.NewProgram(fset, ssa.NaiveForm|ssa.GlobalDebug)
	seen := map[*types.Package]bool{pkg: true}
	var addImports func(p *types.Package)
	addImports = func(p *types.Package) {
		for _, imp := range p.Imports() {
			if seen[imp] {
				continue
			}
			seen[imp] = true
			prog.CreatePackage(imp, nil, nil, true)
			addImports(imp)
		}
	}
	addImports(pkg)
	ssapkg := prog.CreatePackage(pkg, files, info, false)
	ssapkg.Build()
	return prog, ssapkg
}

type posSpan struct {
	pos token.Pos
	end token.Pos
}

type pkgCtx struct {
	fset       *token.FileSet
	pkg        *types.Package
	info       *types.Info
	prog       *ssa.Program
	ssapkg     *ssa.Package
	compLits   map[*token.File][]posSpan // composite literal spans per file
	funcSpans  map[*ssa.Function]posSpan // exact AST extent for declared/literal funcs
	varByPos   map[token.Pos]*types.Var  // defining ident pos -> *types.Var
	lowered    map[*ssa.Function]*events.Func
	byObj      map[*types.Func]*events.Func
	freeVarObj map[*ssa.Function]map[int]*types.Var // child ssa.Function -> non-deferstack freevar index -> *types.Var
	allFuncs   []*events.Func
	ghosts     []GhostHint
}

// Package builds naive-form SSA for pkg and lowers all its functions and
// nested function literals into an events.Package.
func Package(fset *token.FileSet, pkg *types.Package, files []*ast.File, info *types.Info, ghosts []GhostHint) (*events.Package, error) {
	prog, ssapkg := BuildSSA(fset, pkg, files, info)
	return FromSSA(fset, pkg, files, info, prog, ssapkg, ghosts)
}

// FromSSA lowers an already-built naive-form *ssa.Package into an events.Package.
func FromSSA(fset *token.FileSet, pkg *types.Package, files []*ast.File, info *types.Info, prog *ssa.Program, ssapkg *ssa.Package, ghosts []GhostHint) (*events.Package, error) {
	ctx := &pkgCtx{
		fset:       fset,
		pkg:        pkg,
		info:       info,
		prog:       prog,
		ssapkg:     ssapkg,
		compLits:   map[*token.File][]posSpan{},
		funcSpans:  map[*ssa.Function]posSpan{},
		varByPos:   map[token.Pos]*types.Var{},
		lowered:    map[*ssa.Function]*events.Func{},
		byObj:      map[*types.Func]*events.Func{},
		freeVarObj: map[*ssa.Function]map[int]*types.Var{},
		ghosts:     ghosts,
	}
	if info != nil {
		for id, obj := range info.Defs {
			if v, ok := obj.(*types.Var); ok && id != nil && id.Pos().IsValid() {
				ctx.varByPos[id.Pos()] = v
			}
		}
	}

	// Collect composite literal spans, function extents, and blank-ident
	// interface conversions (`var _ I = x`) that go/ssa elides.
	declOrder := []*ssa.Function{}
	seenDecl := map[*ssa.Function]bool{}
	litSpans := map[token.Pos]posSpan{}
	var blankBoxes []events.BlankBox
	for _, file := range files {
		tf := fset.File(file.Pos())
		for _, decl := range file.Decls {
			declPos := decl.Pos()
			ast.Inspect(decl, func(n ast.Node) bool {
				switch x := n.(type) {
				case *ast.CompositeLit:
					if tf != nil {
						ctx.compLits[tf] = append(ctx.compLits[tf], posSpan{x.Pos(), x.End()})
					}
				case *ast.FuncLit:
					litSpans[x.Pos()] = posSpan{x.Pos(), x.End()}
					litSpans[x.Type.Func] = posSpan{x.Pos(), x.End()}
				case *ast.ValueSpec:
					if x.Type != nil && len(x.Values) > 0 {
						to := info.TypeOf(x.Type)
						if to != nil && types.IsInterface(to) {
							if _, isTP := types.Unalias(to).(*types.TypeParam); !isTP {
								if len(x.Values) == len(x.Names) {
									for i, id := range x.Names {
										if id.Name == "_" {
											if from := info.TypeOf(x.Values[i]); from != nil {
												blankBoxes = append(blankBoxes, events.BlankBox{
													Pos:     x.Pos(),
													DeclPos: declPos,
													From:    from,
													To:      to,
												})
											}
										}
									}
								} else if len(x.Values) == 1 {
									if tup, ok := info.TypeOf(x.Values[0]).(*types.Tuple); ok {
										for i, id := range x.Names {
											if id.Name == "_" && i < tup.Len() {
												blankBoxes = append(blankBoxes, events.BlankBox{
													Pos:     x.Pos(),
													DeclPos: declPos,
													From:    tup.At(i).Type(),
													To:      to,
												})
											}
										}
									}
								}
							}
						}
					}
				}
				return true
			})
			fd, ok := decl.(*ast.FuncDecl)
			if !ok {
				continue
			}
			obj, _ := info.Defs[fd.Name].(*types.Func)
			if obj == nil {
				continue
			}
			fn := prog.FuncValue(obj)
			if fn == nil {
				continue
			}
			ctx.funcSpans[fn] = posSpan{fd.Pos(), fd.End()}
			if !seenDecl[fn] {
				seenDecl[fn] = true
				declOrder = append(declOrder, fn)
			}
		}
	}

	if initFn := ssapkg.Func("init"); initFn != nil && !seenDecl[initFn] {
		seenDecl[initFn] = true
		declOrder = append(declOrder, initFn)
	}

	// Also include any methods/functions on ssapkg.Members that weren't in files
	// (none normally, except package init helpers).
	var collectAnons func(fn *ssa.Function)
	ordered := []*ssa.Function{}
	visited := map[*ssa.Function]bool{}
	collectAnons = func(fn *ssa.Function) {
		if fn == nil || visited[fn] {
			return
		}
		visited[fn] = true
		if _, ok := ctx.funcSpans[fn]; !ok && fn.Parent() != nil {
			if sp, ok := litSpans[fn.Pos()]; ok {
				ctx.funcSpans[fn] = sp
			}
		}
		ordered = append(ordered, fn)
		for _, a := range fn.AnonFuncs {
			collectAnons(a)
		}
	}
	for _, fn := range declOrder {
		collectAnons(fn)
	}

	// Pre-create events.Func shells so parent/anon pointers and recursive
	// references resolve cleanly.
	for _, fn := range ordered {
		ef := ctx.shell(fn)
		ctx.lowered[fn] = ef
		if ef.Obj != nil {
			ctx.byObj[ef.Obj] = ef
		}
		ctx.allFuncs = append(ctx.allFuncs, ef)
	}
	for _, fn := range ordered {
		ef := ctx.lowered[fn]
		if fn.Parent() != nil {
			ef.Parent = ctx.lowered[fn.Parent()]
		}
		for _, a := range fn.AnonFuncs {
			if ae := ctx.lowered[a]; ae != nil {
				ef.Anons = append(ef.Anons, ae)
			}
		}
	}

	for _, fn := range ordered {
		if err := ctx.lowerFunc(fn, ctx.lowered[fn]); err != nil {
			return nil, err
		}
	}

	return &events.Package{
		Pkg:        pkg,
		Fset:       fset,
		Funcs:      ctx.allFuncs,
		ByObj:      ctx.byObj,
		BlankBoxes: blankBoxes,
	}, nil
}

func (ctx *pkgCtx) shell(fn *ssa.Function) *events.Func {
	ef := events.NewFunc(fn.Name(), fn.Signature)
	if obj, ok := fn.Object().(*types.Func); ok {
		ef.Obj = obj
	}
	if orig := fn.Origin(); orig != nil {
		if obj, ok := orig.Object().(*types.Func); ok {
			ef.Origin = obj
		}
	}
	ef.Kind = classifyFuncKind(fn)
	ef.TypeParams = fn.TypeParams()
	ef.TypeArgs = fn.TypeArgs()
	ef.HasRecv = fn.Signature != nil && fn.Signature.Recv() != nil
	if sp, ok := ctx.funcSpans[fn]; ok {
		ef.Pos = sp.pos
		ef.End = sp.end
	} else {
		ef.Pos = fn.Pos()
	}
	return ef
}

func classifyFuncKind(f *ssa.Function) events.FuncKind {
	switch {
	case strings.HasSuffix(f.Name(), "$bound"):
		return events.FuncBound
	case strings.HasSuffix(f.Name(), "$thunk"):
		return events.FuncThunk
	case strings.HasPrefix(f.Synthetic, "wrapper"):
		return events.FuncWrapper
	case strings.HasPrefix(f.Synthetic, "instance"), strings.HasPrefix(f.Synthetic, "instantiation"):
		return events.FuncInstance
	case f.Name() == "init" || strings.HasPrefix(f.Name(), "init#"):
		return events.FuncInit
	case f.Parent() != nil:
		return events.FuncLiteral
	case f.Synthetic != "":
		return events.FuncSynthetic
	case len(f.Blocks) == 0:
		return events.FuncExternal
	default:
		return events.FuncDeclared
	}
}

func (ctx *pkgCtx) funcRef(f *ssa.Function) *events.FuncRef {
	ref := &events.FuncRef{
		Name:     f.Name(),
		Sig:      f.Signature,
		Kind:     classifyFuncKind(f),
		TypeArgs: f.TypeArgs(),
	}
	if f.Pkg != nil && f.Pkg.Pkg != nil {
		ref.PkgPath = f.Pkg.Pkg.Path()
	}
	if obj, ok := f.Object().(*types.Func); ok {
		if ref.Kind == events.FuncBound || ref.Kind == events.FuncThunk || ref.Kind == events.FuncWrapper {
			ref.Target = obj
		} else {
			ref.Obj = obj
		}
	}
	if orig := f.Origin(); orig != nil {
		if obj, ok := orig.Object().(*types.Func); ok {
			ref.Origin = obj
		}
	}
	if (ref.Kind == events.FuncThunk || ref.Kind == events.FuncWrapper) && len(f.Params) > 0 {
		ref.ReceiverTy = f.Params[0].Type()
	} else if ref.Kind == events.FuncBound && len(f.FreeVars) > 0 {
		ref.ReceiverTy = f.FreeVars[0].Type()
	}
	if ref.Kind == events.FuncLiteral {
		if ef, ok := ctx.lowered[f]; ok {
			ref.Anon = ef
		}
	}
	return ref
}

func isDeferStackType(t types.Type) bool {
	if t == nil {
		return false
	}
	if p, ok := t.(*types.Pointer); ok {
		t = p.Elem()
	}
	n, ok := t.(*types.Named)
	return ok && n.Obj() != nil && n.Obj().Pkg() == nil && n.Obj().Name() == "deferStack"
}

func isDeferStackVal(v ssa.Value) bool {
	if v == nil {
		return false
	}
	if isDeferStackType(v.Type()) {
		return true
	}
	switch x := v.(type) {
	case *ssa.Alloc:
		return strings.HasPrefix(x.Comment, "defer$")
	case *ssa.FreeVar:
		return strings.HasPrefix(x.Name(), "defer$")
	case *ssa.Call:
		if b, ok := x.Call.Value.(*ssa.Builtin); ok && b.Name() == "ssa:deferstack" {
			return true
		}
	case *ssa.UnOp:
		if x.Op == token.MUL {
			return isDeferStackVal(x.X)
		}
	}
	return false
}

func isUnsafePtr(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Kind() == types.UnsafePointer
}

func isWholeAggregate(t types.Type) bool {
	switch t.Underlying().(type) {
	case *types.Struct, *types.Array:
		return true
	}
	return false
}

func (ctx *pkgCtx) exprText(e ast.Expr) string {
	if e == nil {
		return ""
	}
	var buf bytes.Buffer
	if err := printer.Fprint(&buf, ctx.fset, e); err != nil {
		return ""
	}
	s := strings.Join(strings.Fields(buf.String()), " ")
	if len(s) > 64 {
		s = s[:61] + "..."
	}
	return s
}

func (ctx *pkgCtx) enclosingCompLit(pos token.Pos) (posSpan, bool) {
	if !pos.IsValid() {
		return posSpan{}, false
	}
	tf := ctx.fset.File(pos)
	if tf == nil {
		return posSpan{}, false
	}
	var best posSpan
	found := false
	for _, sp := range ctx.compLits[tf] {
		if sp.pos <= pos && pos <= sp.end {
			if !found || (sp.end-sp.pos) < (best.end-best.pos) {
				best = sp
				found = true
			}
		}
	}
	return best, found
}

type stmtSpan struct {
	id  int
	pos token.Pos
	end token.Pos
}

type fnLower struct {
	ctx       *pkgCtx
	ssaFn     *ssa.Function
	ef        *events.Func
	valMap    map[ssa.Value]events.ValID
	srcText   map[ssa.Value]string
	debugPos  map[ssa.Value]token.Pos
	valObj    map[ssa.Value]*types.Var
	varSlot   map[*types.Var]events.ValID
	litSpans  map[*ssa.Alloc]posSpan
	stmtSpans []stmtSpan
	localVar  map[string]events.ValID // fallback local var name -> ValID
}

func (ctx *pkgCtx) lowerFunc(fn *ssa.Function, ef *events.Func) error {
	fl := &fnLower{
		ctx:      ctx,
		ssaFn:    fn,
		ef:       ef,
		valMap:   map[ssa.Value]events.ValID{},
		srcText:  map[ssa.Value]string{},
		debugPos: map[ssa.Value]token.Pos{},
		valObj:   map[ssa.Value]*types.Var{},
		varSlot:  map[*types.Var]events.ValID{},
		litSpans: map[*ssa.Alloc]posSpan{},
		localVar: map[string]events.ValID{},
	}
	fl.collectStmts()

	// Register parameters.
	for i, p := range fn.Params {
		id := ef.AddVal(events.Val{
			Kind:       events.ValParam,
			Name:       p.Name(),
			Source:     p.Name(),
			Type:       p.Type(),
			Obj:        p.Object(),
			ParamIndex: i,
			DefBlock:   -1,
			DefEvent:   -1,
		})
		ef.Params = append(ef.Params, id)
		fl.valMap[p] = id
		if v, ok := p.Object().(*types.Var); ok && v != nil {
			fl.valObj[p] = v
			fl.varSlot[v] = id
		}
		if p.Name() != "" && p.Name() != "_" {
			fl.localVar[p.Name()] = id
		}
	}

	// Register free variables (skipping defer$stack bookkeeping).
	fvIdx := 0
	fvObjs := ctx.freeVarObj[fn]
	for _, fv := range fn.FreeVars {
		if isDeferStackVal(fv) {
			continue
		}
		var obj types.Object
		if v := fvObjs[fvIdx]; v != nil {
			obj = v
		}
		id := ef.AddVal(events.Val{
			Kind:       events.ValFreeVar,
			Name:       fv.Name(),
			Source:     fv.Name(),
			Type:       fv.Type(),
			Obj:        obj,
			ParamIndex: fvIdx,
			DefBlock:   -1,
			DefEvent:   -1,
		})
		if v, ok := obj.(*types.Var); ok && v != nil {
			fl.valObj[fv] = v
			fl.varSlot[v] = id
		}
		fvIdx++
		ef.FreeVars = append(ef.FreeVars, id)
		fl.valMap[fv] = id
		if fv.Name() != "" && fv.Name() != "_" {
			fl.localVar[fv.Name()] = id
		}
	}

	if len(fn.Blocks) == 0 {
		return nil
	}

	// First pass: collect DebugRef source snippets & variable objects, and
	// pre-allocate ValIDs for all SSA instruction values (so cross-block / Phi
	// uses always resolve).
	namedRes := map[string]*types.Var{}
	if fn.Signature != nil {
		for r := range fn.Signature.Results().Variables() {
			if r.Name() != "" && r.Name() != "_" {
				namedRes[r.Name()] = r
			}
		}
	}
	for bi, b := range fn.Blocks {
		for _, in := range b.Instrs {
			if dr, ok := in.(*ssa.DebugRef); ok {
				if dr.X != nil && dr.Expr != nil {
					if _, exists := fl.srcText[dr.X]; !exists {
						fl.srcText[dr.X] = ctx.exprText(dr.Expr)
					}
					switch dr.X.(type) {
					case *ssa.Alloc, *ssa.Parameter, *ssa.FreeVar, *ssa.Global:
						// Slots and globals are defined once, not at each reference.
					default:
						if !dr.IsAddr {
							if _, exists := fl.debugPos[dr.X]; !exists {
								fl.debugPos[dr.X] = dr.Expr.Pos()
							}
						} else if _, exists := fl.debugPos[dr.X]; !exists {
							fl.debugPos[dr.X] = dr.Expr.Pos()
						}
					}
				}
				if dr.IsAddr && dr.X != nil {
					if v, ok := dr.Object().(*types.Var); ok && v != nil {
						if _, exists := fl.valObj[dr.X]; !exists {
							fl.valObj[dr.X] = v
						}
					}
				}
				continue
			}
			if fl.isBookkeeping(in) {
				continue
			}
			if bi == 0 {
				if st, ok := in.(*ssa.Store); ok {
					if p, ok := st.Val.(*ssa.Parameter); ok {
						if v, ok := p.Object().(*types.Var); ok && v != nil {
							fl.valObj[st.Addr] = v
						}
					}
				}
			}
			if a, ok := in.(*ssa.Alloc); ok {
				if a.Comment == "complit" || a.Comment == "slicelit" {
					if sp, ok := ctx.enclosingCompLit(a.Pos()); ok {
						fl.litSpans[a] = sp
					}
				} else if a.Comment != "" && a.Comment != "varargs" && a.Comment != "new" &&
					a.Comment != "makeslice" && !strings.HasPrefix(a.Comment, "jump$") {
					if v := ctx.varByPos[a.Pos()]; v != nil {
						fl.valObj[a] = v
					} else if bi == 0 {
						if r := namedRes[a.Comment]; r != nil {
							if _, exists := fl.valObj[a]; !exists {
								fl.valObj[a] = r
							}
						}
					}
				}
			}
			if v, ok := in.(ssa.Value); ok {
				name := v.Name()
				if a, ok := in.(*ssa.Alloc); ok && a.Comment != "" {
					name = a.Comment
				}
				id := ef.AddVal(events.Val{
					Kind:     events.ValLocal,
					Name:     name,
					Type:     v.Type(),
					DefBlock: -1,
					DefEvent: -1,
				})
				fl.valMap[v] = id
				if a, ok := in.(*ssa.Alloc); ok && a.Comment != "" &&
					a.Comment != "complit" && a.Comment != "slicelit" &&
					a.Comment != "varargs" && a.Comment != "new" &&
					a.Comment != "makeslice" && !strings.HasPrefix(a.Comment, "jump$") {
					fl.localVar[a.Comment] = id
				}
			}
		}
	}
	// Attach DebugRef source snippets and variable objects onto pre-allocated vals.
	for v, text := range fl.srcText {
		if id, ok := fl.valMap[v]; ok && text != "" {
			ef.Vals[id].Source = text
		}
	}
	for v, obj := range fl.valObj {
		if id, ok := fl.valMap[v]; ok && obj != nil {
			ef.Vals[id].Obj = obj
			// Prefer Alloc/FreeVar address slots over ValParam for varSlot.
			if _, isParam := v.(*ssa.Parameter); !isParam {
				fl.varSlot[obj] = id
			} else if fl.varSlot[obj] == 0 {
				fl.varSlot[obj] = id
			}
		}
	}

	// Create block shells matching go/ssa block indices.
	ef.Blocks = make([]*events.Block, len(fn.Blocks))
	for i, b := range fn.Blocks {
		eb := &events.Block{
			Index:   i,
			Comment: b.Comment,
		}
		for _, p := range b.Preds {
			eb.Preds = append(eb.Preds, p.Index)
		}
		for _, s := range b.Succs {
			eb.Succs = append(eb.Succs, s.Index)
		}
		ef.Blocks[i] = eb
	}
	if fn.Recover != nil {
		ef.RecoverBlock = fn.Recover.Index
	}

	// Pending closures to emit at the end of a predecessor block (before its
	// terminator) when a Phi edge references a *ssa.Function directly.
	type pendingPhiClosure struct {
		predBlock int
		fn        *ssa.Function
		pos       token.Pos
		resID     events.ValID
	}
	var phiClosures []pendingPhiClosure

	// Second pass: lower instructions per block.
	for bi, b := range fn.Blocks {
		eb := ef.Blocks[bi]
		for _, in := range b.Instrs {
			if _, ok := in.(*ssa.DebugRef); ok {
				continue
			}
			if fl.isBookkeeping(in) {
				continue
			}

			// Special handling for Phi edges that reference a *ssa.Function.
			if phi, ok := in.(*ssa.Phi); ok {
				resID := fl.valMap[phi]
				ev := events.Event{
					Kind:   events.Phi,
					Result: resID,
					Pos:    fl.clampPos(phi.Pos()),
					Source: fl.srcText[phi],
				}
				ev.Stmt = fl.stmtAt(ev.Pos)
				for ei, edgeVal := range phi.Edges {
					predIdx := b.Preds[ei].Index
					var vid events.ValID
					if sfn, isFn := edgeVal.(*ssa.Function); isFn {
						vid = ef.AddVal(events.Val{
							Kind:     events.ValLocal,
							Name:     sfn.Name(),
							Type:     sfn.Type(),
							DefBlock: -1,
							DefEvent: -1,
						})
						phiClosures = append(phiClosures, pendingPhiClosure{
							predBlock: predIdx,
							fn:        sfn,
							pos:       fl.clampPos(phi.Pos()),
							resID:     vid,
						})
					} else {
						vid = fl.resolveNonFn(edgeVal)
					}
					ev.PhiEdges = append(ev.PhiEdges, events.PhiEdge{Pred: predIdx, Val: vid})
				}
				fl.appendEvent(eb, ev)
				continue
			}

			ev, err := fl.lowerInstr(eb, in)
			if err != nil {
				return err
			}
			if !(ev.Kind == events.Alloc && (ev.Sub == events.AllocLocalVar || ev.Sub == events.AllocHeapVar)) {
				sp := ev.Pos
				if !sp.IsValid() {
					if v, ok := in.(ssa.Value); ok {
						sp = fl.clampPos(fl.debugPos[v])
					}
				}
				ev.Stmt = fl.stmtAt(sp)
			}
			fl.appendEvent(eb, ev)
		}
	}

	// Splice any Phi-edge closures right before their predecessor block's terminator.
	for _, pc := range phiClosures {
		pb := ef.Blocks[pc.predBlock]
		clEv := events.Event{
			Kind:   events.Closure,
			Result: pc.resID,
			Pos:    pc.pos,
			Func:   ctx.funcRef(pc.fn),
		}
		fl.insertBeforeTerminator(pb, clEv)
	}

	// Propagate Stmt IDs to compiler-generated loads/conversions with NoPos.
	fl.propagateStmtIDs()

	// Place any ghost directives belonging to this function.
	fl.placeGhosts()
	fl.placeExplicitLocalAddrs()

	return nil
}

func (fl *fnLower) isBookkeeping(in ssa.Instruction) bool {
	switch x := in.(type) {
	case *ssa.Alloc:
		return isDeferStackVal(x)
	case *ssa.Call:
		if b, ok := x.Call.Value.(*ssa.Builtin); ok && b.Name() == "ssa:deferstack" {
			return true
		}
	case *ssa.UnOp:
		if x.Op == token.MUL && isDeferStackVal(x.X) {
			return true
		}
	case *ssa.Store:
		return isDeferStackVal(x.Addr) || isDeferStackVal(x.Val)
	}
	return false
}

func (fl *fnLower) appendEvent(eb *events.Block, ev events.Event) {
	idx := len(eb.Events)
	if ev.Result != 0 {
		fl.ef.Vals[ev.Result].DefBlock = eb.Index
		fl.ef.Vals[ev.Result].DefEvent = idx
	}
	eb.Events = append(eb.Events, ev)
}

func (fl *fnLower) insertEventAt(eb *events.Block, at int, ev events.Event) {
	eb.Events = slices.Insert(eb.Events, at, ev)
	// Update DefEvent for this event and any shifted events in eb.
	for i := at; i < len(eb.Events); i++ {
		if r := eb.Events[i].Result; r != 0 {
			fl.ef.Vals[r].DefBlock = eb.Index
			fl.ef.Vals[r].DefEvent = i
		}
	}
}

func (fl *fnLower) insertBeforeTerminator(eb *events.Block, ev events.Event) {
	at := len(eb.Events)
	if at > 0 && eb.Events[at-1].Kind.IsTerminator() {
		at--
	}
	fl.insertEventAt(eb, at, ev)
}

// clampPos returns pos if it lies within the function's AST extent (or if no
// extent is known); otherwise token.NoPos. This handles synthetic SSA
// positions (e.g. a promoted wrapper or //line) cleanly.
func (fl *fnLower) clampPos(pos token.Pos) token.Pos {
	if !pos.IsValid() {
		return token.NoPos
	}
	if fl.ef.Pos.IsValid() && fl.ef.End.IsValid() {
		fnFile := fl.ctx.fset.File(fl.ef.Pos)
		evFile := fl.ctx.fset.File(pos)
		if evFile != fnFile || pos < fl.ef.Pos || pos > fl.ef.End {
			return token.NoPos
		}
	}
	return pos
}

// resolveNonFn resolves any non-*ssa.Function ssa.Value to a ValID.
func (fl *fnLower) resolveNonFn(v ssa.Value) events.ValID {
	if id, ok := fl.valMap[v]; ok {
		return id
	}
	switch x := v.(type) {
	case *ssa.Const:
		id := fl.ef.AddVal(events.Val{
			Kind:     events.ValConst,
			Name:     x.Name(),
			Type:     x.Type(),
			Const:    x.Value,
			IsNil:    x.IsNil(),
			DefBlock: -1,
			DefEvent: -1,
		})
		fl.valMap[v] = id
		return id
	case *ssa.Global:
		name := x.Name()
		if x.Pkg != nil && x.Pkg.Pkg != nil && x.Pkg.Pkg != fl.ctx.pkg {
			name = x.Pkg.Pkg.Path() + "." + name
		}
		id := fl.ef.AddVal(events.Val{
			Kind:     events.ValGlobal,
			Name:     name,
			Source:   x.Name(),
			Type:     x.Type(),
			Obj:      x.Object(),
			DefBlock: -1,
			DefEvent: -1,
		})
		fl.valMap[v] = id
		return id
	case *ssa.Builtin:
		id := fl.ef.AddVal(events.Val{
			Kind:     events.ValBuiltin,
			Name:     x.Name(),
			Type:     x.Type(),
			Obj:      x.Object(),
			DefBlock: -1,
			DefEvent: -1,
		})
		fl.valMap[v] = id
		return id
	case *ssa.Function:
		id := fl.ef.AddVal(events.Val{
			Kind:     events.ValFunc,
			Name:     x.Name(),
			Type:     x.Type(),
			Obj:      x.Object(),
			Func:     fl.ctx.funcRef(x),
			DefBlock: -1,
			DefEvent: -1,
		})
		fl.valMap[v] = id
		return id
	default:
		panic(fmt.Sprintf("lower: unresolved ssa.Value %T (%v)", v, v))
	}
}

// useVal resolves an operand in a non-callee position. If v is a *ssa.Function
// used as a value (plain function, $thunk method expression, generic instance,
// or zero-capture literal), it materializes a Closure event right before the
// current instruction so check sees one uniform Closure event for all function
// values.
func (fl *fnLower) useVal(eb *events.Block, v ssa.Value, pos token.Pos) events.ValID {
	if sfn, ok := v.(*ssa.Function); ok {
		resID := fl.ef.AddVal(events.Val{
			Kind:     events.ValLocal,
			Name:     sfn.Name(),
			Source:   sfn.Name(),
			Type:     sfn.Type(),
			DefBlock: -1,
			DefEvent: -1,
		})
		fl.appendEvent(eb, events.Event{
			Kind:   events.Closure,
			Result: resID,
			Pos:    pos,
			Func:   fl.ctx.funcRef(sfn),
		})
		return resID
	}
	return fl.resolveNonFn(v)
}

func (fl *fnLower) isInitStore(s *ssa.Store) bool {
	root := s.Addr
	for {
		switch x := root.(type) {
		case *ssa.FieldAddr:
			root = x.X
		case *ssa.IndexAddr:
			root = x.X
		default:
			a, ok := root.(*ssa.Alloc)
			if !ok {
				return false
			}
			sp, ok := fl.litSpans[a]
			if !ok {
				return false
			}
			if !s.Pos().IsValid() {
				return true
			}
			return sp.pos <= s.Pos() && s.Pos() <= sp.end
		}
	}
}

func (fl *fnLower) lowerInstr(eb *events.Block, in ssa.Instruction) (events.Event, error) {
	pos := fl.clampPos(in.Pos())
	var resID events.ValID
	var src string
	if v, ok := in.(ssa.Value); ok {
		resID = fl.valMap[v]
		src = fl.srcText[v]
	}

	switch x := in.(type) {
	case *ssa.Alloc:
		var sub events.SubKind
		var flags events.Flags
		if x.Heap {
			flags |= events.FlagHeap
		}
		switch {
		case x.Comment == "complit":
			sub = events.AllocCompLit
		case x.Comment == "slicelit":
			sub = events.AllocSliceLit
		case x.Comment == "varargs":
			sub = events.AllocVarArgs
		case x.Comment == "new":
			sub = events.AllocNew
		case x.Comment == "makeslice":
			sub = events.AllocMakeSlice
		case strings.HasPrefix(x.Comment, "jump$"):
			sub = events.AllocSynthetic
		case x.Heap:
			sub = events.AllocHeapVar
		default:
			sub = events.AllocLocalVar
		}
		var elemTy types.Type
		if ptr, ok := x.Type().(*types.Pointer); ok {
			elemTy = ptr.Elem()
		} else {
			elemTy = x.Type()
		}
		return events.Event{
			Kind:   events.Alloc,
			Sub:    sub,
			Flags:  flags,
			Result: resID,
			Pos:    pos,
			Source: src,
			Type:   elemTy,
		}, nil

	case *ssa.MakeSlice:
		ops := []events.Operand{
			{Role: events.RoleLen, Val: fl.useVal(eb, x.Len, pos)},
			{Role: events.RoleCap, Val: fl.useVal(eb, x.Cap, pos)},
		}
		return events.Event{
			Kind:   events.Alloc,
			Sub:    events.AllocMakeSlice,
			Result: resID,
			Ops:    ops,
			Pos:    pos,
			Source: src,
			Type:   x.Type(),
		}, nil

	case *ssa.MakeMap:
		var ops []events.Operand
		if x.Reserve != nil {
			ops = append(ops, events.Operand{Role: events.RoleLen, Val: fl.useVal(eb, x.Reserve, pos)})
		}
		return events.Event{
			Kind:   events.Alloc,
			Sub:    events.AllocMakeMap,
			Result: resID,
			Ops:    ops,
			Pos:    pos,
			Source: src,
			Type:   x.Type(),
		}, nil

	case *ssa.MakeChan:
		var ops []events.Operand
		if x.Size != nil {
			ops = append(ops, events.Operand{Role: events.RoleLen, Val: fl.useVal(eb, x.Size, pos)})
		}
		return events.Event{
			Kind:   events.Alloc,
			Sub:    events.AllocMakeChan,
			Result: resID,
			Ops:    ops,
			Pos:    pos,
			Source: src,
			Type:   x.Type(),
		}, nil

	case *ssa.FieldAddr:
		var field *types.Var
		if ptr, ok := x.X.Type().Underlying().(*types.Pointer); ok {
			if st, ok := ptr.Elem().Underlying().(*types.Struct); ok && x.Field < st.NumFields() {
				field = st.Field(x.Field)
			}
		}
		return events.Event{
			Kind:       events.Addr,
			Sub:        events.AddrField,
			Result:     resID,
			Ops:        []events.Operand{{Role: events.RoleBase, Val: fl.useVal(eb, x.X, pos)}},
			Pos:        pos,
			Source:     src,
			Field:      field,
			FieldIndex: x.Field,
		}, nil

	case *ssa.IndexAddr:
		return events.Event{
			Kind:   events.Addr,
			Sub:    events.AddrIndex,
			Result: resID,
			Ops: []events.Operand{
				{Role: events.RoleBase, Val: fl.useVal(eb, x.X, pos)},
				{Role: events.RoleIndex, Val: fl.useVal(eb, x.Index, pos)},
			},
			Pos:    pos,
			Source: src,
		}, nil

	case *ssa.Slice:
		ops := []events.Operand{{Role: events.RoleBase, Val: fl.useVal(eb, x.X, pos)}}
		if x.Low != nil {
			ops = append(ops, events.Operand{Role: events.RoleLow, Val: fl.useVal(eb, x.Low, pos)})
		}
		if x.High != nil {
			ops = append(ops, events.Operand{Role: events.RoleHigh, Val: fl.useVal(eb, x.High, pos)})
		}
		if x.Max != nil {
			ops = append(ops, events.Operand{Role: events.RoleMax, Val: fl.useVal(eb, x.Max, pos)})
		}
		return events.Event{
			Kind:   events.Addr,
			Sub:    events.AddrSlice,
			Result: resID,
			Ops:    ops,
			Pos:    pos,
			Source: src,
		}, nil

	case *ssa.SliceToArrayPointer:
		return events.Event{
			Kind:   events.Addr,
			Sub:    events.AddrSliceToArrayPtr,
			Result: resID,
			Ops:    []events.Operand{{Role: events.RoleBase, Val: fl.useVal(eb, x.X, pos)}},
			Pos:    pos,
			Source: src,
			Type:   x.Type(),
		}, nil

	case *ssa.UnOp:
		switch x.Op {
		case token.MUL:
			var flags events.Flags
			if isWholeAggregate(x.Type()) {
				flags |= events.FlagWhole
			}
			return events.Event{
				Kind:   events.Load,
				Sub:    events.LoadMem,
				Flags:  flags,
				Result: resID,
				Ops:    []events.Operand{{Role: events.RoleAddr, Val: fl.useVal(eb, x.X, pos)}},
				Pos:    pos,
				Source: src,
			}, nil
		case token.ARROW:
			var flags events.Flags
			if x.CommaOk {
				flags |= events.FlagCommaOk
			}
			return events.Event{
				Kind:   events.Recv,
				Flags:  flags,
				Result: resID,
				Ops:    []events.Operand{{Role: events.RoleChan, Val: fl.useVal(eb, x.X, pos)}},
				Pos:    pos,
				Source: src,
			}, nil
		default:
			return events.Event{
				Kind:   events.UnOp,
				Result: resID,
				Ops:    []events.Operand{{Role: events.RoleValue, Val: fl.useVal(eb, x.X, pos)}},
				Pos:    pos,
				Source: src,
				Op:     x.Op,
			}, nil
		}

	case *ssa.Lookup:
		sub := events.LoadMap
		if b, ok := x.X.Type().Underlying().(*types.Basic); ok && (b.Info()&types.IsString != 0) {
			sub = events.LoadString
		}
		var flags events.Flags
		if x.CommaOk {
			flags |= events.FlagCommaOk
		}
		keyRole := events.RoleKey
		if sub == events.LoadString {
			keyRole = events.RoleIndex
		}
		return events.Event{
			Kind:   events.Load,
			Sub:    sub,
			Flags:  flags,
			Result: resID,
			Ops: []events.Operand{
				{Role: events.RoleBase, Val: fl.useVal(eb, x.X, pos)},
				{Role: keyRole, Val: fl.useVal(eb, x.Index, pos)},
			},
			Pos:    pos,
			Source: src,
		}, nil

	case *ssa.Store:
		var flags events.Flags
		if isWholeAggregate(x.Val.Type()) {
			flags |= events.FlagWhole
		}
		if fl.isInitStore(x) {
			flags |= events.FlagInit
		}
		return events.Event{
			Kind:  events.Store,
			Sub:   events.StoreMem,
			Flags: flags,
			Ops: []events.Operand{
				{Role: events.RoleAddr, Val: fl.useVal(eb, x.Addr, pos)},
				{Role: events.RoleValue, Val: fl.useVal(eb, x.Val, pos)},
			},
			Pos:    pos,
			Source: src,
		}, nil

	case *ssa.MapUpdate:
		var flags events.Flags
		if isWholeAggregate(x.Value.Type()) {
			flags |= events.FlagWhole
		}
		if mm, ok := x.Map.(*ssa.MakeMap); ok {
			if sp, ok := fl.ctx.enclosingCompLit(mm.Pos()); ok {
				if !x.Pos().IsValid() || (sp.pos <= x.Pos() && x.Pos() <= sp.end) {
					flags |= events.FlagInit
				}
			}
		}
		return events.Event{
			Kind:  events.Store,
			Sub:   events.StoreMap,
			Flags: flags,
			Ops: []events.Operand{
				{Role: events.RoleBase, Val: fl.useVal(eb, x.Map, pos)},
				{Role: events.RoleKey, Val: fl.useVal(eb, x.Key, pos)},
				{Role: events.RoleValue, Val: fl.useVal(eb, x.Value, pos)},
			},
			Pos:    pos,
			Source: src,
		}, nil

	case *ssa.MakeInterface:
		return events.Event{
			Kind:   events.Box,
			Sub:    events.BoxConcrete,
			Result: resID,
			Ops:    []events.Operand{{Role: events.RoleBase, Val: fl.useVal(eb, x.X, pos)}},
			Pos:    pos,
			Source: src,
			Type:   x.Type(),
		}, nil

	case *ssa.ChangeInterface:
		return events.Event{
			Kind:   events.Box,
			Sub:    events.BoxInterface,
			Result: resID,
			Ops:    []events.Operand{{Role: events.RoleBase, Val: fl.useVal(eb, x.X, pos)}},
			Pos:    pos,
			Source: src,
			Type:   x.Type(),
		}, nil

	case *ssa.ChangeType:
		if _, ok := types.Unalias(x.X.Type()).(*types.TypeParam); ok && types.IsInterface(x.Type()) {
			return events.Event{
				Kind:   events.Box,
				Sub:    events.BoxTypeParam,
				Result: resID,
				Ops:    []events.Operand{{Role: events.RoleBase, Val: fl.useVal(eb, x.X, pos)}},
				Pos:    pos,
				Source: src,
				Type:   x.Type(),
			}, nil
		}
		return events.Event{
			Kind:   events.Convert,
			Sub:    events.ConvName,
			Result: resID,
			Ops:    []events.Operand{{Role: events.RoleBase, Val: fl.useVal(eb, x.X, pos)}},
			Pos:    pos,
			Source: src,
			Type:   x.Type(),
		}, nil

	case *ssa.Convert:
		sub := events.ConvRepr
		if isUnsafePtr(x.Type()) || isUnsafePtr(x.X.Type()) {
			sub = events.ConvUnsafe
		}
		return events.Event{
			Kind:   events.Convert,
			Sub:    sub,
			Result: resID,
			Ops:    []events.Operand{{Role: events.RoleBase, Val: fl.useVal(eb, x.X, pos)}},
			Pos:    pos,
			Source: src,
			Type:   x.Type(),
		}, nil

	case *ssa.MultiConvert:
		return events.Event{
			Kind:   events.Convert,
			Sub:    events.ConvTypeParam,
			Result: resID,
			Ops:    []events.Operand{{Role: events.RoleBase, Val: fl.useVal(eb, x.X, pos)}},
			Pos:    pos,
			Source: src,
			Type:   x.Type(),
		}, nil

	case *ssa.TypeAssert:
		var flags events.Flags
		if x.CommaOk {
			flags |= events.FlagCommaOk
		}
		return events.Event{
			Kind:   events.Assert,
			Flags:  flags,
			Result: resID,
			Ops:    []events.Operand{{Role: events.RoleBase, Val: fl.useVal(eb, x.X, pos)}},
			Pos:    pos,
			Source: src,
			Type:   x.AssertedType,
		}, nil

	case *ssa.MakeClosure:
		sfn := x.Fn.(*ssa.Function)
		if !pos.IsValid() && sfn.Pos().IsValid() {
			pos = fl.clampPos(sfn.Pos())
		}
		var ops []events.Operand
		bi := 0
		for _, b := range x.Bindings {
			if isDeferStackVal(b) {
				continue
			}
			vid := fl.useVal(eb, b, pos)
			if v, ok := fl.ef.Vals[vid].Obj.(*types.Var); ok && v != nil {
				m := fl.ctx.freeVarObj[sfn]
				if m == nil {
					m = map[int]*types.Var{}
					fl.ctx.freeVarObj[sfn] = m
				}
				m[bi] = v
			}
			ops = append(ops, events.Operand{Role: events.RoleBind, Index: bi, Val: vid})
			bi++
		}
		return events.Event{
			Kind:   events.Closure,
			Result: resID,
			Ops:    ops,
			Pos:    pos,
			Source: src,
			Func:   fl.ctx.funcRef(sfn),
		}, nil

	case *ssa.Call:
		return fl.lowerCall(eb, events.CallDirect, &x.Call, resID, pos, src), nil

	case *ssa.Go:
		return fl.lowerCall(eb, events.CallGo, &x.Call, 0, pos, src), nil

	case *ssa.Defer:
		return fl.lowerCall(eb, events.CallDefer, &x.Call, 0, pos, src), nil

	case *ssa.RunDefers:
		return events.Event{
			Kind:   events.RunDefers,
			Pos:    pos,
			Source: src,
		}, nil

	case *ssa.Send:
		return events.Event{
			Kind: events.Send,
			Ops: []events.Operand{
				{Role: events.RoleChan, Val: fl.useVal(eb, x.Chan, pos)},
				{Role: events.RoleValue, Val: fl.useVal(eb, x.X, pos)},
			},
			Pos:    pos,
			Source: src,
		}, nil

	case *ssa.Select:
		cases := make([]events.SelectCase, 0, len(x.States))
		for _, st := range x.States {
			sc := events.SelectCase{
				Chan: fl.useVal(eb, st.Chan, pos),
				Pos:  fl.clampPos(st.Pos),
			}
			if st.Dir == types.SendOnly {
				sc.Dir = events.SelectSend
				sc.Send = fl.useVal(eb, st.Send, pos)
			} else {
				sc.Dir = events.SelectRecv
			}
			cases = append(cases, sc)
		}
		return events.Event{
			Kind:        events.Select,
			Result:      resID,
			Pos:         pos,
			Source:      src,
			Blocking:    x.Blocking,
			SelectCases: cases,
		}, nil

	case *ssa.Range:
		var flags events.Flags
		if b, ok := x.X.Type().Underlying().(*types.Basic); ok && (b.Info()&types.IsString != 0) {
			flags |= events.FlagString
		}
		return events.Event{
			Kind:   events.Range,
			Flags:  flags,
			Result: resID,
			Ops:    []events.Operand{{Role: events.RoleBase, Val: fl.useVal(eb, x.X, pos)}},
			Pos:    pos,
			Source: src,
		}, nil

	case *ssa.Next:
		var flags events.Flags
		if x.IsString {
			flags |= events.FlagString
		}
		return events.Event{
			Kind:   events.Next,
			Flags:  flags,
			Result: resID,
			Ops:    []events.Operand{{Role: events.RoleBase, Val: fl.useVal(eb, x.Iter, pos)}},
			Pos:    pos,
			Source: src,
		}, nil

	case *ssa.BinOp:
		return events.Event{
			Kind:   events.BinOp,
			Result: resID,
			Ops: []events.Operand{
				{Role: events.RoleX, Val: fl.useVal(eb, x.X, pos)},
				{Role: events.RoleY, Val: fl.useVal(eb, x.Y, pos)},
			},
			Pos:    pos,
			Source: src,
			Op:     x.Op,
		}, nil

	case *ssa.Field:
		var field *types.Var
		if st, ok := x.X.Type().Underlying().(*types.Struct); ok && x.Field < st.NumFields() {
			field = st.Field(x.Field)
		}
		return events.Event{
			Kind:       events.Proj,
			Sub:        events.ProjField,
			Result:     resID,
			Ops:        []events.Operand{{Role: events.RoleBase, Val: fl.useVal(eb, x.X, pos)}},
			Pos:        pos,
			Source:     src,
			Field:      field,
			FieldIndex: x.Field,
		}, nil

	case *ssa.Index:
		return events.Event{
			Kind:   events.Proj,
			Sub:    events.ProjIndex,
			Result: resID,
			Ops: []events.Operand{
				{Role: events.RoleBase, Val: fl.useVal(eb, x.X, pos)},
				{Role: events.RoleIndex, Val: fl.useVal(eb, x.Index, pos)},
			},
			Pos:    pos,
			Source: src,
		}, nil

	case *ssa.Extract:
		return events.Event{
			Kind:       events.Extract,
			Result:     resID,
			Ops:        []events.Operand{{Role: events.RoleBase, Val: fl.useVal(eb, x.Tuple, pos)}},
			Pos:        pos,
			Source:     src,
			FieldIndex: x.Index,
		}, nil

	case *ssa.If:
		b := x.Block()
		return events.Event{
			Kind:       events.If,
			Ops:        []events.Operand{{Role: events.RoleCond, Val: fl.useVal(eb, x.Cond, pos)}},
			Pos:        pos,
			Source:     src,
			TrueBlock:  b.Succs[0].Index,
			FalseBlock: b.Succs[1].Index,
		}, nil

	case *ssa.Jump:
		b := x.Block()
		return events.Event{
			Kind:        events.Jump,
			Pos:         pos,
			Source:      src,
			TargetBlock: b.Succs[0].Index,
		}, nil

	case *ssa.Return:
		if !pos.IsValid() {
			switch syn := fl.ssaFn.Syntax().(type) {
			case *ast.FuncDecl:
				if syn.Body != nil {
					pos = syn.Body.Rbrace
				}
			case *ast.FuncLit:
				if syn.Body != nil {
					pos = syn.Body.Rbrace
				}
			}
		}
		ops := make([]events.Operand, 0, len(x.Results))
		for i, r := range x.Results {
			ops = append(ops, events.Operand{Role: events.RoleResult, Index: i, Val: fl.useVal(eb, r, pos)})
		}
		return events.Event{
			Kind:   events.Return,
			Ops:    ops,
			Pos:    pos,
			Source: src,
		}, nil

	case *ssa.Panic:
		return events.Event{
			Kind:   events.Panic,
			Ops:    []events.Operand{{Role: events.RoleValue, Val: fl.useVal(eb, x.X, pos)}},
			Pos:    pos,
			Source: src,
		}, nil
	}

	return events.Event{}, fmt.Errorf("lower %s: unknown ssa.Instruction %T", fl.ssaFn.Name(), in)
}

func (fl *fnLower) lowerCall(eb *events.Block, sub events.SubKind, cc *ssa.CallCommon, resID events.ValID, pos token.Pos, src string) events.Event {
	ev := events.Event{
		Kind:   events.Call,
		Sub:    sub,
		Result: resID,
		Pos:    pos,
		Source: src,
	}

	if cc.IsInvoke() {
		ev.CallKind = events.CallInvoke
		ev.Method = cc.Method
		ev.Ops = append(ev.Ops, events.Operand{Role: events.RoleRecv, Val: fl.useVal(eb, cc.Value, pos)})
		for i, a := range cc.Args {
			ev.Ops = append(ev.Ops, events.Operand{Role: events.RoleArg, Index: i, Val: fl.useVal(eb, a, pos)})
		}
		return ev
	}

	switch callee := cc.Value.(type) {
	case *ssa.Builtin:
		ev.CallKind = events.CallBuiltin
		ev.Builtin = callee.Name()
		for i, a := range cc.Args {
			ev.Ops = append(ev.Ops, events.Operand{Role: events.RoleArg, Index: i, Val: fl.useVal(eb, a, pos)})
		}
	case *ssa.Function:
		ev.CallKind = events.CallStatic
		ev.Func = fl.ctx.funcRef(callee)
		argStart := 0
		hasRecv := (callee.Signature != nil && callee.Signature.Recv() != nil) || ev.Func.Kind == events.FuncThunk
		if hasRecv && len(cc.Args) > 0 {
			ev.Ops = append(ev.Ops, events.Operand{Role: events.RoleRecv, Val: fl.useVal(eb, cc.Args[0], pos)})
			argStart = 1
		}
		for i := argStart; i < len(cc.Args); i++ {
			ev.Ops = append(ev.Ops, events.Operand{Role: events.RoleArg, Index: i - argStart, Val: fl.useVal(eb, cc.Args[i], pos)})
		}
	default:
		ev.CallKind = events.CallIndirect
		ev.Ops = append(ev.Ops, events.Operand{Role: events.RoleCallee, Val: fl.useVal(eb, cc.Value, pos)})
		for i, a := range cc.Args {
			ev.Ops = append(ev.Ops, events.Operand{Role: events.RoleArg, Index: i, Val: fl.useVal(eb, a, pos)})
		}
	}
	return ev
}

func (fl *fnLower) funcBody() *ast.BlockStmt {
	switch n := fl.ssaFn.Syntax().(type) {
	case *ast.FuncDecl:
		return n.Body
	case *ast.FuncLit:
		return n.Body
	}
	return nil
}

// collectStmts records the non-overlapping token.Pos spans of simple evaluation
// statements in fl's function body (excluding nested FuncLit bodies).
func (fl *fnLower) collectStmts() {
	body := fl.funcBody()
	if body == nil {
		return
	}
	nextID := 1
	add := func(n ast.Node) {
		if n == nil || !n.Pos().IsValid() || !n.End().IsValid() {
			return
		}
		fl.stmtSpans = append(fl.stmtSpans, stmtSpan{id: nextID, pos: n.Pos(), end: n.End()})
		nextID++
	}
	var walk func(s ast.Stmt)
	walk = func(s ast.Stmt) {
		if s == nil {
			return
		}
		switch s := s.(type) {
		case *ast.BlockStmt:
			for _, st := range s.List {
				walk(st)
			}
		case *ast.LabeledStmt:
			walk(s.Stmt)
		case *ast.IfStmt:
			walk(s.Init)
			add(s.Cond)
			walk(s.Body)
			walk(s.Else)
		case *ast.ForStmt:
			walk(s.Init)
			add(s.Cond)
			walk(s.Post)
			walk(s.Body)
		case *ast.RangeStmt:
			add(s.X)
			walk(s.Body)
		case *ast.SwitchStmt:
			walk(s.Init)
			add(s.Tag)
			if s.Body != nil {
				for _, item := range s.Body.List {
					if cc, ok := item.(*ast.CaseClause); ok {
						for _, e := range cc.List {
							add(e)
						}
						for _, st := range cc.Body {
							walk(st)
						}
					}
				}
			}
		case *ast.TypeSwitchStmt:
			walk(s.Init)
			add(s.Assign)
			if s.Body != nil {
				for _, item := range s.Body.List {
					if cc, ok := item.(*ast.CaseClause); ok {
						for _, st := range cc.Body {
							walk(st)
						}
					}
				}
			}
		case *ast.SelectStmt:
			if s.Body != nil {
				for _, item := range s.Body.List {
					if cc, ok := item.(*ast.CommClause); ok {
						add(cc.Comm)
						for _, st := range cc.Body {
							walk(st)
						}
					}
				}
			}
		case *ast.DeclStmt:
			if gd, ok := s.Decl.(*ast.GenDecl); ok && gd.Tok == token.VAR {
				for _, spec := range gd.Specs {
					if vs, ok := spec.(*ast.ValueSpec); ok {
						add(vs)
					}
				}
			}
		case *ast.AssignStmt, *ast.ReturnStmt, *ast.ExprStmt, *ast.SendStmt, *ast.IncDecStmt, *ast.GoStmt, *ast.DeferStmt:
			add(s)
		}
	}
	walk(body)
	slices.SortFunc(fl.stmtSpans, func(a, b stmtSpan) int {
		if a.pos < b.pos {
			return -1
		}
		if a.pos > b.pos {
			return 1
		}
		return 0
	})
}

func (fl *fnLower) stmtAt(pos token.Pos) int {
	if !pos.IsValid() || len(fl.stmtSpans) == 0 {
		return 0
	}
	lo, hi := 0, len(fl.stmtSpans)
	for lo < hi {
		mid := lo + (hi-lo)/2
		if fl.stmtSpans[mid].pos <= pos {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	if lo == 0 {
		return 0
	}
	sp := fl.stmtSpans[lo-1]
	if pos >= sp.pos && pos < sp.end {
		return sp.id
	}
	return 0
}

// propagateStmtIDs fills Stmt on events whose SSA instruction had NoPos (such as
// implicit LoadMem after AddrField/AddrIndex, implicit Convert/UnOp, or short-
// circuit Phi/If).
func (fl *fnLower) propagateStmtIDs() {
	if len(fl.stmtSpans) == 0 {
		return
	}
	// Pass 1: LoadMem and FlagInit StoreMem of a non-Alloc Addr inherit Addr's Stmt.
	for _, b := range fl.ef.Blocks {
		for ei := range b.Events {
			ev := &b.Events[ei]
			if ev.Stmt != 0 {
				continue
			}
			if (ev.Kind == events.Load && ev.Sub == events.LoadMem) ||
				(ev.Kind == events.Store && ev.Sub == events.StoreMem && ev.Flags&events.FlagInit != 0) {
				aid := ev.OpByRole(events.RoleAddr)
				if av := fl.ef.ValOf(aid); av != nil && av.Kind == events.ValLocal && av.DefBlock >= 0 {
					aev := fl.ef.Blocks[av.DefBlock].Events[av.DefEvent]
					if aev.Kind == events.Addr && aev.Stmt != 0 {
						ev.Stmt = aev.Stmt
					}
				}
			}
		}
	}
	// Pass 2: events with Stmt == 0 whose uses all agree on one Stmt inherit it
	// (iterated to fixed point for short chains like Load -> Convert -> Call).
	type loc struct{ bi, ei int }
	uses := make([][]loc, len(fl.ef.Vals))
	for bi, b := range fl.ef.Blocks {
		for ei, ev := range b.Events {
			for _, op := range ev.Ops {
				if op.Val > 0 && int(op.Val) < len(uses) {
					uses[op.Val] = append(uses[op.Val], loc{bi, ei})
				}
			}
			for _, pe := range ev.PhiEdges {
				if pe.Val > 0 && int(pe.Val) < len(uses) {
					uses[pe.Val] = append(uses[pe.Val], loc{bi, ei})
				}
			}
		}
	}
	for range 4 {
		changed := false
		for bi, b := range fl.ef.Blocks {
			for ei := range b.Events {
				ev := &b.Events[ei]
				if ev.Stmt != 0 {
					continue
				}
				if ev.Kind == events.If {
					cid := ev.OpByRole(events.RoleCond)
					if cv := fl.ef.ValOf(cid); cv != nil && cv.Kind == events.ValLocal && cv.DefBlock >= 0 {
						if s := fl.ef.Blocks[cv.DefBlock].Events[cv.DefEvent].Stmt; s != 0 {
							ev.Stmt = s
							changed = true
							continue
						}
					}
					for _, succ := range b.Succs {
						for _, sev := range fl.ef.Blocks[succ].Events {
							if sev.Kind != events.Phi {
								break
							}
							if sev.Stmt != 0 {
								for _, pe := range sev.PhiEdges {
									if pe.Pred == bi {
										ev.Stmt = sev.Stmt
										changed = true
										break
									}
								}
							}
							if ev.Stmt != 0 {
								break
							}
						}
						if ev.Stmt != 0 {
							break
						}
					}
					continue
				}
				if ev.Result == 0 || ev.Kind == events.Alloc || ev.Kind == events.Closure {
					continue
				}
				us := uses[ev.Result]
				if len(us) == 0 {
					continue
				}
				stmt := 0
				ok := true
				for _, u := range us {
					usStmt := fl.ef.Blocks[u.bi].Events[u.ei].Stmt
					if usStmt == 0 {
						continue
					}
					if stmt == 0 {
						stmt = usStmt
					} else if stmt != usStmt {
						ok = false
						break
					}
				}
				if ok && stmt != 0 {
					ev.Stmt = stmt
					changed = true
				}
			}
		}
		if !changed {
			break
		}
	}
}

// localsAt returns the map of local variable names in lexical scope at pos to
// their lowered slot ValIDs, respecting block scoping and shadowing.
func (fl *fnLower) localsAt(pos token.Pos) map[string]events.ValID {
	locals := map[string]events.ValID{}
	if fl.ctx.pkg != nil && pos.IsValid() {
		if sc := fl.ctx.pkg.Scope().Innermost(pos); sc != nil {
			for cur := sc; cur != nil && cur != fl.ctx.pkg.Scope(); cur = cur.Parent() {
				for _, name := range cur.Names() {
					if _, exists := locals[name]; exists {
						continue
					}
					v, ok := cur.Lookup(name).(*types.Var)
					if !ok || v == nil {
						continue
					}
					if id := fl.varSlot[v]; id != 0 {
						locals[name] = id
					}
				}
			}
			if len(locals) > 0 {
				return locals
			}
		}
	}
	for name, id := range fl.localVar {
		locals[name] = id
	}
	return locals
}

// blockReaches reports whether dst is reachable from src in fl.ef's CFG,
// optionally avoiding stopBlock (-1 means none).
func (fl *fnLower) blockReaches(src, dst, stopBlock int) bool {
	if src == dst {
		return true
	}
	seen := make([]bool, len(fl.ef.Blocks))
	queue := []int{src}
	seen[src] = true
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		for _, succ := range fl.ef.Blocks[cur].Succs {
			if succ == stopBlock {
				continue
			}
			if succ == dst {
				return true
			}
			if !seen[succ] {
				seen[succ] = true
				queue = append(queue, succ)
			}
		}
	}
	return false
}

func unwrapLabeled(s ast.Stmt) ast.Stmt {
	for {
		ls, ok := s.(*ast.LabeledStmt)
		if !ok {
			return s
		}
		s = ls.Stmt
	}
}

func isLoopStmt(s ast.Stmt) bool {
	switch unwrapLabeled(s).(type) {
	case *ast.ForStmt, *ast.RangeStmt:
		return true
	}
	return false
}

func isCompoundStmt(s ast.Stmt) bool {
	switch unwrapLabeled(s).(type) {
	case *ast.IfStmt, *ast.SwitchStmt, *ast.TypeSwitchStmt, *ast.SelectStmt, *ast.ForStmt, *ast.RangeStmt, *ast.BlockStmt:
		return true
	}
	return false
}

func (fl *fnLower) findLoopAST(body *ast.BlockStmt, g GhostHint) ast.Stmt {
	if body == nil {
		return nil
	}
	var exact, enclosing, following ast.Stmt
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		if _, isLit := n.(*ast.FuncLit); isLit {
			return false
		}
		var lp ast.Stmt
		switch s := n.(type) {
		case *ast.ForStmt:
			lp = s
		case *ast.RangeStmt:
			lp = s
		}
		if lp != nil {
			if g.LoopPos.IsValid() && lp.Pos() == g.LoopPos {
				exact = lp
				return false
			}
			if g.Pos >= lp.Pos() && g.Pos <= lp.End() {
				enclosing = lp
			} else if g.Pos < lp.Pos() && (following == nil || lp.Pos() < following.Pos()) {
				following = lp
			}
		}
		return true
	})
	if exact != nil {
		return exact
	}
	if enclosing != nil {
		return enclosing
	}
	return following
}

func nestedLoopSpans(lp ast.Stmt) []posSpan {
	var body *ast.BlockStmt
	switch s := lp.(type) {
	case *ast.ForStmt:
		body = s.Body
	case *ast.RangeStmt:
		body = s.Body
	}
	if body == nil {
		return nil
	}
	var spans []posSpan
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		if _, isLit := n.(*ast.FuncLit); isLit {
			return false
		}
		switch s := n.(type) {
		case *ast.ForStmt:
			spans = append(spans, posSpan{s.Pos(), s.End()})
			return false
		case *ast.RangeStmt:
			spans = append(spans, posSpan{s.Pos(), s.End()})
			return false
		}
		return true
	})
	return spans
}

func posInAny(p token.Pos, spans []posSpan) bool {
	if !p.IsValid() {
		return false
	}
	for _, sp := range spans {
		if p >= sp.pos && p <= sp.end {
			return true
		}
	}
	return false
}

func blockHasEventIn(b *events.Block, from, to token.Pos, exclude []posSpan) (token.Pos, bool) {
	var best token.Pos
	for _, e := range b.Events {
		if e.Kind == events.Phi || e.Kind == events.Ghost || !e.Pos.IsValid() {
			continue
		}
		if e.Pos >= from && e.Pos <= to && !posInAny(e.Pos, exclude) {
			if !best.IsValid() || e.Pos < best {
				best = e.Pos
			}
		}
	}
	return best, best.IsValid()
}

func (fl *fnLower) findLoopHeader(lp ast.Stmt) (headIdx int, backPreds []int) {
	nested := nestedLoopSpans(lp)
	headIdx = -1

	var lpBody *ast.BlockStmt
	var postSpan posSpan
	switch s := lp.(type) {
	case *ast.ForStmt:
		lpBody = s.Body
		if s.Post != nil {
			postSpan = posSpan{s.Post.Pos(), s.Post.End()}
		}
		if s.Cond != nil {
			var bestPos token.Pos
			for _, b := range fl.ef.Blocks {
				if b.Comment != "for.loop" {
					continue
				}
				if p, ok := blockHasEventIn(b, s.Cond.Pos(), s.Cond.End(), nested); ok {
					if headIdx < 0 || p < bestPos {
						headIdx = b.Index
						bestPos = p
					}
				}
			}
			// Constant condition (e.g. `for ; true;`) may have no positioned events in for.loop.
			if headIdx < 0 && lpBody != nil {
				for _, b := range fl.ef.Blocks {
					if b.Comment != "for.loop" {
						continue
					}
					for _, succ := range b.Succs {
						sb := fl.ef.Blocks[succ]
						if sb.Comment == "for.body" {
							if _, ok := blockHasEventIn(sb, lpBody.Lbrace, lpBody.Rbrace, nested); ok {
								headIdx = b.Index
								break
							}
						}
					}
					if headIdx >= 0 {
						break
					}
				}
			}
		} else if lpBody != nil {
			var bestPos token.Pos
			for _, b := range fl.ef.Blocks {
				if b.Comment != "for.body" {
					continue
				}
				if p, ok := blockHasEventIn(b, lpBody.Lbrace, lpBody.Rbrace, nested); ok {
					if headIdx < 0 || p < bestPos {
						headIdx = b.Index
						bestPos = p
					}
				}
			}
			// Empty infinite loop `for {}`: match for.body with self-loop or pred in [s.Pos(), s.Body.Rbrace].
			if headIdx < 0 {
				for _, b := range fl.ef.Blocks {
					if b.Comment != "for.body" {
						continue
					}
					for _, succ := range b.Succs {
						if succ == b.Index {
							headIdx = b.Index
							break
						}
					}
					if headIdx >= 0 {
						break
					}
				}
			}
		}
	case *ast.RangeStmt:
		lpBody = s.Body
		var bestPos token.Pos
		for _, b := range fl.ef.Blocks {
			if !strings.HasSuffix(b.Comment, ".loop") {
				continue
			}
			if p, ok := blockHasEventIn(b, s.Pos(), s.Body.Lbrace, nested); ok {
				if headIdx < 0 || p < bestPos {
					headIdx = b.Index
					bestPos = p
				}
			}
		}
		if headIdx < 0 && lpBody != nil {
			for _, b := range fl.ef.Blocks {
				if !strings.HasSuffix(b.Comment, ".loop") {
					continue
				}
				for _, succ := range b.Succs {
					sb := fl.ef.Blocks[succ]
					if strings.HasSuffix(sb.Comment, ".body") {
						if p, ok := blockHasEventIn(sb, lpBody.Lbrace, lpBody.Rbrace, nested); ok {
							if headIdx < 0 || p < bestPos {
								headIdx = b.Index
								bestPos = p
							}
						}
					}
				}
			}
		}
		if headIdx < 0 && lpBody != nil {
			for _, b := range fl.ef.Blocks {
				if b.Comment != "rangeint.body" {
					continue
				}
				if p, ok := blockHasEventIn(b, lpBody.Lbrace, lpBody.Rbrace, nested); ok {
					if headIdx < 0 || p < bestPos {
						headIdx = b.Index
						bestPos = p
					}
				}
			}
		}
	}

	if headIdx < 0 {
		return -1, nil
	}

	// Determine which predecessors of headIdx are loop back-edges.
	doneIdx := -1
	hb := fl.ef.Blocks[headIdx]
	for _, succ := range hb.Succs {
		if strings.HasSuffix(fl.ef.Blocks[succ].Comment, ".done") {
			doneIdx = succ
			break
		}
	}
	for _, pred := range hb.Preds {
		pb := fl.ef.Blocks[pred]
		isBack := false
		if lpBody != nil {
			if _, ok := blockHasEventIn(pb, lpBody.Lbrace, lpBody.Rbrace, nil); ok {
				isBack = true
			}
		}
		if !isBack && postSpan.pos.IsValid() {
			if _, ok := blockHasEventIn(pb, postSpan.pos, postSpan.end, nil); ok {
				isBack = true
			}
		}
		if !isBack && (pb.Comment == "for.post" || strings.HasSuffix(pb.Comment, ".body") || pred >= headIdx) {
			if fl.blockReaches(headIdx, pred, doneIdx) {
				isBack = true
			}
		}
		if isBack {
			backPreds = append(backPreds, pred)
		}
	}
	return headIdx, backPreds
}

type stmtListContext struct {
	parent   ast.Node // *ast.IfStmt, *ast.CaseClause, *ast.CommClause, *ast.BlockStmt, etc.
	isElse   bool
	stmts    []ast.Stmt
	listFrom token.Pos
	listTo   token.Pos
}

func findEnclosingStmtList(body *ast.BlockStmt, pos token.Pos) (stmtListContext, bool) {
	if body == nil || pos < body.Lbrace || pos > body.Rbrace {
		return stmtListContext{}, false
	}
	best := stmtListContext{parent: body, stmts: body.List, listFrom: body.Lbrace, listTo: body.Rbrace}
	var walk func(n ast.Node, parent ast.Node, isElse bool)
	walk = func(n ast.Node, parent ast.Node, isElse bool) {
		if n == nil || pos < n.Pos() || pos > n.End() {
			return
		}
		if _, isLit := n.(*ast.FuncLit); isLit {
			return
		}
		switch s := n.(type) {
		case *ast.BlockStmt:
			if pos >= s.Lbrace && pos <= s.Rbrace {
				p := parent
				if p == nil {
					p = s
				}
				best = stmtListContext{parent: p, isElse: isElse, stmts: s.List, listFrom: s.Lbrace, listTo: s.Rbrace}
				for _, st := range s.List {
					walk(st, nil, false)
				}
			}
		case *ast.IfStmt:
			walk(s.Init, nil, false)
			walk(s.Body, s, false)
			if s.Else != nil {
				walk(s.Else, s, true)
			}
		case *ast.ForStmt:
			walk(s.Init, nil, false)
			walk(s.Post, nil, false)
			walk(s.Body, s, false)
		case *ast.RangeStmt:
			walk(s.Body, s, false)
		case *ast.LabeledStmt:
			walk(s.Stmt, parent, isElse)
		case *ast.SwitchStmt:
			walk(s.Init, nil, false)
			if s.Body != nil {
				for i, st := range s.Body.List {
					cc := st.(*ast.CaseClause)
					end := s.Body.Rbrace
					if i+1 < len(s.Body.List) {
						end = s.Body.List[i+1].Pos()
					}
					if pos >= cc.Colon && pos <= end {
						best = stmtListContext{parent: cc, stmts: cc.Body, listFrom: cc.Colon, listTo: end}
						for _, bs := range cc.Body {
							walk(bs, nil, false)
						}
					}
				}
			}
		case *ast.TypeSwitchStmt:
			walk(s.Init, nil, false)
			if s.Body != nil {
				for i, st := range s.Body.List {
					cc := st.(*ast.CaseClause)
					end := s.Body.Rbrace
					if i+1 < len(s.Body.List) {
						end = s.Body.List[i+1].Pos()
					}
					if pos >= cc.Colon && pos <= end {
						best = stmtListContext{parent: cc, stmts: cc.Body, listFrom: cc.Colon, listTo: end}
						for _, bs := range cc.Body {
							walk(bs, nil, false)
						}
					}
				}
			}
		case *ast.SelectStmt:
			if s.Body != nil {
				for i, st := range s.Body.List {
					cc := st.(*ast.CommClause)
					end := s.Body.Rbrace
					if i+1 < len(s.Body.List) {
						end = s.Body.List[i+1].Pos()
					}
					if pos >= cc.Colon && pos <= end {
						best = stmtListContext{parent: cc, stmts: cc.Body, listFrom: cc.Colon, listTo: end}
						for _, bs := range cc.Body {
							walk(bs, nil, false)
						}
					}
				}
			}
		}
	}
	walk(body, body, false)
	return best, true
}

func (fl *fnLower) earliestEventIn(from, to token.Pos) (blockIdx, evIdx int, found bool) {
	blockIdx, evIdx = -1, -1
	for _, b := range fl.ef.Blocks {
		for ei, e := range b.Events {
			if e.Kind == events.Phi || e.Kind == events.Ghost || !e.Pos.IsValid() {
				continue
			}
			if e.Pos >= from && e.Pos <= to {
				return b.Index, ei, true
			}
		}
	}
	return blockIdx, evIdx, found
}

func (fl *fnLower) latestEventIn(from, to token.Pos) (blockIdx, evIdx int, found bool) {
	blockIdx, evIdx = -1, -1
	for _, b := range fl.ef.Blocks {
		for ei, e := range b.Events {
			if e.Kind == events.Phi || e.Kind == events.Ghost || !e.Pos.IsValid() {
				continue
			}
			if e.Pos >= from && e.Pos <= to {
				blockIdx = b.Index
				evIdx = ei
				found = true
			}
		}
	}
	return blockIdx, evIdx, found
}

// findCompoundDoneBlock finds the merge (.done) block immediately following a
// compound statement s (if/switch/typeswitch/select/for/range).
func (fl *fnLower) findCompoundDoneBlock(s ast.Stmt) int {
	wantSuffix := ""
	switch unwrapLabeled(s).(type) {
	case *ast.IfStmt:
		wantSuffix = "if.done"
	case *ast.SwitchStmt:
		wantSuffix = "switch.done"
	case *ast.TypeSwitchStmt:
		wantSuffix = "typeswitch.done"
	case *ast.SelectStmt:
		wantSuffix = "select.done"
	case *ast.ForStmt:
		wantSuffix = "for.done"
	case *ast.RangeStmt:
		wantSuffix = ".done"
	default:
		return -1
	}
	inStmt := make([]bool, len(fl.ef.Blocks))
	maxBlock := -1
	for _, b := range fl.ef.Blocks {
		if _, ok := blockHasEventIn(b, s.Pos(), s.End(), nil); ok {
			inStmt[b.Index] = true
			if b.Index > maxBlock {
				maxBlock = b.Index
			}
		}
	}
	// Look for a matching .done block that is a direct successor of any block
	// inside s (preferring the lowest-index .done block after s's blocks, or
	// the outermost .done block targeting outside s).
	best := -1
	for _, b := range fl.ef.Blocks {
		if !strings.HasSuffix(b.Comment, wantSuffix) {
			continue
		}
		// Must not itself be an inner .done block whose events belong strictly inside s.
		if _, inside := blockHasEventIn(b, s.Pos(), s.End(), nil); inside {
			continue
		}
		for _, pred := range b.Preds {
			if inStmt[pred] {
				if best < 0 || b.Index < best {
					best = b.Index
				}
				break
			}
		}
	}
	return best
}

// latestBoolEventIn returns the last event (in block/event order) whose Pos is
// in [from, to] and whose Result has boolean type.
func (fl *fnLower) latestBoolEventIn(from, to token.Pos) (int, int, bool) {
	bestB, bestE := -1, -1
	for _, b := range fl.ef.Blocks {
		for ei, e := range b.Events {
			if e.Kind == events.Phi || e.Kind == events.Ghost || e.Result == 0 {
				continue
			}
			if !e.Pos.IsValid() || e.Pos < from || e.Pos > to {
				continue
			}
			cv := fl.ef.ValOf(e.Result)
			if cv == nil || cv.Type == nil {
				continue
			}
			if basic, ok := cv.Type.Underlying().(*types.Basic); ok && basic.Info()&types.IsBoolean != 0 {
				bestB, bestE = b.Index, ei
			}
		}
	}
	return bestB, bestE, bestB >= 0
}

// splitForElidedIf splits block bi right after event ei (whose Result is the
// bool condition of an empty `if cond {}` elided by go/ssa) to synthesize a
// branch block containing ev.
func (fl *fnLower) splitForElidedIf(bi, ei int, isElse bool, ev events.Event) bool {
	b := fl.ef.Blocks[bi]
	if ei < 0 || ei >= len(b.Events) {
		return false
	}
	condVal := b.Events[ei].Result
	if condVal == 0 {
		return false
	}
	cv := fl.ef.ValOf(condVal)
	if cv == nil || cv.Type == nil {
		return false
	}
	basic, ok := cv.Type.Underlying().(*types.Basic)
	if !ok || basic.Info()&types.IsBoolean == 0 {
		return false
	}

	thenIdx := len(fl.ef.Blocks)
	contIdx := thenIdx + 1
	branchComment := "if.then"
	if isElse {
		branchComment = "if.else"
	}
	branchBlk := &events.Block{
		Index:   thenIdx,
		Comment: branchComment,
		Preds:   []int{bi},
		Succs:   []int{contIdx},
		Events: []events.Event{
			ev,
			{Kind: events.Jump, TargetBlock: contIdx},
		},
	}
	tail := append([]events.Event(nil), b.Events[ei+1:]...)
	oldSuccs := append([]int(nil), b.Succs...)
	contBlk := &events.Block{
		Index:   contIdx,
		Comment: "if.done",
		Preds:   []int{bi, thenIdx},
		Succs:   oldSuccs,
		Events:  tail,
	}
	fl.ef.Blocks = append(fl.ef.Blocks, branchBlk, contBlk)

	// Re-point Val.DefBlock/DefEvent for moved tail events.
	for ti, tev := range contBlk.Events {
		if tev.Result != 0 {
			fl.ef.Vals[tev.Result].DefBlock = contIdx
			fl.ef.Vals[tev.Result].DefEvent = ti
		}
	}
	// Update old successors' Preds and PhiEdges from bi to contIdx.
	for _, succIdx := range oldSuccs {
		sb := fl.ef.Blocks[succIdx]
		for pi, p := range sb.Preds {
			if p == bi {
				sb.Preds[pi] = contIdx
			}
		}
		for sei := range sb.Events {
			if sb.Events[sei].Kind == events.Phi {
				for pei := range sb.Events[sei].PhiEdges {
					if sb.Events[sei].PhiEdges[pei].Pred == bi {
						sb.Events[sei].PhiEdges[pei].Pred = contIdx
					}
				}
			}
		}
	}

	// Truncate b and append the synthesized If terminator.
	trueBlk, falseBlk := thenIdx, contIdx
	if isElse {
		trueBlk, falseBlk = contIdx, thenIdx
	}
	ifEv := events.Event{
		Kind:       events.If,
		Ops:        []events.Operand{{Role: events.RoleCond, Val: condVal}},
		TrueBlock:  trueBlk,
		FalseBlock: falseBlk,
		Pos:        b.Events[ei].Pos,
	}
	b.Events = append(b.Events[:ei+1:ei+1], ifEv)
	b.Succs = []int{trueBlk, falseBlk}
	return true
}

// placeGhosts inserts Ghost events for body directives belonging to fl.ef.
func (fl *fnLower) placeGhosts() {
	if len(fl.ctx.ghosts) == 0 || !fl.ef.Pos.IsValid() || !fl.ef.End.IsValid() || len(fl.ef.Blocks) == 0 {
		return
	}
	fnFile := fl.ctx.fset.File(fl.ef.Pos)
	var mine []GhostHint
	for _, g := range fl.ctx.ghosts {
		if !g.Pos.IsValid() || fl.ctx.fset.File(g.Pos) != fnFile {
			continue
		}
		if g.Pos < fl.ef.Pos || g.Pos > fl.ef.End {
			continue
		}
		// Skip ghosts that belong to an inner function literal.
		inAnon := false
		for _, a := range fl.ef.Anons {
			if a.Pos.IsValid() && a.End.IsValid() && g.Pos >= a.Pos && g.Pos <= a.End {
				inAnon = true
				break
			}
		}
		if !inAnon {
			mine = append(mine, g)
		}
	}
	if len(mine) == 0 {
		return
	}

	slices.SortStableFunc(mine, func(a, b GhostHint) int {
		if a.Pos < b.Pos {
			return -1
		}
		if a.Pos > b.Pos {
			return 1
		}
		return 0
	})

	body := fl.funcBody()

	insertAtBlockStart := func(b *events.Block, ev events.Event) {
		at := 0
		for at < len(b.Events) && (b.Events[at].Kind == events.Phi || b.Events[at].Kind == events.Ghost) {
			at++
		}
		fl.insertEventAt(b, at, ev)
	}

	for _, g := range mine {
		scopePos := g.ScopePos
		if !scopePos.IsValid() {
			scopePos = g.Pos
		}
		ev := events.Event{
			Kind: events.Ghost,
			Pos:  fl.clampPos(g.Pos),
			Ghost: &events.GhostData{
				Verb:   g.Verb,
				Text:   g.Text,
				Assume: g.Assume,
				IsLoop: g.IsLoop,
				Pos:    g.Pos,
				Locals: fl.localsAt(scopePos),
			},
		}

		// Case 1: Loop invariant -> place at the start of the loop's header block.
		if g.IsLoop {
			if lp := fl.findLoopAST(body, g); lp != nil {
				if headIdx, backPreds := fl.findLoopHeader(lp); headIdx >= 0 {
					ev.Ghost.LoopBackPreds = backPreds
					insertAtBlockStart(fl.ef.Blocks[headIdx], ev)
					continue
				}
			}
			// Fallback without AST: match by comment and position span.
			bestBlock := -1
			var bestPos token.Pos
			for _, b := range fl.ef.Blocks {
				if !strings.Contains(b.Comment, "loop") {
					continue
				}
				for _, e := range b.Events {
					if e.Pos.IsValid() && e.Pos >= g.Pos && (!g.EndPos.IsValid() || e.Pos <= g.EndPos) {
						if bestBlock < 0 || e.Pos < bestPos {
							bestBlock = b.Index
							bestPos = e.Pos
						}
						break
					}
				}
			}
			if bestBlock >= 0 {
				insertAtBlockStart(fl.ef.Blocks[bestBlock], ev)
				continue
			}
		}

		// Case 2: Straight-line body directive -> place using enclosing AST statement list.
		if ctx, ok := findEnclosingStmtList(body, g.Pos); ok {
			var prevStmt, nextStmt ast.Stmt
			for _, st := range ctx.stmts {
				if st.End() <= g.Pos {
					prevStmt = st
				} else if st.Pos() >= g.Pos && nextStmt == nil {
					nextStmt = st
				}
			}

			if nextStmt != nil {
				if bi, ei, ok := fl.earliestEventIn(nextStmt.Pos(), nextStmt.End()); ok {
					b := fl.ef.Blocks[bi]
					// If nextStmt is a loop and its earliest event is already inside the
					// loop header block, place the directive before entering the loop.
					if isLoopStmt(nextStmt) && (strings.HasSuffix(b.Comment, ".loop") || strings.HasSuffix(b.Comment, ".body")) {
						if headIdx, backPreds := fl.findLoopHeader(unwrapLabeled(nextStmt)); headIdx == bi {
							for _, pred := range b.Preds {
								if !slices.Contains(backPreds, pred) {
									fl.insertBeforeTerminator(fl.ef.Blocks[pred], ev)
									bi = -1
									break
								}
							}
							if bi < 0 {
								continue
							}
						}
					}
					for ei < len(b.Events) && b.Events[ei].Kind == events.Phi {
						ei++
					}
					fl.insertEventAt(b, ei, ev)
					continue
				}
			}

			if prevStmt != nil {
				if isCompoundStmt(prevStmt) {
					if doneIdx := fl.findCompoundDoneBlock(prevStmt); doneIdx >= 0 {
						insertAtBlockStart(fl.ef.Blocks[doneIdx], ev)
						continue
					}
				}
				if bi, ei, ok := fl.latestEventIn(prevStmt.Pos(), prevStmt.End()); ok {
					b := fl.ef.Blocks[bi]
					// Place right after prevStmt's last event (or before terminator if ei is terminator).
					if ei >= len(b.Events)-1 && b.Events[len(b.Events)-1].Kind.IsTerminator() {
						fl.insertBeforeTerminator(b, ev)
					} else {
						at := ei + 1
						for at < len(b.Events) && b.Events[at].Kind == events.Ghost {
							at++
						}
						fl.insertEventAt(b, at, ev)
					}
					continue
				}
			}

			// Empty statement list (e.g. `if cond { //pact:assert ... }` or empty func body).
			if len(ctx.stmts) == 0 {
				if ifs, ok := ctx.parent.(*ast.IfStmt); ok {
					if bi, ei, ok := fl.latestBoolEventIn(ifs.Pos(), ifs.Body.Lbrace); ok {
						b := fl.ef.Blocks[bi]
						if n := len(b.Events); n > 0 && b.Events[n-1].Kind == events.If {
							if !ctx.isElse {
								insertAtBlockStart(fl.ef.Blocks[b.Events[n-1].TrueBlock], ev)
								continue
							}
							fb := fl.ef.Blocks[b.Events[n-1].FalseBlock]
							if fb.Comment == "if.else" {
								insertAtBlockStart(fb, ev)
								continue
							}
						} else if fl.splitForElidedIf(bi, ei, ctx.isElse, ev) {
							continue
						}
					} else if bi, _, ok := fl.latestEventIn(ifs.Pos(), ifs.Body.Lbrace); ok {
						b := fl.ef.Blocks[bi]
						if n := len(b.Events); n > 0 && b.Events[n-1].Kind == events.If {
							if !ctx.isElse {
								insertAtBlockStart(fl.ef.Blocks[b.Events[n-1].TrueBlock], ev)
								continue
							}
							fb := fl.ef.Blocks[b.Events[n-1].FalseBlock]
							if fb.Comment == "if.else" {
								insertAtBlockStart(fb, ev)
								continue
							}
						}
					}
				} else if ctx.parent == body {
					fl.insertBeforeTerminator(fl.ef.Blocks[0], ev)
					continue
				}
			}
		}

		// Fallback: earliest event at or after g.Pos.
		bestBlock, bestIdx := -1, -1
		var bestPos token.Pos
		for _, b := range fl.ef.Blocks {
			for ei, e := range b.Events {
				if e.Kind == events.Phi || e.Kind == events.Ghost {
					continue
				}
				if e.Pos.IsValid() && e.Pos >= g.Pos {
					if bestBlock < 0 || e.Pos < bestPos {
						bestBlock = b.Index
						bestIdx = ei
						bestPos = e.Pos
					}
					break
				}
			}
		}
		if bestBlock >= 0 {
			b := fl.ef.Blocks[bestBlock]
			for bestIdx < len(b.Events) && b.Events[bestIdx].Kind == events.Phi {
				bestIdx++
			}
			fl.insertEventAt(b, bestIdx, ev)
			continue
		}

		// Last fallback: after the latest preceding event (before its block's terminator).
		var prevPos token.Pos
		for _, b := range fl.ef.Blocks {
			for _, e := range b.Events {
				if e.Pos.IsValid() && e.Pos <= g.Pos && e.Pos >= prevPos {
					prevPos = e.Pos
					bestBlock = b.Index
				}
			}
		}
		if bestBlock < 0 {
			bestBlock = 0
		}
		fl.insertBeforeTerminator(fl.ef.Blocks[bestBlock], ev)
	}
}

// placeExplicitLocalAddrs records explicit unary `&v` expressions on local
// variables (which go/ssa turns into direct references to the AllocHeap slot
// and elides completely when discarded via `_ = &v`).
func (fl *fnLower) placeExplicitLocalAddrs() {
	body := fl.funcBody()
	if body == nil || fl.ctx.info == nil || len(fl.ef.Blocks) == 0 {
		return
	}
	slotByVar := map[*types.Var]events.ValID{}
	for i := 1; i < len(fl.ef.Vals); i++ {
		v := &fl.ef.Vals[i]
		tv, ok := v.Obj.(*types.Var)
		if !ok || tv == nil {
			continue
		}
		if v.Kind == events.ValFreeVar {
			slotByVar[tv] = v.ID
		} else if v.Kind == events.ValLocal && v.DefBlock >= 0 {
			def := fl.ef.Blocks[v.DefBlock].Events[v.DefEvent]
			if def.Kind == events.Alloc && (def.Sub == events.AllocLocalVar || def.Sub == events.AllocHeapVar) {
				slotByVar[tv] = v.ID
			}
		}
	}
	if len(slotByVar) == 0 {
		return
	}

	type localAddr struct {
		pos     token.Pos
		slot    events.ValID
		name    string
		discard bool
	}
	var found []localAddr
	discarded := map[*ast.UnaryExpr]bool{}
	var walk func(n ast.Node)
	walk = func(n ast.Node) {
		if n == nil {
			return
		}
		if _, isLit := n.(*ast.FuncLit); isLit {
			return
		}
		switch s := n.(type) {
		case *ast.AssignStmt:
			if len(s.Lhs) == len(s.Rhs) {
				for i, lhs := range s.Lhs {
					if id, ok := ast.Unparen(lhs).(*ast.Ident); ok && id.Name == "_" {
						if u, ok := ast.Unparen(s.Rhs[i]).(*ast.UnaryExpr); ok && u.Op == token.AND {
							discarded[u] = true
						}
					}
				}
			}
		case *ast.ValueSpec:
			if len(s.Names) == len(s.Values) {
				for i, nm := range s.Names {
					if nm.Name == "_" {
						if u, ok := ast.Unparen(s.Values[i]).(*ast.UnaryExpr); ok && u.Op == token.AND {
							discarded[u] = true
						}
					}
				}
			}
		case *ast.UnaryExpr:
			if s.Op == token.AND {
				if id, ok := ast.Unparen(s.X).(*ast.Ident); ok {
					if tv, ok := fl.ctx.info.Uses[id].(*types.Var); ok {
						if slot := slotByVar[tv]; slot != 0 {
							found = append(found, localAddr{
								pos:     s.Pos(),
								slot:    slot,
								name:    id.Name,
								discard: discarded[s],
							})
						}
					}
				}
			}
		}
		ast.Inspect(n, func(child ast.Node) bool {
			if child == nil || child == n {
				return true
			}
			walk(child)
			return false
		})
	}
	walk(body)

	for _, la := range found {
		var flags events.Flags
		if la.discard {
			flags = events.FlagDiscard
		}
		ev := events.Event{
			Kind:   events.Addr,
			Sub:    events.AddrLocal,
			Flags:  flags,
			Pos:    fl.clampPos(la.pos),
			Source: "&" + la.name,
			Ops:    []events.Operand{{Role: events.RoleBase, Val: la.slot}},
		}
		slotVal := fl.ef.ValOf(la.slot)
		bestBlock, bestIdx := -1, -1
		var bestPos token.Pos
		for _, b := range fl.ef.Blocks {
			for ei, e := range b.Events {
				if e.Kind == events.Phi || e.Kind == events.Ghost {
					continue
				}
				if e.Pos.IsValid() && e.Pos >= la.pos {
					if bestBlock < 0 || e.Pos < bestPos {
						bestBlock = b.Index
						bestIdx = ei
						bestPos = e.Pos
					}
					break
				}
			}
		}
		if bestBlock >= 0 {
			b := fl.ef.Blocks[bestBlock]
			for bestIdx < len(b.Events) && b.Events[bestIdx].Kind == events.Phi {
				bestIdx++
			}
			if slotVal != nil && slotVal.Kind == events.ValLocal && slotVal.DefBlock == bestBlock && bestIdx <= slotVal.DefEvent {
				bestIdx = slotVal.DefEvent + 1
			}
			if bestIdx >= len(b.Events) {
				fl.insertBeforeTerminator(b, ev)
			} else {
				fl.insertEventAt(b, bestIdx, ev)
			}
			continue
		}
		var prevPos token.Pos
		for _, b := range fl.ef.Blocks {
			for _, e := range b.Events {
				if e.Pos.IsValid() && e.Pos <= la.pos && e.Pos >= prevPos {
					prevPos = e.Pos
					bestBlock = b.Index
				}
			}
		}
		if bestBlock < 0 {
			bestBlock = 0
		}
		fl.insertBeforeTerminator(fl.ef.Blocks[bestBlock], ev)
	}
}
