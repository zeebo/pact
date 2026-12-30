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
	Pos    token.Pos
	EndPos token.Pos // optional end of span (e.g. loop or block)
	Verb   string
	Text   string
	IsLoop bool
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
	fset      *token.FileSet
	pkg       *types.Package
	prog      *ssa.Program
	ssapkg    *ssa.Package
	compLits  map[*token.File][]posSpan // composite literal spans per file
	funcSpans map[*ssa.Function]posSpan // exact AST extent for declared/literal funcs
	lowered   map[*ssa.Function]*events.Func
	byObj     map[*types.Func]*events.Func
	allFuncs  []*events.Func
	ghosts    []GhostHint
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
		fset:      fset,
		pkg:       pkg,
		prog:      prog,
		ssapkg:    ssapkg,
		compLits:  map[*token.File][]posSpan{},
		funcSpans: map[*ssa.Function]posSpan{},
		lowered:   map[*ssa.Function]*events.Func{},
		byObj:     map[*types.Func]*events.Func{},
		ghosts:    ghosts,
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

type fnLower struct {
	ctx      *pkgCtx
	ssaFn    *ssa.Function
	ef       *events.Func
	valMap   map[ssa.Value]events.ValID
	srcText  map[ssa.Value]string
	litSpans map[*ssa.Alloc]posSpan
	localVar map[string]events.ValID // local var name -> ValID (for Ghost.Locals)
}

func (ctx *pkgCtx) lowerFunc(fn *ssa.Function, ef *events.Func) error {
	fl := &fnLower{
		ctx:      ctx,
		ssaFn:    fn,
		ef:       ef,
		valMap:   map[ssa.Value]events.ValID{},
		srcText:  map[ssa.Value]string{},
		litSpans: map[*ssa.Alloc]posSpan{},
		localVar: map[string]events.ValID{},
	}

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
		if p.Name() != "" && p.Name() != "_" {
			fl.localVar[p.Name()] = id
		}
	}

	// Register free variables (skipping defer$stack bookkeeping).
	fvIdx := 0
	for _, fv := range fn.FreeVars {
		if isDeferStackVal(fv) {
			continue
		}
		id := ef.AddVal(events.Val{
			Kind:       events.ValFreeVar,
			Name:       fv.Name(),
			Source:     fv.Name(),
			Type:       fv.Type(),
			ParamIndex: fvIdx,
			DefBlock:   -1,
			DefEvent:   -1,
		})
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

	// First pass: collect DebugRef source snippets and pre-allocate ValIDs for
	// all SSA instruction values (so cross-block / Phi uses always resolve).
	for _, b := range fn.Blocks {
		for _, in := range b.Instrs {
			if dr, ok := in.(*ssa.DebugRef); ok {
				if dr.X != nil && dr.Expr != nil {
					if _, exists := fl.srcText[dr.X]; !exists {
						fl.srcText[dr.X] = ctx.exprText(dr.Expr)
					}
				}
				continue
			}
			if fl.isBookkeeping(in) {
				continue
			}
			if a, ok := in.(*ssa.Alloc); ok {
				if a.Comment == "complit" || a.Comment == "slicelit" {
					if sp, ok := ctx.enclosingCompLit(a.Pos()); ok {
						fl.litSpans[a] = sp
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
	// Attach DebugRef source snippets onto pre-allocated vals.
	for v, text := range fl.srcText {
		if id, ok := fl.valMap[v]; ok && text != "" {
			ef.Vals[id].Source = text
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

	// Place any ghost directives belonging to this function.
	fl.placeGhosts()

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
		var ops []events.Operand
		bi := 0
		for _, b := range x.Bindings {
			if isDeferStackVal(b) {
				continue
			}
			ops = append(ops, events.Operand{Role: events.RoleBind, Index: bi, Val: fl.useVal(eb, b, pos)})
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

	for _, g := range mine {
		locals := map[string]events.ValID{}
		for name, id := range fl.localVar {
			locals[name] = id
		}
		ev := events.Event{
			Kind: events.Ghost,
			Pos:  fl.clampPos(g.Pos),
			Ghost: &events.GhostData{
				Verb:   g.Verb,
				Text:   g.Text,
				Pos:    g.Pos,
				Locals: locals,
			},
		}

		// Find the best block and insertion index by position.
		bestBlock, bestIdx := -1, -1
		var bestPos token.Pos
		if g.IsLoop {
			// Prefer a loop header block whose events fall in [g.Pos, g.EndPos].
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
				b := fl.ef.Blocks[bestBlock]
				at := 0
				for at < len(b.Events) && b.Events[at].Kind == events.Phi {
					at++
				}
				fl.insertEventAt(b, at, ev)
				continue
			}
		}

		// Straight-line placement: earliest event at or after g.Pos.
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

		// Fallback: after the latest preceding event (before its block's terminator).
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
