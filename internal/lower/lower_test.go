package lower_test

import (
	"fmt"
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/zeebo/pact/internal/events"
	"github.com/zeebo/pact/internal/lower"
	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/unitchecker"
)

func TestMain(m *testing.M) {
	if os.Getenv("PACT_LOWER_CORPUS_HELPER") == "1" {
		a := &analysis.Analyzer{
			Name: "lowercheck",
			Doc:  "lower and validate events for every function in a package",
			Run: func(pass *analysis.Pass) (any, error) {
				if len(pass.Files) == 0 {
					return nil, nil
				}
				epkg, err := lower.Package(pass.Fset, pass.Pkg, pass.Files, pass.TypesInfo, nil)
				if err != nil {
					return nil, err
				}
				for _, fn := range epkg.Funcs {
					if errs := events.Validate(fn, pass.Fset); len(errs) > 0 {
						return nil, fmt.Errorf("validate %s.%s: %v", pass.Pkg.Path(), fn.Name, errs[0])
					}
				}
				return nil, nil
			},
		}
		unitchecker.Main(a)
		return
	}
	os.Exit(m.Run())
}

// TestImportBoundary enforces that package lower knows nothing about pact's
// checker, tokens, or contracts.
func TestImportBoundary(t *testing.T) {
	files, err := filepath.Glob("*.go")
	if err != nil {
		t.Fatal(err)
	}
	fset := token.NewFileSet()
	for _, file := range files {
		if strings.HasSuffix(file, "_test.go") {
			continue
		}
		f, err := parser.ParseFile(fset, file, nil, parser.ImportsOnly)
		if err != nil {
			t.Fatal(err)
		}
		for _, imp := range f.Imports {
			p := strings.Trim(imp.Path.Value, `"`)
			if p == "github.com/zeebo/pact/check" || strings.HasPrefix(p, "github.com/zeebo/pact/check/") {
				t.Errorf("%s imports forbidden package %q", file, p)
			}
		}
	}
}

func lowerSource(t *testing.T, src string, ghosts []lower.GhostHint) *events.Package {
	t.Helper()
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, "p.go", src, parser.ParseComments)
	if err != nil {
		t.Fatalf("parse: %v", err)
	}
	info := &types.Info{
		Types:      map[ast.Expr]types.TypeAndValue{},
		Defs:       map[*ast.Ident]types.Object{},
		Uses:       map[*ast.Ident]types.Object{},
		Implicits:  map[ast.Node]types.Object{},
		Selections: map[*ast.SelectorExpr]*types.Selection{},
		Scopes:     map[ast.Node]*types.Scope{},
		Instances:  map[*ast.Ident]types.Instance{},
	}
	cfg := &types.Config{Importer: importer.Default()}
	pkg, err := cfg.Check("p", fset, []*ast.File{f}, info)
	if err != nil {
		t.Fatalf("typecheck: %v", err)
	}
	epkg, err := lower.Package(fset, pkg, []*ast.File{f}, info, ghosts)
	if err != nil {
		t.Fatalf("lower: %v", err)
	}
	for _, fn := range epkg.Funcs {
		if errs := events.Validate(fn, fset); len(errs) > 0 {
			t.Fatalf("validate %s:\n%v\n%s", fn.Name, errs, events.FormatFunc(fn, fset))
		}
	}
	return epkg
}

func findFunc(t *testing.T, epkg *events.Package, name string) *events.Func {
	t.Helper()
	for _, f := range epkg.Funcs {
		if f.Name == name {
			return f
		}
	}
	t.Fatalf("function %q not found", name)
	return nil
}

// TestEventKinds exercises every row of the event table and verifies golden
// event shapes and well-formedness.
func TestEventKinds(t *testing.T) {
	src := `package p

import "unsafe"

type S struct {
	a int
	b [2]int
}

func makeS(n int) S      { return S{a: n} }
func (s *S) M(x int) int { return s.a + x }
func (s *S) N()          {}

type I interface {
	M(int) int
	N()
}
type J interface{ M(int) int }

func AllKinds(n int, str string, ch chan int, m map[string]int, i I, fn func(int) int, s []int) (int, bool) {
	// alloc: local, complit, new, makeslice, makemap, makechan
	v := S{a: n}
	v.a = 99
	p := new(S)
	sl := make([]int, n, n+1)
	mp := make(map[string]int, 4)
	c2 := make(chan int, 1)

	// addr: field, index, slice, slice2array
	_ = &v.a
	_ = &sl[0]
	sub := sl[0:1:1]
	ap := (*[1]int)(sub)

	// load (mem whole, map commaok, string) and store (mem whole, map)
	w := *p
	*p = w
	mv, ok := m["k"]
	mp["k"] = mv + int(str[0])

	// box: concrete, interface
	var ii I = &v
	var jj J = ii

	// assert (commaok and single)
	_, _ = jj.(*S)
	_ = jj.(*S)

	// convert: name, repr, unsafe
	type myInt int
	mi := myInt(n)
	f64 := float64(mi)
	up := unsafe.Pointer(p)
	_ = f64
	_ = up

	// closure (literal with capture, bound method, thunk, plain func)
	cl := func(k int) int { return k + n }
	mvFn := p.M
	thFn := (*S).M
	plain := AllKinds
	_ = plain

	// call: direct/go/defer x static/invoke/indirect/builtin + rundefers
	defer p.M(1)
	go cl(2)
	r := i.M(mvFn(thFn(p, len(ap))))

	// send, recv, select
	c2 <- r
	got, cok := <-c2
	select {
	case ch <- got:
	case x := <-ch:
		got += x
	default:
	}

	// range, next (map and string)
	for k, val := range mp {
		got += len(k) + val
	}
	for idx, ch := range "ab" {
		got += idx + int(ch)
	}

	// unop, binop, proj (field/index), phi via &&
	cond := ok && cok && (got != -n)
	if !cond {
		panic("boom")
	}
	arr := [2]int{1, 2}
	_ = arr[0] + makeS(n).a
	return got, cond
}

func GenericBox[T any](x T) any {
	return x
}

func GenericConvert[T ~int | ~int64](x T) int64 {
	return int64(x)
}
`
	epkg := lowerSource(t, src, nil)

	seenKinds := map[events.Kind]bool{}
	seenSubs := map[events.SubKind]bool{}
	seenCallKinds := map[events.CallKind]bool{}
	sawWholeLoad, sawWholeStore, sawInitStore, sawNonInitFieldStore := false, false, false, false
	for _, f := range epkg.Funcs {
		for _, b := range f.Blocks {
			for _, ev := range b.Events {
				seenKinds[ev.Kind] = true
				if ev.Sub != events.SubNone {
					seenSubs[ev.Sub] = true
				}
				if ev.CallKind != events.CallKindNone {
					seenCallKinds[ev.CallKind] = true
				}
				if ev.Kind == events.Load && ev.Flags&events.FlagWhole != 0 {
					sawWholeLoad = true
				}
				if ev.Kind == events.Store && ev.Flags&events.FlagWhole != 0 {
					sawWholeStore = true
				}
				if ev.Kind == events.Store && ev.Flags&events.FlagInit != 0 {
					sawInitStore = true
				}
				if ev.Kind == events.Store && ev.Sub == events.StoreMem && ev.Flags&events.FlagInit == 0 {
					if addr := f.ValOf(ev.OpByRole(events.RoleAddr)); addr != nil && addr.DefBlock >= 0 {
						defEv := f.Blocks[addr.DefBlock].Events[addr.DefEvent]
						if defEv.Kind == events.Addr && defEv.Sub == events.AddrField {
							sawNonInitFieldStore = true
						}
					}
				}
			}
		}
	}

	wantKinds := []events.Kind{
		events.Alloc, events.Addr, events.Load, events.Store,
		events.Box, events.Assert, events.Convert, events.Closure,
		events.Call, events.RunDefers, events.Send, events.Recv,
		events.Select, events.Range, events.Next, events.UnOp,
		events.BinOp, events.Proj, events.Extract, events.Phi,
		events.If, events.Jump, events.Return, events.Panic,
	}
	for _, k := range wantKinds {
		if !seenKinds[k] {
			t.Errorf("missing event kind %s", k)
		}
	}
	wantSubs := []events.SubKind{
		events.AllocLocalVar, events.AllocCompLit, events.AllocNew,
		events.AllocMakeSlice, events.AllocMakeMap, events.AllocMakeChan,
		events.AddrField, events.AddrIndex, events.AddrSlice, events.AddrSliceToArrayPtr,
		events.LoadMem, events.LoadMap,
		events.StoreMem, events.StoreMap,
		events.BoxConcrete, events.BoxInterface, events.BoxTypeParam,
		events.ConvName, events.ConvRepr, events.ConvUnsafe, events.ConvTypeParam,
		events.CallDirect, events.CallGo, events.CallDefer,
		events.ProjField, events.ProjIndex,
	}
	for _, s := range wantSubs {
		if !seenSubs[s] {
			t.Errorf("missing subkind %s", s)
		}
	}
	for _, ck := range []events.CallKind{events.CallStatic, events.CallInvoke, events.CallIndirect, events.CallBuiltin} {
		if !seenCallKinds[ck] {
			t.Errorf("missing call kind %s", ck)
		}
	}
	if !sawWholeLoad || !sawWholeStore {
		t.Errorf("expected whole load (%v) and whole store (%v)", sawWholeLoad, sawWholeStore)
	}
	if !sawInitStore || !sawNonInitFieldStore {
		t.Errorf("expected init store (%v) and non-init field store (%v)", sawInitStore, sawNonInitFieldStore)
	}
}

// TestSameEvents verifies that distinct Go spellings from Section 5 of the
// design doc lower to the same event kinds and operand roles.
func TestSameEvents(t *testing.T) {
	t.Run("RecvDerefSpelling", func(t *testing.T) {
		src := `package p
type C struct{ n int }
func (c *C) leak() {}
type S struct{ cur *C }
func f1(s *S) { s.cur.leak() }
func f2(s *S) { (*s.cur).leak() }
`
		epkg := lowerSource(t, src, nil)
		sig := func(name string) []string {
			f := findFunc(t, epkg, name)
			var out []string
			for _, b := range f.Blocks {
				for _, ev := range b.Events {
					out = append(out, ev.Kind.String()+"."+ev.Sub.String()+"."+ev.CallKind.String())
				}
			}
			return out
		}
		s1, s2 := strings.Join(sig("f1"), ";"), strings.Join(sig("f2"), ";")
		if s1 != s2 {
			t.Errorf("f1 vs f2 event sequence differs:\nf1: %s\nf2: %s", s1, s2)
		}
	})

	t.Run("MapKeySixSpellings", func(t *testing.T) {
		src := `package p
func s1(m map[*int]int, k *int) { m[k] = 1 }
func s2(p *map[*int]int, k *int) { (*p)[k] = 1 }
func s3(ms []map[*int]int, k *int) { ms[0][k] = 1 }
func s4(m map[*int]int, k *int) { m[k]++ }
func s5(m map[*int]int, k *int) { m[k] += 2 }
func s6(m map[*int]int, k *int, xs []int) {
	for m[k] = range xs {
	}
}
func s7(m map[*int]int, k *int, ch chan int) {
	select {
	case m[k] = <-ch:
	}
}
`
		epkg := lowerSource(t, src, nil)
		for _, name := range []string{"s1", "s2", "s3", "s4", "s5", "s6", "s7"} {
			f := findFunc(t, epkg, name)
			found := false
			for _, b := range f.Blocks {
				for _, ev := range b.Events {
					if ev.Kind == events.Store && ev.Sub == events.StoreMap {
						keyVal := f.ValOf(ev.OpByRole(events.RoleKey))
						if keyVal != nil && keyVal.Type.String() == "*int" {
							found = true
						}
					}
				}
			}
			if !found {
				t.Errorf("%s did not lower to store.map with *int key:\n%s", name, events.FormatFunc(f, epkg.Fset))
			}
		}
	})

	t.Run("BoxAllSpellings", func(t *testing.T) {
		src := `package p
type T struct{ x int }
func take(a any) {}
func ret(t *T) (any, int) { return t, 0 }
func b1(t *T) { var a any = t; _ = a }
func b2(t *T) { var a any; a = t; _ = a }
func b3(t *T) { var a any; var n int; a, n = t, 1; _, _ = a, n }
func b4(t *T) { take(t) }
func b5(t *T) { _, _ = ret(t) }
func b6(ts []*T) {
	var a any
	for _, a = range ts {
		_ = a
	}
}
`
		epkg := lowerSource(t, src, nil)
		for _, name := range []string{"ret", "b1", "b2", "b3", "b4", "b6"} {
			f := findFunc(t, epkg, name)
			found := false
			for _, b := range f.Blocks {
				for _, ev := range b.Events {
					if ev.Kind == events.Box && ev.Sub == events.BoxConcrete {
						base := f.ValOf(ev.OpByRole(events.RoleBase))
						if base != nil && strings.HasSuffix(base.Type.String(), "*p.T") {
							found = true
						}
					}
				}
			}
			if !found {
				t.Errorf("%s did not emit box.concrete for *p.T:\n%s", name, events.FormatFunc(f, epkg.Fset))
			}
		}
	})

	t.Run("MethodExprValueVsCall", func(t *testing.T) {
		src := `package p
type T struct{}
func (t *T) M() {}
func asVal() func(*T) { return (*T).M }
func asCall(t *T) { (*T).M(t) }
`
		epkg := lowerSource(t, src, nil)
		fv := findFunc(t, epkg, "asVal")
		sawClosure := false
		for _, b := range fv.Blocks {
			for _, ev := range b.Events {
				if ev.Kind == events.Closure && ev.Func != nil && ev.Func.Kind == events.FuncThunk {
					sawClosure = true
				}
			}
		}
		if !sawClosure {
			t.Errorf("asVal missing thunk Closure event:\n%s", events.FormatFunc(fv, epkg.Fset))
		}

		fc := findFunc(t, epkg, "asCall")
		sawStaticCall := false
		for _, b := range fc.Blocks {
			for _, ev := range b.Events {
				if ev.Kind == events.Call && ev.CallKind == events.CallStatic && ev.OpByRole(events.RoleRecv) != 0 {
					sawStaticCall = true
				}
			}
		}
		if !sawStaticCall {
			t.Errorf("asCall missing static Call with RoleRecv:\n%s", events.FormatFunc(fc, epkg.Fset))
		}
	})

	t.Run("VariadicCallAndGo", func(t *testing.T) {
		src := `package p
func sink(xs ...int) {}
func f1() { sink(1, 2) }
func f2() { go sink(1, 2) }
`
		epkg := lowerSource(t, src, nil)
		for _, tc := range []struct {
			name string
			sub  events.SubKind
		}{{"f1", events.CallDirect}, {"f2", events.CallGo}} {
			f := findFunc(t, epkg, tc.name)
			sawVarArgs, sawCall := false, false
			for _, b := range f.Blocks {
				for _, ev := range b.Events {
					if ev.Kind == events.Alloc && ev.Sub == events.AllocVarArgs {
						sawVarArgs = true
					}
					if ev.Kind == events.Call && ev.Sub == tc.sub && ev.CallKind == events.CallStatic {
						sawCall = true
					}
				}
			}
			if !sawVarArgs || !sawCall {
				t.Errorf("%s: varargs=%v call=%v:\n%s", tc.name, sawVarArgs, sawCall, events.FormatFunc(f, epkg.Fset))
			}
		}
	})
}

func TestGhostPlacement(t *testing.T) {
	src := `package p
func f(n int) int {
	x := n
	//pact:assert x >= 0
	for i := 0; i < x; i++ {
		//pact:invariant i >= 0
		x += 0
	}
	return x
}
`
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "p.go", src, parser.ParseComments)
	if err != nil {
		t.Fatal(err)
	}
	var ghosts []lower.GhostHint
	for _, g := range file.Comments {
		for _, c := range g.List {
			if rest, ok := strings.CutPrefix(c.Text, "//pact:"); ok {
				verb, text, _ := strings.Cut(rest, " ")
				ghosts = append(ghosts, lower.GhostHint{
					Pos:    c.Pos(),
					Verb:   verb,
					Text:   text,
					IsLoop: verb == "invariant",
				})
			}
		}
	}
	epkg := lowerSource(t, src, ghosts)
	f := findFunc(t, epkg, "f")
	found := map[string]bool{}
	for _, b := range f.Blocks {
		for _, ev := range b.Events {
			if ev.Kind == events.Ghost && ev.Ghost != nil {
				found[ev.Ghost.Verb] = true
				if ev.Ghost.Locals["x"] == 0 {
					t.Errorf("ghost %s missing local x in Locals", ev.Ghost.Verb)
				}
			}
		}
	}
	if !found["assert"] || !found["invariant"] {
		t.Errorf("expected both assert and invariant ghosts, got %v\n%s", found, events.FormatFunc(f, epkg.Fset))
	}
}

func TestGhostPlacementComplex(t *testing.T) {
	src := `package p

func complex(n int, s []int) int {
	x := n
	if n > 0 {
		x++
		//pact:assert end_of_then
	}
	if n < 0 {
		//pact:assert empty_then
	}
	//pact:assume before_cond_loop
	for x > 0 {
		x--
	}
	//pact:invariant outer_inv
	for i := 0; i < len(s); i++ {
		//pact:invariant inner_inv
		for j := 0; j < i; j++ {
			x += s[j]
		}
	}
	//pact:invariant range_inv
	for _, v := range s {
		x += v
	}
	//pact:invariant inf_inv
	for {
		if x <= 0 {
			break
		}
		x--
	}
	{
		x := 99
		//pact:assert inner_x
		_ = x
	}
	//pact:assert outer_x
	return x
}
`
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "p.go", src, parser.ParseComments)
	if err != nil {
		t.Fatal(err)
	}
	// Collect loops by line to populate LoopPos/ScopePos/EndPos like check does.
	loopByLine := map[int]ast.Stmt{}
	ast.Inspect(file, func(n ast.Node) bool {
		switch s := n.(type) {
		case *ast.ForStmt:
			loopByLine[fset.Position(s.Pos()).Line] = s
		case *ast.RangeStmt:
			loopByLine[fset.Position(s.Pos()).Line] = s
		}
		return true
	})
	var ghosts []lower.GhostHint
	for _, g := range file.Comments {
		for _, c := range g.List {
			if rest, ok := strings.CutPrefix(c.Text, "//pact:"); ok {
				verb, text, _ := strings.Cut(rest, " ")
				h := lower.GhostHint{
					Pos:    c.Pos(),
					Verb:   verb,
					Text:   text,
					IsLoop: verb == "invariant",
				}
				if h.IsLoop {
					ln := fset.Position(c.Pos()).Line
					if lp := loopByLine[ln+1]; lp != nil {
						h.LoopPos = lp.Pos()
						h.EndPos = lp.End()
						h.ScopePos = lp.Pos()
						if fs, ok := lp.(*ast.ForStmt); ok && fs.Body != nil {
							h.ScopePos = fs.Body.Lbrace
						}
					}
				}
				ghosts = append(ghosts, h)
			}
		}
	}

	epkg := lowerSource(t, src, ghosts)
	f := findFunc(t, epkg, "complex")

	type placed struct {
		block *events.Block
		gd    *events.GhostData
	}
	byText := map[string]placed{}
	for _, b := range f.Blocks {
		for _, ev := range b.Events {
			if ev.Kind == events.Ghost && ev.Ghost != nil {
				byText[ev.Ghost.Text] = placed{b, ev.Ghost}
			}
		}
	}

	wantTexts := []string{
		"end_of_then", "empty_then", "before_cond_loop",
		"outer_inv", "inner_inv", "range_inv", "inf_inv",
		"inner_x", "outer_x",
	}
	for _, wt := range wantTexts {
		if _, ok := byText[wt]; !ok {
			t.Fatalf("missing ghost %q\n%s", wt, events.FormatFunc(f, epkg.Fset))
		}
	}

	if got := byText["end_of_then"].block.Comment; got != "if.then" {
		t.Errorf("end_of_then placed in %q, want if.then\n%s", got, events.FormatFunc(f, epkg.Fset))
	}
	if got := byText["empty_then"].block.Comment; got != "if.then" {
		t.Errorf("empty_then placed in %q, want if.then\n%s", got, events.FormatFunc(f, epkg.Fset))
	}
	if got := byText["before_cond_loop"].block.Comment; strings.Contains(got, "for.loop") {
		t.Errorf("before_cond_loop placed inside loop header %q, want pre-loop block\n%s", got, events.FormatFunc(f, epkg.Fset))
	}
	if p := byText["outer_inv"]; p.block.Comment != "for.loop" || len(p.gd.LoopBackPreds) == 0 || p.gd.Locals["i"] == 0 {
		t.Errorf("outer_inv: block=%q backPreds=%v locals[i]=%v", p.block.Comment, p.gd.LoopBackPreds, p.gd.Locals["i"])
	}
	if p := byText["inner_inv"]; p.block.Comment != "for.loop" || p.block.Index == byText["outer_inv"].block.Index || p.gd.Locals["j"] == 0 {
		t.Errorf("inner_inv: block=%d(%q) outer=%d locals[j]=%v", p.block.Index, p.block.Comment, byText["outer_inv"].block.Index, p.gd.Locals["j"])
	}
	if p := byText["range_inv"]; !strings.HasSuffix(p.block.Comment, ".loop") || len(p.gd.LoopBackPreds) == 0 {
		t.Errorf("range_inv: block=%q backPreds=%v", p.block.Comment, p.gd.LoopBackPreds)
	}
	if p := byText["inf_inv"]; p.block.Comment != "for.body" || len(p.gd.LoopBackPreds) == 0 {
		t.Errorf("inf_inv: block=%q backPreds=%v", p.block.Comment, p.gd.LoopBackPreds)
	}
	innerX := byText["inner_x"].gd.Locals["x"]
	outerX := byText["outer_x"].gd.Locals["x"]
	if innerX == 0 || outerX == 0 || innerX == outerX {
		t.Errorf("shadowed x not distinguished: inner_x=%v outer_x=%v", innerX, outerX)
	}
}

func testCorpus(t *testing.T, dir string, patterns ...string) {
	t.Helper()
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	args := append([]string{"vet", "-vettool=" + exe}, patterns...)
	cmd := exec.Command("go", args...)
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), "GOWORK=off", "PACT_LOWER_CORPUS_HELPER=1")
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("go vet %v failed: %v\n%s", patterns, err, out)
	}
	if s := strings.TrimSpace(string(out)); s != "" {
		t.Fatalf("unexpected output for %v:\n%s", patterns, s)
	}
}

func TestCorpusTestdataAndProbes(t *testing.T) {
	root, err := filepath.Abs("../..")
	if err != nil {
		t.Fatal(err)
	}
	testCorpus(t, root, "./testdata/good", "./testdata/bad", "./testdata/general", "./testdata/generalbad", "./testdata/dep", "./testdata/depuser", "./testdata/db", "./testdata/raft", "./testdata/user", "./testdata/wsuser", "./testdata/contracts")
	testCorpus(t, filepath.Join(root, "testdata", "probes"), "./...")
}

func TestCorpusStd(t *testing.T) {
	if testing.Short() {
		t.Skip("skipping full std corpus in -short mode")
	}
	root, err := filepath.Abs("../..")
	if err != nil {
		t.Fatal(err)
	}
	testCorpus(t, root, "std")
}
