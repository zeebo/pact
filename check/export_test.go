package check

import (
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"reflect"
	"strings"
	"testing"

	"golang.org/x/tools/go/analysis"
)

type memImporter struct {
	pkgs map[string]*types.Package
	std  types.Importer
}

func (m memImporter) Import(path string) (*types.Package, error) {
	if p := m.pkgs[path]; p != nil {
		return p, nil
	}
	return m.std.Import(path)
}

type pkgRunResult struct {
	pkg     *types.Package
	diags   []analysis.Diagnostic
	pkgFact *exports
}

// runPackages type-checks and runs Analyzer in order over synthetic packages,
// propagating PackageFacts and ObjectFacts the same way unitchecker does
// (dropping indirect PackageFacts while keeping direct PackageFacts and ObjectFacts).
func runPackages(t *testing.T, order []string, sources map[string]string) map[string]pkgRunResult {
	t.Helper()
	fset := token.NewFileSet()
	pkgs := map[string]*types.Package{}
	pkgFacts := map[*types.Package]map[reflect.Type]analysis.Fact{}
	objFacts := map[types.Object]map[reflect.Type]analysis.Fact{}
	imp := memImporter{pkgs: pkgs, std: importer.Default()}
	out := map[string]pkgRunResult{}

	for _, path := range order {
		src := sources[path]
		f, err := parser.ParseFile(fset, path+"/"+path+".go", src, parser.ParseComments)
		if err != nil {
			t.Fatalf("parse %s: %v", path, err)
		}
		info := &types.Info{
			Types:      map[ast.Expr]types.TypeAndValue{},
			Instances:  map[*ast.Ident]types.Instance{},
			Defs:       map[*ast.Ident]types.Object{},
			Uses:       map[*ast.Ident]types.Object{},
			Implicits:  map[ast.Node]types.Object{},
			Selections: map[*ast.SelectorExpr]*types.Selection{},
			Scopes:     map[ast.Node]*types.Scope{},
		}
		conf := types.Config{Importer: imp}
		pkg, err := conf.Check(path, fset, []*ast.File{f}, info)
		if err != nil {
			t.Fatalf("typecheck %s: %v", path, err)
		}
		pkgs[path] = pkg

		direct := map[*types.Package]bool{pkg: true}
		for _, p := range pkg.Imports() {
			direct[p] = true
		}

		var diags []analysis.Diagnostic
		pass := &analysis.Pass{
			Analyzer:  Analyzer,
			Fset:      fset,
			Files:     []*ast.File{f},
			Pkg:       pkg,
			TypesInfo: info,
			Report: func(d analysis.Diagnostic) {
				diags = append(diags, d)
			},
			ImportPackageFact: func(p *types.Package, fact analysis.Fact) bool {
				if !direct[p] {
					return false // matches internal/facts: only direct PackageFacts survive
				}
				if m := pkgFacts[p]; m != nil {
					if v := m[reflect.TypeOf(fact)]; v != nil {
						reflect.ValueOf(fact).Elem().Set(reflect.ValueOf(v).Elem())
						return true
					}
				}
				return false
			},
			ExportPackageFact: func(fact analysis.Fact) {
				if pkgFacts[pkg] == nil {
					pkgFacts[pkg] = map[reflect.Type]analysis.Fact{}
				}
				pkgFacts[pkg][reflect.TypeOf(fact)] = fact
			},
			ImportObjectFact: func(obj types.Object, fact analysis.Fact) bool {
				if m := objFacts[obj]; m != nil {
					if v := m[reflect.TypeOf(fact)]; v != nil {
						reflect.ValueOf(fact).Elem().Set(reflect.ValueOf(v).Elem())
						return true
					}
				}
				return false
			},
			ExportObjectFact: func(obj types.Object, fact analysis.Fact) {
				if objFacts[obj] == nil {
					objFacts[obj] = map[reflect.Type]analysis.Fact{}
				}
				objFacts[obj][reflect.TypeOf(fact)] = fact
			},
		}
		if _, err := Analyzer.Run(pass); err != nil {
			t.Fatalf("analyze %s: %v", path, err)
		}
		var ef *exports
		if m := pkgFacts[pkg]; m != nil {
			ef, _ = m[reflect.TypeOf((*exports)(nil))].(*exports)
		}
		out[path] = pkgRunResult{pkg: pkg, diags: diags, pkgFact: ef}
	}
	return out
}

func TestExportPruningAndTransitivity(t *testing.T) {
	res := runPackages(t, []string{"a", "b", "c", "internal"}, map[string]string{
		"a": `package a

//pact:token linear Open(it *Iter)
//pact:token linear Ready(x int)

type Iter struct{}

//pact:assume nopanic
//pact:assume provides Open(it)
func NewIter() (it *Iter) { return &Iter{} }

//pact:assume nopanic
//pact:requires Open(it)
func (it *Iter) Close() {
	//pact:use Open(it)
}
`,
		"b": `package b

import "a"

//pact:provides a.Open(it)
func Make() (it *a.Iter) { return a.NewIter() }

//pact:assume nopanic
//pact:assume provides a.Ready(x)
func Prep(x int) {}
`,
		"c": `package c

import "b"

func badLeakIter() {
	_ = b.Make()
}

func badLeakToken() {
	b.Prep(1)
}

func okCloseIter() {
	it := b.Make()
	it.Close()
}
`,
		"internal": `package internal

import "a"

func helper() {
	it := a.NewIter()
	it.Close()
}

func Public(x int) int {
	helper()
	return x + 1
}
`,
	})

	if len(res["a"].diags) != 0 || len(res["b"].diags) != 0 || len(res["internal"].diags) != 0 {
		t.Fatalf("unexpected diagnostics: a=%v b=%v internal=%v", res["a"].diags, res["b"].diags, res["internal"].diags)
	}
	if res["internal"].pkgFact != nil {
		t.Fatalf("internal should not export any package fact, got %+v", res["internal"].pkgFact)
	}
	var msgs []string
	for _, d := range res["c"].diags {
		msgs = append(msgs, d.Message)
	}
	if len(msgs) != 2 || !strings.Contains(msgs[0]+msgs[1], "Open") || !strings.Contains(msgs[0]+msgs[1], "Ready") {
		t.Fatalf("expected Open and Ready leak diagnostics in c, got %v", msgs)
	}
}

func TestInferNoPanicPreFilterSoundness(t *testing.T) {
	res := runPackages(t, []string{"leaf", "caller"}, map[string]string{
		"leaf": `package leaf

func helper(p *int) int {
	if p == nil {
		panic("nil")
	}
	return *p
}

func CondNonNil(p *int) int {
	return helper(p)
}

func StraightLinePanic() {
	panic("always")
}

func unusedHelper() int {
	return 1
}
`,
		"caller": `package caller

import "leaf"

//pact:nopanic
func okCond() int {
	x := 1
	return leaf.CondNonNil(&x)
}

//pact:nopanic
func badAlways() {
	leaf.StraightLinePanic()
}
`,
	})

	if len(res["leaf"].diags) != 0 {
		t.Fatalf("unexpected leaf diagnostics: %v", res["leaf"].diags)
	}
	if len(res["caller"].diags) != 1 || !strings.Contains(res["caller"].diags[0].Message, "StraightLinePanic may panic") {
		t.Fatalf("expected single StraightLinePanic diagnostic in caller, got %v", res["caller"].diags)
	}
}

func TestCrossPackageGuardedAnonStruct(t *testing.T) {
	res := runPackages(t, []string{"store", "user"}, map[string]string{
		"store": `package store

import "sync"

type WrapMu struct {
	sync.RWMutex
}

type Store struct {
	//pact:guarded
	Mu struct {
		WrapMu
		N int
	}
}

//pact:writes s.Mu
func (s *Store) IncLocked() { s.Mu.N++ }
`,
		"user": `package user

import "store"

func ok(s *store.Store) int {
	s.Mu.Lock()
	s.Mu.N++
	s.IncLocked()
	s.Mu.Unlock()

	s.Mu.RLock()
	defer s.Mu.RUnlock()
	return s.Mu.N
}

func badNoLock(s *store.Store) int {
	return s.Mu.N
}

func badWriteUnderRLock(s *store.Store) {
	s.Mu.RLock()
	defer s.Mu.RUnlock()
	s.Mu.N++
}
`,
	})

	if len(res["store"].diags) != 0 {
		t.Fatalf("unexpected store diagnostics: %v", res["store"].diags)
	}
	if len(res["user"].diags) != 2 {
		t.Fatalf("expected 2 diagnostics in user, got %v", res["user"].diags)
	}
	if !strings.Contains(res["user"].diags[0].Message, "needs read Own(s.Mu)") {
		t.Fatalf("unexpected first diagnostic: %v", res["user"].diags[0])
	}
	if !strings.Contains(res["user"].diags[1].Message, "needs Own(s.Mu)") {
		t.Fatalf("unexpected second diagnostic: %v", res["user"].diags[1])
	}
}

func TestCrossPackageConfined(t *testing.T) {
	res := runPackages(t, []string{"store", "user"}, map[string]string{
		"store": `package store

import "sync"

type Store struct {
	//pact:guarded
	Mu struct {
		sync.RWMutex
		//pact:confined
		Items map[string]int
	}
}

//pact:reads s.Mu
//pact:confined read r to Own(s.Mu)
func (s *Store) View() (r map[string]int) {
	return s.Mu.Items
}
`,
		"user": `package user

import (
	"maps"
	"store"
)

func ok(s *store.Store, ext map[string]int) map[string]int {
	func() {
		s.Mu.Lock()
		defer s.Mu.Unlock()
		s.Mu.Items = maps.Clone(ext)
		if s.Mu.Items != nil {
			s.Mu.Items["k"] = 1
		}
	}()

	s.Mu.RLock()
	defer s.Mu.RUnlock()
	v := s.View()
	_ = v["k"]
	return maps.Clone(v)
}

func bad(s *store.Store, ext map[string]int) map[string]int {
	var v map[string]int
	func() {
		s.Mu.Lock()
		defer s.Mu.Unlock()
		s.Mu.Items = ext
		v = s.View()
		v["k"] = 2
	}()
	_ = v["k"]
	return v
}
`,
	})

	if len(res["store"].diags) != 0 {
		t.Fatalf("unexpected store diagnostics: %v", res["store"].diags)
	}
	if len(res["user"].diags) != 4 {
		t.Fatalf("expected 4 diagnostics in user, got %v", res["user"].diags)
	}
	wants := []string{
		"may alias it outside its guard",
		"read-only confined view",
		"reading through v needs read Own(s.Mu)",
		"returning v would escape its guard Own(s.Mu)",
	}
	for i, w := range wants {
		if !strings.Contains(res["user"].diags[i].Message, w) {
			t.Fatalf("diag[%d] = %q, want substring %q", i, res["user"].diags[i].Message, w)
		}
	}
}

func TestReachableExportPkgsPolymorphicGenerics(t *testing.T) {
	res := runPackages(t, []string{"poly"}, map[string]string{
		"poly": `package poly

type Maybe[T any] struct {
	v  T
	ok bool
}

func (m Maybe[T]) Or(other Maybe[T]) Maybe[T] {
	if m.ok {
		return m
	}
	return other
}

func Some[T any](v T) Maybe[T] {
	return Maybe[T]{v: v, ok: true}
}
`,
	})
	if len(res["poly"].diags) != 0 {
		t.Fatalf("unexpected diagnostics: %v", res["poly"].diags)
	}
}

func TestAuditOnRecvProvides(t *testing.T) {
	fset := token.NewFileSet()
	src := `package p

//pact:fact Blessed(n int)

//pact:on recv provides Blessed(v) if ok
type blessings chan int
`
	f, err := parser.ParseFile(fset, "p.go", src, parser.ParseComments)
	if err != nil {
		t.Fatal(err)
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
	pkg, err := (&types.Config{}).Check("p", fset, []*ast.File{f}, info)
	if err != nil {
		t.Fatal(err)
	}
	var diags []string
	pass := &analysis.Pass{
		Analyzer:          Analyzer,
		Fset:              fset,
		Files:             []*ast.File{f},
		Pkg:               pkg,
		TypesInfo:         info,
		Report:            func(d analysis.Diagnostic) { diags = append(diags, d.Message) },
		ImportPackageFact: func(*types.Package, analysis.Fact) bool { return false },
		ExportPackageFact: func(analysis.Fact) {},
		ImportObjectFact:  func(types.Object, analysis.Fact) bool { return false },
		ExportObjectFact:  func(types.Object, analysis.Fact) {},
	}
	if _, err := run(pass, "", nil, true, ""); err != nil {
		t.Fatal(err)
	}
	if len(diags) != 1 || !strings.Contains(diags[0], "audit: on recv provides Blessed(v) if ok") {
		t.Fatalf("expected audit report for on recv provides, got %v", diags)
	}
}
