package check

import (
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"testing"

	"golang.org/x/tools/go/analysis"
)

func TestShallowEscapeSummary(t *testing.T) {
	const src = `package p

type inner struct{ k int }

var kept *inner

func (i *inner) Keep() { kept = i }

type Sub struct {
	n    int
	buf  []byte
	arr  [4]int
	in   inner
	hook func()
	self interface{ Bump() }
}

var (
	global *Sub
	fn     func()
)

func (x *Sub) Bump()                { x.n++ }
func (x *Sub) WriteBuf(p []byte)    { x.buf = append(x.buf, p...) }
func (x *Sub) ArmSelf()             { x.hook = func() { x.n++ } }
func (x *Sub) SetSelf()             { x.self = x }
func (x *Sub) Leak()                { global = x }
func (x *Sub) Self() *Sub           { return x }
func (x *Sub) View() []int          { return x.arr[:] }
func (x *Sub) NP() *int             { return &x.n }
func (x *Sub) Later() func()        { return func() { x.n++ } }
func (x *Sub) Bumper() func()       { return x.Bump }
func (x *Sub) Spawn()               { go func() { x.n++ }() }
func (x *Sub) Send(ch chan *Sub)    { ch <- x }
func (x *Sub) KeepInner()           { x.in.Keep() }

func Run(f func())   { f() }
func Store(f func()) { fn = f }
`
	fset := token.NewFileSet()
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
	conf := types.Config{Importer: importer.Default()}
	pkg, err := conf.Check("p", fset, []*ast.File{f}, info)
	if err != nil {
		t.Fatal(err)
	}

	facts := map[string]shallowEscapeFact{}
	pass := &analysis.Pass{
		Analyzer:          Analyzer,
		Fset:              fset,
		Files:             []*ast.File{f},
		Pkg:               pkg,
		TypesInfo:         info,
		Report:            func(d analysis.Diagnostic) {},
		ImportPackageFact: func(*types.Package, analysis.Fact) bool { return false },
		ExportPackageFact: func(analysis.Fact) {},
		ImportObjectFact:  func(types.Object, analysis.Fact) bool { return false },
		ExportObjectFact: func(obj types.Object, fact analysis.Fact) {
			if sf, ok := fact.(*shallowEscapeFact); ok {
				if fnObj, ok := obj.(*types.Func); ok {
					facts[fnObj.Name()] = *sf
				}
			}
		},
	}
	if _, err := run(pass, "", nil, false, ""); err != nil {
		t.Fatal(err)
	}

	wantNoEscape := func(name string, slot int, want bool) {
		t.Helper()
		sf := facts[name]
		got := slot < len(sf.Ops) && (sf.Ops[slot]&shallowAll) == shallowAll
		if got != want {
			var bits uint8
			if slot < len(sf.Ops) {
				bits = sf.Ops[slot]
			}
			t.Errorf("%s slot %d: shallowNoEscape=%v (bits=%#x), want %v", name, slot, got, bits, want)
		}
	}

	// Receiver (slot 0) checks:
	wantNoEscape("Bump", 0, true)
	wantNoEscape("WriteBuf", 0, true) // key shallow case: x.buf = append(x.buf, p...)
	wantNoEscape("ArmSelf", 0, false)
	wantNoEscape("SetSelf", 0, false)
	wantNoEscape("Leak", 0, false)
	wantNoEscape("Self", 0, false)
	wantNoEscape("View", 0, false)
	wantNoEscape("NP", 0, false)
	wantNoEscape("Later", 0, false)
	wantNoEscape("Bumper", 0, false)
	wantNoEscape("Spawn", 0, false)
	wantNoEscape("Send", 0, false)
	wantNoEscape("KeepInner", 0, false)

	// Parameter 0 (slot 1) checks:
	wantNoEscape("Run", 1, true)
	wantNoEscape("Store", 1, false)
}
