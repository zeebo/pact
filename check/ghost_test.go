package check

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
	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/unitchecker"
)

func TestMain(m *testing.M) {
	if os.Getenv("PACT_CHECK_GHOST_CORPUS") == "1" {
		a := &analysis.Analyzer{
			Name: "ghostcheck",
			Doc:  "verify body directive and loop invariant ghost placement and validation",
			Run: func(pass *analysis.Pass) (any, error) {
				if len(pass.Files) == 0 {
					return nil, nil
				}
				c := &checker{
					pass: pass, pkg: pass.Pkg, info: pass.TypesInfo, files: pass.Files, auditMode: true,
					contracts: map[string]*Contract{}, tokens: map[string]*TokenDecl{}, defs: map[string]*Def{}, ops: map[string]*TypeOp{},
					invariants: map[string][]Invariant{}, structInvariants: map[string][]Invariant{}, zeroUnsafeInv: map[string]bool{}, elemInvariants: map[string][]Invariant{}, zeroUnsafeElem: map[string]bool{}, mapInvariants: map[string][]Invariant{}, fieldElemInvariants: map[string][]Invariant{}, fieldMapInvariants: map[string][]Invariant{}, varInvariants: map[*types.Var][]Invariant{}, loopInvs: map[ast.Stmt][]directive{}, litDirs: map[*ast.FuncLit][]directive{}, litVar: map[*ast.FuncLit]*types.Var{}, pure: map[string]bool{}, pureDefs: map[string][]pureDef{}, pureCallDefs: map[string]pureDef{}, pureZero: map[string]term{},
					rules:  new([]Rule),
					consts: map[string]bool{}, assumedConsts: map[string]bool{}, confined: map[string]bool{}, owned: map[string]bool{}, recovers: map[string]bool{}, special: map[string]bool{},
					side: map[string]*types.Package{}, sidePaths: map[string]bool{},
					sideDefs: map[string]bool{}, sideOps: map[string]bool{}, sideConsts: map[string]bool{}, sideConfined: map[string]bool{}, sideOwned: map[string]bool{},
					sideInvariants: map[string]bool{}, sideStructInvariants: map[string]bool{}, sideZeroUnsafeInv: map[string]bool{}, sideElemInvariants: map[string]bool{}, sideZeroUnsafeElem: map[string]bool{}, sideMapInvariants: map[string]bool{}, sideFieldElemInvariants: map[string]bool{}, sideFieldMapInvariants: map[string]bool{}, sideRules: map[string]bool{},
					distrust: map[string]bool{},
					externs:  map[ast.Expr]bool{}, body: map[token.Pos]directive{}, used: map[token.Pos]bool{}, seen: map[errKey]bool{},
					addrs: map[*types.Var]*types.Var{}, inferredNoPanic: map[*types.Func]noPanicFact{}, inferredNever: map[*types.Func]neverFact{}, inferredShallow: map[*types.Func]shallowEscapeFact{}, neverClosed: map[*types.Var]bool{},
					zeroTypeParams: map[*types.Func]zeroTypeParamFact{}, newReqCache: map[types.Type]bool{}, specialCache: map[types.Type]bool{},
				}
				c.collect()
				epkg := c.eventsPkg()
				if epkg == nil {
					return nil, fmt.Errorf("%s: eventsPkg returned nil", pass.Pkg.Path())
				}
				placed := map[token.Pos]*events.Block{}
				for _, ef := range epkg.Funcs {
					if errs := events.Validate(ef, pass.Fset); len(errs) > 0 {
						return nil, fmt.Errorf("%s.%s: validate: %v", pass.Pkg.Path(), ef.Name, errs[0])
					}
					for _, b := range ef.Blocks {
						for _, ev := range b.Events {
							if ev.Kind == events.Ghost && ev.Ghost != nil {
								placed[ev.Ghost.Pos] = b
							}
						}
					}
				}
				inFuncBody := func(pos token.Pos) bool {
					for _, f := range pass.Files {
						for _, d := range f.Decls {
							if fd, ok := d.(*ast.FuncDecl); ok && fd.Body != nil {
								if pos >= fd.Body.Lbrace && pos <= fd.Body.Rbrace {
									return true
								}
							}
						}
					}
					return false
				}
				for pos, d := range c.body {
					if inFuncBody(pos) && placed[pos] == nil {
						return nil, fmt.Errorf("%s: body directive //pact:%s %s at %s not placed", pass.Pkg.Path(), d.verb, d.text, pass.Fset.Position(pos))
					}
				}
				for _, ds := range c.loopInvs {
					for _, d := range ds {
						b := placed[d.pos]
						if b == nil {
							return nil, fmt.Errorf("%s: loop invariant //pact:%s %s at %s not placed", pass.Pkg.Path(), d.verb, d.text, pass.Fset.Position(d.pos))
						}
						if !strings.HasSuffix(b.Comment, ".loop") && b.Comment != "for.body" {
							return nil, fmt.Errorf("%s: loop invariant at %s placed in non-loop block %q", pass.Pkg.Path(), pass.Fset.Position(d.pos), b.Comment)
						}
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

func TestGhostPlacementCorpus(t *testing.T) {
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	root, err := filepath.Abs("..")
	if err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("go", "vet", "-vettool="+exe,
		"./testdata/good", "./testdata/bad", "./testdata/general", "./testdata/generalbad",
		"./testdata/dep", "./testdata/depuser", "./testdata/db", "./testdata/raft",
		"./testdata/user", "./testdata/wsuser", "./testdata/contracts")
	cmd.Dir = root
	cmd.Env = append(os.Environ(), "GOWORK=off", "PACT_CHECK_GHOST_CORPUS=1")
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("ghost corpus check failed: %v\n%s", err, out)
	}
}

func TestGhostPlacementOnTestdata(t *testing.T) {
	pkgs := []string{
		"../testdata/db",
		"../testdata/dep",
	}
	for _, dir := range pkgs {
		t.Run(filepath.Base(dir), func(t *testing.T) {
			matches, err := filepath.Glob(filepath.Join(dir, "*.go"))
			if err != nil || len(matches) == 0 {
				t.Fatalf("glob %s: %v", dir, err)
			}
			fset := token.NewFileSet()
			var files []*ast.File
			for _, m := range matches {
				if strings.HasSuffix(m, "_test.go") {
					continue
				}
				f, err := parser.ParseFile(fset, m, nil, parser.ParseComments)
				if err != nil {
					t.Fatal(err)
				}
				files = append(files, f)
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
			pkg, err := conf.Check(filepath.Base(dir), fset, files, info)
			if err != nil {
				t.Fatal(err)
			}
			pass := &analysis.Pass{
				Analyzer:          Analyzer,
				Fset:              fset,
				Files:             files,
				Pkg:               pkg,
				TypesInfo:         info,
				Report:            func(analysis.Diagnostic) {},
				ImportPackageFact: func(*types.Package, analysis.Fact) bool { return false },
				ExportPackageFact: func(analysis.Fact) {},
				ImportObjectFact:  func(types.Object, analysis.Fact) bool { return false },
				ExportObjectFact:  func(types.Object, analysis.Fact) {},
			}
			c := &checker{
				pass: pass, pkg: pass.Pkg, info: pass.TypesInfo, files: pass.Files,
				contracts: map[string]*Contract{}, tokens: map[string]*TokenDecl{}, defs: map[string]*Def{}, ops: map[string]*TypeOp{},
				invariants: map[string][]Invariant{}, structInvariants: map[string][]Invariant{}, zeroUnsafeInv: map[string]bool{}, elemInvariants: map[string][]Invariant{}, zeroUnsafeElem: map[string]bool{}, mapInvariants: map[string][]Invariant{}, fieldElemInvariants: map[string][]Invariant{}, fieldMapInvariants: map[string][]Invariant{}, varInvariants: map[*types.Var][]Invariant{}, loopInvs: map[ast.Stmt][]directive{}, litDirs: map[*ast.FuncLit][]directive{}, litVar: map[*ast.FuncLit]*types.Var{}, pure: map[string]bool{}, pureDefs: map[string][]pureDef{}, pureCallDefs: map[string]pureDef{}, pureZero: map[string]term{},
				rules:  new([]Rule),
				consts: map[string]bool{}, assumedConsts: map[string]bool{}, confined: map[string]bool{}, owned: map[string]bool{}, recovers: map[string]bool{}, special: map[string]bool{},
				side: map[string]*types.Package{}, sidePaths: map[string]bool{},
				sideDefs: map[string]bool{}, sideOps: map[string]bool{}, sideConsts: map[string]bool{}, sideConfined: map[string]bool{}, sideOwned: map[string]bool{},
				sideInvariants: map[string]bool{}, sideStructInvariants: map[string]bool{}, sideZeroUnsafeInv: map[string]bool{}, sideElemInvariants: map[string]bool{}, sideZeroUnsafeElem: map[string]bool{}, sideMapInvariants: map[string]bool{}, sideFieldElemInvariants: map[string]bool{}, sideFieldMapInvariants: map[string]bool{}, sideRules: map[string]bool{},
				distrust: map[string]bool{},
				externs:  map[ast.Expr]bool{}, body: map[token.Pos]directive{}, used: map[token.Pos]bool{}, seen: map[errKey]bool{},
				addrs: map[*types.Var]*types.Var{}, inferredNoPanic: map[*types.Func]noPanicFact{}, inferredNever: map[*types.Func]neverFact{}, inferredShallow: map[*types.Func]shallowEscapeFact{}, neverClosed: map[*types.Var]bool{},
				zeroTypeParams: map[*types.Func]zeroTypeParamFact{}, newReqCache: map[types.Type]bool{}, specialCache: map[types.Type]bool{},
			}
			c.collect()
			epkg := c.eventsPkg()
			if epkg == nil {
				t.Fatal("eventsPkg returned nil")
			}

			placed := map[token.Pos]bool{}
			for _, ef := range epkg.Funcs {
				if errs := events.Validate(ef, fset); len(errs) > 0 {
					t.Errorf("%s: validate: %v", ef.Name, errs[0])
				}
				for _, b := range ef.Blocks {
					for _, ev := range b.Events {
						if ev.Kind == events.Ghost && ev.Ghost != nil {
							placed[ev.Ghost.Pos] = true
						}
					}
				}
			}

			// Verify every body directive inside a function body was placed.
			inFuncBody := func(pos token.Pos) bool {
				for _, f := range files {
					for _, d := range f.Decls {
						if fd, ok := d.(*ast.FuncDecl); ok && fd.Body != nil {
							if pos >= fd.Body.Lbrace && pos <= fd.Body.Rbrace {
								return true
							}
						}
					}
				}
				return false
			}
			for pos, d := range c.body {
				if inFuncBody(pos) && !placed[pos] {
					t.Errorf("body directive //pact:%s %s at %s was not placed", d.verb, d.text, fset.Position(pos))
				}
			}
			for _, ds := range c.loopInvs {
				for _, d := range ds {
					if !placed[d.pos] {
						t.Errorf("loop invariant //pact:%s %s at %s was not placed", d.verb, d.text, fset.Position(d.pos))
					}
				}
			}
		})
	}
}
