package events_test

import (
	"go/parser"
	"go/token"
	"path/filepath"
	"strings"
	"testing"

	"github.com/zeebo/pact/internal/events"
)

// TestImportBoundary enforces the architecture rule that package events must
// never depend on go/ast, go/ssa, lower, or check.
func TestImportBoundary(t *testing.T) {
	files, err := filepath.Glob("*.go")
	if err != nil {
		t.Fatal(err)
	}
	fset := token.NewFileSet()
	forbidden := []string{
		"go/ast",
		"golang.org/x/tools/go/ssa",
		"github.com/zeebo/pact/internal/lower",
		"github.com/zeebo/pact/check",
	}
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
			for _, bad := range forbidden {
				if p == bad || strings.HasPrefix(p, bad+"/") {
					t.Errorf("%s imports forbidden package %q", file, p)
				}
			}
		}
	}
}

func TestParseAndValidate(t *testing.T) {
	prog := `
func Demo (x: int, p: *int)
b0:
  v1 = alloc.local <int>
  store.mem addr:v1 val:x
  v2 = load.mem addr:v1
  ghost assert x >= 0
  if cond:true -> b1, b2
b1:
  return result0:v2
b2:
  panic val:nil
`
	f, err := events.Parse(prog)
	if err != nil {
		t.Fatalf("Parse: %v", err)
	}
	if errs := events.Validate(f, nil); len(errs) > 0 {
		t.Fatalf("Validate: %v", errs)
	}
	out := events.FormatFunc(f, nil)
	for _, want := range []string{
		"func Demo",
		"alloc.local <int>",
		"store.mem addr:",
		"load.mem addr:",
		"ghost assert x >= 0",
		"if cond:true:bool -> b1, b2",
		"return result0:",
		"panic val:nil:",
	} {
		if !strings.Contains(out, want) {
			t.Errorf("formatted output missing %q:\n%s", want, out)
		}
	}
}

func TestValidateRejectsBrokenIR(t *testing.T) {
	// Missing terminator.
	f := events.NewFunc("bad", nil)
	f.Blocks = []*events.Block{{
		Index: 0,
		Events: []events.Event{
			{Kind: events.RunDefers},
		},
	}}
	if errs := events.Validate(f, nil); len(errs) == 0 {
		t.Fatalf("expected error for block without terminator")
	}

	// Use before def in same block.
	f2, err := events.Parse("func Bad (x: int)\nb0:\n  v1 = alloc.local <int>\n  return result0:v1\n")
	if err != nil {
		t.Fatal(err)
	}
	// Swap events so return comes before alloc (with jump instead to test def order).
	f2.Blocks[0].Events = []events.Event{
		{Kind: events.Store, Sub: events.StoreMem, Ops: []events.Operand{
			{Role: events.RoleAddr, Val: f2.Blocks[0].Events[0].Result},
			{Role: events.RoleValue, Val: f2.Params[0]},
		}},
		f2.Blocks[0].Events[0],
		{Kind: events.Return},
	}
	f2.Vals[f2.Blocks[0].Events[1].Result].DefEvent = 1
	if errs := events.Validate(f2, nil); len(errs) == 0 {
		t.Fatalf("expected use-before-def error")
	}
}
