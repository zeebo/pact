package check

import (
	"os"
	"slices"
	"strings"
	"testing"
)

// TestEverythingDocumented fails when a directive, an operation or a prelude
// token has no entry in the reference.
func TestEverythingDocumented(t *testing.T) {
	b, err := os.ReadFile("../docs/reference.md")
	if err != nil {
		t.Fatal(err)
	}
	ref := string(b)
	verbs := slices.Concat(contractVerbs,
		[]string{Fact, "token", "rule"},                                             // package level
		[]string{"owned", "guarded", "on", "const", "where", "guards", "invariant"}, // types and fields
		[]string{"assume", "assert", "use", "turn", "fold", "unfold"},               // bodies
		[]string{"distrust"}, // workspace
	)
	for _, v := range verbs {
		if !strings.Contains(ref, "\n### `"+v) && !strings.Contains(ref, ", `"+v) {
			t.Errorf("no heading for %q", v)
		}
	}
	for _, op := range slices.Concat(neverOps, []string{"new", "read", "write", "send", "recv", "close", "copy", "addr"}) {
		if !strings.Contains(ref, "| `"+op+"`") {
			t.Errorf("operation %q isn't in a table", op)
		}
	}
	for line := range strings.Lines(prelude) {
		for _, prefix := range []string{"//pact:fact ", "//pact:token affine ", "//pact:token linear ", "//pact:token abstract "} {
			if rest, ok := strings.CutPrefix(line, prefix); ok {
				name, _, _ := strings.Cut(rest, "(")
				if !strings.Contains(ref, "| `"+name+"(") {
					t.Errorf("prelude token %s isn't in the prelude table", name)
				}
			}
		}
	}
}
