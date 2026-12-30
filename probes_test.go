package pact_test

import (
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"testing"
)

// TestProbes runs pactvet over the probe corpus in testdata/probes and checks
// every top-level function's verdict against testdata/probes/baseline.txt.
func TestProbes(t *testing.T) {
	tool := filepath.Join(t.TempDir(), "pactvet")
	if out, err := exec.Command("go", "build", "-o", tool, "./cmd/pactvet").CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}

	probeRoot := filepath.Join("testdata", "probes")
	baseBytes, err := os.ReadFile(filepath.Join(probeRoot, "baseline.txt"))
	if err != nil {
		t.Fatal(err)
	}
	type funcKey struct {
		file string
		name string
	}
	want := map[funcKey]string{}
	for line := range strings.Lines(string(baseBytes)) {
		fields := strings.Fields(line)
		if len(fields) == 0 {
			continue
		}
		if len(fields) != 3 || (fields[2] != "accepted" && fields[2] != "REPORTED") {
			t.Fatalf("baseline.txt: bad line %q", strings.TrimSpace(line))
		}
		want[funcKey{fields[0], fields[1]}] = fields[2]
	}

	cmd := exec.Command("go", "vet", "-vettool="+tool, "./...")
	cmd.Dir = probeRoot
	cmd.Env = append(os.Environ(), "GOWORK=off")
	out, _ := cmd.CombinedOutput()

	diagRE := regexp.MustCompile(`^(?:vet: )?(?:\./)?(\S+\.go):(\d+):\d+: (.*)$`)
	type diag struct {
		line int
		msg  string
	}
	diags := map[string][]diag{}
	for line := range strings.Lines(string(out)) {
		s := strings.TrimSpace(line)
		if s == "" || strings.HasPrefix(s, "#") {
			continue
		}
		m := diagRE.FindStringSubmatch(s)
		if m == nil {
			t.Errorf("unexpected vet output: %s", s)
			continue
		}
		ln, _ := strconv.Atoi(m[2])
		rel := filepath.ToSlash(filepath.Clean(m[1]))
		diags[rel] = append(diags[rel], diag{ln, m[3]})
	}

	funcRE := regexp.MustCompile(`^func (?:\([^)]*\) )?([A-Za-z0-9_]+)`)
	got := map[funcKey]string{}
	msgs := map[funcKey][]string{}

	entries, err := os.ReadDir(probeRoot)
	if err != nil {
		t.Fatal(err)
	}
	for _, ent := range entries {
		if !ent.IsDir() {
			continue
		}
		files, err := filepath.Glob(filepath.Join(probeRoot, ent.Name(), "*.go"))
		if err != nil {
			t.Fatal(err)
		}
		slices.Sort(files)
		for _, f := range files {
			rel, err := filepath.Rel(probeRoot, f)
			if err != nil {
				t.Fatal(err)
			}
			rel = filepath.ToSlash(rel)
			src, err := os.ReadFile(f)
			if err != nil {
				t.Fatal(err)
			}
			type span struct {
				start int
				name  string
			}
			var funcs []span
			ln := 0
			for line := range strings.Lines(string(src)) {
				ln++
				if m := funcRE.FindStringSubmatch(line); m != nil {
					funcs = append(funcs, span{ln, m[1]})
				}
			}
			byFunc := map[string][]string{}
			for _, d := range diags[rel] {
				owner := ""
				for i, sp := range funcs {
					end := 1 << 30
					if i+1 < len(funcs) {
						end = funcs[i+1].start
					}
					if sp.start <= d.line && d.line < end {
						owner = sp.name
						break
					}
				}
				if owner == "" {
					t.Errorf("%s:%d: diagnostic outside any function: %s", rel, d.line, d.msg)
					continue
				}
				byFunc[owner] = append(byFunc[owner], d.msg)
			}
			for _, sp := range funcs {
				k := funcKey{rel, sp.name}
				if len(byFunc[sp.name]) > 0 {
					got[k] = "REPORTED"
					msgs[k] = byFunc[sp.name]
				} else {
					got[k] = "accepted"
				}
			}
		}
	}

	mismatches := 0
	for k, w := range want {
		g, ok := got[k]
		if !ok {
			t.Errorf("missing probe function %s %s", k.file, k.name)
			mismatches++
			continue
		}
		if g != w {
			extra := ""
			if len(msgs[k]) > 0 {
				extra = " (" + msgs[k][0] + ")"
			}
			t.Errorf("%s %s: got %s, want %s%s", k.file, k.name, g, w, extra)
			mismatches++
		}
	}
	for k := range got {
		if _, ok := want[k]; !ok {
			t.Errorf("extra probe function not in baseline.txt: %s %s", k.file, k.name)
			mismatches++
		}
	}
	t.Logf("%d probe functions checked, %d mismatches", len(want), mismatches)
}
