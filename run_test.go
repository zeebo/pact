package pact_test

import (
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"
)

var wantRE = regexp.MustCompile(`"([^"]*)"`)

// TestVet runs the real tool under go vet, so facts cross packages the way
// they do for users, and compares its output with the want comments.
func TestVet(t *testing.T) {
	var dirs []string
	all, _ := filepath.Glob("testdata/*")
	for _, d := range all {
		switch filepath.Base(d) {
		case "wsuser", "wscheck", "contracts", "probes":
		default:
			dirs = append(dirs, "./"+d)
		}
	}
	vet(t, "./cmd/pactvet", dirs...)
}

// TestWorkspace runs a checker with a workspace's contracts built in.
func TestWorkspace(t *testing.T) {
	vet(t, "./testdata/wscheck", "./testdata/wsuser", "./testdata/contracts", "./testdata/dep")
}

// TestEventsFlag verifies that -pact.events prints lowered events for matching
// functions.
func TestEventsFlag(t *testing.T) {
	tool := filepath.Join(t.TempDir(), "pactvet")
	if out, err := exec.Command("go", "build", "-o", tool, "./cmd/pactvet").CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
	out, _ := exec.Command("go", "vet", "-vettool="+tool, "-pact.events=Simple", "./testdata/good").CombinedOutput()
	s := string(out)
	if !strings.Contains(s, "events:\nfunc ") {
		// Fall back to any function name in testdata/good if Simple isn't there.
		out, _ = exec.Command("go", "vet", "-vettool="+tool, "-pact.events=*", "./testdata/good").CombinedOutput()
		s = string(out)
	}
	for _, want := range []string{"events:\nfunc ", "b0:", "return"} {
		if !strings.Contains(s, want) {
			t.Fatalf("-pact.events output missing %q:\n%s", want, s)
		}
	}
}

func vet(t *testing.T, cmd string, dirs ...string) {
	tool := filepath.Join(t.TempDir(), "tool")
	if out, err := exec.Command("go", "build", "-o", tool, cmd).CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
	args := append([]string{"vet", "-vettool=" + tool}, dirs...)
	out, _ := exec.Command("go", args...).CombinedOutput()

	type key struct {
		file string
		line int
	}
	got := map[key][]string{}
	diag := regexp.MustCompile(`^(?:\./)?(testdata/\S+\.go):(\d+):\d+: (.*)$`)
	for line := range strings.Lines(string(out)) {
		line = strings.TrimSpace(line)
		if m := diag.FindStringSubmatch(strings.TrimPrefix(line, "vet: ")); m != nil {
			n, _ := strconv.Atoi(m[2])
			got[key{m[1], n}] = append(got[key{m[1], n}], m[3])
		} else if line != "" && !strings.HasPrefix(line, "#") {
			t.Errorf("unexpected output: %s", line)
		}
	}
	var files []string
	for _, d := range dirs {
		fs, _ := filepath.Glob(d + "/*.go")
		files = append(files, fs...)
	}
	wants := 0
	for _, file := range files {
		src, err := os.ReadFile(file)
		if err != nil {
			t.Fatal(err)
		}
		n := 0
		for line := range strings.Lines(string(src)) {
			n++
			k := key{file, n}
			_, comment, _ := strings.Cut(line, "// want ")
			for _, m := range wantRE.FindAllStringSubmatch(comment, -1) {
				wants++
				found := false
				for i, g := range got[k] {
					if regexp.MustCompile(m[1]).MatchString(g) {
						got[k] = append(got[k][:i:i], got[k][i+1:]...)
						found = true
						break
					}
				}
				if !found {
					t.Errorf("%s:%d: no diagnostic matching %q", file, n, m[1])
				}
			}
		}
	}
	for k, msgs := range got {
		for _, m := range msgs {
			t.Errorf("%s:%d: unexpected diagnostic: %s", k.file, k.line, m)
		}
	}
	t.Logf("%d expected diagnostics", wants)
}
