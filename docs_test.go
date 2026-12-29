package pact_test

import (
	"fmt"
	"go/format"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"
)

// TestDocs checks the Go code in the documentation. The blocks under one
// heading make up one package. A comment "// error: text" says that pact
// reports text on that line, and it must report nothing else. A block after
// "<!-- not checked -->" is skipped.
func TestDocs(t *testing.T) {
	tool := filepath.Join(t.TempDir(), "tool")
	if out, err := exec.Command("go", "build", "-o", tool, "./cmd/pactvet").CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
	root := t.TempDir()
	initModule := exec.Command("go", "mod", "init", "pact-docs")
	initModule.Dir = root
	initModule.Env = append(initModule.Environ(), "GOWORK=off")
	if out, err := initModule.CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}

	files, _ := filepath.Glob("docs/*.md")
	files = append(files, "README.md")
	std := regexp.MustCompile(`\b(bytes|errors|fmt|io|log|maps|os|slices|sync)\.[A-Z]`)
	comment := regexp.MustCompile(`//.*`)
	want := map[string]string{} // "dir/file:line" to error text
	where := map[string]string{}
	var dirs []string
	for _, file := range files {
		src, err := os.ReadFile(file)
		if err != nil {
			t.Fatal(err)
		}
		heading, code := "", ""
		flush := func() {
			if code == "" {
				return
			}
			imports := map[string]bool{}
			for _, m := range std.FindAllStringSubmatch(comment.ReplaceAllString(code, ""), -1) {
				imports[m[1]] = true
			}
			head := "package doc\n"
			for _, p := range slices.Sorted(maps.Keys(imports)) {
				head += fmt.Sprintf("import %q\n", p)
			}
			dir := filepath.Join(root, fmt.Sprintf("d%02d", len(dirs)))
			dirs = append(dirs, "./"+filepath.Base(dir))
			where[filepath.Base(dir)] = file + ": " + heading
			all := head + code
			if _, err := format.Source([]byte(all)); err != nil {
				t.Errorf("%s: %s: %v", file, heading, err)
			}
			os.MkdirAll(dir, 0o777)
			os.WriteFile(filepath.Join(dir, "doc.go"), []byte(all), 0o666)
			for i, line := range strings.Split(all, "\n") {
				if _, e, ok := strings.Cut(line, "// error: "); ok {
					want[fmt.Sprintf("%s:%d", filepath.Base(dir), i+1)] = e
				}
			}
			code = ""
		}
		in, skip := false, false
		for line := range strings.Lines(string(src)) {
			switch {
			case strings.HasPrefix(line, "```"):
				if in {
					in, skip = false, false
				} else {
					in, skip = true, skip || strings.TrimSpace(line) != "```go"
				}
			case in && !skip:
				code += line
			case in:
			case strings.HasPrefix(line, "#"):
				flush()
				heading = strings.TrimSpace(line)
			case strings.HasPrefix(line, "<!-- not checked -->"):
				skip = true
			}
		}
		flush()
	}

	vet := exec.Command("go", append([]string{"vet", "-vettool=" + tool}, dirs...)...)
	vet.Dir = root
	vet.Env = append(vet.Environ(), "GOWORK=off")
	out, _ := vet.CombinedOutput()
	diag := regexp.MustCompile(`(d\d\d)/doc\.go:(\d+):\d+: (.*)`)
	hit := map[string]bool{}
	for line := range strings.Lines(string(out)) {
		m := diag.FindStringSubmatch(line)
		if m == nil {
			if s := strings.TrimSpace(line); s != "" && !strings.HasPrefix(s, "#") {
				t.Errorf("unexpected output: %s", s)
			}
			continue
		}
		key := m[1] + ":" + m[2]
		if w := want[key]; w == "" || !strings.Contains(m[3], w) {
			t.Errorf("%s (line %s of the package): unexpected: %s", where[m[1]], m[2], m[3])
		} else {
			hit[key] = true
		}
	}
	for key, w := range want {
		if !hit[key] {
			t.Errorf("%s (%s): not reported: %s", where[key[:3]], key, w)
		}
	}
	t.Logf("%d packages, %d errors", len(dirs), len(want))
}
