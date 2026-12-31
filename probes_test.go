package pact_test

import (
	"go/ast"
	"go/parser"
	"go/token"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"sort"
	"strconv"
	"strings"
	"testing"
)

type probeFuncKey struct {
	file string
	name string
}

func buildPactVet(t *testing.T) string {
	t.Helper()
	tool := filepath.Join(t.TempDir(), "pactvet")
	if out, err := exec.Command("go", "build", "-o", tool, "./cmd/pactvet").CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
	return tool
}

func loadProbeBaseline(t *testing.T, path string) map[probeFuncKey]string {
	t.Helper()
	baseBytes, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	want := map[probeFuncKey]string{}
	for line := range strings.Lines(string(baseBytes)) {
		fields := strings.Fields(line)
		if len(fields) == 0 {
			continue
		}
		if len(fields) != 3 || (fields[2] != "accepted" && fields[2] != "REPORTED") {
			t.Fatalf("baseline.txt: bad line %q", strings.TrimSpace(line))
		}
		want[probeFuncKey{fields[0], fields[1]}] = fields[2]
	}
	return want
}

func runProbes(t *testing.T, tool, probeRoot string) (map[probeFuncKey]string, map[probeFuncKey][]string) {
	t.Helper()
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
	got := map[probeFuncKey]string{}
	msgs := map[probeFuncKey][]string{}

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
			if filepath.Base(f) == "zz_split.go" {
				continue
			}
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
				k := probeFuncKey{rel, sp.name}
				if len(byFunc[sp.name]) > 0 {
					got[k] = "REPORTED"
					msgs[k] = byFunc[sp.name]
				} else {
					got[k] = "accepted"
				}
			}
		}
	}
	return got, msgs
}

// TestProbes runs pactvet over the probe corpus in testdata/probes and checks
// every top-level function's verdict against testdata/probes/baseline.txt.
func TestProbes(t *testing.T) {
	tool := buildPactVet(t)
	probeRoot := filepath.Join("testdata", "probes")
	want := loadProbeBaseline(t, filepath.Join(probeRoot, "baseline.txt"))
	got, msgs := runProbes(t, tool, probeRoot)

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

var rewriteBinOf = map[token.Token]string{
	token.ADD_ASSIGN: "+", token.SUB_ASSIGN: "-", token.MUL_ASSIGN: "*", token.QUO_ASSIGN: "/",
	token.REM_ASSIGN: "%", token.AND_ASSIGN: "&", token.OR_ASSIGN: "|", token.XOR_ASSIGN: "^",
	token.SHL_ASSIGN: "<<", token.SHR_ASSIGN: ">>", token.AND_NOT_ASSIGN: "&^",
}

// rewriteProbeCorpus copies src to dst applying a semantics-preserving source
// rewrite in place at token offsets so //pact: comments stay anchored:
//   - "split": turns assignments / op= / ++ / -- into tuple assignments with a
//     short-circuiting && operand so LHS addresses and RHS values cross blocks.
//   - "lit": wraps each simple statement in an immediately-invoked func literal.
func rewriteProbeCorpus(t *testing.T, src, dst, mode string) int {
	t.Helper()
	type edit struct {
		off, del int
		ins      string
	}
	allBlank := func(es []ast.Expr) bool {
		for _, e := range es {
			if id, ok := e.(*ast.Ident); !ok || id.Name != "_" {
				return false
			}
		}
		return true
	}

	count := 0
	pkgs := map[string]string{}
	err := filepath.WalkDir(src, func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		rel, _ := filepath.Rel(src, path)
		out := filepath.Join(dst, rel)
		if d.IsDir() {
			return os.MkdirAll(out, 0o755)
		}
		data, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		if !strings.HasSuffix(path, ".go") {
			return os.WriteFile(out, data, 0o644)
		}
		fset := token.NewFileSet()
		f, err := parser.ParseFile(fset, path, data, parser.ParseComments)
		if err != nil {
			return err
		}
		tf := fset.File(f.Pos())
		off := func(p token.Pos) int { return tf.Offset(p) }
		text := func(n ast.Node) string { return string(data[off(n.Pos()):off(n.End())]) }
		var edits []edit
		rewriteStmt := func(s ast.Stmt) {
			switch mode {
			case "lit":
				switch s := s.(type) {
				case *ast.ExprStmt, *ast.IncDecStmt, *ast.SendStmt:
				case *ast.AssignStmt:
					if s.Tok == token.DEFINE {
						return
					}
				default:
					return
				}
				txt := text(s)
				if strings.Contains(txt, "recover(") || strings.HasPrefix(strings.TrimSpace(txt), "panic(") {
					return
				}
				edits = append(edits, edit{off(s.Pos()), 0, "func() { "}, edit{off(s.End()), 0, " }()"})
				count++
			case "split":
				switch s := s.(type) {
				case *ast.AssignStmt:
					if s.Tok == token.ASSIGN && len(s.Lhs) == len(s.Rhs) && !allBlank(s.Lhs) {
						count++
						edits = append(edits,
							edit{off(s.Lhs[len(s.Lhs)-1].End()), 0, ", _"},
							edit{off(s.Rhs[len(s.Rhs)-1].End()), 0, ", pactSplitA && pactSplitB"})
						return
					}
					if op, ok := rewriteBinOf[s.Tok]; ok && len(s.Lhs) == 1 && len(s.Rhs) == 1 {
						count++
						edits = append(edits,
							edit{off(s.TokPos), len(s.Tok.String()), ", _ = " + text(s.Lhs[0]) + " " + op + " ("},
							edit{off(s.Rhs[0].End()), 0, "), pactSplitA && pactSplitB"})
					}
				case *ast.IncDecStmt:
					op := "+"
					if s.Tok == token.DEC {
						op = "-"
					}
					count++
					edits = append(edits, edit{off(s.TokPos), 2, ", _ = " + text(s.X) + " " + op + " 1, pactSplitA && pactSplitB"})
				}
			}
		}
		for _, decl := range f.Decls {
			fd, ok := decl.(*ast.FuncDecl)
			if !ok || fd.Body == nil {
				continue
			}
			ast.Inspect(fd.Body, func(m ast.Node) bool {
				switch m := m.(type) {
				case *ast.BlockStmt:
					for _, s := range m.List {
						rewriteStmt(s)
					}
				case *ast.CaseClause:
					for _, s := range m.Body {
						rewriteStmt(s)
					}
				case *ast.CommClause:
					for _, s := range m.Body {
						rewriteStmt(s)
					}
				}
				return true
			})
		}
		sort.SliceStable(edits, func(i, j int) bool { return edits[i].off > edits[j].off })
		for _, e := range edits {
			data = append(data[:e.off:e.off], append([]byte(e.ins), data[e.off+e.del:]...)...)
		}
		pkgs[filepath.Dir(out)] = f.Name.Name
		return os.WriteFile(out, data, 0o644)
	})
	if err != nil {
		t.Fatal(err)
	}
	if mode == "split" {
		for dir, name := range pkgs {
			if err := os.WriteFile(filepath.Join(dir, "zz_split.go"), []byte("package "+name+"\n\nvar pactSplitA, pactSplitB = true, true\n"), 0o644); err != nil {
				t.Fatal(err)
			}
		}
	}
	return count
}

// TestProbesRewrite verifies that semantics-preserving CFG rewrites of the
// probe corpus never turn a REPORTED function into accepted (and for split,
// never change any verdict at all).
func TestProbesRewrite(t *testing.T) {
	tool := buildPactVet(t)
	probeRoot := filepath.Join("testdata", "probes")
	want := loadProbeBaseline(t, filepath.Join(probeRoot, "baseline.txt"))

	for _, tc := range []struct {
		mode           string
		allowToReport  bool
	}{
		{mode: "split", allowToReport: false},
		{mode: "lit", allowToReport: true},
	} {
		t.Run(tc.mode, func(t *testing.T) {
			dst := filepath.Join(t.TempDir(), "probes")
			n := rewriteProbeCorpus(t, probeRoot, dst, tc.mode)
			if n == 0 {
				t.Fatalf("mode %s rewrote 0 statements", tc.mode)
			}
			got, msgs := runProbes(t, tool, dst)
			toAcc, toRep := 0, 0
			for k, w := range want {
				g, ok := got[k]
				if !ok {
					t.Errorf("missing probe function %s %s", k.file, k.name)
					continue
				}
				if w == "REPORTED" && g == "accepted" {
					t.Errorf("%s %s: REPORTED -> accepted under %s rewrite", k.file, k.name, tc.mode)
					toAcc++
				} else if w == "accepted" && g == "REPORTED" && !tc.allowToReport {
					extra := ""
					if len(msgs[k]) > 0 {
						extra = " (" + msgs[k][0] + ")"
					}
					t.Errorf("%s %s: accepted -> REPORTED under %s rewrite%s", k.file, k.name, tc.mode, extra)
					toRep++
				}
			}
			t.Logf("%s: %d statements rewritten, %d functions checked, %d to accepted, %d to reported", tc.mode, n, len(want), toAcc, toRep)
		})
	}
}
