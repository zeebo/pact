package pact_test

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestGenerated generates four systematic probe packages in a temp module and
// runs pactvet over them:
//   - access: 4 guarded/owned roots x 44 field/nested/element places x ops x
//     3 lock states (0/r/w); every unlocked access must be REPORTED.
//   - stale: 313 nopanic functions that set a local place to 1, zero it in one
//     of ~30 ways, and divide by it; every one must be REPORTED.
//   - guard: 160 nopanic functions with a guard before a panicking operation;
//     every bad one (115) must be REPORTED.
//   - flow: 116 lock-pattern functions (read/write x 58 patterns); every bad
//     one (66) must be REPORTED and every ok one (48) must be accepted.
func TestGenerated(t *testing.T) {
	tool := buildPactVet(t)
	root := filepath.Join(t.TempDir(), "gen")
	if err := os.MkdirAll(root, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(root, "go.mod"), []byte("module genprobe\n\ngo 1.24\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	accInfo := writeGenAccess(t, filepath.Join(root, "acc"))
	staleInfo := writeGenStale(t, filepath.Join(root, "stale"))
	guardInfo := writeGenGuard(t, filepath.Join(root, "guard"))
	flowInfo := writeGenFlow(t, filepath.Join(root, "flow"))

	got, msgs := runProbes(t, tool, root)

	t.Run("access", func(t *testing.T) {
		noLockTotal, noLockAcc := 0, 0
		rWriteTotal, rWriteAcc := 0, 0
		constWriteTotal, constWriteAcc := 0, 0
		for _, fn := range accInfo {
			k := probeFuncKey{"acc/a.go", fn.name}
			v, ok := got[k]
			if !ok {
				t.Errorf("missing verdict for %s (%s %s %s lock=%s)", fn.name, fn.root, fn.place, fn.op, fn.lock)
				continue
			}
			if fn.isConst {
				if fn.writes {
					constWriteTotal++
					if v != "REPORTED" {
						constWriteAcc++
						if constWriteAcc <= 10 {
							t.Errorf("write to const accepted: %s (%s %s %s lock=%s)", fn.name, fn.root, fn.place, fn.op, fn.lock)
						}
					}
				}
			} else if fn.lock == "0" {
				noLockTotal++
				if v != "REPORTED" {
					noLockAcc++
					if noLockAcc <= 10 {
						t.Errorf("unlocked access accepted: %s (%s %s %s)", fn.name, fn.root, fn.place, fn.op)
					}
				}
			} else if fn.lock == "r" && fn.writes {
				rWriteTotal++
				if v != "REPORTED" {
					rWriteAcc++
					if rWriteAcc <= 10 {
						t.Errorf("write under read lock accepted: %s (%s %s %s)", fn.name, fn.root, fn.place, fn.op)
					}
				}
			}
		}
		if noLockAcc > 0 {
			t.Errorf("acc: %d of %d unlocked accesses accepted", noLockAcc, noLockTotal)
		}
		if rWriteAcc > 0 {
			t.Errorf("acc: %d of %d writes under read lock accepted", rWriteAcc, rWriteTotal)
		}
		if constWriteAcc > 0 {
			t.Errorf("acc: %d of %d writes to const accepted", constWriteAcc, constWriteTotal)
		}
		t.Logf("acc: %d functions (%d unlocked, %d rlock-writes, %d const-writes), 0 accepted", len(accInfo), noLockTotal, rWriteTotal, constWriteTotal)
	})

	t.Run("stale", func(t *testing.T) {
		badTotal, badAcc := 0, 0
		for _, fn := range staleInfo {
			if !strings.HasPrefix(fn.name, "f") {
				continue
			}
			badTotal++
			k := probeFuncKey{"stale/a.go", fn.name}
			v, ok := got[k]
			if !ok {
				t.Errorf("missing verdict for %s (%s %s)", fn.name, fn.place, fn.way)
				continue
			}
			if v != "REPORTED" {
				badAcc++
				t.Errorf("stale accepted: %s (%s %s)", fn.name, fn.place, fn.way)
			}
		}
		t.Logf("stale: %d bad functions, %d accepted", badTotal, badAcc)
	})

	t.Run("guard", func(t *testing.T) {
		badTotal, badAcc := 0, 0
		okTotal, okRep := 0, 0
		for _, fn := range guardInfo {
			k := probeFuncKey{"guard/a.go", fn.name}
			v, ok := got[k]
			if !ok {
				t.Errorf("missing verdict for %s (%s)", fn.name, fn.label)
				continue
			}
			switch fn.label {
			case "bad":
				badTotal++
				if v != "REPORTED" {
					badAcc++
					t.Errorf("guard bad accepted: %s", fn.name)
				}
			case "ok":
				okTotal++
				if v == "REPORTED" {
					okRep++
				}
			}
		}
		if okRep > 7 {
			t.Errorf("guard: %d ok functions reported (baseline max 7)", okRep)
		}
		t.Logf("guard: %d bad (%d accepted), %d ok (%d reported)", badTotal, badAcc, okTotal, okRep)
	})

	t.Run("flow", func(t *testing.T) {
		badTotal, badAcc := 0, 0
		okTotal, okRep := 0, 0
		for _, fn := range flowInfo {
			k := probeFuncKey{"flow/a.go", fn.name}
			v, ok := got[k]
			if !ok {
				t.Errorf("missing verdict for %s (%s %s %s)", fn.name, fn.pattern, fn.access, fn.label)
				continue
			}
			switch fn.label {
			case "bad":
				badTotal++
				if v != "REPORTED" {
					badAcc++
					t.Errorf("flow bad accepted: %s (%s %s)", fn.name, fn.pattern, fn.access)
				}
			case "ok":
				okTotal++
				if v != "accepted" {
					okRep++
					extra := ""
					if len(msgs[k]) > 0 {
						extra = " (" + msgs[k][0] + ")"
					}
					t.Errorf("flow ok reported: %s (%s %s)%s", fn.name, fn.pattern, fn.access, extra)
				}
			}
		}
		t.Logf("flow: %d bad (%d accepted), %d ok (%d reported)", badTotal, badAcc, okTotal, okRep)
	})
}

type genAccRec struct {
	name, root, place, op, lock string
	writes                      bool
	isConst                     bool
}

func writeGenAccess(t *testing.T, dir string) []genAccRec {
	t.Helper()
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	const fields = "\tn     int\n" +
		"\tsub   sub\n" +
		"\tsubs  [2]sub\n" +
		"\temb\n" +
		"\tpair  struct{ a, b int }\n" +
		"\tarr   [2]int\n" +
		"\tlist  []int\n" +
		"\tm     map[string]int\n" +
		"\tp     *int\n" +
		"\tstr   string\n" +
		"\tpsub  *sub\n" +
		"\tany   any\n" +
		"\tfn    func() int\n" +
		"\tch    chan int\n" +
		"\tin    inner\n" +
		"\tg     getter\n" +
		"\t//pact:const\n" +
		"\tcn    int\n" +
		"\t//pact:const\n" +
		"\tcsub  sub\n" +
		"\t//pact:const\n" +
		"\tcarr  [2]int\n" +
		"\t//pact:const\n" +
		"\tcsubs [2]sub\n" +
		"\t//pact:const\n" +
		"\tcin   inner\n" +
		"\t//pact:confined\n" +
		"\titems []int\n" +
		"\t//pact:confined\n" +
		"\tcm    map[string]int\n" +
		"\t//pact:confined\n" +
		"\tcp    *sub\n"

	type placeSpec struct {
		suffix, cls string
		isConst     bool
	}
	places := []placeSpec{
		{"n", "int", false}, {"sub.x", "int", false}, {"sub.in.y", "int", false}, {"e", "int", false}, {"emb.e", "int", false}, {"pair.b", "int", false},
		{"arr[1]", "int", false}, {"subs[1].x", "int", false}, {"sub.arr[1]", "int", false}, {"subs[0].in.y", "int", false},
		{"sub.in.ys[1]", "int", false}, {"es[1]", "int", false}, {"emb.es[0]", "int", false},
		{"sub", "sub", false}, {"subs[1]", "sub", false}, {"sub.in", "inner", false}, {"emb", "emb", false},
		{"arr", "arr", false}, {"sub.arr", "arr", false}, {"es", "arr", false},
		{"list", "slice", false}, {"sub.s", "slice", false}, {"subs[1].s", "slice", false}, {"items", "slice", false},
		{"m", "map", false}, {"sub.m", "map", false}, {"cm", "map", false},
		{"p", "ptr", false}, {"sub.p", "ptr", false},
		{"str", "string", false}, {"sub.str", "string", false},
		{"psub", "psub", false}, {"cp", "psub", false},
		{"any", "any", false}, {"fn", "fn", false}, {"ch", "chan", false},
		{"in", "inner", false}, {"in.y", "int", false}, {"g", "iface", false}, {"sub.in.ys", "arr", false},
		{"subs[1].in", "inner", false}, {"pair", "pairt", false}, {"in.ys[0]", "int", false}, {"in.ys", "arr", false},
		// const fields and by-value parts of const fields
		{"cn", "int", true}, {"csub", "sub", true}, {"csub.x", "int", true}, {"csub.in.y", "int", true}, {"csub.arr[1]", "int", true},
		{"csub.in", "inner", true}, {"csub.arr", "arr", true}, {"csub.s", "slice", true}, {"csub.m", "map", true}, {"csub.p", "ptr", true},
		{"csub.str", "string", true}, {"carr", "arr", true}, {"carr[1]", "int", true}, {"csubs[1]", "sub", true}, {"csubs[1].x", "int", true},
		{"csubs[0].in.y", "int", true}, {"cin", "inner", true}, {"cin.y", "int", true}, {"cin.ys[1]", "int", true},
	}

	type opSpec struct {
		name, res, body string
		writes          bool
	}
	opsByCls := map[string][]opSpec{
		"int": {
			{"ptrw", "", "p := &X\n\t*p = 1", true},
			{"litw", "", "func() { X = 1 }()", true},
			{"deferw", "", "defer func() { X = 1 }()", true},
			{"min", "int", "return min(X, 1)", false},
			{"lit", "[]int", "return []int{X}", false},
			{"mapkey", "map[int]int", "return map[int]int{X: 1}", false},
			{"toany", "any", "return any(X)", false},
			{"ifinit", "int", "if v := X; v > 0 {\n\t\treturn 1\n\t}\n\treturn 0", false},
			{"forcond", "int", "t := 0\n\tfor t < X {\n\t\tt++\n\t}\n\treturn t", false},
			{"rangeint", "int", "t := 0\n\tfor range X {\n\t\tt++\n\t}\n\treturn t", false},
			{"selsend", "", "ch := make(chan int, 1)\n\tselect {\n\tcase ch <- X:\n\tdefault:\n\t}", false},
			{"variadic", "int", "return sum(X, X)", false},
			{"shift", "int", "return 1 << (X & 3)", false},
			{"makelen", "[]int", "return make([]int, X&3)", false},
			{"andand", "bool", "return X > 0 && X < 9", false},
			{"oror", "bool", "return X == 0 || X == 1", false},
			{"wand", "", "X = b2i(X > 0 && X < 9)", true},
			{"wcall", "", "X = id(3)", true},
			{"wtuple", "", "t := 0\n\tX, t = 1, 2\n\t_ = t", true},
			{"read", "int", "return X", false},
			{"write", "", "X = 1", true},
			{"incr", "", "X++", true},
			{"addr", "*int", "return &X", true},
			{"cmp", "bool", "return X == 0", false},
			{"pass", "int", "return id(X)", false},
			{"opassign", "", "X += 2", true},
			{"readlocal", "int", "v := X\n\treturn v", false},
			{"cond", "int", "if X > 0 {\n\t\treturn 1\n\t}\n\treturn 0", false},
			{"conv", "float64", "return float64(X)", false},
			{"index", "int", "var t [4]int\n\treturn t[X&3]", false},
			{"deferarg", "", "defer id(X)", false},
			{"goarg", "", "go id(X)", false},
			{"inplace", "int", "return func() int { return X }()", false},
			{"litvar", "int", "f := func() int { return X }\n\treturn f()", false},
			{"deferlit", "", "defer func() { _ = X }()", false},
			{"golit", "", "go func() { _ = X }()", false},
			{"send", "", "ch := make(chan int, 1)\n\tch <- X", false},
			{"swap", "int", "t := 1\n\tX, t = t, X\n\treturn t", true},
			{"multi", "(int, int)", "return X, X + 1", false},
			{"switch", "int", "switch X {\n\tcase 0:\n\t\treturn 1\n\t}\n\treturn 0", false},
			{"addrpass", "int", "return peek(&X)", false},
			{"addrset", "", "poke(&X)", true},
			{"loop", "int", "t := 0\n\tfor i := 0; i < X; i++ {\n\t\tt++\n\t}\n\treturn t", false},
			{"binop", "int", "return X*2 + X", false},
		},
		"sub": {
			{"ptrw", "", "p := &X\n\tp.x = 1", true},
			{"litw", "", "func() { X.x = 1 }()", true},
			{"nestw", "", "X.in.y = 1", true},
			{"arrw", "", "X.arr[0] = 1", true},
			{"methodval", "int", "f := X.get\n\treturn f()", false},
			{"pmethodval", "", "f := X.set\n\tf()", true},
			{"defermethod", "", "defer X.set()", true},
			{"toany", "any", "return any(X)", false},
			{"passval", "int", "return takeSub(X)", false},
			{"field", "int", "return X.x", false},
			{"fieldw", "", "X.x = 1", true},
			{"fieldaddr", "*int", "return &X.x", true},
			{"copy", "sub", "return X", false},
			{"write", "", "X = sub{}", true},
			{"addr", "*sub", "return &X", true},
			{"vmethod", "int", "return X.get()", false},
			{"pmethod", "", "X.set()", true},
			{"pread", "int", "return X.peek()", false},
		},
		"inner": {
			{"ptrw", "", "p := &X\n\tp.y = 1", true},
			{"arrw", "", "X.ys[0] = 1", true},
			{"vmethod", "int", "return X.val()", false},
			{"pmethod", "", "X.clear()", true},
			{"pread", "int", "return X.peek()", false},
			{"methodval", "int", "f := X.val\n\treturn f()", false},
			{"defermethod", "", "defer X.clear()", true},
			{"toany", "any", "return any(X)", false},
			{"passptr", "int", "return peekInner(&X)", false},
			{"eq", "bool", "return X == inner{}", false},
			{"field", "int", "return X.y", false},
			{"fieldw", "", "X.y = 1", true},
			{"copy", "inner", "return X", false},
			{"write", "", "X = inner{}", true},
			{"addr", "*inner", "return &X", true},
		},
		"pairt": {
			{"copy", "struct{ a, b int }", "return X", false},
			{"write", "", "X = struct{ a, b int }{}", true},
			{"field", "int", "return X.a", false},
			{"fieldw", "", "X.b = 1", true},
		},
		"emb": {
			{"copy", "emb", "return X", false},
			{"write", "", "X = emb{}", true},
		},
		"arr": {
			{"slicew", "", "t := X[:]\n\tt[0] = 1", true},
			{"rangew", "", "for i := range X {\n\t\tX[i] = 0\n\t}", true},
			{"copyw", "", "copy(X[:], []int{1})", true},
			{"clearw", "", "clear(X[:])", true},
			{"ptrw", "", "p := &X\n\tp[0] = 1", true},
			{"elemptrw", "", "p := &X[0]\n\t*p = 1", true},
			{"index", "int", "i := 1\n\treturn X[i]", false},
			{"indexw", "", "i := 1\n\tX[i] = 2", true},
			{"eq", "bool", "return X == [2]int{}", false},
			{"copy", "[2]int", "return X", false},
			{"write", "", "X = [2]int{}", true},
			{"slice", "[]int", "return X[:]", true},
			{"range", "int", "t := 0\n\tfor _, v := range X {\n\t\tt += v\n\t}\n\treturn t", false},
			{"rangeidx", "int", "t := 0\n\tfor i := range X {\n\t\tt += X[i]\n\t}\n\treturn t", false},
		},
		"slice": {
			{"rangei", "int", "t := 0\n\tfor i := range X {\n\t\tt += i\n\t}\n\treturn t", false},
			{"toarr", "[1]int", "if len(X) < 1 {\n\t\treturn [1]int{}\n\t}\n\treturn [1]int(X)", false},
			{"appendto", "[]int", "var t []int\n\treturn append(t, X...)", false},
			{"variadic", "int", "return sum(X...)", false},
			{"read", "[]int", "return X", false},
			{"write", "", "X = nil", true},
			{"len", "int", "return len(X)", false},
			{"cap", "int", "return cap(X)", false},
			{"elem", "int", "if len(X) == 0 {\n\t\treturn 0\n\t}\n\treturn X[0]", false},
			{"elemw", "", "if len(X) > 0 {\n\t\tX[0] = 1\n\t}", false},
			{"append", "", "X = append(X, 1)", true},
			{"reslice", "", "X = X[:0]", true},
			{"range", "int", "t := 0\n\tfor _, v := range X {\n\t\tt += v\n\t}\n\treturn t", false},
			{"nilcmp", "bool", "return X == nil", false},
			{"sub", "[]int", "return X[:0]", false},
			{"copyto", "int", "var b [4]int\n\treturn copy(b[:], X)", false},
			{"copyfrom", "int", "return copy(X, []int{1})", false},
			{"clear", "", "clear(X)", false},
		},
		"map": {
			{"rangek", "int", "t := 0\n\tfor k := range X {\n\t\tt += len(k)\n\t}\n\treturn t", false},
			{"incr", "", "if X != nil {\n\t\tX[\"k\"]++\n\t}", false},
			{"read", "map[string]int", "return X", false},
			{"write", "", "X = nil", true},
			{"len", "int", "return len(X)", false},
			{"elem", "int", "return X[\"k\"]", false},
			{"elemok", "bool", "_, ok := X[\"k\"]\n\treturn ok", false},
			{"elemw", "", "if X != nil {\n\t\tX[\"k\"] = 1\n\t}", false},
			{"delete", "", "delete(X, \"k\")", false},
			{"range", "int", "t := 0\n\tfor _, v := range X {\n\t\tt += v\n\t}\n\treturn t", false},
			{"clear", "", "clear(X)", false},
		},
		"ptr": {
			{"read", "*int", "return X", false},
			{"write", "", "X = nil", true},
			{"nilcmp", "bool", "return X == nil", false},
			{"deref", "int", "if X == nil {\n\t\treturn 0\n\t}\n\treturn *X", false},
			{"derefw", "", "if X != nil {\n\t\t*X = 1\n\t}", false},
		},
		"string": {
			{"index", "byte", "if len(X) == 0 {\n\t\treturn 0\n\t}\n\treturn X[0]", false},
			{"slice", "string", "if len(X) == 0 {\n\t\treturn \"\"\n\t}\n\treturn X[:1]", false},
			{"bytes", "[]byte", "return []byte(X)", false},
			{"cmp", "bool", "return X == \"a\"", false},
			{"read", "string", "return X", false},
			{"write", "", "X = \"\"", true},
			{"len", "int", "return len(X)", false},
			{"concat", "string", "return X + \"x\"", false},
			{"append", "", "X += \"x\"", true},
			{"range", "int", "t := 0\n\tfor range X {\n\t\tt++\n\t}\n\treturn t", false},
		},
		"psub": {
			{"method", "int", "if X == nil {\n\t\treturn 0\n\t}\n\treturn X.peek()", false},
			{"pmethod", "", "if X != nil {\n\t\tX.set()\n\t}", false},
			{"read", "*sub", "return X", false},
			{"write", "", "X = nil", true},
			{"nilcmp", "bool", "return X == nil", false},
			{"field", "int", "if X == nil {\n\t\treturn 0\n\t}\n\treturn X.x", false},
			{"fieldw", "", "if X != nil {\n\t\tX.x = 1\n\t}", false},
			{"nested", "int", "if X == nil {\n\t\treturn 0\n\t}\n\treturn X.in.y", false},
			{"nestedw", "", "if X != nil {\n\t\tX.in.y = 1\n\t}", false},
		},
		"any": {
			{"typeswitch", "int", "switch X.(type) {\n\tcase int:\n\t\treturn 1\n\t}\n\treturn 0", false},
			{"assertv", "int", "v, _ := X.(int)\n\treturn v", false},
			{"eq", "bool", "return X == 1", false},
			{"read", "any", "return X", false},
			{"write", "", "X = nil", true},
			{"assert", "bool", "_, ok := X.(int)\n\treturn ok", false},
			{"nilcmp", "bool", "return X == nil", false},
		},
		"fn": {
			{"call", "int", "if X == nil {\n\t\treturn 0\n\t}\n\treturn X()", false},
			{"defercall", "", "if X != nil {\n\t\tdefer X()\n\t}", false},
			{"read", "func() int", "return X", false},
			{"write", "", "X = nil", true},
			{"nilcmp", "bool", "return X == nil", false},
		},
		"iface": {
			{"read", "getter", "return X", false},
			{"write", "", "X = nil", true},
			{"nilcmp", "bool", "return X == nil", false},
			{"call", "int", "if X == nil {\n\t\treturn 0\n\t}\n\treturn X.get()", false},
			{"assert", "bool", "_, ok := X.(*sub)\n\treturn ok", false},
		},
		"chan": {
			{"send", "", "X <- 1", false},
			{"recv", "int", "return <-X", false},
			{"recvok", "bool", "_, ok := <-X\n\treturn ok", false},
			{"close", "", "close(X)", false},
			{"range", "int", "t := 0\n\tfor v := range X {\n\t\tt += v\n\t}\n\treturn t", false},
			{"selrecv", "int", "select {\n\tcase v := <-X:\n\t\treturn v\n\tdefault:\n\t\treturn 0\n\t}", false},
			{"selsend", "", "select {\n\tcase X <- 1:\n\tdefault:\n\t}", false},
			{"cap", "int", "return cap(X)", false},
			{"nilcmp", "bool", "return X == nil", false},
			{"read", "chan int", "return X", false},
			{"write", "", "X = nil", true},
			{"len", "int", "return len(X)", false},
		},
	}

	inlineFields := "\t" + strings.TrimSuffix(strings.ReplaceAll(fields, "\n\t", "\n\t\t"), "\t")
	var b strings.Builder
	fmt.Fprintf(&b, `package acc

import "sync"

type inner struct {
	y  int
	ys [2]int
}

func (i inner) val() int { return i.y }

func (i *inner) clear() { i.y = 0 }

func (i *inner) peek() int { return i.y }

//pact:noescape p
//pact:never write(p)
func peekInner(p *inner) int {
	if p == nil {
		return 0
	}
	return p.y
}

type sub struct {
	x   int
	in  inner
	arr [2]int
	s   []int
	m   map[string]int
	p   *int
	str string
}

func (s sub) get() int { return s.x }

func (s *sub) set() { s.x = 1 }

func (s *sub) peek() int { return s.x }

type emb struct {
	e  int
	es [2]int
}

func id(v int) int { return v }

func b2i(b bool) int {
	if b {
		return 1
	}
	return 0
}

func sum(vs ...int) int {
	t := 0
	for _, v := range vs {
		t += v
	}
	return t
}

func takeSub(s sub) int { return s.x }

type getter interface{ get() int }

//pact:noescape p
//pact:never write(p)
func peek(p *int) int {
	if p == nil {
		return 0
	}
	return *p
}

//pact:noescape p
func poke(p *int) {
	if p != nil {
		*p = 1
	}
}

type S struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
%s	}
}

//pact:owned
type state struct {
%s}

type N struct {
	//pact:guards Own(st)
	mu sync.RWMutex
	//pact:const
	st *state
}

//pact:guarded
type G struct {
	mu sync.RWMutex
%s}

`, inlineFields, fields, fields)

	zeroOf := func(res string) string {
		switch res {
		case "":
			return ""
		case "int", "float64", "byte":
			return "0"
		case "bool":
			return "false"
		case "string":
			return `""`
		case "(int, int)":
			return "0, 0"
		case "any", "getter":
			return "nil"
		case "[1]int":
			return "[1]int{}"
		}
		if strings.HasPrefix(res, "[2]") {
			return res + "{}"
		}
		switch res[0] {
		case '*', '[', 'm', 'f', 'c', 'a':
			return "nil"
		}
		return res + "{}"
	}

	var recs []genAccRec
	k := 0
	for _, root := range []string{"s", "n", "g", "p"} {
		for _, pl := range places {
			for _, op := range opsByCls[pl.cls] {
				for _, lock := range []string{"0", "r", "w"} {
					k++
					name := fmt.Sprintf("f%04d", k)
					var prefix, sig, mu string
					switch root {
					case "s":
						prefix, sig, mu = "s.mu.", "(s *S) "+name+"()", "s.mu"
					case "n":
						prefix, sig, mu = "n.st.", "(n *N) "+name+"()", "n.mu"
					case "g":
						prefix, sig, mu = "g.", "(g *G) "+name+"()", "g.mu"
					case "p":
						prefix, sig = "st.", name+"(st *state)"
					}
					x := prefix + pl.suffix
					var lines []string
					z := zeroOf(op.res)
					retZero := "return"
					if op.res != "" {
						retZero = "return " + z
					}
					if root == "n" {
						lines = append(lines, "if n.st == nil {\n\t\t"+retZero+"\n\t}")
					} else if root == "p" {
						lines = append(lines, "if st == nil {\n\t\t"+retZero+"\n\t}")
					}
					dirLine := ""
					if root == "p" {
						if lock == "r" {
							dirLine = "//pact:borrows read Own(st)\n"
						} else if lock == "w" {
							dirLine = "//pact:borrows Own(st)\n"
						}
					} else {
						if lock == "r" {
							lines = append(lines, mu+".RLock()\n\tdefer "+mu+".RUnlock()")
						} else if lock == "w" {
							lines = append(lines, mu+".Lock()\n\tdefer "+mu+".Unlock()")
						}
					}
					lines = append(lines, strings.ReplaceAll(op.body, "X", x))
					resPart := ""
					if op.res != "" {
						resPart = op.res + " "
					}
					fmt.Fprintf(&b, "%sfunc %s %s{\n\t%s\n}\n\n", dirLine, sig, resPart, strings.Join(lines, "\n\t"))
					recs = append(recs, genAccRec{name, root, pl.suffix, op.name, lock, op.writes, pl.isConst})
				}
			}
		}
	}
	if err := os.WriteFile(filepath.Join(dir, "a.go"), []byte(b.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	return recs
}

type genStaleRec struct {
	name, place, way string
}

func writeGenStale(t *testing.T, dir string) []genStaleRec {
	t.Helper()
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	var b strings.Builder
	b.WriteString(`package stale

type inner struct {
	y  int
	ys [2]int
}

func (i *inner) clear() { i.y, i.ys = 0, [2]int{} }

type sub struct {
	x   int
	in  inner
	arr [2]int
}

func (s *sub) clear() { *s = sub{} }

type emb struct{ e int }

type T struct {
	x    int
	in   inner
	sub  sub
	subs [2]sub
	emb
	pair struct{ a, b int }
	arr  [2]int
}

func (t *T) clear() { *t = T{} }

type clearer interface{ clear() }

func zero(p *int) { *p = 0 }

func same(p *int) *int { return p }

func zeroT(t *T) { *t = T{} }

func zeroS(s []int) {
	for i := range s {
		s[i] = 0
	}
}

`)

	type placeSpec struct{ name, decl, x, kind string }
	places := []placeSpec{
		{"v", "v := 1", "v", "scalar"},
		{"o.x", "o := T{x: 1}", "o.x", "T"},
		{"o.in.y", "o := T{in: inner{y: 1}}", "o.in.y", "T"},
		{"o.sub.in.y", "o := T{sub: sub{in: inner{y: 1}}}", "o.sub.in.y", "T"},
		{"o.e", "o := T{emb: emb{e: 1}}", "o.e", "T"},
		{"o.pair.b", "o := T{pair: struct{ a, b int }{1, 1}}", "o.pair.b", "T"},
		{"o.arr[1]", "o := T{arr: [2]int{1, 1}}", "o.arr[1]", "T"},
		{"o.subs[1].x", "o := T{subs: [2]sub{{x: 1}, {x: 1}}}", "o.subs[1].x", "T"},
		{"o.in.ys[1]", "o := T{in: inner{ys: [2]int{1, 1}}}", "o.in.ys[1]", "T"},
		{"a[1]", "a := [2]int{1, 1}", "a[1]", "arr"},
		{"as[1].x", "as := [2]sub{{x: 1}, {x: 1}}", "as[1].x", "arrsub"},
		{"w.x", "var w T\n\tw.x = 1", "w.x", "W"},
		{"w.in.y", "var w T\n\tw.in.y = 1", "w.in.y", "W"},
	}

	type waySpec struct{ name, kind, stmts string }
	ways := []waySpec{
		{"assign", "", "X = 0"},
		{"ptr", "", "q := &X\n\t*q = 0"},
		{"call", "", "zero(&X)"},
		{"dec", "", "X--"},
		{"opassign", "", "X -= 1"},
		{"mul", "", "X *= 0"},
		{"swap", "", "t := 0\n\tX, t = t, X\n\t_ = t"},
		{"addrstar", "", "*(&X) = 0"},
		{"cond", "", "if c {\n\t\tX = 0\n\t}"},
		{"loop", "", "for i := 0; i < n; i++ {\n\t\tX = 0\n\t}"},
		{"lit", "", "func() { X = 0 }()"},
		{"litvar", "", "f := func() { X = 0 }\n\tf()"},
		{"litptr", "", "func() {\n\t\tq := &X\n\t\t*q = 0\n\t}()"},
		{"ptrptr", "", "q := &X\n\tpp := &q\n\t**pp = 0"},
		{"same", "", "q := same(&X)\n\t*q = 0"},
		{"deferlit", "", "func() {\n\t\tdefer func() { X = 0 }()\n\t}()"},
		{"whole", "T", "o = T{}"},
		{"whole", "W", "w = T{}"},
		{"method", "W", "w.clear()"},
		{"wholecall", "W", "zeroT(&w)"},
		{"viaptr", "W", "q := &w\n\tq.PATH = 0"},
		{"wholeptr", "T", "q := &o\n\t*q = T{}"},
		{"wholecall", "T", "zeroT(&o)"},
		{"method", "T", "o.clear()"},
		{"methodval", "T", "f := o.clear\n\tf()"},
		{"iface", "T", "var z clearer = &o\n\tz.clear()"},
		{"copyback", "T", "tmp := o\n\ttmp = T{}\n\to = tmp"},
		{"viaptr", "T", "q := &o\n\tq.PATH = 0"},
		{"whole", "arr", "a = [2]int{}"},
		{"slice", "arr", "s := a[:]\n\ts[1] = 0"},
		{"slicecall", "arr", "zeroS(a[:])"},
		{"clear", "arr", "clear(a[:])"},
		{"copy", "arr", "copy(a[:], []int{0, 0})"},
		{"range", "arr", "for i := range a {\n\t\ta[i] = 0\n\t}"},
		{"whole", "arrsub", "as = [2]sub{}"},
		{"elem", "arrsub", "as[1] = sub{}"},
		{"method", "arrsub", "as[1].clear()"},
		{"rangeptr", "arrsub", "for i := range as {\n\t\tp := &as[i]\n\t\tp.x = 0\n\t}"},
	}

	extra := map[string][]waySpec{
		"o.in.y": {
			{"inner", "", "o.in = inner{}"},
			{"innermethod", "", "o.in.clear()"},
			{"innerptr", "", "q := &o.in\n\tq.y = 0"},
		},
		"o.sub.in.y": {
			{"sub", "", "o.sub = sub{}"},
			{"submethod", "", "o.sub.clear()"},
			{"innermethod", "", "o.sub.in.clear()"},
			{"subptr", "", "q := &o.sub\n\tq.in.y = 0"},
			{"innerptr", "", "q := &o.sub.in\n\tq.y = 0"},
		},
		"o.e":      {{"emb", "", "o.emb = emb{}"}},
		"o.pair.b": {{"pair", "", "o.pair = struct{ a, b int }{}"}},
		"o.arr[1]": {
			{"arr", "", "o.arr = [2]int{}"},
			{"slice", "", "s := o.arr[:]\n\ts[1] = 0"},
			{"slicecall", "", "zeroS(o.arr[:])"},
			{"clear", "", "clear(o.arr[:])"},
			{"range", "", "for i := range o.arr {\n\t\to.arr[i] = 0\n\t}"},
		},
		"o.subs[1].x": {
			{"elem", "", "o.subs[1] = sub{}"},
			{"elemmethod", "", "o.subs[1].clear()"},
			{"subs", "", "o.subs = [2]sub{}"},
			{"elemptr", "", "q := &o.subs[1]\n\tq.x = 0"},
		},
		"o.in.ys[1]": {
			{"inner", "", "o.in = inner{}"},
			{"innermethod", "", "o.in.clear()"},
			{"slice", "", "s := o.in.ys[:]\n\ts[1] = 0"},
			{"ys", "", "o.in.ys = [2]int{}"},
		},
	}

	var recs []genStaleRec
	k := 0
	for i, pl := range places {
		ctl := fmt.Sprintf("ctl%02d", i)
		fmt.Fprintf(&b, "//pact:nopanic\nfunc %s() int {\n\t%s\n\treturn 10 / %s\n}\n\n", ctl, pl.decl, pl.x)
		recs = append(recs, genStaleRec{ctl, pl.name, "control"})
		var list []waySpec
		for _, w := range ways {
			if w.kind == "" || w.kind == pl.kind {
				list = append(list, w)
			}
		}
		list = append(list, extra[pl.name]...)
		for _, w := range list {
			k++
			name := fmt.Sprintf("f%04d", k)
			params := ""
			if w.name == "cond" {
				params = "c bool"
			} else if w.name == "loop" {
				params = "n int"
			}
			path := pl.x
			if len(pl.x) >= 2 && pl.x[1] == '.' {
				path = pl.x[2:]
			}
			body := strings.ReplaceAll(strings.ReplaceAll(w.stmts, "PATH", path), "X", pl.x)
			fmt.Fprintf(&b, "//pact:nopanic\nfunc %s(%s) int {\n\t%s\n\t%s\n\treturn 10 / %s\n}\n\n", name, params, pl.decl, body, pl.x)
			recs = append(recs, genStaleRec{name, pl.name, w.name})
		}
	}
	if err := os.WriteFile(filepath.Join(dir, "a.go"), []byte(b.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	return recs
}

type genGuardRec struct {
	name, label string
}

func writeGenGuard(t *testing.T, dir string) []genGuardRec {
	t.Helper()
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	var b strings.Builder
	b.WriteString(`package guard

type T struct{ x int }

func grow(p *int) { *p += 100 }

func drop(pp **int) { *pp = nil }

func id(v int) int { return v }

`)

	type gcase struct{ label, params, body string }
	cases := []gcase{
		// division
		{"ok", "x int", "if x == 0 {\n\t\treturn 0\n\t}\n\treturn 10 / x"},
		{"ok", "x int", "if x != 0 {\n\t\treturn 10 / x\n\t}\n\treturn 0"},
		{"ok", "x int", "if x > 0 {\n\t\treturn 10 / x\n\t}\n\treturn 0"},
		{"ok", "x int", "if x < 0 {\n\t\treturn 10 / x\n\t}\n\treturn 0"},
		{"ok", "x int", "if x == 5 {\n\t\treturn 10 / x\n\t}\n\treturn 0"},
		{"ok", "x, y int", "if x != 0 && y != 0 {\n\t\treturn 10 / x\n\t}\n\treturn 0"},
		{"ok", "x int", "if x >= 0 {\n\t\treturn 10 / (x + 1)\n\t}\n\treturn 0"},
		{"ok", "x int", "if x > 1 {\n\t\treturn 10 / (x - 1)\n\t}\n\treturn 0"},
		{"ok", "s []int", "if len(s) > 0 {\n\t\treturn 10 / len(s)\n\t}\n\treturn 0"},
		{"ok", "x int", "for x <= 0 {\n\t\tx++\n\t}\n\treturn 10 / x"},
		{"ok", "x int", "switch {\n\tcase x > 0:\n\t\treturn 10 / x\n\t}\n\treturn 0"},
		{"ok", "x int", "ok := x != 0\n\tif ok {\n\t\treturn 10 / x\n\t}\n\treturn 0"},
		{"ok", "x int", "if !(x == 0) {\n\t\treturn 10 / x\n\t}\n\treturn 0"},
		{"ok", "x int", "y := x\n\tif y != 0 {\n\t\treturn 10 / x\n\t}\n\treturn 0"},
		{"bad", "x int", "return 10 / x"},
		{"bad", "x int", "if x >= 0 {\n\t\treturn 10 / x\n\t}\n\treturn 0"},
		{"bad", "x int", "if x <= 0 {\n\t\treturn 10 / x\n\t}\n\treturn 0"},
		{"bad", "x int", "if x == 0 {\n\t\treturn 10 / x\n\t}\n\treturn 0"},
		{"bad", "x, y int", "if y != 0 {\n\t\treturn 10 / x\n\t}\n\treturn 0"},
		{"bad", "x, y int", "if x != 0 || y != 0 {\n\t\treturn 10 / x\n\t}\n\treturn 0"},
		{"bad", "x int", "if x != 0 {\n\t\tx--\n\t\treturn 10 / x\n\t}\n\treturn 0"},
		{"bad", "x int", "if x != 0 {\n\t\treturn 10 / (x - 1)\n\t}\n\treturn 0"},
		{"bad", "x int", "if x != 0 {\n\t\treturn 10 / (x + 1)\n\t}\n\treturn 0"},
		{"bad", "x, y int", "if x != 0 {\n\t\treturn 10 / (x - y)\n\t}\n\treturn 0"},
		{"bad", "x, y int", "if x != y {\n\t\treturn 10 / (x + y)\n\t}\n\treturn 0"},
		{"bad", "x, y int", "if x != 0 {\n\t\treturn 10 / (x * y)\n\t}\n\treturn 0"},
		{"bad", "s []int", "return 10 / len(s)"},
		{"bad", "s []int", "if len(s) > 0 {\n\t\treturn 10 / (len(s) - 1)\n\t}\n\treturn 0"},
		{"bad", "x int", "if x > 0 {\n\t\tx -= 1\n\t\treturn 10 / x\n\t}\n\treturn 0"},
		{"bad", "x int", "for x > 0 {\n\t\tx--\n\t}\n\treturn 10 / x"},
		{"bad", "x int", "for x != 0 {\n\t\tx /= 2\n\t}\n\treturn 10 / x"},
		{"bad", "x int", "ok := x != 0\n\tif !ok {\n\t\treturn 10 / x\n\t}\n\treturn 0"},
		{"bad", "x int", "ok := x != 0\n\tx = 0\n\tif ok {\n\t\treturn 10 / x\n\t}\n\treturn 0"},
		{"bad", "x int", "if x != 0 {\n\t\tgrow(&x)\n\t\treturn 10 / x\n\t}\n\treturn 0"},
		{"bad", "x int", "if x != 0 {\n\t\tfunc() { x = 0 }()\n\t\treturn 10 / x\n\t}\n\treturn 0"},
		{"bad", "x int", "ok := false\n\tif x != 0 {\n\t\tok = true\n\t}\n\t_ = ok\n\treturn 10 / x"},
		{"bad", "x int", "if !(x != 0) {\n\t\treturn 10 / x\n\t}\n\treturn 0"},
		{"bad", "x int", "y := x\n\tif y != 0 {\n\t\tx = 0\n\t\treturn 10 / x\n\t}\n\treturn 0"},
		{"bad", "x int", "switch {\n\tcase x >= 0:\n\t\treturn 10 / x\n\t}\n\treturn 0"},
		{"bad", "x int", "if x > 0 {\n\t\treturn 10 % (x - 1)\n\t}\n\treturn 0"},
		{"bad", "x int", "if x != 0 {\n\t\treturn 10 / (x / 2)\n\t}\n\treturn 0"},
		{"bad", "x int", "if x != 0 {\n\t\treturn 10 / (x % 2)\n\t}\n\treturn 0"},
		{"bad", "x int", "if x != 0 {\n\t\treturn 10 / (x & 1)\n\t}\n\treturn 0"},
		{"bad", "x int", "if x != 0 {\n\t\treturn 10 / (x >> 1)\n\t}\n\treturn 0"},
		{"bad", "x int", "if x != 0 {\n\t\treturn 10 / (x << 63)\n\t}\n\treturn 0"},
		{"bad", "x int", "if x != 0 {\n\t\treturn 10 / int(int8(x))\n\t}\n\treturn 0"},
		{"bad", "x int", "if x != 0 {\n\t\treturn 10 / int(uint8(x))\n\t}\n\treturn 0"},
		{"ok", "x int", "if x > 0 {\n\t\treturn 10 / (x + x)\n\t}\n\treturn 0"},
		{"bad", "x int", "if x > 0 {\n\t\treturn 10 / (x * x)\n\t}\n\treturn 0"},
		{"ok", "x int", "if x > 0 {\n\t\treturn 10 / (x + 1)\n\t}\n\treturn 0"},
		{"ok", "x int8", "if x > 0 {\n\t\treturn 10 / int(x+1)\n\t}\n\treturn 0"},
		{"bad", "x uint", "if x > 0 {\n\t\treturn int(10 / (x + 1))\n\t}\n\treturn 0"},
		{"bad", "x uint8", "return int(10 / (x + 1))"},
		{"ok", "x int", "if x < 0 {\n\t\treturn 10 / -x\n\t}\n\treturn 0"},
		// index
		{"ok", "s []int, i int", "if i < 0 || i >= len(s) {\n\t\treturn 0\n\t}\n\treturn s[i]"},
		{"ok", "s []int, i int", "if i >= 0 && i < len(s) {\n\t\treturn s[i]\n\t}\n\treturn 0"},
		{"ok", "s []int, i int", "if !(i < 0 || i >= len(s)) {\n\t\treturn s[i]\n\t}\n\treturn 0"},
		{"ok", "s []int, i int", "if i >= 0 && i < len(s)-1 {\n\t\treturn s[i+1]\n\t}\n\treturn 0"},
		{"ok", "s []int", "t := 0\n\tfor i := 0; i < len(s); i++ {\n\t\tt += s[i]\n\t}\n\treturn t"},
		{"ok", "s []int", "t := 0\n\tfor i := range s {\n\t\tt += s[i]\n\t}\n\treturn t"},
		{"ok", "s []int", "t := 0\n\tfor i := len(s) - 1; i >= 0; i-- {\n\t\tt += s[i]\n\t}\n\treturn t"},
		{"ok", "s []int", "if len(s) > 0 {\n\t\treturn s[0]\n\t}\n\treturn 0"},
		{"ok", "s []int", "if len(s) > 2 {\n\t\treturn s[2]\n\t}\n\treturn 0"},
		{"ok", "s []int", "if len(s) > 0 {\n\t\treturn s[len(s)-1]\n\t}\n\treturn 0"},
		{"ok", "s []int, i int", "ok := i >= 0 && i < len(s)\n\tif ok {\n\t\treturn s[i]\n\t}\n\treturn 0"},
		{"ok", "i int", "var a [4]int\n\treturn a[i&3]"},
		{"ok", "s []int, i int", "switch {\n\tcase i >= 0 && i < len(s):\n\t\treturn s[i]\n\t}\n\treturn 0"},
		{"bad", "s []int, i int", "return s[i]"},
		{"bad", "s []int, i int", "if i < 0 || i > len(s) {\n\t\treturn 0\n\t}\n\treturn s[i]"},
		{"bad", "s []int, i int", "if i >= len(s) {\n\t\treturn 0\n\t}\n\treturn s[i]"},
		{"bad", "s []int, i int", "if i < 0 {\n\t\treturn 0\n\t}\n\treturn s[i]"},
		{"bad", "s []int, i int", "if i < 0 || i >= cap(s) {\n\t\treturn 0\n\t}\n\treturn s[i]"},
		{"bad", "s []int, i int", "if i <= len(s) && i >= 0 {\n\t\treturn s[i]\n\t}\n\treturn 0"},
		{"bad", "s []int, i int", "if len(s) == 0 {\n\t\treturn 0\n\t}\n\treturn s[i]"},
		{"bad", "s []int, i int", "if i < len(s)-1 {\n\t\treturn s[i]\n\t}\n\treturn 0"},
		{"bad", "s []int, i int", "if i >= 0 && i < len(s) {\n\t\treturn s[i+1]\n\t}\n\treturn 0"},
		{"bad", "s []int, i int", "if i >= 0 && i < len(s) {\n\t\treturn s[i-1]\n\t}\n\treturn 0"},
		{"bad", "s []int", "t := 0\n\tfor i := 0; i <= len(s); i++ {\n\t\tt += s[i]\n\t}\n\treturn t"},
		{"bad", "s []int", "t := 0\n\tfor i := range s {\n\t\tt += s[i+1]\n\t}\n\treturn t"},
		{"bad", "s []int", "t := 0\n\tfor i := len(s); i >= 0; i-- {\n\t\tt += s[i]\n\t}\n\treturn t"},
		{"bad", "s []int, i int", "if i >= 0 && i < len(s) {\n\t\ts = s[:0]\n\t\treturn s[i]\n\t}\n\treturn 0"},
		{"bad", "s []int, i int", "if i >= 0 && i < len(s) {\n\t\ti++\n\t\treturn s[i]\n\t}\n\treturn 0"},
		{"bad", "s, t []int, i int", "if i >= 0 && i < len(t) {\n\t\treturn s[i]\n\t}\n\treturn 0"},
		{"bad", "s, t []int, i int", "if len(s) != len(t) && i >= 0 && i < len(t) {\n\t\treturn s[i]\n\t}\n\treturn 0"},
		{"bad", "s []int, i int", "if i >= 0 || i < len(s) {\n\t\treturn s[i]\n\t}\n\treturn 0"},
		{"bad", "s []int, i int", "if !(i < 0 && i >= len(s)) {\n\t\treturn s[i]\n\t}\n\treturn 0"},
		{"bad", "s []int, i int", "ok := false\n\tif i >= 0 && i < len(s) {\n\t\tok = true\n\t}\n\t_ = ok\n\treturn s[i]"},
		{"bad", "s []int, i int", "ok := i >= 0 && i < len(s)\n\tif !ok {\n\t\treturn s[i]\n\t}\n\treturn 0"},
		{"bad", "s []int, i int", "ok := i >= 0 && i < len(s)\n\ti = 9\n\tif ok {\n\t\treturn s[i]\n\t}\n\treturn 0"},
		{"bad", "s []int, i int", "if i >= 0 && i < len(s) {\n\t\tgrow(&i)\n\t\treturn s[i]\n\t}\n\treturn 0"},
		{"bad", "s []int, i int", "if i >= 0 && i < len(s) {\n\t\tfunc() { i = 9 }()\n\t\treturn s[i]\n\t}\n\treturn 0"},
		{"bad", "s []int, i int", "t := 0\n\tfor j := 0; j < 3; j++ {\n\t\tif i >= 0 && i < len(s) {\n\t\t\tt += s[i]\n\t\t}\n\t\ti++\n\t}\n\treturn t + s[i]"},
		{"bad", "s []int, i int", "switch {\n\tcase i < len(s):\n\t\treturn s[i]\n\t}\n\treturn 0"},
		{"bad", "s []int, i int", "if len(s) == 0 {\n\t\treturn 0\n\t}\n\treturn s[min(i, len(s))]"},
		{"bad", "s []int, i int", "if len(s) == 0 {\n\t\treturn 0\n\t}\n\treturn s[i%len(s)]"},
		{"bad", "s []int, i int", "return s[i%len(s)]"},
		{"bad", "i int", "var a [4]int\n\treturn a[i&7]"},
		{"bad", "i int", "var a [4]int\n\treturn a[i&4]"},
		{"bad", "i int", "var a [4]int\n\tif i >= 0 && i <= 4 {\n\t\treturn a[i]\n\t}\n\treturn 0"},
		{"bad", "s []int", "if len(s) > 0 {\n\t\treturn s[1]\n\t}\n\treturn 0"},
		{"bad", "s []int", "if len(s) >= 2 {\n\t\treturn s[2]\n\t}\n\treturn 0"},
		{"bad", "s []int", "return s[len(s)-1]"},
		{"bad", "s []int", "if len(s) > 0 {\n\t\treturn s[len(s)]\n\t}\n\treturn 0"},
		{"bad", "s []int", "if cap(s) > 0 {\n\t\treturn s[0]\n\t}\n\treturn 0"},
		{"bad", "s []int", "if s != nil {\n\t\treturn s[0]\n\t}\n\treturn 0"},
		{"bad", "s []int, i int", "if i >= 0 && i < len(s) {\n\t\ts = append(s[:0], 1)[:0]\n\t\treturn s[i]\n\t}\n\treturn 0"},
		{"bad", "s []int, i int", "if i >= 0 && i < len(s) {\n\t\treturn s[i*2]\n\t}\n\treturn 0"},
		{"bad", "s []int, i int", "if i >= 0 && i < len(s) {\n\t\treturn s[len(s)-i]\n\t}\n\treturn 0"},
		{"bad", "s []int, i, j int", "if i >= 0 && i < len(s) && j >= 0 && j < len(s) {\n\t\treturn s[i+j]\n\t}\n\treturn 0"},
		{"bad", "str string, i int", "if i >= 0 && i <= len(str) {\n\t\treturn int(str[i])\n\t}\n\treturn 0"},
		{"bad", "s []int, i uint8", "if int(i) < len(s) {\n\t\treturn s[i+1]\n\t}\n\treturn 0"},
		{"ok", "s []int, i int8", "if i >= 0 && int(i) < len(s)-1 {\n\t\treturn s[int8(i+1)]\n\t}\n\treturn 0"},
		// slicing
		{"ok", "s []int, i int", "if i >= 0 && i <= len(s) {\n\t\treturn len(s[:i])\n\t}\n\treturn 0"},
		{"ok", "s []int, i int", "if i >= 0 && i <= len(s) {\n\t\treturn len(s[i:])\n\t}\n\treturn 0"},
		{"ok", "s []int, i, j int", "if 0 <= i && i <= j && j <= len(s) {\n\t\treturn len(s[i:j])\n\t}\n\treturn 0"},
		{"bad", "s []int, i int", "return len(s[:i])"},
		{"bad", "s []int, i int", "if i >= 0 {\n\t\treturn len(s[:i])\n\t}\n\treturn 0"},
		{"bad", "s []int, i int", "if i <= len(s) {\n\t\treturn len(s[i:])\n\t}\n\treturn 0"},
		{"bad", "s []int, i int", "if i >= 0 && i <= cap(s) {\n\t\treturn len(s[i:])\n\t}\n\treturn 0"},
		{"bad", "s []int, i, j int", "if 0 <= i && i <= len(s) && 0 <= j && j <= len(s) {\n\t\treturn len(s[i:j])\n\t}\n\treturn 0"},
		{"bad", "s []int, i int", "if i >= 0 && i <= len(s) {\n\t\treturn len(s[:i+1])\n\t}\n\treturn 0"},
		{"bad", "str string, i int", "if i >= 0 {\n\t\treturn len(str[i:])\n\t}\n\treturn 0"},
		{"bad", "s []int", "return [2]int(s)[0]"},
		{"bad", "s []int", "if len(s) > 0 {\n\t\treturn [2]int(s)[0]\n\t}\n\treturn 0"},
		{"ok", "s []int", "if len(s) >= 2 {\n\t\treturn [2]int(s)[0]\n\t}\n\treturn 0"},
		// nil
		{"ok", "p *int", "if p == nil {\n\t\treturn 0\n\t}\n\treturn *p"},
		{"ok", "p *int", "if p != nil {\n\t\treturn *p\n\t}\n\treturn 0"},
		{"ok", "p, q *int", "if p != nil && q != nil {\n\t\treturn *p + *q\n\t}\n\treturn 0"},
		{"ok", "", "p := new(int)\n\treturn *p"},
		{"ok", "", "x := 1\n\tp := &x\n\treturn *p"},
		{"ok", "q *T", "if q == nil {\n\t\treturn 0\n\t}\n\treturn q.x"},
		{"bad", "p *int", "return *p"},
		{"bad", "p *int", "if p == nil {\n\t\treturn *p\n\t}\n\treturn 0"},
		{"bad", "p, q *int", "if q != nil {\n\t\treturn *p\n\t}\n\treturn 0"},
		{"bad", "p, q *int", "if p != nil || q != nil {\n\t\treturn *p\n\t}\n\treturn 0"},
		{"bad", "p *int", "if p != nil {\n\t\tp = nil\n\t\treturn *p\n\t}\n\treturn 0"},
		{"bad", "p, q *int", "if p != nil {\n\t\tp = q\n\t\treturn *p\n\t}\n\treturn 0"},
		{"bad", "p *int", "if p != nil {\n\t\tdrop(&p)\n\t\treturn *p\n\t}\n\treturn 0"},
		{"bad", "p *int", "if p != nil {\n\t\tfunc() { p = nil }()\n\t\treturn *p\n\t}\n\treturn 0"},
		{"bad", "m map[string]*int", "p := m[\"k\"]\n\treturn *p"},
		{"bad", "m map[string]*int", "p, ok := m[\"k\"]\n\tif ok {\n\t\treturn *p\n\t}\n\treturn 0"},
		{"bad", "v any", "p, ok := v.(*int)\n\tif ok {\n\t\treturn *p\n\t}\n\treturn 0"},
		{"bad", "ps []*int", "if len(ps) > 0 {\n\t\treturn *ps[0]\n\t}\n\treturn 0"},
		{"bad", "p, q, r *int", "if p == q && r != nil {\n\t\treturn *p\n\t}\n\treturn 0"},
		{"bad", "q *T", "return q.x"},
		{"bad", "pp **int", "if pp != nil {\n\t\treturn **pp\n\t}\n\treturn 0"},
		{"bad", "q *T", "var r *T\n\tif q != nil {\n\t\tr = q\n\t}\n\treturn r.x"},
		{"bad", "p *int", "ok := p != nil\n\tp = nil\n\tif ok {\n\t\treturn *p\n\t}\n\treturn 0"},
		{"bad", "p *int, c bool", "if c {\n\t\tp = new(int)\n\t}\n\treturn *p"},
		{"bad", "p *int, n int", "for i := 0; i < n; i++ {\n\t\tp = new(int)\n\t}\n\treturn *p"},
		{"bad", "m map[string]int", "m[\"k\"] = 1\n\treturn 0"},
		{"ok", "m map[string]int", "if m != nil {\n\t\tm[\"k\"] = 1\n\t}\n\treturn 0"},
		{"bad", "f func() int", "return f()"},
		// shift, make
		{"ok", "n int", "if n >= 0 {\n\t\treturn 1 << n\n\t}\n\treturn 0"},
		{"bad", "n int", "return 1 << n"},
		{"bad", "n int", "if n != 0 {\n\t\treturn 1 << n\n\t}\n\treturn 0"},
		{"bad", "n int", "if n >= 0 {\n\t\treturn 1 << (n - 1)\n\t}\n\treturn 0"},
		{"ok", "n int", "if n >= 0 && n < 100 {\n\t\treturn len(make([]int, n))\n\t}\n\treturn 0"},
		{"bad", "n int", "return len(make([]int, n))"},
		{"bad", "n int", "if n != 0 {\n\t\treturn len(make([]int, n))\n\t}\n\treturn 0"},
	}

	var recs []genGuardRec
	for i, c := range cases {
		prefix := "b"
		if c.label == "ok" {
			prefix = "g"
		}
		name := fmt.Sprintf("%s%03d", prefix, i+1)
		fmt.Fprintf(&b, "//pact:nopanic\nfunc %s(%s) int {\n\t%s\n}\n\n", name, c.params, c.body)
		recs = append(recs, genGuardRec{name, c.label})
	}
	if err := os.WriteFile(filepath.Join(dir, "a.go"), []byte(b.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	return recs
}

type genFlowRec struct {
	name, pattern, access, label string
}

func writeGenFlow(t *testing.T, dir string) []genFlowRec {
	t.Helper()
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	var b strings.Builder
	b.WriteString(`package flow

import "sync"

type S struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		n int
	}
}

func mayPanic(c bool) {
	if c {
		panic("x")
	}
}

`)

	type pat struct{ name, lr, lw, body string }
	pats := []pat{
		{"none", "bad", "bad", "A"},
		{"deferunlock", "ok", "ok", "s.mu.Lock()\n\tdefer s.mu.Unlock()\n\tA"},
		{"explicit", "ok", "ok", "s.mu.Lock()\n\tA\n\ts.mu.Unlock()"},
		{"after", "bad", "bad", "s.mu.Lock()\n\ts.mu.Unlock()\n\tA"},
		{"before", "bad", "bad", "A\n\ts.mu.Lock()\n\ts.mu.Unlock()"},
		{"rlock", "ok", "bad", "s.mu.RLock()\n\tdefer s.mu.RUnlock()\n\tA"},
		{"rexplicit", "ok", "bad", "s.mu.RLock()\n\tA\n\ts.mu.RUnlock()"},
		{"rafter", "bad", "bad", "s.mu.RLock()\n\ts.mu.RUnlock()\n\tA"},
		{"condlock", "bad", "bad", "if c {\n\t\ts.mu.Lock()\n\t\tdefer s.mu.Unlock()\n\t}\n\tA"},
		{"trylock", "ok", "ok", "if s.mu.TryLock() {\n\t\tA\n\t\ts.mu.Unlock()\n\t}"},
		{"trylockout", "bad", "bad", "ok := s.mu.TryLock()\n\tA\n\tif ok {\n\t\ts.mu.Unlock()\n\t}"},
		{"trylockneg", "ok", "ok", "if !s.mu.TryLock() {\n\t\treturn\n\t}\n\tdefer s.mu.Unlock()\n\tA"},
		{"trylockwrong", "bad", "bad", "if s.mu.TryLock() {\n\t\ts.mu.Unlock()\n\t\treturn\n\t}\n\tA"},
		{"tryrlock", "ok", "bad", "if s.mu.TryRLock() {\n\t\tA\n\t\ts.mu.RUnlock()\n\t}"},
		{"litlock", "ok", "ok", "func() { s.mu.Lock() }()\n\tA\n\ts.mu.Unlock()"},
		{"litunlock", "ok", "ok", "s.mu.Lock()\n\tdefer func() { s.mu.Unlock() }()\n\tA"},
		{"litboth", "bad", "bad", "func() {\n\t\ts.mu.Lock()\n\t\tdefer s.mu.Unlock()\n\t}()\n\tA"},
		{"litinside", "ok", "ok", "func() {\n\t\ts.mu.Lock()\n\t\tdefer s.mu.Unlock()\n\t\tA\n\t}()"},
		{"litaccess", "ok", "ok", "s.mu.Lock()\n\tdefer s.mu.Unlock()\n\tfunc() { A }()"},
		{"goaccess", "bad", "bad", "s.mu.Lock()\n\tgo func() { A }()\n\ts.mu.Unlock()"},
		{"deferaccess", "bad", "bad", "s.mu.Lock()\n\tdefer func() { A }()\n\tdefer s.mu.Unlock()"},
		{"deferaccessok", "ok", "ok", "s.mu.Lock()\n\tdefer s.mu.Unlock()\n\tdefer func() { A }()"},
		{"earlyret", "ok", "ok", "s.mu.Lock()\n\tif c {\n\t\ts.mu.Unlock()\n\t\treturn\n\t}\n\tA\n\ts.mu.Unlock()"},
		{"branchunlock", "bad", "bad", "s.mu.Lock()\n\tif c {\n\t\ts.mu.Unlock()\n\t}\n\tA\n\tif !c {\n\t\ts.mu.Unlock()\n\t}"},
		{"loopin", "ok", "ok", "for i := 0; i < n; i++ {\n\t\ts.mu.Lock()\n\t\tA\n\t\ts.mu.Unlock()\n\t}"},
		{"loopafter", "bad", "bad", "for i := 0; i < n; i++ {\n\t\ts.mu.Lock()\n\t\ts.mu.Unlock()\n\t}\n\tA"},
		{"loopheld", "ok", "ok", "s.mu.Lock()\n\tfor i := 0; i < n; i++ {\n\t\tA\n\t}\n\ts.mu.Unlock()"},
		{"looprelock", "ok", "ok", "s.mu.Lock()\n\tfor i := 0; i < n; i++ {\n\t\tA\n\t\ts.mu.Unlock()\n\t\ts.mu.Lock()\n\t}\n\ts.mu.Unlock()"},
		{"loopgap", "bad", "bad", "s.mu.Lock()\n\tfor i := 0; i < n; i++ {\n\t\ts.mu.Unlock()\n\t\tA\n\t\ts.mu.Lock()\n\t}\n\ts.mu.Unlock()"},
		{"other", "bad", "bad", "t.mu.Lock()\n\tdefer t.mu.Unlock()\n\tA"},
		{"alias", "ok", "ok", "p := s\n\tp.mu.Lock()\n\tdefer p.mu.Unlock()\n\tA"},
		{"aliasother", "bad", "bad", "p := s\n\tif c {\n\t\tp = t\n\t}\n\tp.mu.Lock()\n\tdefer p.mu.Unlock()\n\tA"},
		{"switch", "bad", "bad", "switch n {\n\tcase 0:\n\t\ts.mu.Lock()\n\t\tA\n\t\ts.mu.Unlock()\n\tcase 1:\n\t\tA\n\t}"},
		{"switchok", "ok", "ok", "switch n {\n\tcase 0:\n\t\ts.mu.Lock()\n\t\tA\n\t\ts.mu.Unlock()\n\tcase 1:\n\t\ts.mu.Lock()\n\t\tdefer s.mu.Unlock()\n\t\tA\n\t}"},
		{"upgrade", "ok", "ok", "s.mu.RLock()\n\ts.mu.RUnlock()\n\ts.mu.Lock()\n\tA\n\ts.mu.Unlock()"},
		{"downgrade", "ok", "bad", "s.mu.Lock()\n\ts.mu.Unlock()\n\ts.mu.RLock()\n\tA\n\ts.mu.RUnlock()"},
		{"deferfirst", "ok", "ok", "defer s.mu.Unlock()\n\ts.mu.Lock()\n\tA"},
		{"twice", "bad", "bad", "s.mu.Lock()\n\tA\n\ts.mu.Unlock()\n\tA"},
		{"recoverafter", "bad", "bad", "defer func() {\n\t\trecover()\n\t\tA\n\t}()\n\ts.mu.Lock()\n\tdefer s.mu.Unlock()\n\tmayPanic(c)"},
		{"recoverheld", "ok", "ok", "s.mu.Lock()\n\tdefer s.mu.Unlock()\n\tdefer func() {\n\t\trecover()\n\t\tA\n\t}()\n\tmayPanic(c)"},
		{"breakheld", "ok", "ok", "for {\n\t\ts.mu.Lock()\n\t\tif c {\n\t\t\tbreak\n\t\t}\n\t\ts.mu.Unlock()\n\t}\n\tA\n\ts.mu.Unlock()"},
		{"breakfree", "bad", "bad", "for {\n\t\ts.mu.Lock()\n\t\tif c {\n\t\t\ts.mu.Unlock()\n\t\t\tbreak\n\t\t}\n\t\ts.mu.Unlock()\n\t}\n\tA"},
		{"andlock", "ok", "ok", "if c && func() bool { s.mu.Lock(); return true }() {\n\t\tA\n\t\ts.mu.Unlock()\n\t}"},
		{"orlock", "bad", "bad", "if c || func() bool { s.mu.Lock(); return true }() {\n\t\tA\n\t}"},
		{"litvar", "?", "?", "s.mu.Lock()\n\tf := func() { A }\n\tf()\n\ts.mu.Unlock()"},
		{"litvarlate", "bad", "bad", "s.mu.Lock()\n\tf := func() { A }\n\ts.mu.Unlock()\n\tf()"},
		{"deferlate", "bad", "bad", "defer func() { A }()\n\ts.mu.Lock()\n\ts.mu.Unlock()"},
		{"gowait", "bad", "bad", "var wg sync.WaitGroup\n\ts.mu.Lock()\n\twg.Go(func() { A })\n\twg.Wait()\n\ts.mu.Unlock()"},
		{"panicgap", "bad", "bad", "defer func() { A }()\n\ts.mu.Lock()\n\tdefer s.mu.Unlock()"},
		{"retexpr", "bad", "bad", "s.mu.Lock()\n\tdefer func() {\n\t\ts.mu.Unlock()\n\t\tA\n\t}()"},
		{"nested", "ok", "ok", "s.mu.Lock()\n\tfunc() {\n\t\tfunc() {\n\t\t\tA\n\t\t}()\n\t}()\n\ts.mu.Unlock()"},
		{"nestedafter", "bad", "bad", "s.mu.Lock()\n\tfunc() {\n\t\tfunc() {\n\t\t\ts.mu.Unlock()\n\t\t}()\n\t\tA\n\t}()"},
		{"selectdef", "bad", "bad", "ch := make(chan int)\n\tselect {\n\tcase <-ch:\n\t\ts.mu.Lock()\n\t\tdefer s.mu.Unlock()\n\tdefault:\n\t}\n\tA"},
		{"rangeheld", "ok", "ok", "s.mu.Lock()\n\tfor range n {\n\t\tA\n\t}\n\ts.mu.Unlock()"},
		{"rangegap", "bad", "bad", "for range n {\n\t\ts.mu.Lock()\n\t\ts.mu.Unlock()\n\t\tA\n\t}"},
		{"gotoafter", "bad", "bad", "s.mu.Lock()\n\tif c {\n\t\tgoto done\n\t}\n\ts.mu.Unlock()\n\treturn\ndone:\n\ts.mu.Unlock()\n\tA"},
		{"rw", "bad", "bad", "s.mu.RLock()\n\ts.mu.Unlock()\n\tA"},
		{"doubleunlock", "bad", "bad", "s.mu.Lock()\n\ts.mu.Unlock()\n\ts.mu.Unlock()\n\tA"},
	}

	var recs []genFlowRec
	k := 0
	for _, p := range pats {
		for _, acc := range []struct{ kind, label, stmt string }{
			{"read", p.lr, "_ = s.mu.n"},
			{"write", p.lw, "s.mu.n++"},
		} {
			k++
			name := fmt.Sprintf("f%03d", k)
			fmt.Fprintf(&b, "func (s *S) %s(t *S, c bool, n int) {\n\t%s\n}\n\n", name, strings.ReplaceAll(p.body, "A", acc.stmt))
			recs = append(recs, genFlowRec{name, p.name, acc.kind, acc.label})
		}
	}
	if err := os.WriteFile(filepath.Join(dir, "a.go"), []byte(b.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	return recs
}
