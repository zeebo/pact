package check

import (
	"fmt"
	"go/constant"
	"testing"
)

func TestTheoryBuildGraphClearsCachedDistances(t *testing.T) {
	// 127 variables + zero = 128 nodes on the first buildGraph (uses apsp).
	// Add a != between a variable and an out-of-graph constant that equals it
	// via <= so the closure loop appends a new edge and calls buildGraph again
	// with 129 nodes (> 128, switching to sssp).
	atoms := make(map[Atom]bool, 130)
	for i := range 127 {
		v := fmt.Sprintf("v%d", i)
		atoms[le(v, zero, 0)] = true
	}
	// v0 <= 0 and v0 != 1 is not tight; make v0 <= 1 and v0 != 1 where 1 is
	// not in the initial graph: v0 <= 0 implies v0 <= 1 (dist(v0, 1) = -1, not 0).
	// To trigger dist == 0 with a new constant node, use v0 <= 0 and v0 != 0?
	// 0 is already in idx. Use v0 <= 2 via v0 <= v1 + 1 and v1 <= 1?
	// Even simpler: directly test buildGraph transition from 128 to 129 nodes.
	th := newTheory(atoms)
	if th.n != 128 || th.apsp == nil {
		t.Fatalf("initial buildGraph: n=%d apsp=%v", th.n, th.apsp != nil)
	}
	th.le = append(th.le, le("v127", zero, 0))
	th.buildGraph()
	if th.n != 129 || th.apsp != nil {
		t.Fatalf("rebuilt graph: n=%d apsp=%v", th.n, th.apsp != nil)
	}
	if d, ok := th.dist("v127", zero); !ok || d != 0 {
		t.Fatalf("dist(v127, zero) = (%d, %v), want (0, true)", d, ok)
	}
}

func TestStateFindMixedArity(t *testing.T) {
	st := newState()
	t3 := mkTok(implied, []term{"v1", "v2", "c:<=:0"})
	t4 := mkTok(implied, []term{"v1", "v2", "c:<=:0", "c:1"})
	st.toks[t4] = hold{}
	if _, ok := st.find(t3); ok {
		t.Fatal("find matched token with different arity")
	}
}

func TestTheoryFoldIntConsts(t *testing.T) {
	atoms := map[Atom]bool{le(zero, "v", 0): true}
	for i := range int64(200) {
		atoms[ne("v", intTerm(i))] = true
	}
	th := newTheory(atoms)
	if th.n != 2 {
		t.Fatalf("th.n = %d, want 2", th.n)
	}
	if d, ok := th.dist(intTerm(200), "v"); !ok || d != 0 {
		t.Fatalf("dist(200, v) = (%d, %v), want (0, true)", d, ok)
	}
}

func TestTheoryStringOrder(t *testing.T) {
	// Transitivity: a < b && b <= c => a < c, a <= c, a != c.
	th := newTheory(map[Atom]bool{
		sle("a", "b", -1): true,
		sle("b", "c", 0):  true,
	})
	if th.dead {
		t.Fatal("unexpected dead state")
	}
	if !th.entails(sle("a", "c", -1)) {
		t.Fatal("expected a < c")
	}
	if !th.entails(sle("a", "c", 0)) {
		t.Fatal("expected a <= c")
	}
	if !th.entails(ne("a", "c")) {
		t.Fatal("expected a != c")
	}
	if th.entails(sle("b", "c", -1)) {
		t.Fatal("should not entail strict b < c from b <= c")
	}

	// Antisymmetry: a <= b && b <= a => a == b.
	thEq := newTheory(map[Atom]bool{
		sle("a", "b", 0): true,
		sle("b", "a", 0): true,
	})
	if thEq.dead {
		t.Fatal("unexpected dead state for a <= b && b <= a")
	}
	if !thEq.entails(eq("a", "b")) {
		t.Fatal("expected a == b from a <= b && b <= a")
	}

	// Strict cycle is dead: a < b && b <= a.
	thDead := newTheory(map[Atom]bool{
		sle("a", "b", -1): true,
		sle("b", "a", 0):  true,
	})
	if !thDead.dead {
		t.Fatal("expected dead state for a < b && b <= a")
	}

	// Tightening with !=: a <= b && a != b => a < b.
	thTight := newTheory(map[Atom]bool{
		sle("a", "b", 0): true,
		ne("a", "b"):     true,
	})
	if !thTight.entails(sle("a", "b", -1)) {
		t.Fatal("expected a < b from a <= b && a != b")
	}

	// String constants and empty-string bottom.
	sA := constTerm(constant.MakeString("a"))
	sB := constTerm(constant.MakeString("b"))
	sEmpty := constTerm(constant.MakeString(""))
	thConst := newTheory(map[Atom]bool{
		sle(sB, "x", 0): true,
	})
	if !thConst.entails(sle(sA, "x", -1)) {
		t.Fatal(`expected "a" < x from "b" <= x`)
	}
	if !thConst.entails(sle(sEmpty, "x", -1)) {
		t.Fatal(`expected "" < x from "b" <= x`)
	}
	thEmpty := newTheory(map[Atom]bool{
		sle("y", sEmpty, -1): true,
	})
	if !thEmpty.dead {
		t.Fatal(`expected y < "" to be dead`)
	}
}
