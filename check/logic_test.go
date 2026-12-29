package check

import (
	"fmt"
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
