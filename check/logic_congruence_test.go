package check

import (
	"math/rand/v2"
	"strings"
	"testing"
)

// Records with a pointer field n and an int field f, to exercise the
// rewriting of compound equalities (congruence).

type rmodel struct {
	p, q int       // identities of ‹p› and ‹q›
	n    [3]int    // identity -> identity
	f    [3]int64  // identity -> int
	a    int64     // ‹a›
}

// eval returns (isRecord, recordIdentity, intValue, ok)
func (m rmodel) eval(t term) (rec bool, id int, v int64, ok bool) {
	if c, isC := intConst(t); isC {
		return false, 0, c, true
	}
	if t == "‹a›" {
		return false, 0, m.a, true
	}
	parts := strings.Split(t, ".")
	switch parts[0] {
	case "‹p›":
		id = m.p
	case "‹q›":
		id = m.q
	default:
		return false, 0, 0, false
	}
	for i, f := range parts[1:] {
		switch f {
		case "n":
			id = m.n[id]
		case "f":
			if i != len(parts)-2 {
				return false, 0, 0, false
			}
			return false, 0, m.f[id], true
		default:
			return false, 0, 0, false
		}
	}
	return true, id, 0, true
}

func (m rmodel) holds(a Atom) bool {
	r1, i1, v1, ok1 := m.eval(a.A)
	r2, i2, v2, ok2 := m.eval(a.B)
	if !ok1 || !ok2 || r1 != r2 {
		panic("bad atom")
	}
	if r1 {
		if a.Op == "==" {
			return i1 == i2
		}
		return i1 != i2
	}
	switch a.Op {
	case "==":
		return v1 == v2
	case "!=":
		return v1 != v2
	}
	return v1 <= v2+a.K
}

func randRec(r *rand.Rand) term {
	t := []string{"‹p›", "‹q›"}[r.IntN(2)]
	for r.IntN(3) == 0 {
		t += ".n"
	}
	return t
}

func randInt2(r *rand.Rand) term {
	switch r.IntN(6) {
	case 0:
		return intTerm(int64(r.IntN(3) - 1))
	case 1:
		return "‹a›"
	}
	return randRec(r) + ".f"
}

func randAtom2(r *rand.Rand) Atom {
	if r.IntN(2) == 0 {
		x, y := randRec(r), randRec(r)
		if r.IntN(3) == 0 {
			return ne(x, y)
		}
		return eq(x, y)
	}
	x, y := randInt2(r), randInt2(r)
	switch r.IntN(4) {
	case 0:
		return eq(x, y)
	case 1:
		return ne(x, y)
	}
	return le(x, y, int64(r.IntN(3)-1))
}

func TestTheoryCongruence(t *testing.T) {
	r := rand.New(rand.NewPCG(3, 4))
	var all []rmodel
	var m rmodel
	for m.p = 0; m.p < 3; m.p++ {
		for m.q = 0; m.q < 3; m.q++ {
			for nn := 0; nn < 27; nn++ {
				m.n = [3]int{nn % 3, nn / 3 % 3, nn / 9}
				for ff := 0; ff < 27; ff++ {
					m.f = [3]int64{int64(ff%3) - 1, int64(ff/3%3) - 1, int64(ff/9) - 1}
					for m.a = -1; m.a <= 1; m.a++ {
						all = append(all, m)
					}
				}
			}
		}
	}
	bad, deadCount, entailed, checked := 0, 0, 0, 0
	trials := 6000
	if testing.Short() {
		trials = 300
	}
	for iter := 0; iter < trials && bad < 10; iter++ {
		n := 1 + r.IntN(6)
		atoms := map[Atom]bool{}
		for len(atoms) < n {
			a := randAtom2(r)
			if a.A == a.B && a.Op != "le" {
				continue
			}
			atoms[a] = true
		}
		th := newTheory(atoms)
		var models []rmodel
	next:
		for _, m := range all {
			for a := range atoms {
				if !m.holds(a) {
					continue next
				}
			}
			models = append(models, m)
		}
		if th.dead {
			deadCount++
			if len(models) > 0 {
				bad++
				t.Errorf("dead, but %v has a model: %+v", atoms, models[0])
			}
			continue
		}
		for q := 0; q < 12; q++ {
			g := randAtom2(r)
			checked++
			if !th.entails(g) {
				continue
			}
			entailed++
			for _, m := range models {
				if !m.holds(g) {
					bad++
					t.Errorf("%v entails %v, but not in model %+v", atoms, g, m)
					break
				}
			}
		}
	}
	t.Logf("dead=%d entailed=%d of %d queries", deadCount, entailed, checked)
}
