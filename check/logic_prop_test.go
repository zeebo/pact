package check

import (
	"fmt"
	"math/rand/v2"
	"testing"
)

// A model assigns integers to int ids and one of a few (identity, length)
// values to string ids. len(s) is a function of the value, so congruence holds.

var intIDs = []string{"‹a›", "‹b›", "‹c›"}
var strIDs = []string{"‹s›", "‹t›"}
var strLens = []int64{0, 1, 1, 2, 3} // value k has length strLens[k]

const lo, hi = -4, 4

type model struct {
	iv [3]int64
	sv [2]int
}

func (m model) intTerm(t term) (int64, bool) {
	if c, ok := intConst(t); ok {
		return c, true
	}
	for i, id := range intIDs {
		if t == id {
			return m.iv[i], true
		}
	}
	for i, id := range strIDs {
		if t == "len("+id+")" {
			return strLens[m.sv[i]], true
		}
	}
	return 0, false
}

func (m model) strTerm(t term) (int, bool) {
	for i, id := range strIDs {
		if t == id {
			return m.sv[i], true
		}
	}
	return 0, false
}

func (m model) holds(a Atom) bool {
	if x, ok := m.intTerm(a.A); ok {
		y, ok := m.intTerm(a.B)
		if !ok {
			panic("mixed sorts " + fmt.Sprint(a))
		}
		switch a.Op {
		case "==":
			return x == y
		case "!=":
			return x != y
		}
		return x <= y+a.K
	}
	x, ok1 := m.strTerm(a.A)
	y, ok2 := m.strTerm(a.B)
	if !ok1 || !ok2 {
		panic("bad atom " + fmt.Sprint(a))
	}
	if a.Op == "==" {
		return x == y
	}
	return x != y
}

func allModels(yield func(model) bool) {
	var m model
	for m.iv[0] = lo; m.iv[0] <= hi; m.iv[0]++ {
		for m.iv[1] = lo; m.iv[1] <= hi; m.iv[1]++ {
			for m.iv[2] = lo; m.iv[2] <= hi; m.iv[2]++ {
				for m.sv[0] = 0; m.sv[0] < len(strLens); m.sv[0]++ {
					for m.sv[1] = 0; m.sv[1] < len(strLens); m.sv[1]++ {
						if !yield(m) {
							return
						}
					}
				}
			}
		}
	}
}

func randIntTerm(r *rand.Rand) term {
	switch r.IntN(10) {
	case 0, 1, 2:
		return intTerm(int64(r.IntN(7) - 3))
	case 3, 4:
		return "len(" + strIDs[r.IntN(len(strIDs))] + ")"
	}
	return intIDs[r.IntN(len(intIDs))]
}

func randAtom(r *rand.Rand) Atom {
	if r.IntN(6) == 0 {
		if r.IntN(2) == 0 {
			return eq(strIDs[0], strIDs[1])
		}
		return ne(strIDs[0], strIDs[1])
	}
	x, y := randIntTerm(r), randIntTerm(r)
	switch r.IntN(4) {
	case 0:
		return eq(x, y)
	case 1:
		return ne(x, y)
	}
	return le(x, y, int64(r.IntN(5)-2))
}

func TestTheorySound(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 2))
	bad := 0
	deadCount, entailed, checked := 0, 0, 0
	trials := 30000
	if testing.Short() {
		trials = 1000
	}
	for iter := 0; iter < trials && bad < 10; iter++ {
		n := 1 + r.IntN(6)
		atoms := map[Atom]bool{}
		for len(atoms) < n {
			atoms[randAtom(r)] = true
		}
		th := newTheory(atoms)
		var models []model
		allModels(func(m model) bool {
			for a := range atoms {
				if !m.holds(a) {
					return true
				}
			}
			models = append(models, m)
			return true
		})
		if th.dead {
			deadCount++
			if len(models) > 0 {
				bad++
				t.Errorf("dead, but %v has a model: %+v", atoms, models[0])
			}
			continue
		}
		for q := 0; q < 12; q++ {
			g := randAtom(r)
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
