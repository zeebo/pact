package check

import (
	"slices"
	"strconv"
	"strings"
)

// A term is the canonical name of a value that can't change. It is built from
// atomic ids such as "‹120.0›", constants ("c:5", "nil", "true"), fields
// "t.name" and "len(t)". A variable that is assigned gets a new id, so a
// statement about a term stays true forever.
type term = string

const (
	idOpen, idClose = "‹", "›"
	zero            = "c:0"
)

func atomicID(t term) bool {
	return strings.HasPrefix(t, idOpen) && strings.Index(t, idClose) == len(t)-len(idClose)
}

func isConst(t term) bool {
	return t == "nil" || t == "true" || t == "false" || strings.HasPrefix(t, "c:")
}

func intConst(t term) (int64, bool) {
	s, ok := strings.CutPrefix(t, "c:")
	if !ok {
		return 0, false
	}
	n, err := strconv.ParseInt(s, 10, 64)
	return n, err == nil && n > -1<<40 && n < 1<<40
}

// An Atom is a comparison: A == B, A != B, or (as "le") A <= B + K.
type Atom struct {
	Op   string // "==", "!=" or "le"
	A, B term
	K    int64
}

func eq(a, b term) Atom {
	if b < a {
		a, b = b, a
	}
	return Atom{Op: "==", A: a, B: b}
}

func ne(a, b term) Atom {
	if a == "true" || b == "true" {
		if a == "true" {
			a = b
		}
		return eq(a, "false")
	}
	if a == "false" || b == "false" {
		if a == "false" {
			a = b
		}
		return eq(a, "true")
	}
	x := eq(a, b)
	x.Op = "!="
	return x
}

func le(a, b term, k int64) Atom { return Atom{"le", a, b, k} }

func (a Atom) not() Atom {
	switch a.Op {
	case "==":
		return ne(a.A, a.B)
	case "!=":
		return eq(a.A, a.B)
	}
	return le(a.B, a.A, -a.K-1)
}

func (a Atom) replace(old, new string) Atom {
	a.A, a.B = strings.ReplaceAll(a.A, old, new), strings.ReplaceAll(a.B, old, new)
	if a.Op != "le" && a.B < a.A {
		a.A, a.B = a.B, a.A
	}
	return a
}

func (a Atom) mentions(s string) bool { return strings.Contains(a.A, s) || strings.Contains(a.B, s) }

// A theory is a set of known atoms, in a form that answers questions quickly.
type theory struct {
	ids  map[string]term // rewrite an id to a term
	sub  [][2]term       // rewrite a field, where no id could be rewritten
	ne   []Atom
	le   []Atom
	dead bool // the atoms contradict each other, so this path can't happen
}

func newTheory(atoms map[Atom]bool) *theory {
	th := &theory{ids: map[string]term{}}
	list := make([]Atom, 0, len(atoms))
	for a := range atoms {
		list = append(list, a)
	}
	slices.SortFunc(list, cmpAtom)
	for _, a := range list {
		if a.Op != "==" {
			continue
		}
		x, y := th.norm(a.A), th.norm(a.B)
		if x == y {
			continue
		}
		if !atomicID(x) || atomicID(y) && x < y {
			x, y = y, x
		}
		switch {
		case atomicID(x) && !strings.Contains(y, x):
			th.ids[x] = y // neither has a rewritable id left, so there is no cycle
		case isConst(x) && isConst(y):
			th.dead = true
		default: // two fields, or a field and a constant
			if isConst(x) {
				x, y = y, x
			}
			if !strings.Contains(y, x) {
				th.sub = append(th.sub, [2]term{x, y})
			}
		}
	}
	for _, a := range list {
		if a.Op == "==" {
			continue
		}
		a.A, a.B = th.norm(a.A), th.norm(a.B)
		if a.Op == "!=" {
			if a.A == a.B {
				th.dead = true
			}
			th.ne = append(th.ne, a)
		} else {
			th.le = append(th.le, a)
		}
	}
	if !th.dead && len(th.le) > 0 {
		for _, a := range th.le {
			if d, ok := th.dist(a.A, a.B); ok && a.A == a.B && a.K < 0 || ok && d < 0 && a.A == a.B {
				th.dead = true
			}
			if d, ok := th.dist(a.B, a.A); ok && d+a.K < 0 {
				th.dead = true
			}
		}
	}
	return th
}

func cmpAtom(a, b Atom) int {
	if c := strings.Compare(a.A, b.A); c != 0 {
		return c
	}
	if c := strings.Compare(a.B, b.B); c != 0 {
		return c
	}
	if c := strings.Compare(a.Op, b.Op); c != 0 {
		return c
	}
	return int(a.K - b.K)
}

func (th *theory) norm(t term) term {
	for range 100 {
		u := t
		if len(th.ids) > 0 {
			for _, id := range ids(u) {
				if r, ok := th.ids[id]; ok {
					u = strings.ReplaceAll(u, id, r)
				}
			}
		}
		if u == t {
			for _, s := range th.sub {
				u = replaceTerm(u, s[0], s[1])
			}
		}
		if u == t {
			break
		}
		t = u
	}
	return t
}

// replaceTerm replaces old in t where old is a whole subterm.
func replaceTerm(t, old, new term) term {
	if t == old {
		return new
	}
	if atomicID(old) {
		return strings.ReplaceAll(t, old, new)
	}
	if rest, ok := strings.CutPrefix(t, old+"."); ok {
		return new + "." + rest
	}
	if t == "len("+old+")" {
		return "len(" + new + ")"
	}
	return t
}

// dist returns the least d proven such that a <= b + d.
func (th *theory) dist(a, b term) (int64, bool) {
	type node = term
	best := map[node]int64{a: 0}
	edges := th.le
	nodes := map[term]bool{a: true, b: true, zero: true}
	for _, e := range edges {
		nodes[e.A], nodes[e.B] = true, true
	}
	edges = slices.Clone(edges)
	for n := range nodes {
		if c, ok := intConst(n); ok && n != zero {
			edges = append(edges, le(n, zero, c), le(zero, n, -c))
		}
		if strings.HasPrefix(n, "len(") {
			edges = append(edges, le(zero, n, 0))
		}
	}
	for range len(nodes) {
		changed := false
		for _, e := range edges {
			if d, ok := best[e.A]; ok {
				if old, ok := best[e.B]; !ok || d+e.K < old {
					best[e.B] = d + e.K
					changed = true
				}
			}
		}
		if !changed {
			break
		}
	}
	d, ok := best[b]
	return d, ok
}

func (th *theory) entails(g Atom) bool {
	if th.dead {
		return true
	}
	a, b := th.norm(g.A), th.norm(g.B)
	switch g.Op {
	case "==":
		if a == b {
			return true
		}
		if len(th.le) == 0 || isConst(a) && isConst(b) {
			return false
		}
		d1, ok1 := th.dist(a, b)
		d2, ok2 := th.dist(b, a)
		return ok1 && ok2 && d1 <= 0 && d2 <= 0
	case "!=":
		if a == b {
			return false
		}
		if isConst(a) && isConst(b) {
			return true
		}
		for _, x := range th.ne {
			if x.A == a && x.B == b || x.A == b && x.B == a {
				return true
			}
		}
		if len(th.le) == 0 {
			return false
		}
		d1, ok1 := th.dist(a, b)
		d2, ok2 := th.dist(b, a)
		return ok1 && d1 < 0 || ok2 && d2 < 0
	}
	d, ok := th.dist(a, b)
	return ok && d <= g.K
}
