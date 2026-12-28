package check

import (
	"fmt"
	"go/ast"
	"go/types"
	"maps"
	"slices"
	"strings"
)

// A tok is a token applied to particular values.
type tok struct {
	name string
	args string // terms joined by \x00
}

func (t tok) terms() []term {
	if t.args == "" {
		return nil
	}
	return strings.Split(t.args, "\x00")
}

func mkTok(name string, args []term) tok { return tok{name, strings.Join(args, "\x00")} }

// A hold says when a token is held: always (no guard), or exactly when a guard
// is true, or on some unknown set of paths.
type hold struct {
	guard   [4]Atom // conditions that all mean the same; the first is zero if unconditional
	unknown bool
}

func when(a Atom) hold { return hold{guard: [4]Atom{a}} }

func (h hold) certain() bool { return h == hold{} }

// A deferred call, with its arguments already evaluated.
type deferred struct {
	call *ast.CallExpr
	args string // terms, joined by \x00
	when Atom   // if set, registered exactly on the paths where this is true
	may  bool   // registered on some unknown set of paths
}

type state struct {
	env    map[*types.Var]term // variables only this function's own code can change
	toks   map[tok]hold
	atoms  map[Atom]bool
	defers [][]deferred // innermost inlined function last
	th     *theory      // cache for atoms
}

func newState() *state {
	return &state{env: map[*types.Var]term{}, toks: map[tok]hold{}, atoms: map[Atom]bool{}, defers: [][]deferred{nil}}
}

func (s *state) clone() *state {
	t := &state{env: maps.Clone(s.env), toks: maps.Clone(s.toks), atoms: maps.Clone(s.atoms), th: s.th}
	for _, d := range s.defers {
		t.defers = append(t.defers, slices.Clone(d))
	}
	return t
}

func (s *state) theory() *theory {
	if s.th == nil {
		s.th = newTheory(s.atoms)
	}
	return s.th
}

func (s *state) entails(a Atom) bool { return s.theory().entails(a) }

func (s *state) all(as []Atom) bool {
	return !slices.ContainsFunc(as, func(a Atom) bool { return !s.entails(a) })
}

// learn adds a and settles what depended on it. The path is dead if it can't
// be true.
func (s *state) learn(a Atom) {
	if s.entails(a) {
		return
	}
	if len(s.atoms) < 200 || atomicBool(a) { // forgetting a comparison is always safe
		s.atoms[a] = true
		s.th = nil
	}
	for t, h := range s.toks {
		if h.unknown {
			continue
		}
		for _, g := range h.guard {
			if g == (Atom{}) {
				break
			}
			if s.entails(g) {
				s.toks[t] = hold{}
				break
			} else if s.entails(g.not()) {
				delete(s.toks, t)
				break
			}
		}
	}
}

func (s *state) dead() bool { return s.theory().dead }

// find returns the held token that equals t given what is known.
func (s *state) find(t tok) (tok, bool) {
	if _, ok := s.toks[t]; ok {
		return t, true
	}
	want := t.terms()
	for _, u := range sortedKeys(s.toks, func(t tok) string { return t.name + t.args }) {
		if u.name != t.name {
			continue
		}
		same := true
		for i, x := range u.terms() {
			if !s.entails(eq(x, want[i])) {
				same = false
				break
			}
		}
		if same {
			return u, true
		}
	}
	return t, false
}

func (s *state) key() string {
	var b strings.Builder
	for _, v := range slices.SortedFunc(maps.Keys(s.env), byPos) {
		fmt.Fprint(&b, v.Pos(), s.env[v], ";")
	}
	for _, t := range sortedKeys(s.toks, func(t tok) string { return t.name + t.args }) {
		fmt.Fprint(&b, t, s.toks[t], ";")
	}
	for _, a := range slices.SortedFunc(maps.Keys(s.atoms), cmpAtom) {
		fmt.Fprint(&b, a, ";")
	}
	for _, d := range s.defers {
		for _, x := range d {
			fmt.Fprint(&b, x.call.Pos(), x.args, x.when, x.may, ",")
		}
		fmt.Fprint(&b, "|")
	}
	return b.String()
}

// rename replaces an id everywhere in s.
func (s *state) rename(old, new string) {
	for v, t := range s.env {
		s.env[v] = strings.ReplaceAll(t, old, new)
	}
	toks := map[tok]hold{}
	for t, h := range s.toks {
		t.args = strings.ReplaceAll(t.args, old, new)
		for i := range h.guard {
			h.guard[i] = h.guard[i].replace(old, new)
		}
		toks[t] = h
	}
	s.toks = toks
	atoms := map[Atom]bool{}
	for a := range s.atoms {
		atoms[a.replace(old, new)] = true
	}
	s.atoms, s.th = atoms, nil
	for _, d := range s.defers {
		for i := range d {
			d[i].args = strings.ReplaceAll(d[i].args, old, new)
			d[i].when = d[i].when.replace(old, new)
		}
	}
}

// ids lists the atomic ids in t.
func ids(t string) (out []string) {
	for {
		i := strings.Index(t, idOpen)
		if i < 0 {
			return out
		}
		j := strings.Index(t[i:], idClose)
		if j < 0 {
			return out
		}
		out = append(out, t[i:i+j+len(idClose)])
		t = t[i+j+len(idClose):]
	}
}

// joiner merges the states arriving at one point.
type joiner struct {
	c    *checker
	at   string               // names the point, for the ids of merged variables
	kill func(id string) bool // the id may mean different things in different states
	lost func(*state, tok)    // a must token became unreachable
}

// join returns a state that is true of every input. A must token held in only
// some of them stays, marked with the condition that decides it if there is
// one, so that it can't be forgotten.
func (j *joiner) join(in []*state) *state {
	var live []*state
	for _, s := range in {
		if s != nil && !s.dead() {
			live = append(live, s)
		}
	}
	if len(live) == 0 {
		if len(in) > 0 {
			return in[0]
		}
		return nil
	}
	prefix := idOpen + "φ" + j.at + "."
	in = live
	pre := make([]*state, len(in))
	for i, s := range in {
		pre[i] = s.clone()
		// Values merged here last time around a loop are now history.
		done := map[string]bool{}
		for _, id := range ids(s.key()) {
			if strings.HasPrefix(id, prefix) && !done[id] {
				done[id] = true
				pre[i].rename(id, "‹old"+strings.TrimPrefix(id, idOpen))
			}
		}
	}
	bad := func(t string) bool {
		for _, id := range ids(t) {
			if strings.HasPrefix(id, prefix) {
				continue // made by this join; older ones were renamed above
			}
			if strings.HasPrefix(id, "‹old") || j.kill(id) {
				return true
			}
		}
		return false
	}

	out := newState()
	groups := map[string]string{}
	for _, v := range slices.SortedFunc(maps.Keys(pre[0].env), byPos) {
		same, missing := true, false
		tuple := ""
		for _, s := range pre {
			t, ok := s.env[v]
			missing = missing || !ok
			same = same && t == pre[0].env[v]
			tuple += t + "\x00"
		}
		if missing {
			continue
		}
		if same && !bad(pre[0].env[v]) {
			out.env[v] = pre[0].env[v]
			continue
		}
		id, ok := groups[tuple]
		if !ok {
			id = fmt.Sprintf("%s%d%s", prefix, v.Pos(), idClose)
			groups[tuple] = id
			for _, s := range pre {
				s.atoms[eq(id, s.env[v])] = true
				s.th = nil
			}
		}
		out.env[v] = id
	}

	// alias rewrites a term of one input into names that survive the join.
	alias := func(s *state, t string) []string {
		res := []string{t}
		for _, id := range sortedKeys(invert(groups), func(s string) string { return s }) {
			for a := range s.atoms {
				other := ""
				if a.Op == "==" && a.A == id {
					other = a.B
				} else if a.Op == "==" && a.B == id {
					other = a.A
				}
				if other == "" || isConst(other) || !strings.Contains(t, other) {
					continue
				}
				res = append(res, strings.ReplaceAll(t, other, id))
			}
		}
		var ok []string
		for _, r := range res {
			if !bad(r) {
				ok = append(ok, r)
			}
		}
		slices.Sort(ok)
		return slices.Compact(ok)
	}

	// Atoms true in every input.
	cand := map[Atom]bool{}
	for _, s := range pre {
		for a := range s.atoms {
			for _, x := range alias(s, a.A) {
				for _, y := range alias(s, a.B) {
					b := a
					b.A, b.B = x, y
					if b.Op != "le" {
						if x == y {
							continue
						}
						if y < x {
							b.A, b.B = y, x
						}
					}
					cand[b] = true
				}
			}
		}
		for _, id := range groups {
			for a := range s.atoms {
				if a.Op == "==" && (a.A == id && isConst(a.B) || a.B == id && isConst(a.A)) {
					c := a.B
					if c == id {
						c = a.A
					}
					if _, ok := intConst(c); ok {
						cand[le(id, c, 0)], cand[le(c, id, 0)] = true, true
					}
				}
			}
			cand[ne(id, "nil")] = true
		}
	}
	for a := range cand {
		if !slices.ContainsFunc(pre, func(s *state) bool { return !s.entails(a) }) {
			out.atoms[a] = true
		}
	}

	// Tokens.
	type occur struct {
		h  hold
		ok bool
	}
	covered := make([]map[tok]bool, len(pre))
	for i := range covered {
		covered[i] = map[tok]bool{}
	}
	for i, s := range pre {
		for _, t := range sortedKeys(s.toks, func(t tok) string { return t.name + t.args }) {
			if covered[i][t] {
				continue
			}
			variants := alias(s, t.args)
			if len(variants) == 0 {
				if j.c.kind(t.name) == Must {
					j.lost(s, t)
				}
				continue
			}
			fact := j.c.kind(t.name) == Fact
			best, bestN := "", -1
			for _, v := range variants { // prefer the name that most inputs share
				n := 0
				for k, s2 := range pre {
					if x, ok := s2.find(tok{t.name, v}); ok && !covered[k][x] {
						n++
					}
				}
				n *= 2
				if strings.Contains(v, prefix) {
					n++ // a variable still holds it under this name
				}
				if n > bestN {
					best, bestN = v, n
				}
			}
			if !fact {
				variants = []string{best}
			}
			for _, v := range variants {
				u := tok{t.name, v}
				if _, dup := out.toks[u]; dup {
					continue
				}
				occ := make([]occur, len(pre))
				for k, s2 := range pre {
					// One permit can't be matched twice, or it would be duplicated.
					if x, ok := s2.find(u); ok && (fact || !covered[k][x]) {
						occ[k] = occur{s2.toks[x], true}
						if !fact {
							covered[k][x] = true
						}
					}
				}
				all := true
				for _, o := range occ {
					all = all && o.ok && o.h.certain()
				}
				if all {
					out.toks[u] = hold{}
					continue
				}
				path, onPath := Atom{}, len(pre) == 2 && occ[0].ok != occ[1].ok && (occ[0].h.certain() || !occ[0].ok) && (occ[1].h.certain() || !occ[1].ok)
				if onPath {
					path = eq(prefix+"path"+idClose, fmt.Sprint(occ[0].ok))
				}
				if g, ok := findGuard(pre, func(k int) (hold, bool) { return occ[k].h, occ[k].ok }, cand, bad, alias); ok {
					for i := range g.guard {
						if onPath && (g.guard[i] == Atom{} || i == len(g.guard)-1) {
							g.guard[i] = path
							break
						}
					}
					out.toks[u] = g
				} else if onPath && t.name != implied {
					// No named condition decides it, so remember which way we came.
					out.toks[u] = when(path)
				} else if j.c.kind(t.name) == Must {
					out.toks[u] = hold{unknown: true}
				}
			}
		}
	}

	// Deferred calls.
	out.defers = nil
	for lvl := range pre[0].defers {
		var ds []deferred
		n := 0
		for {
			same := n < len(pre[0].defers[lvl])
			for _, s := range pre {
				if !same {
					break
				}
				if lvl >= len(s.defers) || n >= len(s.defers[lvl]) || s.defers[lvl][n] != pre[0].defers[lvl][n] {
					same = false
				}
			}
			if !same {
				break
			}
			ds = append(ds, pre[0].defers[lvl][n])
			n++
		}
		have := map[*ast.CallExpr]bool{}
		for i, s := range pre {
			for _, d := range s.defers[lvl][n:] {
				if have[d.call] {
					continue
				}
				have[d.call] = true
				both := len(pre) == 2 && slices.ContainsFunc(pre[1-i].defers[lvl][n:], func(o deferred) bool { return o.call == d.call })
				if len(pre) == 2 && !both && !d.may && d.when == (Atom{}) {
					d.when = eq(prefix+"path"+idClose, fmt.Sprint(i == 0))
				} else {
					d.when, d.may = Atom{}, true // its old condition no longer says it all
				}
				ds = append(ds, d)
			}
		}
		for i := range ds {
			if bad(ds[i].when.A) || bad(ds[i].when.B) {
				ds[i].when, ds[i].may = Atom{}, true
			}
			if bad(ds[i].args) {
				var ts []term
				for _, t := range strings.Split(ds[i].args, "\x00") {
					if v := alias(pre[0], t); len(v) > 0 && !ds[i].may && ds[i].when == (Atom{}) {
						t = v[0]
						for _, s := range pre {
							if !s.entails(eq(t, strings.Split(s.defers[lvl][i].args, "\x00")[len(ts)])) {
								t = "‹old?›"
							}
						}
					} else {
						t = "‹old?›"
					}
					ts = append(ts, t)
				}
				ds[i].args = strings.Join(ts, "\x00")
			}
		}
		out.defers = append(out.defers, ds)
	}
	return out
}

func invert(m map[string]string) map[string]bool {
	out := map[string]bool{}
	for _, v := range m {
		out[v] = true
	}
	return out
}

// findGuard looks for a condition that is true in exactly the inputs that hold
// the token.
func findGuard(pre []*state, occ func(int) (hold, bool), _ map[Atom]bool, bad func(string) bool, alias func(*state, string) []string) (hold, bool) {
	cands := map[Atom]bool{}
	for i, s := range pre {
		h, ok := occ(i)
		if h.unknown {
			return hold{}, false
		}
		add := func(a Atom, neg bool) {
			for _, x := range alias(s, a.A) {
				for _, y := range alias(s, a.B) {
					b := a
					b.A, b.B = x, y
					if b.Op != "le" && y < x {
						b.A, b.B = y, x
					}
					if neg {
						b = b.not()
					}
					cands[b] = true
				}
			}
		}
		for _, g := range h.guard {
			if g != (Atom{}) {
				add(g, false)
			}
		}
		for a := range s.atoms {
			add(a, !ok)
		}
	}
	var out hold
	n := 0
	for _, g := range slices.SortedFunc(maps.Keys(cands), cmpAtom) {
		if bad(g.A) || bad(g.B) || g.A == g.B {
			continue
		}
		good := true
		for i, s := range pre {
			h, ok := occ(i)
			switch {
			case !ok:
				good = s.entails(g.not())
			case h.certain():
				good = s.entails(g)
			default:
				good = slices.Contains(h.guard[:], g)
			}
			if !good {
				break
			}
		}
		if good && n < len(out.guard) {
			out.guard[n] = g
			n++
		}
	}
	return out, n > 0
}

func atomicBool(a Atom) bool { return a.Op != "le" && (isConst(a.A) || isConst(a.B)) }

func (s *state) mentions(id string) bool {
	for _, t := range s.env {
		if strings.Contains(t, id) {
			return true
		}
	}
	for t, h := range s.toks {
		if strings.Contains(t.args, id) {
			return true
		}
		for _, g := range h.guard {
			if g.mentions(id) {
				return true
			}
		}
	}
	for a := range s.atoms {
		if a.mentions(id) {
			return true
		}
	}
	for _, d := range s.defers {
		for _, x := range d {
			if strings.Contains(x.args, id) || x.when.mentions(id) {
				return true
			}
		}
	}
	return false
}
