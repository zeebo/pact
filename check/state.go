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
	guard   [4]Atom // conditions that all mean the same (or, if suff, each implies the fact); first is zero if unconditional
	and     [4]Atom
	unknown bool
	suff    bool
}

func when(a Atom) hold { return hold{guard: [4]Atom{a}} }

func whenAll(as []Atom) hold {
	switch len(as) {
	case 0:
		return hold{}
	case 1:
		return when(as[0])
	}
	if len(as) > len(hold{}.and) {
		return hold{unknown: true}
	}
	var h hold
	copy(h.and[:], as)
	return h
}

func (h hold) certain() bool { return h == hold{} }

func (h hold) show(describe func(term) string) string {
	if h.and[0] != (Atom{}) {
		var parts []string
		for _, g := range h.and {
			if g == (Atom{}) {
				break
			}
			parts = append(parts, showAtom(g, describe))
		}
		return strings.Join(parts, " && ")
	}
	return showAtom(h.guard[0], describe)
}

// A deferred call, with its arguments already evaluated.
type deferred struct {
	call  *ast.CallExpr
	args  string // terms, joined by \x00
	when  Atom   // if set, registered exactly on the paths where this is true
	may   bool   // registered on some unknown set of paths
	multi bool
	noRec bool // function value evaluated at defer is known not to call recover()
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
		if h.and[0] != (Atom{}) {
			var rem []Atom
			dead := false
			for _, g := range h.and {
				if g == (Atom{}) {
					break
				}
				if s.entails(g.not()) {
					dead = true
					break
				}
				if !s.entails(g) {
					rem = append(rem, g)
				}
			}
			if dead {
				delete(s.toks, t)
			} else {
				s.toks[t] = whenAll(rem)
			}
			continue
		}
		if !h.suff {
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
			continue
		}
		settled := false
		for _, g := range h.guard {
			if g == (Atom{}) {
				break
			}
			if s.entails(g) {
				s.toks[t] = hold{}
				settled = true
				break
			}
		}
		if settled {
			continue
		}
		var rem [4]Atom
		rn := 0
		changed := false
		for _, g := range h.guard {
			if g == (Atom{}) {
				break
			}
			if s.entails(g.not()) {
				changed = true
				continue
			}
			rem[rn] = g
			rn++
		}
		if changed {
			if rn == 0 {
				delete(s.toks, t)
			} else {
				h.guard = rem
				s.toks[t] = h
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
			fmt.Fprint(&b, x.call.Pos(), x.args, x.when, x.may, x.multi, x.noRec, ",")
		}
		fmt.Fprint(&b, "|")
	}
	return b.String()
}

func replaceJoined(s, old, new string) string {
	if s == "" || !strings.Contains(s, old) {
		return s
	}
	parts := strings.Split(s, "\x00")
	for i, p := range parts {
		parts[i] = replaceInTerm(p, old, new)
	}
	return strings.Join(parts, "\x00")
}

// rename replaces an id everywhere in s.
func (s *state) rename(old, new string) {
	for v, t := range s.env {
		s.env[v] = replaceInTerm(t, old, new)
	}
	toks := map[tok]hold{}
	for t, h := range s.toks {
		t.args = replaceJoined(t.args, old, new)
		for i := range h.guard {
			h.guard[i] = h.guard[i].replace(old, new)
		}
		for i := range h.and {
			h.and[i] = h.and[i].replace(old, new)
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
			d[i].args = replaceJoined(d[i].args, old, new)
			d[i].when = d[i].when.replace(old, new)
		}
	}
}

func (s *state) allIDs() (out []string) {
	add := func(t string) {
		out = append(out, ids(t)...)
	}
	for _, t := range s.env {
		add(t)
	}
	for t, h := range s.toks {
		add(t.args)
		for _, g := range h.guard {
			if g != (Atom{}) {
				add(g.A)
				add(g.B)
			}
		}
		for _, g := range h.and {
			if g != (Atom{}) {
				add(g.A)
				add(g.B)
			}
		}
	}
	for a := range s.atoms {
		add(a.A)
		add(a.B)
	}
	for _, ds := range s.defers {
		for _, d := range ds {
			add(d.args)
			if d.when != (Atom{}) {
				add(d.when.A)
				add(d.when.B)
			}
		}
	}
	return out
}

// ids lists the atomic ids in t.
func ids(t string) (out []string) {
	if strings.Contains(t, "\x00") {
		for p := range strings.SplitSeq(t, "\x00") {
			out = append(out, ids(p)...)
		}
		return out
	}
	if isConst(t) {
		return nil
	}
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
	c      *checker
	at     string                    // names the point, for the ids of merged variables
	loop   bool                      // true at loop headers (avoid widening intervals)
	prev   *state                    // previous converged/iterated state at this block (for loop widening)
	kill   func(id string) bool      // the id may mean different things in different states
	lost   func(*state, tok)         // a must token became unreachable
	derive func(*state, Assert) bool // optional rule derivation in a pre-join state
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
		for _, id := range s.allIDs() {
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
	type phiInfo struct {
		id  string
		typ types.Type
	}
	var intPhis []string
	var phis []phiInfo
	phiSeen := map[string]bool{}
	intPhiSeen := map[string]bool{}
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
		if !phiSeen[id] {
			phiSeen[id] = true
			phis = append(phis, phiInfo{id: id, typ: v.Type()})
		}
		if b, ok := under(v.Type()).(*types.Basic); ok && b.Info()&types.IsInteger != 0 && !intPhiSeen[id] {
			intPhiSeen[id] = true
			intPhis = append(intPhis, id)
		}
		out.env[v] = id
	}

	// alias rewrites a term of one input into names that survive the join.
	alias := func(s *state, t string) []string {
		res := []string{t}
		for _, id := range sortedKeys(invert(groups), func(s string) string { return s }) {
			var others []string
			for a := range s.atoms {
				other := ""
				if a.Op == "==" && a.A == id {
					other = a.B
				} else if a.Op == "==" && a.B == id {
					other = a.A
				}
				if other != "" && !isConst(other) {
					others = append(others, other)
				}
			}
			if len(others) == 0 {
				continue
			}
			curLen := len(res)
			for i := 0; i < curLen && len(res) < 32; i++ {
				for _, other := range others {
					if !strings.Contains(res[i], other) {
						continue
					}
					parts := strings.Split(res[i], "\x00")
					changed := false
					for j, p := range parts {
						if r := replaceTerm(p, other, id); r != p {
							parts[j] = r
							changed = true
						}
					}
					if changed {
						res = append(res, strings.Join(parts, "\x00"))
					}
				}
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
	if len(intPhis) > 0 && len(intPhis) <= 16 {
		var upperBounds []string
		upperSeen := map[string]bool{}
		for _, s := range pre {
			for a := range s.atoms {
				if a.Op == "le" && !isConst(a.B) && !bad(a.B) && !intPhiSeen[a.B] && !upperSeen[a.B] {
					upperSeen[a.B] = true
					upperBounds = append(upperBounds, a.B)
				}
			}
		}
		allEntail := func(a Atom) bool {
			return !slices.ContainsFunc(pre, func(s *state) bool { return !s.entails(a) })
		}
		for _, a := range intPhis {
			if allEntail(le(zero, a, -1)) {
				out.atoms[le(zero, a, -1)] = true
			} else if allEntail(le(zero, a, 0)) {
				out.atoms[le(zero, a, 0)] = true
			}
			if len(upperBounds) <= 16 {
				for _, u := range upperBounds {
					if allEntail(le(a, u, -1)) {
						out.atoms[le(a, u, -1)] = true
					} else if allEntail(le(a, u, 0)) {
						out.atoms[le(a, u, 0)] = true
					}
				}
			}
			for _, b := range intPhis {
				if a == b {
					continue
				}
				for _, k := range [3]int64{-1, 0, 1} {
					if allEntail(le(a, b, k)) {
						out.atoms[le(a, b, k)] = true
						break
					}
				}
			}
		}
	}
	if j.loop && j.prev != nil {
		pth := j.prev.theory()
		for a := range out.atoms {
			if a.Op != "le" {
				continue
			}
			if strings.HasPrefix(a.A, prefix) && isConst(a.B) {
				if c, ok := intConst(a.B); ok && c > -(1<<60) && c < 1<<60 && j.prev.mentions(a.A) {
					d, okPrev := pth.dist(pth.norm(a.A), zero)
					if !okPrev || c+a.K > d {
						delete(out.atoms, a)
					}
				}
			} else if isConst(a.A) && strings.HasPrefix(a.B, prefix) {
				if c, ok := intConst(a.A); ok && c > -(1<<60) && c < 1<<60 && j.prev.mentions(a.B) {
					d, okPrev := pth.dist(zero, pth.norm(a.B))
					if !okPrev || c-a.K < -d {
						delete(out.atoms, a)
					}
				}
			}
		}
	}
	if !j.loop {
		for _, id := range groups {
			hasLo, hasHi := true, true
			var lo, hi int64
			for i, s := range pre {
				th := s.theory()
				nid := th.norm(id)
				if hasLo {
					if d, ok := th.dist(zero, nid); ok && -d > -1<<40 && -d < 1<<40 {
						if i == 0 || -d < lo {
							lo = -d
						}
					} else {
						hasLo = false
					}
				}
				if hasHi {
					if d, ok := th.dist(nid, zero); ok && d > -1<<40 && d < 1<<40 {
						if i == 0 || d > hi {
							hi = d
						}
					} else {
						hasHi = false
					}
				}
			}
			if hasLo {
				out.atoms[le(intTerm(lo), id, 0)] = true
			}
			if hasHi {
				out.atoms[le(id, intTerm(hi), 0)] = true
			}
		}
	}

	// Materialize rule-derived unary facts about phi variables before joining
	// tokens, so facts derived from local terms that die at the join survive.
	if j.derive != nil && len(phis) > 0 && len(*j.c.rules) > 0 {
		var ruleToks []string
		seenTok := map[string]bool{}
		for _, r := range *j.c.rules {
			if !r.Becomes && r.Then.Token != "" && len(r.Then.Args) == 1 && j.c.kind(r.Then.Token) == Fact && !seenTok[r.Then.Token] {
				seenTok[r.Then.Token] = true
				ruleToks = append(ruleToks, r.Then.Token)
			}
		}
		slices.Sort(ruleToks)
		for _, tk := range ruleToks {
			td := j.c.tokens[tk]
			if td == nil || len(td.Params) != 1 {
				continue
			}
			for _, p := range phis {
				if p.typ == nil || (!td.Loose[0] && canonType(p.typ) != td.Params[0]) {
					continue
				}
				want := mkTok(tk, []term{p.id})
				a := Assert{Token: tk, Args: []term{p.id}}
				for _, s := range pre {
					if u, ok := s.find(want); ok && s.toks[u].certain() {
						continue
					}
					if j.derive(s, a) {
						s.toks[want] = hold{}
					}
				}
			}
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
				if occ[0].ok && occ[0].h.and[0] != (Atom{}) {
					var shared []Atom
					okAnd := true
					for _, g := range occ[0].h.and {
						if g == (Atom{}) {
							break
						}
						if !bad(g.A) && !bad(g.B) {
							shared = append(shared, g)
							continue
						}
						var found Atom
						for _, x := range alias(pre[0], g.A) {
							for _, y := range alias(pre[0], g.B) {
								b := g
								b.A, b.B = x, y
								if b.Op != "le" && y < x {
									b.A, b.B = y, x
								}
								if !bad(b.A) && !bad(b.B) && b.A != b.B {
									found = b
									break
								}
							}
							if found != (Atom{}) {
								break
							}
						}
						if found == (Atom{}) {
							okAnd = false
							break
						}
						shared = append(shared, found)
					}
					for k := 1; okAnd && k < len(occ); k++ {
						if !occ[k].ok || occ[k].h.and[0] == (Atom{}) {
							okAnd = false
							break
						}
						th := pre[k].theory()
						n := 0
						for _, hg := range occ[k].h.and {
							if hg == (Atom{}) {
								break
							}
							n++
							if !slices.ContainsFunc(shared, func(sg Atom) bool { return atomsEquiv(th, hg, sg) }) {
								okAnd = false
								break
							}
						}
						if n != len(shared) {
							okAnd = false
							break
						}
						for _, sg := range shared {
							if !slices.ContainsFunc(occ[k].h.and[:n], func(hg Atom) bool { return atomsEquiv(th, hg, sg) }) {
								okAnd = false
								break
							}
						}
					}
					if okAnd && len(shared) > 0 {
						out.toks[u] = whenAll(shared)
						continue
					}
				}
				path, onPath := Atom{}, !j.loop && len(pre) == 2 && occ[0].ok != occ[1].ok && (occ[0].h.certain() || !occ[0].ok) && (occ[1].h.certain() || !occ[1].ok)
				if onPath {
					path = eq(prefix+"path"+idClose, fmt.Sprint(occ[0].ok))
				}
				if g, ok := findGuard(pre, func(k int) (hold, bool) { return occ[k].h, occ[k].ok }, fact, bad, alias); ok {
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
		type dkey struct {
			call *ast.CallExpr
			args string
		}
		counts := make([]map[*ast.CallExpr]int, len(pre))
		for i, s := range pre {
			counts[i] = map[*ast.CallExpr]int{}
			for _, d := range s.defers[lvl][n:] {
				counts[i][d.call]++
			}
		}
		have := map[dkey]int{}
		haveCall := map[*ast.CallExpr]int{}
		for i, s := range pre {
			for _, d := range s.defers[lvl][n:] {
				multi := d.multi || counts[i][d.call] > 1
				if multi {
					if idx, ok := haveCall[d.call]; ok {
						ds[idx].multi = true
						ds[idx].when, ds[idx].may = Atom{}, true
						ds[idx].noRec = ds[idx].noRec && d.noRec
						if ds[idx].args != d.args {
							ds[idx].args = unknownArgs(ds[idx].args)
						}
						continue
					}
					d.multi, d.when, d.may = true, Atom{}, true
					haveCall[d.call] = len(ds)
					have[dkey{d.call, d.args}] = len(ds)
					ds = append(ds, d)
					continue
				}
				k := dkey{d.call, d.args}
				if idx, ok := have[k]; ok {
					if d.multi {
						ds[idx].multi = true
					}
					ds[idx].noRec = ds[idx].noRec && d.noRec
					continue
				}
				if idx, ok := haveCall[d.call]; ok && ds[idx].multi {
					ds[idx].noRec = ds[idx].noRec && d.noRec
					if ds[idx].args != d.args {
						ds[idx].args = unknownArgs(ds[idx].args)
					}
					continue
				}
				both := len(pre) == 2 && slices.ContainsFunc(pre[1-i].defers[lvl][n:], func(o deferred) bool { return o.call == d.call && o.args == d.args })
				if !j.loop && len(pre) == 2 && !both && !d.may && d.when == (Atom{}) {
					d.when = eq(prefix+"path"+idClose, fmt.Sprint(i == 0))
				} else {
					d.when, d.may = Atom{}, true // its old condition no longer says it all
				}
				have[k] = len(ds)
				if _, ok := haveCall[d.call]; !ok {
					haveCall[d.call] = len(ds)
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

func unknownArgs(args string) string {
	parts := strings.Split(args, "\x00")
	for i := range parts {
		parts[i] = "‹old?›"
	}
	return strings.Join(parts, "\x00")
}

func invert(m map[string]string) map[string]bool {
	out := map[string]bool{}
	for _, v := range m {
		out[v] = true
	}
	return out
}

// findGuard looks for a condition that is true in exactly the inputs that hold
// the token (or, for facts, a sufficient condition that holds on at least one
// input that holds the fact and is false on every input that doesn't).
func findGuard(pre []*state, occ func(int) (hold, bool), fact bool, bad func(string) bool, alias func(*state, string) []string) (hold, bool) {
	cands := map[Atom]bool{}
	for i, s := range pre {
		h, ok := occ(i)
		if h.unknown || h.and[0] != (Atom{}) {
			if !fact {
				return hold{}, false
			}
			ok, h = false, hold{}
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
			if fact && ok && !h.certain() {
				add(a, true)
			}
		}
	}
	var exact, suffSimple, suffComp []Atom
	for _, g := range slices.SortedFunc(maps.Keys(cands), cmpAtom) {
		if bad(g.A) || bad(g.B) || g.A == g.B {
			continue
		}
		goodExact, goodSuff, someTrue := true, fact, false
		for i, s := range pre {
			h, ok := occ(i)
			if h.unknown || h.and[0] != (Atom{}) {
				ok, h = false, hold{}
			}
			switch {
			case !ok:
				neg := s.entails(g.not())
				goodExact = goodExact && neg
				goodSuff = goodSuff && neg
			case h.certain():
				pos := s.entails(g)
				goodExact = goodExact && pos
				if !s.entails(g.not()) {
					someTrue = true
				}
			default:
				th := s.theory()
				eqv := slices.ContainsFunc(h.guard[:], func(hg Atom) bool {
					return hg != (Atom{}) && atomsEquiv(th, hg, g)
				})
				if !eqv && fact {
					neg := s.entails(g.not())
					goodExact = goodExact && neg
					goodSuff = goodSuff && neg
				} else {
					goodExact = goodExact && eqv
					goodSuff = goodSuff && eqv
					if eqv && !s.entails(g.not()) {
						someTrue = true
					}
				}
			}
			if !goodExact && !goodSuff {
				break
			}
		}
		if goodExact && (!fact || someTrue) {
			exact = append(exact, g)
		} else if goodSuff && someTrue {
			if (atomicID(g.A) || isConst(g.A)) && (atomicID(g.B) || isConst(g.B)) {
				suffSimple = append(suffSimple, g)
			} else {
				suffComp = append(suffComp, g)
			}
		}
	}
	var out hold
	n := 0
	for i, list := range [][]Atom{exact, suffSimple, suffComp} {
		for _, g := range list {
			if n == len(out.guard) {
				break
			}
			out.guard[n] = g
			if i > 0 {
				out.suff = true
			}
			n++
		}
	}
	return out, n > 0
}

func atomsEquiv(th *theory, a, b Atom) bool {
	if a.Op != b.Op || a.K != b.K {
		return false
	}
	aA, aB := th.norm(a.A), th.norm(a.B)
	bA, bB := th.norm(b.A), th.norm(b.B)
	if aA == bA && aB == bB {
		return true
	}
	return a.Op != "le" && aA == bB && aB == bA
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
		for _, g := range h.and {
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
