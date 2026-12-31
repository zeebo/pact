package check

import (
	"fmt"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"

	"github.com/zeebo/pact/internal/events"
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
	and     []Atom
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
	return hold{and: slices.Clone(as)}
}

func (h hold) certain() bool {
	return h.guard[0] == (Atom{}) && len(h.and) == 0 && !h.unknown && !h.suff
}

func (h hold) same(o hold) bool {
	return h.guard == o.guard && h.unknown == o.unknown && h.suff == o.suff && slices.Equal(h.and, o.and)
}

func (h hold) show(describe func(term) string) string {
	if len(h.and) > 0 {
		parts := make([]string, len(h.and))
		for i, g := range h.and {
			parts[i] = showAtom(g, describe)
		}
		return strings.Join(parts, " && ")
	}
	return showAtom(h.guard[0], describe)
}

type deferSite struct {
	evFn  *events.Func
	evBlk int
	evIdx int
}

// A deferred call, with its arguments already evaluated.
type deferred struct {
	evFn     *events.Func
	evBlk    int
	evIdx    int
	evPos    token.Pos
	args     string // terms, joined by \x00
	when     Atom   // if set, registered exactly on the paths where this is true
	may      bool   // registered on some unknown set of paths
	multi    bool
	noRec    bool // function value evaluated at defer is known not to call recover()
	nonNilFn bool // indirect function value evaluated at defer is known != nil
}

func (d deferred) site() deferSite {
	return deferSite{d.evFn, d.evBlk, d.evIdx}
}

func (d deferred) pos() token.Pos {
	return d.evPos
}

const (
	confinedLostTok = "‹confined›"  // unmatchable sentinel when a tether's guard loses its identity
	fieldInvTok     = "‹field-inv›" // sentinel tether for a struct field's context-bound collection invariant
)

type freshCollMeta struct {
	kind     string // "sliceLit", "makeSlice", "makeMap", "clone"
	elems    []term
	keys     []term
	cloneSrc term
	hasZero  bool
	tainted  bool
}

func (m *freshCollMeta) clone() *freshCollMeta {
	if m == nil {
		return nil
	}
	c := *m
	c.elems = slices.Clone(m.elems)
	c.keys = slices.Clone(m.keys)
	return &c
}

func (m *freshCollMeta) same(o *freshCollMeta) bool {
	if m == nil || o == nil {
		return m == o
	}
	return m.kind == o.kind && m.cloneSrc == o.cloneSrc && m.hasZero == o.hasZero && m.tainted == o.tainted &&
		slices.Equal(m.elems, o.elems) && slices.Equal(m.keys, o.keys)
}

// A tether binds a value's backing storage (map, slice, or pointer target)
// to a token that must be held while reading or writing through it.
type tether struct {
	tok      tok    // guarding token (e.g. Own(s.mu) or IterValid(it))
	field    string // confined field key if sourced from a struct field, or ""
	owner    term   // owning struct term if sourced from a struct field, or ""
	readOnly bool   // true if writes through this view are never allowed
	expired  bool   // true once the guarding token hold was consumed or cleared
}

func tetherKey(th tether) string {
	r := "0"
	if th.readOnly {
		r = "1"
	}
	e := "0"
	if th.expired {
		e = "1"
	}
	return th.tok.name + "\x01" + th.tok.args + "\x01" + th.field + "\x01" + th.owner + "\x01" + r + "\x01" + e
}

func addTetherTo(m map[term][]tether, k term, th tether) {
	if k == "" || k == "nil" {
		return
	}
	cur := m[k]
	for i, ex := range cur {
		if ex.tok == th.tok && ex.field == th.field && ex.owner == th.owner && ex.readOnly == th.readOnly {
			if ex.expired || !th.expired {
				return
			}
			next := slices.Clone(cur)
			next[i].expired = true
			slices.SortFunc(next, func(a, b tether) int {
				return strings.Compare(tetherKey(a), tetherKey(b))
			})
			m[k] = next
			return
		}
	}
	next := append(slices.Clone(cur), th)
	slices.SortFunc(next, func(a, b tether) int {
		return strings.Compare(tetherKey(a), tetherKey(b))
	})
	m[k] = next
}

type state struct {
	env        map[*types.Var]term // variables only this function's own code can change
	toks       map[tok]hold
	atoms      map[Atom]bool
	defers     [][]deferred // innermost inlined function last
	tied       map[term][]tether
	fresh      map[term]term           // locally allocated, unescaped term -> root allocation id
	freshColls map[term]*freshCollMeta // provenance for fresh slices/maps by root allocation id
	th         *theory                 // cache for atoms
}

func newState() *state {
	return &state{
		env:    map[*types.Var]term{},
		toks:   map[tok]hold{},
		atoms:  map[Atom]bool{},
		defers: [][]deferred{nil},
		tied:   map[term][]tether{},
		fresh:  map[term]term{},
	}
}

func (s *state) clone() *state {
	t := &state{
		env:   maps.Clone(s.env),
		toks:  maps.Clone(s.toks),
		atoms: maps.Clone(s.atoms),
		tied:  maps.Clone(s.tied),
		fresh: maps.Clone(s.fresh),
		th:    s.th,
	}
	if len(s.freshColls) > 0 {
		t.freshColls = make(map[term]*freshCollMeta, len(s.freshColls))
		for k, v := range s.freshColls {
			t.freshColls[k] = v.clone()
		}
	}
	for _, d := range s.defers {
		t.defers = append(t.defers, slices.Clone(d))
	}
	return t
}

func (s *state) tethersOf(t term) []tether {
	if t == "" || t == "nil" || len(s.tied) == 0 || s.entails(eq(t, "nil")) {
		return nil
	}
	var out []tether
	if ths := s.tied[t]; len(ths) > 0 {
		out = append(out, ths...)
	}
	for k, ths := range s.tied {
		if k != t && s.entails(eq(k, t)) {
			for _, th := range ths {
				if !slices.Contains(out, th) {
					out = append(out, th)
				}
			}
		}
	}
	if len(out) > 1 {
		slices.SortFunc(out, func(a, b tether) int {
			return strings.Compare(tetherKey(a), tetherKey(b))
		})
	}
	return out
}

func (s *state) freshOf(t term) (term, bool) {
	if t == "" || t == "nil" || len(s.fresh) == 0 || s.entails(eq(t, "nil")) {
		return "", false
	}
	if a, ok := s.fresh[t]; ok {
		return a, true
	}
	for k, a := range s.fresh {
		if k != t && s.entails(eq(k, t)) {
			return a, true
		}
	}
	return "", false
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

func (s *state) knownDead() bool {
	if s.th != nil && s.th.dead {
		return true
	}
	return s.atoms[eq("true", "false")]
}

func isSimpleBoolOrNil(a Atom) bool {
	if !a.symmetric() {
		return false
	}
	isBN := func(t term) bool { return t == "true" || t == "false" || t == "nil" }
	return (isBN(a.A) && atomicID(a.B)) || (isBN(a.B) && atomicID(a.A))
}

func (s *state) toksMention(a Atom) bool {
	if len(s.toks) == 0 {
		return false
	}
	aIDs := ids(a.A)
	aIDs = append(aIDs, ids(a.B)...)
	if len(aIDs) == 0 {
		return false
	}
	for t, h := range s.toks {
		for _, id := range aIDs {
			if strings.Contains(t.args, id) {
				return true
			}
			for _, g := range h.guard {
				if g != (Atom{}) && g.mentions(id) {
					return true
				}
			}
			for _, g := range h.and {
				if g != (Atom{}) && g.mentions(id) {
					return true
				}
			}
		}
	}
	return false
}

// learn adds a and settles what depended on it. The path is dead if it can't
// be true.
func (s *state) learn(a Atom) {
	if s.atoms[a] {
		return
	}
	if s.th != nil && s.th.entails(a) {
		return
	}
	keep := len(s.atoms) < 200 || a == eq("true", "false") || (len(s.atoms) < 400 && isSimpleBoolOrNil(a)) || s.toksMention(a)
	if keep { // forgetting a comparison is always safe
		if len(s.atoms) >= 180 && len(s.atoms) < 200 && s.entails(a) {
			return
		}
		s.atoms[a] = true
		s.th = nil
	} else if len(s.toks) == 0 || s.entails(a) {
		return
	}
	if len(s.toks) == 0 {
		return
	}
	for t, h := range s.toks {
		if h.unknown {
			continue
		}
		if len(h.and) > 0 {
			var rem []Atom
			dead := false
			for _, g := range h.and {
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
		got := u.terms()
		if len(got) != len(want) {
			continue
		}
		same := true
		for i, x := range got {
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

func varKey(v *types.Var) string {
	if strings.HasPrefix(v.Name(), "‹") {
		return strings.TrimPrefix(v.Name(), "‹")
	}
	return fmt.Sprint(v.Pos())
}

func (s *state) key() string {
	var b strings.Builder
	for _, v := range slices.SortedFunc(maps.Keys(s.env), byPos) {
		fmt.Fprint(&b, varKey(v), "=", s.env[v], ";")
	}
	for _, t := range sortedKeys(s.toks, func(t tok) string { return t.name + t.args }) {
		fmt.Fprint(&b, t, s.toks[t], ";")
	}
	for _, a := range slices.SortedFunc(maps.Keys(s.atoms), cmpAtom) {
		fmt.Fprint(&b, a, ";")
	}
	for _, d := range s.defers {
		for _, x := range d {
			fmt.Fprint(&b, x.pos(), x.args, x.when, x.may, x.multi, x.noRec, x.nonNilFn, ",")
		}
		fmt.Fprint(&b, "|")
	}
	for _, k := range slices.Sorted(maps.Keys(s.tied)) {
		fmt.Fprint(&b, "T:", k, "=")
		for _, th := range s.tied[k] {
			fmt.Fprint(&b, tetherKey(th), ",")
		}
		fmt.Fprint(&b, ";")
	}
	for _, k := range slices.Sorted(maps.Keys(s.fresh)) {
		fmt.Fprint(&b, "F:", k, "=", s.fresh[k], ";")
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
		if len(h.and) > 0 {
			and := make([]Atom, len(h.and))
			for i, g := range h.and {
				and[i] = g.replace(old, new)
			}
			h.and = and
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
	if len(s.tied) > 0 {
		tied := map[term][]tether{}
		for k, ths := range s.tied {
			nk := replaceInTerm(k, old, new)
			for _, th := range ths {
				th.tok.args = replaceJoined(th.tok.args, old, new)
				th.owner = replaceInTerm(th.owner, old, new)
				addTetherTo(tied, nk, th)
			}
		}
		s.tied = tied
	}
	if len(s.fresh) > 0 {
		fresh := map[term]term{}
		for k, a := range s.fresh {
			fresh[replaceInTerm(k, old, new)] = replaceInTerm(a, old, new)
		}
		s.fresh = fresh
	}
	if len(s.freshColls) > 0 {
		fc := make(map[term]*freshCollMeta, len(s.freshColls))
		for k, m := range s.freshColls {
			nm := m.clone()
			nm.cloneSrc = replaceInTerm(nm.cloneSrc, old, new)
			for i, e := range nm.elems {
				nm.elems[i] = replaceInTerm(e, old, new)
			}
			for i, ke := range nm.keys {
				nm.keys[i] = replaceInTerm(ke, old, new)
			}
			fc[replaceInTerm(k, old, new)] = nm
		}
		s.freshColls = fc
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
	for k, ths := range s.tied {
		add(k)
		for _, th := range ths {
			add(th.tok.args)
			add(th.owner)
		}
	}
	for k, a := range s.fresh {
		add(k)
		add(a)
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
	groupIDs := make([]string, 0, len(groups))
	phiOthers := make([]map[string][]string, len(pre))
	phiConsts := make([]map[string][]string, len(pre))
	for i := range pre {
		phiOthers[i] = map[string][]string{}
		phiConsts[i] = map[string][]string{}
	}
	preIdx := make(map[*state]int, len(pre))
	for i, s := range pre {
		preIdx[s] = i
	}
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
			id = fmt.Sprintf("%s%s%s", prefix, varKey(v), idClose)
			groups[tuple] = id
			groupIDs = append(groupIDs, id)
			for i, s := range pre {
				val := s.env[v]
				s.atoms[eq(id, val)] = true
				s.th = nil
				if val != "" {
					if isConst(val) {
						phiConsts[i][id] = append(phiConsts[i][id], val)
					} else {
						phiOthers[i][id] = append(phiOthers[i][id], val)
					}
				}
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
	slices.Sort(groupIDs)

	// alias rewrites a term of one input into names that survive the join.
	alias := func(s *state, t string) []string {
		res := []string{t}
		if len(groupIDs) > 0 {
			si, ok := preIdx[s]
			if ok {
				for _, id := range groupIDs {
					others := phiOthers[si][id]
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
	for si, s := range pre {
		for a := range s.atoms {
			for _, x := range alias(s, a.A) {
				for _, y := range alias(s, a.B) {
					b := a
					b.A, b.B = x, y
					if b.symmetric() {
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
		for _, id := range groupIDs {
			for _, c := range phiConsts[si][id] {
				if _, ok := intConst(c); ok {
					cand[le(id, c, 0)], cand[le(c, id, 0)] = true, true
				} else if _, ok := strConst(c); ok {
					cand[sle(id, c, 0)], cand[sle(c, id, 0)] = true, true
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
				if occ[0].ok && len(occ[0].h.and) > 0 {
					var shared []Atom
					okAnd := true
					for _, g := range occ[0].h.and {
						if !bad(g.A) && !bad(g.B) {
							shared = append(shared, g)
							continue
						}
						var found Atom
						for _, x := range alias(pre[0], g.A) {
							for _, y := range alias(pre[0], g.B) {
								b := g
								b.A, b.B = x, y
								if b.symmetric() && y < x {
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
						if !occ[k].ok || len(occ[k].h.and) != len(shared) {
							okAnd = false
							break
						}
						th := pre[k].theory()
						for _, hg := range occ[k].h.and {
							if !slices.ContainsFunc(shared, func(sg Atom) bool { return atomsEquiv(th, hg, sg) }) {
								okAnd = false
								break
							}
						}
						if !okAnd {
							break
						}
						for _, sg := range shared {
							if !slices.ContainsFunc(occ[k].h.and, func(hg Atom) bool { return atomsEquiv(th, hg, sg) }) {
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
				path, onPath := Atom{}, false
				if !j.loop && len(pre) == 2 && occ[0].ok != occ[1].ok && (occ[0].h.certain() || !occ[0].ok) && (occ[1].h.certain() || !occ[1].ok) {
					onPath = true
					path = eq(prefix+"path"+idClose, fmt.Sprint(occ[0].ok))
				} else if !j.loop && len(pre) > 2 {
					onlyIdx := -1
					for k := range pre {
						if occ[k].ok {
							if !occ[k].h.certain() || onlyIdx >= 0 {
								onlyIdx = -2
								break
							}
							onlyIdx = k
						}
					}
					if onlyIdx >= 0 {
						onPath = true
						path = eq(prefix+"path"+idClose, fmt.Sprint(onlyIdx))
					}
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

	// Helper to rewrite tethers from an incoming state into surviving terms.
	rewriteTether := func(s *state, th tether) tether {
		if bad(th.tok.args) {
			parts := th.tok.terms()
			lost := false
			for i, p := range parts {
				if !bad(p) {
					continue
				}
				if al := alias(s, p); len(al) > 0 {
					parts[i] = al[0]
				} else {
					lost = true
					break
				}
			}
			if lost {
				th.tok = tok{name: confinedLostTok}
				th.owner = ""
			} else {
				th.tok.args = strings.Join(parts, "\x00")
			}
		}
		if bad(th.owner) {
			if al := alias(s, th.owner); len(al) > 0 {
				th.owner = al[0]
			} else {
				th.owner = ""
			}
		}
		return th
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
			site deferSite
			args string
		}
		counts := make([]map[deferSite]int, len(pre))
		for i, s := range pre {
			counts[i] = map[deferSite]int{}
			for _, d := range s.defers[lvl][n:] {
				counts[i][d.site()]++
			}
		}
		have := map[dkey]int{}
		haveCall := map[deferSite]int{}
		for i, s := range pre {
			for _, d := range s.defers[lvl][n:] {
				dsite := d.site()
				multi := d.multi || counts[i][dsite] > 1
				if multi {
					if idx, ok := haveCall[dsite]; ok {
						ds[idx].multi = true
						ds[idx].when, ds[idx].may = Atom{}, true
						ds[idx].noRec = ds[idx].noRec && d.noRec
						if ds[idx].args != d.args {
							ds[idx].args = unknownArgs(ds[idx].args)
						}
						continue
					}
					d.multi, d.when, d.may = true, Atom{}, true
					haveCall[dsite] = len(ds)
					have[dkey{dsite, d.args}] = len(ds)
					ds = append(ds, d)
					continue
				}
				k := dkey{dsite, d.args}
				if idx, ok := have[k]; ok {
					if d.multi {
						ds[idx].multi = true
					}
					ds[idx].noRec = ds[idx].noRec && d.noRec
					continue
				}
				if idx, ok := haveCall[dsite]; ok && ds[idx].multi {
					ds[idx].noRec = ds[idx].noRec && d.noRec
					if ds[idx].args != d.args {
						ds[idx].args = unknownArgs(ds[idx].args)
					}
					continue
				}
				if !j.loop && !d.may && d.when == (Atom{}) && len(pre) == 2 {
					both := slices.ContainsFunc(pre[1-i].defers[lvl][n:], func(o deferred) bool { return o.site() == dsite && o.args == d.args })
					if !both {
						d.when = eq(prefix+"path"+idClose, fmt.Sprint(i == 0))
					} else {
						d.when, d.may = Atom{}, true
					}
				} else if !j.loop && !d.may && d.when == (Atom{}) && len(pre) > 2 {
					other := false
					for pi := range pre {
						if pi != i && slices.ContainsFunc(pre[pi].defers[lvl][n:], func(o deferred) bool { return o.site() == dsite && o.args == d.args }) {
							other = true
							break
						}
					}
					if !other {
						d.when = eq(prefix+"path"+idClose, fmt.Sprint(i))
					} else {
						d.when, d.may = Atom{}, true
					}
				} else {
					d.when, d.may = Atom{}, true // its old condition no longer says it all
				}
				have[k] = len(ds)
				if _, ok := haveCall[dsite]; !ok {
					haveCall[dsite] = len(ds)
				}
				ds = append(ds, d)
			}
		}
		for i := range ds {
			if bad(ds[i].when.A) || bad(ds[i].when.B) {
				ds[i].when, ds[i].may = Atom{}, true
			}
			args := strings.Split(ds[i].args, "\x00")
			changed := false
			for argIdx, t := range args {
				if t != "‹old?›" && !bad(t) {
					continue
				}
				changed = true
				resolved := false
				if t != "‹old?›" {
					if v := alias(pre[0], t); len(v) > 0 && !ds[i].may && ds[i].when == (Atom{}) {
						cand := v[0]
						allEq := true
						for _, s := range pre {
							if lvl >= len(s.defers) || i >= len(s.defers[lvl]) {
								allEq = false
								break
							}
							sArgs := strings.Split(s.defers[lvl][i].args, "\x00")
							if argIdx >= len(sArgs) || !s.entails(eq(cand, sArgs[argIdx])) {
								allEq = false
								break
							}
						}
						if allEq {
							args[argIdx] = cand
							resolved = true
						}
					}
				}
				if !resolved {
					var dt term
					for _, s := range pre {
						if lvl >= len(s.defers) {
							continue
						}
						for _, d := range s.defers[lvl] {
							if d.site() != ds[i].site() {
								continue
							}
							sArgs := strings.Split(d.args, "\x00")
							if argIdx >= len(sArgs) {
								continue
							}
							for _, th := range s.tethersOf(sArgs[argIdx]) {
								if dt == "" {
									dt = prefix + fmt.Sprintf("d%d_%d_%d", lvl, i, argIdx) + idClose
								}
								addTetherTo(out.tied, dt, rewriteTether(s, th))
							}
						}
					}
					if dt != "" {
						args[argIdx] = dt
					} else {
						args[argIdx] = "‹old?›"
					}
				}
			}
			if changed {
				ds[i].args = strings.Join(args, "\x00")
			}
		}
		out.defers = append(out.defers, ds)
	}
	// Tethers join by sound union: if a value may be tethered on any path,
	// it stays tethered after the join.
	for _, v := range slices.SortedFunc(maps.Keys(out.env), byPos) {
		outTerm := out.env[v]
		for _, s := range pre {
			for _, th := range s.tethersOf(s.env[v]) {
				addTetherTo(out.tied, outTerm, rewriteTether(s, th))
			}
		}
	}
	for _, s := range pre {
		for k, ths := range s.tied {
			if !bad(k) && k != "nil" && !s.entails(eq(k, "nil")) {
				for _, th := range ths {
					addTetherTo(out.tied, k, rewriteTether(s, th))
				}
			}
		}
	}
	// Freshness joins conservatively by intersection (nil is compatible with fresh).
	for _, v := range slices.SortedFunc(maps.Keys(out.env), byPos) {
		outTerm := out.env[v]
		if outTerm == "" || outTerm == "nil" {
			continue
		}
		allFresh := true
		anyNonNil := false
		sameAlloc := true
		var alloc0 term
		allocs := make([]term, len(pre))
		for i, s := range pre {
			vt := s.env[v]
			if vt == "nil" || (vt != "" && s.entails(eq(vt, "nil"))) {
				continue
			}
			a, ok := s.freshOf(vt)
			if !ok {
				allFresh = false
				break
			}
			anyNonNil = true
			allocs[i] = a
			if alloc0 == "" {
				alloc0 = a
			} else if a != alloc0 {
				sameAlloc = false
			}
		}
		if !allFresh || !anyNonNil {
			continue
		}
		if sameAlloc && !bad(alloc0) {
			out.fresh[outTerm] = alloc0
		} else {
			aliased := false
			for _, v2 := range slices.SortedFunc(maps.Keys(out.env), byPos) {
				if v2 == v {
					continue
				}
				for i, s := range pre {
					if allocs[i] == "" {
						continue
					}
					if a2, ok := s.freshOf(s.env[v2]); ok && a2 == allocs[i] {
						aliased = true
						break
					}
				}
				if aliased {
					break
				}
			}
			if !aliased {
				out.fresh[outTerm] = outTerm
			}
		}
	}
	for k, a0 := range pre[0].fresh {
		if bad(k) || bad(a0) {
			continue
		}
		all := true
		for _, s := range pre[1:] {
			if a, ok := s.freshOf(k); !ok || a != a0 {
				all = false
				break
			}
		}
		if all {
			out.fresh[k] = a0
		}
	}
	if len(out.fresh) > 0 && len(pre[0].freshColls) > 0 {
		kept := map[term]bool{}
		for _, a := range out.fresh {
			kept[a] = true
		}
		for a, m0 := range pre[0].freshColls {
			if !kept[a] || bad(a) || m0 == nil || m0.tainted {
				continue
			}
			okMeta := !bad(m0.cloneSrc)
			for _, e := range m0.elems {
				if bad(e) {
					okMeta = false
					break
				}
			}
			for _, ke := range m0.keys {
				if bad(ke) {
					okMeta = false
					break
				}
			}
			for _, s := range pre[1:] {
				if !okMeta {
					break
				}
				if !m0.same(s.freshColls[a]) {
					okMeta = false
				}
			}
			if okMeta {
				if out.freshColls == nil {
					out.freshColls = map[term]*freshCollMeta{}
				}
				out.freshColls[a] = m0.clone()
			}
		}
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
		if h.unknown || len(h.and) > 0 {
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
					if b.symmetric() && y < x {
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
			if h.unknown || len(h.and) > 0 {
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
	return a.symmetric() && aA == bB && aB == bA
}

func atomicBool(a Atom) bool { return a.symmetric() && (isConst(a.A) || isConst(a.B)) }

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
