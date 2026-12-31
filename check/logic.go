package check

import (
	"cmp"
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
	emptyStr        = `c:String""`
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

func strConst(t term) (string, bool) {
	s, ok := strings.CutPrefix(t, "c:String")
	if !ok {
		return "", false
	}
	u, err := strconv.Unquote(s)
	return u, err == nil
}

func intTerm(n int64) term {
	return "c:" + strconv.FormatInt(n, 10)
}

// An Atom is a comparison: A == B, A != B, integer A <= B + K ("le"),
// or string A <= B ("sle", K == 0) / A < B ("sle", K == -1).
type Atom struct {
	Op   string // "==", "!=", "le", or "sle"
	A, B term
	K    int64
}

func (a Atom) symmetric() bool { return a.Op == "==" || a.Op == "!=" }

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

func le(a, b term, k int64) Atom  { return Atom{"le", a, b, k} }
func sle(a, b term, k int64) Atom { return Atom{"sle", a, b, k} }

func (a Atom) not() Atom {
	switch a.Op {
	case "==":
		return ne(a.A, a.B)
	case "!=":
		return eq(a.A, a.B)
	case "sle":
		return sle(a.B, a.A, -a.K-1)
	}
	return le(a.B, a.A, -a.K-1)
}

func replaceInTerm(t, old, new string) string {
	if isConst(t) {
		return t
	}
	return strings.ReplaceAll(t, old, new)
}

func (a Atom) replace(old, new string) Atom {
	a.A, a.B = replaceInTerm(a.A, old, new), replaceInTerm(a.B, old, new)
	if a.symmetric() && a.B < a.A {
		a.A, a.B = a.B, a.A
	}
	return a
}

func (a Atom) mentions(s string) bool {
	return !isConst(a.A) && strings.Contains(a.A, s) || !isConst(a.B) && strings.Contains(a.B, s)
}

const distInf = int64(1) << 50

type diffEdge struct {
	u, v int
	w    int64
}

type strConstNode struct {
	val string
	idx int
}

// A theory is a set of known atoms, in a form that answers questions quickly.
type theory struct {
	ids     map[string]term // rewrite an id to a term
	sub     map[term]term   // rewrite a compound term x -> y, where no id could be rewritten
	ne      []Atom
	le      []Atom
	sle     []Atom
	dead    bool // the atoms contradict each other, so this path can't happen
	idx     map[term]int
	n       int
	apsp    []int64
	edges   []diffEdge
	sssp    map[int][]int64
	sidx    map[term]int
	sn      int
	sapsp   []int8 // 1 = unreachable, 0 = <=, -1 = <
	sedges  []diffEdge
	ssssp   map[int][]int8
	sconsts []strConstNode
}

func termBetter(a, b term) bool {
	ca, cb := isConst(a), isConst(b)
	if ca != cb {
		return ca
	}
	if len(a) != len(b) {
		return len(a) < len(b)
	}
	return a < b
}

func newTheory(atoms map[Atom]bool) *theory {
	th := &theory{ids: map[string]term{}}
	list := make([]Atom, 0, len(atoms))
	for a := range atoms {
		list = append(list, a)
	}
	slices.SortFunc(list, cmpAtom)
	var byID map[string]map[term]struct{}
	addSub := func(x, y term) {
		if th.sub == nil {
			th.sub = map[term]term{}
			byID = map[string]map[term]struct{}{}
		}
		th.sub[x] = y
		for _, id := range ids(x) {
			b := byID[id]
			if b == nil {
				b = map[term]struct{}{}
				byID[id] = b
			}
			b[x] = struct{}{}
		}
		for _, id := range ids(y) {
			b := byID[id]
			if b == nil {
				b = map[term]struct{}{}
				byID[id] = b
			}
			b[x] = struct{}{}
		}
	}
	delSub := func(x term) {
		y := th.sub[x]
		delete(th.sub, x)
		for _, id := range ids(x) {
			delete(byID[id], x)
		}
		for _, id := range ids(y) {
			delete(byID[id], x)
		}
	}
	var queue []Atom
	addEq := func(a Atom) {
		x, y := th.norm(a.A), th.norm(a.B)
		if x == y {
			return
		}
		if atomicID(x) || atomicID(y) {
			if !atomicID(x) || atomicID(y) && x < y {
				x, y = y, x
			}
			if atomicID(x) && !strings.Contains(y, x) {
				th.ids[x] = y // neither has a rewritable id left, so there is no cycle
				if bucket := byID[x]; len(bucket) > 0 {
					keys := make([]term, 0, len(bucket))
					for k := range bucket {
						keys = append(keys, k)
					}
					slices.Sort(keys)
					for _, k := range keys {
						v, ok := th.sub[k]
						if !ok {
							continue
						}
						delSub(k)
						queue = append(queue, eq(k, v))
					}
				}
				return
			}
		}
		if isConst(x) && isConst(y) {
			th.dead = true
			return
		}
		if termBetter(x, y) {
			x, y = y, x
		}
		if strings.Contains(y, x) {
			return
		}
		if len(th.sub) > 0 {
			var cands []term
			if xIDs := ids(x); len(xIDs) > 0 {
				if bucket := byID[xIDs[0]]; len(bucket) > 0 {
					cands = make([]term, 0, len(bucket))
					for k := range bucket {
						cands = append(cands, k)
					}
				}
			} else {
				cands = make([]term, 0, len(th.sub))
				for k := range th.sub {
					cands = append(cands, k)
				}
			}
			if len(cands) > 1 {
				slices.Sort(cands)
			}
			for _, k := range cands {
				v, ok := th.sub[k]
				if !ok {
					continue
				}
				s0, s1 := replaceTerm(k, x, y), replaceTerm(v, x, y)
				if s0 != k || s1 != v {
					delSub(k)
					queue = append(queue, eq(s0, s1))
				}
			}
		}
		addSub(x, y)
	}
	var compound []Atom
	for _, a := range list {
		if a.Op != "==" {
			continue
		}
		if atomicID(a.A) || atomicID(a.B) {
			addEq(a)
		} else {
			compound = append(compound, a)
		}
	}
	queue = append(queue, compound...)
	for steps := 0; len(queue) > 0 && !th.dead && steps < 512; steps++ {
		a := queue[0]
		queue = queue[1:]
		addEq(a)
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
			if a.A == zero && strings.HasPrefix(a.B, "len(") {
				th.le = append(th.le, le(zero, a.B, -1))
			} else if a.B == zero && strings.HasPrefix(a.A, "len(") {
				th.le = append(th.le, le(zero, a.A, -1))
			}
		} else if a.Op == "sle" {
			th.sle = append(th.sle, a)
		} else {
			th.le = append(th.le, a)
		}
	}
	if !th.dead && len(th.le) > 0 {
		th.buildGraph()
		for !th.dead && len(th.ne) > 0 {
			added := false
			for _, a := range th.ne {
				_, inA := th.idx[a.A]
				_, inB := th.idx[a.B]
				if !inA && !inB {
					continue
				}
				_, cA := intConst(a.A)
				_, cB := intConst(a.B)
				if !(inA || cA) || !(inB || cB) {
					continue
				}
				if d, ok := th.dist(a.A, a.B); ok && d == 0 {
					th.le = append(th.le, le(a.A, a.B, -1))
					added = true
				}
				if d, ok := th.dist(a.B, a.A); ok && d == 0 {
					th.le = append(th.le, le(a.B, a.A, -1))
					added = true
				}
			}
			if !added {
				break
			}
			th.buildGraph()
		}
	}
	if !th.dead && len(th.sle) > 0 {
		th.buildStrGraph()
		for !th.dead && len(th.ne) > 0 {
			added := false
			for _, a := range th.ne {
				_, inA := th.sidx[a.A]
				_, inB := th.sidx[a.B]
				if !inA && !inB {
					continue
				}
				_, cA := strConst(a.A)
				_, cB := strConst(a.B)
				if !(inA || cA) || !(inB || cB) {
					continue
				}
				if d, ok := th.strDist(a.A, a.B); ok && d == 0 {
					th.sle = append(th.sle, sle(a.A, a.B, -1))
					added = true
				}
				if d, ok := th.strDist(a.B, a.A); ok && d == 0 {
					th.sle = append(th.sle, sle(a.B, a.A, -1))
					added = true
				}
			}
			if !added {
				break
			}
			th.buildStrGraph()
		}
	}
	return th
}

func (th *theory) buildGraph() {
	th.apsp = nil
	th.edges = nil
	th.sssp = nil
	idx := map[term]int{zero: 0}
	addNode := func(t term) int {
		if i, ok := idx[t]; ok {
			return i
		}
		i := len(idx)
		idx[t] = i
		return i
	}
	edges := make([]diffEdge, 0, len(th.le)*2)
	for _, e := range th.le {
		cA, okA := intConst(e.A)
		cB, okB := intConst(e.B)
		if okA && okB {
			if cA > cB+e.K {
				th.dead = true
				return
			}
			continue
		}
		var u, v int
		w := e.K
		if okA {
			u = 0
			v = addNode(e.B)
			w -= cA
		} else if okB {
			u = addNode(e.A)
			v = 0
			w += cB
		} else {
			u, v = addNode(e.A), addNode(e.B)
		}
		edges = append(edges, diffEdge{u, v, w})
	}
	for t, i := range idx {
		if strings.HasPrefix(t, "len(") {
			edges = append(edges, diffEdge{0, i, 0})
		}
	}
	n := len(idx)
	th.idx = idx
	th.n = n
	if n <= 128 {
		d := make([]int64, n*n)
		for i := range d {
			d[i] = distInf
		}
		for i := range n {
			d[i*n+i] = 0
		}
		for _, e := range edges {
			if e.w < d[e.u*n+e.v] {
				d[e.u*n+e.v] = e.w
			}
		}
		for k := range n {
			kn := k * n
			for i := range n {
				in := i * n
				dik := d[in+k]
				if dik >= distInf {
					continue
				}
				for j := range n {
					dkj := d[kn+j]
					if dkj >= distInf {
						continue
					}
					if s := dik + dkj; s < d[in+j] {
						d[in+j] = s
					}
				}
				if d[in+i] < 0 {
					th.dead = true
					return
				}
			}
		}
		th.apsp = d
		return
	}
	th.edges = edges
	pot := make([]int64, n)
	for iter := range n {
		changed := false
		for _, e := range edges {
			if pot[e.u]+e.w < pot[e.v] {
				pot[e.v] = pot[e.u] + e.w
				changed = true
				if iter == n-1 {
					th.dead = true
					return
				}
			}
		}
		if !changed {
			break
		}
	}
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
	return cmp.Compare(a.K, b.K)
}

func (th *theory) norm(t term) term {
	if isConst(t) {
		return t
	}
	for range 100 {
		u := t
		if len(th.ids) > 0 {
			for _, id := range ids(u) {
				if r, ok := th.ids[id]; ok {
					u = replaceInTerm(u, id, r)
				}
			}
		}
		if u == t && len(th.sub) > 0 {
			u = th.rewriteSub(u)
		}
		if u == t || isConst(u) {
			t = u
			break
		}
		t = u
	}
	if inner, ok := strings.CutPrefix(t, "len(c:String\""); ok && strings.HasSuffix(inner, "\")") {
		if unq, err := strconv.Unquote("\"" + inner[:len(inner)-1]); err == nil {
			return intTerm(int64(len(unq)))
		}
	}
	return t
}

// parseCallTerm splits a top-level call term `head(arg0,arg1,...)` into head
// and arguments, respecting nested parentheses, atomic IDs ‹...›, and quoted
// string constants c:String"...".
func parseCallTerm(t term) (head string, args []term, ok bool) {
	if len(t) < 3 || t[len(t)-1] != ')' || isConst(t) {
		return "", nil, false
	}
	// Walk forward tracking quotes, ‹...›, and paren depth to find the '('
	// that matches the final ')'.
	inID := false
	inStr := false
	depth := 0
	openIdx := -1
	var commaPos []int
	for i := 0; i < len(t); i++ {
		if inStr {
			if t[i] == '\\' {
				i++
				continue
			}
			if t[i] == '"' {
				inStr = false
			}
			continue
		}
		if inID {
			if strings.HasPrefix(t[i:], idClose) {
				inID = false
				i += len(idClose) - 1
			}
			continue
		}
		if strings.HasPrefix(t[i:], idOpen) {
			inID = true
			i += len(idOpen) - 1
			continue
		}
		if t[i] == '"' {
			inStr = true
			continue
		}
		switch t[i] {
		case '(':
			if depth == 0 {
				openIdx = i
				commaPos = commaPos[:0]
			}
			depth++
		case ')':
			depth--
			if depth < 0 {
				return "", nil, false
			}
			if depth == 0 && i != len(t)-1 {
				openIdx = -1
			}
		case ',':
			if depth == 1 && openIdx >= 0 {
				commaPos = append(commaPos, i)
			}
		}
	}
	if depth != 0 || openIdx <= 0 {
		return "", nil, false
	}
	head = t[:openIdx]
	inner := t[openIdx+1 : len(t)-1]
	if inner == "" {
		return head, nil, true
	}
	args = make([]term, 0, len(commaPos)+1)
	start := openIdx + 1
	for _, cp := range commaPos {
		args = append(args, t[start:cp])
		start = cp + 1
	}
	args = append(args, t[start:len(t)-1])
	return head, args, true
}

// splitTopField splits t at its last '.' outside ‹...›, (...), and "...".
func splitTopField(t term) (base, field string, ok bool) {
	if isConst(t) || strings.HasPrefix(t, "fn:") {
		return "", "", false
	}
	inID := false
	inStr := false
	depth := 0
	lastDot := -1
	for i := 0; i < len(t); i++ {
		if inStr {
			if t[i] == '\\' {
				i++
				continue
			}
			if t[i] == '"' {
				inStr = false
			}
			continue
		}
		if inID {
			if strings.HasPrefix(t[i:], idClose) {
				inID = false
				i += len(idClose) - 1
			}
			continue
		}
		if strings.HasPrefix(t[i:], idOpen) {
			inID = true
			i += len(idOpen) - 1
			continue
		}
		if t[i] == '"' {
			inStr = true
			continue
		}
		switch t[i] {
		case '(':
			depth++
		case ')':
			if depth > 0 {
				depth--
			}
		case '.':
			if depth == 0 {
				lastDot = i
			}
		}
	}
	if lastDot <= 0 || lastDot == len(t)-1 {
		return "", "", false
	}
	return t[:lastDot], t[lastDot+1:], true
}

func (th *theory) rewriteSub(t term) term {
	if isConst(t) || len(th.sub) == 0 {
		return t
	}
	if r, ok := th.sub[t]; ok {
		return r
	}
	if head, args, ok := parseCallTerm(t); ok {
		changed := false
		if head != "len" && !strings.HasPrefix(head, "fn:") {
			if recv, meth, ok2 := splitTopField(head); ok2 {
				if nrecv := th.rewriteSub(recv); nrecv != recv {
					head = nrecv + "." + meth
					changed = true
				}
			}
		}
		for i, a := range args {
			if na := th.rewriteSub(a); na != a {
				args[i] = na
				changed = true
			}
		}
		if changed {
			return head + "(" + strings.Join(args, ",") + ")"
		}
		return t
	}
	inID := false
	inStr := false
	depth := 0
	for i := 0; i < len(t); i++ {
		if inStr {
			if t[i] == '\\' {
				i++
				continue
			}
			if t[i] == '"' {
				inStr = false
			}
			continue
		}
		if inID {
			if strings.HasPrefix(t[i:], idClose) {
				inID = false
				i += len(idClose) - 1
			}
			continue
		}
		if strings.HasPrefix(t[i:], idOpen) {
			inID = true
			i += len(idOpen) - 1
			continue
		}
		if t[i] == '"' {
			inStr = true
			continue
		}
		switch t[i] {
		case '(':
			depth++
		case ')':
			if depth > 0 {
				depth--
			}
		case '.':
			if depth == 0 {
				if r, ok := th.sub[t[:i]]; ok {
					return r + t[i:]
				}
			}
		}
	}
	if base, field, ok := splitTopField(t); ok {
		if nb := th.rewriteSub(base); nb != base {
			return nb + "." + field
		}
	}
	return t
}

// replaceTerm replaces old in t where old is a whole subterm.
func replaceTerm(t, old, new term) term {
	if isConst(t) {
		return t
	}
	if t == old {
		return new
	}
	if atomicID(old) {
		return strings.ReplaceAll(t, old, new)
	}
	if head, args, ok := parseCallTerm(t); ok {
		changed := false
		if head != "len" && !strings.HasPrefix(head, "fn:") {
			if recv, meth, ok2 := splitTopField(head); ok2 {
				if nrecv := replaceTerm(recv, old, new); nrecv != recv {
					head = nrecv + "." + meth
					changed = true
				}
			}
		}
		for i, a := range args {
			if na := replaceTerm(a, old, new); na != a {
				args[i] = na
				changed = true
			}
		}
		if changed {
			return head + "(" + strings.Join(args, ",") + ")"
		}
		return t
	}
	if rest, ok := strings.CutPrefix(t, old+"."); ok {
		return new + "." + rest
	}
	if base, field, ok := splitTopField(t); ok {
		if nb := replaceTerm(base, old, new); nb != base {
			return nb + "." + field
		}
	}
	return t
}

func (th *theory) distIdx(u, v int) (int64, bool) {
	if u == v {
		return 0, true
	}
	if th.apsp != nil {
		d := th.apsp[u*th.n+v]
		if d >= distInf {
			return 0, false
		}
		return d, true
	}
	if th.sssp == nil {
		th.sssp = map[int][]int64{}
	}
	best, ok := th.sssp[u]
	if !ok {
		best = make([]int64, th.n)
		for i := range best {
			best[i] = distInf
		}
		best[u] = 0
		for range th.n {
			changed := false
			for _, e := range th.edges {
				if best[e.u] < distInf && best[e.u]+e.w < best[e.v] {
					best[e.v] = best[e.u] + e.w
					changed = true
				}
			}
			if !changed {
				break
			}
		}
		th.sssp[u] = best
	}
	if best[v] >= distInf {
		return 0, false
	}
	return best[v], true
}

// dist returns the least d proven such that a <= b + d.
func (th *theory) dist(a, b term) (int64, bool) {
	if a == b {
		return 0, true
	}
	if th.idx == nil {
		ca, okA := intConst(a)
		if !okA {
			return 0, false
		}
		if cb, okB := intConst(b); okB {
			return ca - cb, true
		}
		if strings.HasPrefix(b, "len(") {
			return ca, true
		}
		return 0, false
	}
	u, okU := th.idx[a]
	var offA int64
	if !okU {
		ca, ok := intConst(a)
		if !ok {
			return 0, false
		}
		u, offA = 0, ca
	}
	v, okV := th.idx[b]
	var offB int64
	if !okV {
		if cb, ok := intConst(b); ok {
			v, offB = 0, -cb
		} else if strings.HasPrefix(b, "len(") {
			v, offB = 0, 0
		} else {
			return 0, false
		}
	}
	d, ok := th.distIdx(u, v)
	if !ok {
		return 0, false
	}
	return offA + d + offB, true
}

func (th *theory) buildStrGraph() {
	th.sapsp = nil
	th.sedges = nil
	th.ssssp = nil
	th.sconsts = nil
	sidx := map[term]int{emptyStr: 0}
	addNode := func(t term) int {
		if i, ok := sidx[t]; ok {
			return i
		}
		i := len(sidx)
		sidx[t] = i
		return i
	}
	edges := make([]diffEdge, 0, len(th.sle)*2)
	for _, e := range th.sle {
		sa, okA := strConst(e.A)
		sb, okB := strConst(e.B)
		if okA && okB {
			if e.K < 0 {
				if !(sa < sb) {
					th.dead = true
					return
				}
			} else if !(sa <= sb) {
				th.dead = true
				return
			}
			continue
		}
		u, v := addNode(e.A), addNode(e.B)
		w := int64(0)
		if e.K < 0 {
			w = -1
		}
		edges = append(edges, diffEdge{u, v, w})
	}
	for t, i := range sidx {
		if i > 0 {
			edges = append(edges, diffEdge{0, i, 0})
		}
		if s, ok := strConst(t); ok {
			th.sconsts = append(th.sconsts, strConstNode{val: s, idx: i})
		}
	}
	slices.SortFunc(th.sconsts, func(a, b strConstNode) int {
		return cmp.Compare(a.val, b.val)
	})
	for i := 0; i+1 < len(th.sconsts); i++ {
		if th.sconsts[i].val < th.sconsts[i+1].val {
			edges = append(edges, diffEdge{th.sconsts[i].idx, th.sconsts[i+1].idx, -1})
		}
	}
	n := len(sidx)
	th.sidx = sidx
	th.sn = n
	if n <= 128 {
		d := make([]int8, n*n)
		for i := range d {
			d[i] = 1
		}
		for i := range n {
			d[i*n+i] = 0
		}
		for _, e := range edges {
			w := int8(0)
			if e.w < 0 {
				w = -1
			}
			if w < d[e.u*n+e.v] {
				d[e.u*n+e.v] = w
			}
		}
		for k := range n {
			kn := k * n
			for i := range n {
				in := i * n
				dik := d[in+k]
				if dik > 0 {
					continue
				}
				for j := range n {
					dkj := d[kn+j]
					if dkj > 0 {
						continue
					}
					w := int8(0)
					if dik < 0 || dkj < 0 {
						w = -1
					}
					if w < d[in+j] {
						d[in+j] = w
					}
				}
				if d[in+i] < 0 {
					th.dead = true
					return
				}
			}
		}
		th.sapsp = d
		return
	}
	th.sedges = edges
	pot := make([]int64, n)
	for iter := range n {
		changed := false
		for _, e := range edges {
			if pot[e.u]+e.w < pot[e.v] {
				pot[e.v] = pot[e.u] + e.w
				changed = true
				if iter == n-1 {
					th.dead = true
					return
				}
			}
		}
		if !changed {
			break
		}
	}
}

func (th *theory) strDistIdx(u, v int) (int8, bool) {
	if u == v {
		return 0, true
	}
	if th.sapsp != nil {
		d := th.sapsp[u*th.sn+v]
		if d > 0 {
			return 1, false
		}
		return d, true
	}
	if th.ssssp == nil {
		th.ssssp = map[int][]int8{}
	}
	best, ok := th.ssssp[u]
	if !ok {
		dist := make([]int64, th.sn)
		for i := range dist {
			dist[i] = distInf
		}
		dist[u] = 0
		for range th.sn {
			changed := false
			for _, e := range th.sedges {
				if dist[e.u] < distInf && dist[e.u]+e.w < dist[e.v] {
					dist[e.v] = dist[e.u] + e.w
					changed = true
				}
			}
			if !changed {
				break
			}
		}
		best = make([]int8, th.sn)
		for i, x := range dist {
			switch {
			case x >= distInf:
				best[i] = 1
			case x < 0:
				best[i] = -1
			default:
				best[i] = 0
			}
		}
		th.ssssp[u] = best
	}
	if best[v] > 0 {
		return 1, false
	}
	return best[v], true
}

func (th *theory) hasNe(a, b term) bool {
	for _, x := range th.ne {
		if x.A == a && x.B == b || x.A == b && x.B == a {
			return true
		}
	}
	return false
}

// strDist returns -1 if a < b, 0 if a <= b (and not proven <), or false.
func (th *theory) strDist(a, b term) (int8, bool) {
	if a == b {
		return 0, true
	}
	sa, okA := strConst(a)
	sb, okB := strConst(b)
	if okA && okB {
		if sa < sb {
			return -1, true
		}
		return 1, false
	}
	if th.sidx == nil {
		if okA && sa == "" {
			if th.hasNe(a, b) {
				return -1, true
			}
			return 0, true
		}
		return 1, false
	}
	u, okU := th.sidx[a]
	v, okV := th.sidx[b]
	if okU && okV {
		return th.strDistIdx(u, v)
	}
	if !okU && okA && okV {
		// Smallest constant c >= sa in sconsts.
		pos, _ := slices.BinarySearchFunc(th.sconsts, sa, func(c strConstNode, target string) int {
			return cmp.Compare(c.val, target)
		})
		if pos < len(th.sconsts) {
			c := th.sconsts[pos]
			if d, ok := th.strDistIdx(c.idx, v); ok {
				if sa < c.val || d < 0 {
					return -1, true
				}
				return 0, true
			}
		}
		return 1, false
	}
	if okU && !okV && okB {
		// Largest constant c <= sb in sconsts.
		pos, found := slices.BinarySearchFunc(th.sconsts, sb, func(c strConstNode, target string) int {
			return cmp.Compare(c.val, target)
		})
		if !found {
			pos--
		}
		if pos >= 0 {
			c := th.sconsts[pos]
			if d, ok := th.strDistIdx(u, c.idx); ok {
				if c.val < sb || d < 0 {
					return -1, true
				}
				return 0, true
			}
		}
		return 1, false
	}
	if okA && sa == "" {
		if th.hasNe(a, b) {
			return -1, true
		}
		return 0, true
	}
	return 1, false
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
		if isConst(a) && isConst(b) {
			return false
		}
		if len(th.le) > 0 {
			d1, ok1 := th.dist(a, b)
			d2, ok2 := th.dist(b, a)
			if ok1 && ok2 && d1 <= 0 && d2 <= 0 {
				return true
			}
		}
		if len(th.sle) > 0 {
			d1, ok1 := th.strDist(a, b)
			d2, ok2 := th.strDist(b, a)
			if ok1 && ok2 && d1 <= 0 && d2 <= 0 {
				return true
			}
		}
		return false
	case "!=":
		if a == b {
			return false
		}
		if isConst(a) && isConst(b) {
			return true
		}
		if th.hasNe(a, b) {
			return true
		}
		if len(th.le) > 0 {
			d1, ok1 := th.dist(a, b)
			d2, ok2 := th.dist(b, a)
			if ok1 && d1 < 0 || ok2 && d2 < 0 {
				return true
			}
		}
		if len(th.sle) > 0 {
			d1, ok1 := th.strDist(a, b)
			d2, ok2 := th.strDist(b, a)
			if ok1 && d1 < 0 || ok2 && d2 < 0 {
				return true
			}
		}
		return false
	case "sle":
		d, ok := th.strDist(a, b)
		return ok && int64(d) <= g.K
	}
	d, ok := th.dist(a, b)
	return ok && d <= g.K
}
