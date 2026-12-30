package np3

// ---- variadic min-len slot confusion ----

func second(xs ...[]int) []int { return xs[1] }

//pact:nopanic
func variadicMinLen(a []int) []int {
	if len(a) >= 2 {
		return second(a)
	}
	return nil
}

func firstOf(xs ...string) string { return xs[0] }

//pact:nopanic
func variadicNone() string { return firstOf() }

// ---- pure method over a map's length ----

type Set struct{ m map[int]bool }

//pact:pure
func (s Set) Size() int { return len(s.m) }

//pact:nopanic
func pureLenMap(s Set, arr []int) int {
	if s.m == nil {
		return 0
	}
	if s.Size() == 0 {
		s.m[1] = true
		if s.Size() != 0 {
			return arr[5]
		}
	}
	return 0
}

// ---- loops ----

//pact:nopanic
func loopGrow(n int) int {
	var arr [4]int
	i := 0
	for j := 0; j < n; j++ {
		if i < 3 {
			i++
		} else {
			i += 2
		}
	}
	return arr[i]
}

//pact:nopanic
func rangeReassign(s []int) int {
	t := 0
	for i := range s {
		s = s[:0]
		t += s[i]
	}
	return t
}

//pact:nopanic
func forShrink(s []int) int {
	t := 0
	for i := 0; i < len(s); i++ {
		s = s[:len(s)/2]
		t += s[i]
	}
	return t
}

//pact:nopanic
func whileDec(s []int, i int) int {
	if i < 0 || i >= len(s) {
		return 0
	}
	for i >= 0 {
		i--
	}
	return s[i]
}

//pact:nopanic
func gotoLoop(s []int) int {
	i := 0
loop:
	if i < len(s) {
		i += 2
		goto loop
	}
	if len(s) > 0 {
		return s[i-1]
	}
	return 0
}

//pact:nopanic
func nestedBreak(s []int) int {
	i := 0
outer:
	for {
		for {
			i++
			if i > 10 {
				break outer
			}
		}
	}
	return s[i]
}

// ---- aliasing ----

//pact:nopanic
func ptrLocal(s []int, i int) int {
	p := &i
	if i >= 0 && i < len(s) {
		*p = 1000
		return s[i]
	}
	return 0
}

//pact:nopanic
func closureMut(s []int, i int) int {
	if i >= 0 && i < len(s) {
		func() { i = 1000 }()
		return s[i]
	}
	return 0
}

//pact:nopanic
func closureMutVar(s []int, i int) int {
	inc := func() { i = 1000 }
	if i >= 0 && i < len(s) {
		inc()
		return s[i]
	}
	return 0
}

func set(p *int) { *p = 1000 }

//pact:nopanic
func callMut(s []int, i int) int {
	if i >= 0 && i < len(s) {
		set(&i)
		return s[i]
	}
	return 0
}

type T struct {
	s []int
	i int
}

//pact:nopanic
func fieldAlias(p, q *T) int {
	if p == nil || q == nil {
		return 0
	}
	if p.i >= 0 && p.i < len(p.s) {
		q.i = 1000
		return p.s[p.i]
	}
	return 0
}

//pact:nopanic
func fieldSame(p *T) int {
	if p == nil {
		return 0
	}
	if p.i >= 0 && p.i < len(p.s) {
		return p.s[p.i]
	}
	return 0
}

var gs []int
var gi int

func shrink() { gs = nil }

//pact:nopanic
func globals() int {
	if gi >= 0 && gi < len(gs) {
		shrink()
		return gs[gi]
	}
	return 0
}

//pact:nopanic
func structLocal(s []int) int {
	var t T
	t.s = s
	t.i = 0
	if t.i < len(t.s) {
		t.i = 50
		return t.s[t.i]
	}
	return 0
}

//pact:nopanic
func arrayElem(s []int) int {
	var idx [2]int
	if idx[0] < len(s) {
		idx[0] = 50
		return s[idx[0]]
	}
	return 0
}

//pact:nopanic
func swapAssign(s []int, i, j int) int {
	if i >= 0 && i < len(s) {
		i, j = j, i
		return s[i]
	}
	return 0
}

//pact:nopanic
func multiIndex(s []int, i int) int {
	if i >= 0 && i < len(s) {
		i, s[i] = 1000, 5
		return s[i]
	}
	return 0
}

//pact:nopanic
func shortCircuit(s []int, i int) int {
	if i >= 0 && i < len(s) && func() bool { s = nil; return true }() {
		return s[i]
	}
	return 0
}

//pact:nopanic
func rangeArrayCopy(s []int) int {
	arr := [3]int{0, 1, 2}
	t := 0
	for i, v := range arr {
		arr[2] = 100
		if i < len(s) && v < len(s) {
			t += s[v]
		}
		_ = i
	}
	if arr[2] < len(s) {
		return s[arr[2]]
	}
	return t
}

//pact:nopanic
func deferMut(s []int, i int) (r int) {
	if i < 0 || i >= len(s) {
		return 0
	}
	defer func() {
		r = s[i]
	}()
	i = 1000
	return 0
}

//pact:nopanic
func deferArgs(s []int, i int) (r int) {
	if i < 0 || i >= len(s) {
		return 0
	}
	defer func(j int) {
		r = s[j]
	}(i)
	i = 1000
	return 0
}
