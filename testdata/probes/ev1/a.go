// Constructs whose go/ssa form the event design depends on.
package ev1

import "sync"

type inner struct{ k int }

type T struct {
	a   int
	in  inner
	arr [4]int
	s   []int
	m   map[string]int
	mu  sync.Mutex
}

func (t *T) ptr()   {}
func (t T) val()    {}
func (i *inner) p() {}

type E struct {
	sync.Mutex
	T
}

type I interface{ ptr() }

func lit(x int) *T { return &T{a: x} }

func litval(x int) T { return T{a: x} }

func zero() (t T) { return }

func copyLocal(p *T) int {
	x := *p
	y := x
	return y.a
}

func whole(p, q *T) { *p = *q }

func recvAddr(p *T) { p.in.p() }

func mval(p *T) func() { return p.in.p }

func mexpr() func(*E) { return (*E).Unlock }

func promoted(e *E) { e.ptr() }

func box(p *T) I { return p }

func tuple() (any, error) { return two() }

func two() (inner, error) { return inner{}, nil }

func rng(xs []inner) (out any) {
	for _, out = range xs {
	}
	return
}

func mapkey(m map[*T]bool, p *T) { m[p] = true }

func app(p *T, v int) { p.s = append(p.s, v) }

func cp(dst, src []T) { copy(dst, src) }

func clr(p *T) { clear(p.s) }

func sl(p *T) []int { return p.arr[1:] }

func idx(p *T, i int) int { return p.s[i] }

func look(p *T) (int, bool) {
	v, ok := p.m["k"]
	return v, ok
}

func closure(p *T) func() {
	n := 0
	return func() { n++; p.a = n }
}

func dfr(p *T) {
	p.mu.Lock()
	defer p.mu.Unlock()
	defer func() { recover() }()
	p.a++
}

func gofn(p *T, ch chan *T) {
	go p.ptr()
	ch <- p
}

func sel(a, b chan int) int {
	select {
	case v := <-a:
		return v
	case b <- 1:
	default:
	}
	return 0
}

func tsw(x any) int {
	switch v := x.(type) {
	case *T:
		return v.a
	case I:
		return 1
	}
	return 0
}

func gen[P any](v P) any {
	var z P
	_ = z
	return v
}

func useGen(p *T) any { return gen(p) }

func andor(p *T, i int) bool { return p != nil && i < len(p.s) && p.s[i] > 0 }

func rangeFunc(seq func(func(int) bool)) (n int) {
	for v := range seq {
		n += v
	}
	return
}
