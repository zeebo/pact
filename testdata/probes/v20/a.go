package v20

import "sync"

type sub struct{ y int }
type sub2 sub

type box struct{ p *sub }
type box2 struct{ b *box }

// each claims not to write through s, and does

//pact:noescape s
//pact:never write(s)
func (s *sub) w01() int {
	q := (*sub2)(s)
	q.y++
	return q.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) w02() int {
	var a any = s
	q := a.(*sub)
	q.y++
	return q.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) w03() int {
	for _, q := range []*sub{s} {
		q.y++
	}
	return s.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) w04() int {
	b := &box{}
	bb := &box2{b: b}
	bb.b.p = s
	b.p.y++
	return s.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) w05() int {
	ps := make([]*sub, 1)
	qs := ps[:]
	qs[0] = s
	ps[0].y++
	return s.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) w06() int {
	m := map[int]*sub{0: s}
	m[0].y++
	return s.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) w07() int {
	p := &s.y
	*p++
	return s.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) w08() int {
	arr := [1]*sub{s}
	arr[0].y++
	return s.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) w09() int {
	set := func(q *sub) { q.y++ }
	set(s)
	return s.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) w10() int {
	ps := make([]*sub, 1)
	func(dst []*sub) { dst[0] = s }(ps)
	ps[0].y++
	return s.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) w11() int {
	ps := make([]*sub, 1)
	qs := append([]*sub(nil), ps...)
	_ = qs
	rs := [][]*sub{ps}
	for _, r := range rs {
		r[0] = s
	}
	ps[0].y++
	return s.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) w12() int {
	type pair struct{ a, b *sub }
	pr := pair{a: s}
	pr2 := pr
	pr2.a.y++
	return s.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) w13() int {
	ch := make(chan *sub, 1)
	ch <- s
	q := <-ch
	q.y++
	return s.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) w14() (n int) {
	defer func() {
		q := s
		q.y++
	}()
	return s.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) w15() int {
	q := *(&s)
	q.y++
	return s.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) w16() int {
	var q *sub
	pp := &q
	*pp = s
	q.y++
	return s.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) w17() int {
	var q *sub
	if true {
		q = s
	}
	q.y, _ = 1, 2
	return s.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) w18() int {
	q := []*sub{s}[0]
	q.y++
	return s.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) w19() int {
	q := struct{ p *sub }{s}.p
	q.y++
	return s.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) w20() int {
	q := func() *sub { return s }()
	q.y++
	return s.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) w21() int {
	f := func() *sub { return s }
	f().y++
	return s.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) get() int { return s.y }

type Stats struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		sub sub
	}
}

func (s *Stats) viaRLock() int {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return s.mu.sub.w01()
}
