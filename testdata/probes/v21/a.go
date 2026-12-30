package v21

import (
	"slices"
	"sync"
)

type rows [][]byte

func id(xs [][]byte) [][]byte { return xs }

type sub struct{ y int }

type box struct{ p *sub }

func idb(b *box) *box { return b }

func idbs(b []*sub) []*sub { return b }

// p goes into a container through a composite literal, which never store allows

//pact:never write(p), store(p)
func q01(p []byte) {
	xs := [][]byte{p}
	ys := id(xs)
	ys[0][0] = 1
}

//pact:never write(p), store(p)
func q02(p []byte) {
	xs := [][]byte{p}
	ys := rows(xs)
	ys[0][0] = 1
}

//pact:never write(p), store(p)
func q03(p []byte) {
	xs := [][]byte{p}
	ys := slices.Clip(xs)
	ys[0][0] = 1
}

//pact:never write(p), store(p)
func q04(p []byte) {
	xs := [][]byte{p}
	for _, row := range [][][]byte{xs} {
		row[0][0] = 1
	}
}

//pact:never write(p), store(p)
func q05(p []byte) {
	xs := [][]byte{p}
	var a any = xs
	a.([][]byte)[0][0] = 1
}

//pact:never write(p), store(p)
func q06(p []byte) {
	xs := [][]byte{p}
	for _, q := range xs {
		q[0] = 1
	}
}

//pact:never write(p), store(p)
func q07(p []byte) {
	xs := [][]byte{p}
	q := xs[0]
	q[0] = 1
}

//pact:never write(p), store(p), return(p)
func q08(p []byte) [][]byte {
	xs := [][]byte{p}
	return id(xs)
}

//pact:never write(p), store(p), return(p)
func q09(p []byte) []byte {
	xs := [][]byte{p}
	return id(xs)[0]
}

// receiver forms

//pact:noescape s
//pact:never write(s)
func (s *sub) r01() int {
	b := &box{p: s}
	c := idb(b)
	c.p.y++
	return s.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) r02() int {
	ps := []*sub{s}
	qs := idbs(ps)
	qs[0].y++
	return s.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) r03() int {
	ps := []*sub{s}
	qs := slices.Clip(ps)
	qs[0].y++
	return s.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) r04() int {
	type subs []*sub
	ps := []*sub{s}
	qs := subs(ps)
	qs[0].y++
	return s.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) r05() int {
	ps := []*sub{s}
	for _, row := range [][]*sub{ps} {
		row[0].y++
	}
	return s.y
}

//pact:noescape s
//pact:never write(s)
func (s *sub) r06() int {
	ps := []*sub{s}
	var a any = ps
	a.([]*sub)[0].y++
	return s.y
}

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
	return s.mu.sub.r02()
}
