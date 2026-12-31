package v01

import (
	"bytes"
	"strings"
	"sync"
	"sync/atomic"
)

// Variants of finding 1: every w* function writes with read access only.

type sub struct{ y int }

func (s *sub) bump()    { s.y++ }
func (s *sub) get() int { return s.y }
func (s sub) val() int  { return s.y }

type Stats struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		hist  [4]int
		grid  [2][2]int
		items [2]struct{ x int }
		subs  [2]sub
		buf   bytes.Buffer
		sb    strings.Builder
		sub   sub
		psub  *sub
		n     atomic.Int64
		nest  struct {
			arr [2]int
			s   sub
		}
		fns [1]func()
	}
}

func (s *Stats) w01() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.grid[0][1] = 1 }
func (s *Stats) w02() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.items[1].x = 7 }
func (s *Stats) w03() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.items[1].x++ }
func (s *Stats) w04() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.subs[0].bump() }
func (s *Stats) w05() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.nest.arr[1] = 2 }
func (s *Stats) w06() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.nest.s.bump() }
func (s *Stats) w07() {
	s.mu.RLock()
	defer s.mu.RUnlock()
	s.mu.hist[0], s.mu.hist[1] = s.mu.hist[1], s.mu.hist[0]
}
func (s *Stats) w08() { s.mu.RLock(); defer s.mu.RUnlock(); f := s.mu.sub.bump; f() }
func (s *Stats) w09() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sb.WriteString("x") }
func (s *Stats) w10() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.n.Add(1) }
func (s *Stats) w11() {
	s.mu.RLock()
	defer s.mu.RUnlock()
	for i := range s.mu.hist {
		s.mu.hist[i] = 0
	}
}
func (s *Stats) w12(ch chan int) { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.hist[2] = <-ch }
func (s *Stats) w13(ch chan int) {
	s.mu.RLock()
	defer s.mu.RUnlock()
	select {
	case s.mu.hist[3] = <-ch:
	default:
	}
}
func (s *Stats) w14() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.hist[0] |= 1 }
func (s *Stats) w15() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.fns[0] = nil }
func (s *Stats) w16() { s.mu.RLock(); defer s.mu.RUnlock(); (&s.mu.sub).bump() }
func (s *Stats) w17() { s.mu.RLock(); defer s.mu.RUnlock(); defer s.mu.sub.bump() }
func (s *Stats) w18() { s.mu.RLock(); defer s.mu.RUnlock(); go s.mu.sub.bump() }
func (s *Stats) w19() { s.mu.RLock(); defer s.mu.RUnlock(); (*sub).bump(&s.mu.sub) }
func (s *Stats) w20() { s.mu.RLock(); defer s.mu.RUnlock(); clear(s.mu.hist[:]) }
func (s *Stats) w21() {
	s.mu.RLock()
	defer s.mu.RUnlock()
	func() { s.mu.hist[0] = 9 }()
}
func (s *Stats) w22() {
	s.mu.RLock()
	defer s.mu.RUnlock()
	var m map[string]int
	m["k"], s.mu.hist[0] = 1, 2
}
func (s *Stats) w23() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.items[0] = struct{ x int }{1} }
func (s *Stats) w24() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.subs[1] = sub{} }
func (s *Stats) w25() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.nest.s = sub{} }

// r* functions only read: these should pass under the read lock.

func (s *Stats) r01() int {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return s.mu.hist[0] + s.mu.grid[1][1] + s.mu.items[0].x
}
func (s *Stats) r02() int {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return s.mu.sub.val() + s.mu.subs[1].val()
}
func (s *Stats) r03() int    { s.mu.RLock(); defer s.mu.RUnlock(); return s.mu.buf.Len() }
func (s *Stats) r04() string { s.mu.RLock(); defer s.mu.RUnlock(); return s.mu.buf.String() }
func (s *Stats) r05() int64  { s.mu.RLock(); defer s.mu.RUnlock(); return s.mu.n.Load() }
func (s *Stats) r06() int    { s.mu.RLock(); defer s.mu.RUnlock(); return s.mu.sub.get() }
func (s *Stats) r07() int    { s.mu.RLock(); defer s.mu.RUnlock(); return s.mu.sb.Len() }
func (s *Stats) r08() int {
	s.mu.RLock()
	defer s.mu.RUnlock()
	t := 0
	for _, v := range s.mu.hist {
		t += v
	}
	return t
}
