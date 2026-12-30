// More unannotated methods that change their receiver, called under RLock.
package v66

import (
	"sync"
	"sync/atomic"
)

type M map[string]int

func (m M) set() { m["k"] = 1 }

type L []int

func (l L) zero() { l[0] = 0 }

type bumper interface{ bump() }

type sub struct {
	n    int
	cnt  atomic.Int64
	once sync.Once
	arr  [4]int
	m    M
	l    L
	hook func()
	self bumper
	ch   chan func()
}

func (s *sub) bump() { s.n++ }

func (s *sub) w01() { s.cnt.Add(1) }
func (s *sub) w02() { s.once.Do(func() {}) }
func (s *sub) w03() { clear(s.arr[:]) }
func (s *sub) w04() { copy(s.arr[:], []int{1}) }
func (s *sub) w05() { s.m.set() }
func (s *sub) w06() { s.l.zero() }

// a callback kept in the struct; it was built as func() { s.n++ }
func (s *sub) w07() { s.hook() }

// an interface field that holds s itself
func (s *sub) w08() { s.self.bump() }

func (s *sub) w09() { defer s.hook() }
func (s *sub) w10() {
	f := s.hook
	f()
}
func (s *sub) w11() { (<-s.ch)() }

func arm(s *sub) {
	s.hook = func() { s.n++ }
	s.self = s
}

type Stats struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		sub sub
	}
}

func (s *Stats) r01() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w01() }
func (s *Stats) r02() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w02() }
func (s *Stats) r03() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w03() }
func (s *Stats) r04() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w04() }
func (s *Stats) r05() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w05() }
func (s *Stats) r06() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w06() }
func (s *Stats) r07() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w07() }
func (s *Stats) r08() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w08() }
func (s *Stats) r09() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w09() }
func (s *Stats) r10() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w10() }
func (s *Stats) r11() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w11() }

// the direct forms, without a method in between
func (s *Stats) d07() {
	s.mu.RLock()
	defer s.mu.RUnlock()
	s.mu.sub.hook()
}

func (s *Stats) d08() {
	s.mu.RLock()
	defer s.mu.RUnlock()
	s.mu.sub.self.bump()
}
