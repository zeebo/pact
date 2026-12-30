// More ways to keep the receiver, at a7d7642. Unannotated methods called
// under RLock on a field held by value: every r* must be reported.
package v58

import (
	"maps"
	"sync"
)

type sub struct{ n int }

type holder struct {
	m     map[*sub]bool
	items []*sub
	p     *sub
}

type Set[K comparable] struct{ m map[K]struct{} }

func (st Set[K]) Add(k K) { st.m[k] = struct{}{} }

var (
	pool   = make([]*sub, 4)
	reg    = map[*sub]bool{}
	regArr = map[[1]*sub]int{}
	counts = map[*sub]int{}
	regs   = []map[*sub]bool{{}}
	set    = Set[*sub]{m: map[*sub]struct{}{}}
	sm     sync.Map
	global *sub
	spare  *sub
	leaked any
	gh     holder
	ch     = make(chan bool, 1)
	regPtr = &reg
)

func (s *sub) e01() { _ = append(pool[:0], s) }
func (s *sub) e02() { panic(s) }
func (s *sub) e03() {
	select {
	case reg[s] = <-ch:
	default:
	}
}
func (s *sub) e04()          { (*regPtr)[s] = true }
func (s *sub) e05(h *holder) { h.m[s] = true }
func (s *sub) e06()          { regs[0][s] = true }
func (s *sub) e07() {
	for reg[s] = range ch {
	}
}
func (s *sub) e08() { counts[s] <<= 1 }
func (s *sub) e09() { regArr[[1]*sub{s}] = 1 }
func (s *sub) e10() { maps.Copy(reg, map[*sub]bool{s: true}) }
func (s *sub) e11() { maps.Insert(reg, maps.All(map[*sub]bool{s: true})) }
func (s *sub) e12() { sm.LoadOrStore(s, 1) }
func (s *sub) e13() { set.Add(s) }
func (s *sub) e14() {
	var leak *sub
	func() { leak = s }()
	global = leak
}
func (s *sub) e15()                      { global, spare = s, global }
func (s *sub) e16()                      { gh.p = s }
func (s *sub) e17(h *holder)             { h.items = append(h.items, s) }
func (s *sub) e18(yield func(*sub) bool) { yield(s) }
func (s *sub) e19()                      { defer func() { global = s }() }
func (s *sub) e20(h *holder)             { h.p = s }
func (s *sub) e21()                      { copy(pool[1:], []*sub{s}) }
func (s *sub) e22()                      { pool = append(pool[:1], s) }
func (s *sub) e23() {
	k := [1]*sub{s}
	regArr[k]++
}
func (s *sub) e24() {
	m := reg
	k := s
	m[k] = true
}

type Stats struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		sub sub
	}
}

func (s *Stats) r01() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e01() }
func (s *Stats) r02() {
	defer func() { leaked = recover() }()
	s.mu.RLock()
	defer s.mu.RUnlock()
	s.mu.sub.e02()
}
func (s *Stats) r03()                  { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e03() }
func (s *Stats) r04()                  { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e04() }
func (s *Stats) r05(h *holder)         { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e05(h) }
func (s *Stats) r06()                  { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e06() }
func (s *Stats) r07()                  { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e07() }
func (s *Stats) r08()                  { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e08() }
func (s *Stats) r09()                  { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e09() }
func (s *Stats) r10()                  { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e10() }
func (s *Stats) r11()                  { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e11() }
func (s *Stats) r12()                  { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e12() }
func (s *Stats) r13()                  { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e13() }
func (s *Stats) r14()                  { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e14() }
func (s *Stats) r15()                  { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e15() }
func (s *Stats) r16()                  { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e16() }
func (s *Stats) r17(h *holder)         { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e17(h) }
func (s *Stats) r18(y func(*sub) bool) { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e18(y) }
func (s *Stats) r19()                  { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e19() }
func (s *Stats) r20(h *holder)         { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e20(h) }
func (s *Stats) r21()                  { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e21() }
func (s *Stats) r22()                  { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e22() }
func (s *Stats) r23()                  { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e23() }
func (s *Stats) r24()                  { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e24() }
