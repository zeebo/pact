// More forms of keeping the receiver. Unannotated methods called under RLock:
// every r* must be reported.
package v45

import (
	"maps"
	"sync"
)

type sub struct{ n int }

func (s *sub) bump() { s.n++ }

var (
	reg      = map[*sub]bool{}
	counts   = map[*sub]int{}
	lists    = map[*sub][]int{}
	nested   = map[string]map[*sub]int{"a": {}}
	byVal    = map[string]*sub{}
	arr      [2]*sub
	chanKeys = map[chan *sub]bool{}
)

func put[K comparable, V any](m map[K]V, k K, v V) { m[k] = v }

func (s *sub) e01() { counts[s]++ }
func (s *sub) e02() { counts[s] += 2 }
func (s *sub) e03() { lists[s] = append(lists[s], 1) }
func (s *sub) e04() { nested["a"][s] = 1 }
func (s *sub) e05() { put(reg, s, true) }
func (s *sub) e06() { maps.Copy(reg, map[*sub]bool{s: true}) }
func (s *sub) e07() map[*sub]bool {
	m := map[*sub]bool{}
	m[s] = true
	return m
}
func (s *sub) e08() { byVal["k"] = s }
func (s *sub) e09() { arr[1] = s }
func (s *sub) e10() {
	m := map[*sub]bool{}
	m[s] = true
	maps.Copy(reg, m)
}
func (s *sub) e11() {
	m := reg
	m[s] = true
}
func (s *sub) e12() {
	ch := make(chan *sub, 1)
	chanKeys[ch] = true
	ch <- s
}
func (s *sub) e13() {
	var ok bool
	reg[s], ok = true, false
	_ = ok
}
func (s *sub) e14() {
	type pair struct{ a, b *sub }
	m := map[pair]bool{}
	m[pair{a: s}] = true
	for k := range m {
		arr[0] = k.a
	}
}
func (s *sub) e15() (out map[*sub]bool) {
	out = map[*sub]bool{}
	out[s] = true
	return
}
func (s *sub) e16()        { go s.bump() }
func (s *sub) e17()        { go func(p *sub) { p.n++ }(s) }
func (s *sub) e18() func() { return s.bump }
func (s *sub) e19() (out *sub) {
	out = s
	return
}
func (s *sub) e20() any { return s }

type Stats struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		sub sub
	}
}

func (s *Stats) r01() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e01() }
func (s *Stats) r02() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e02() }
func (s *Stats) r03() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e03() }
func (s *Stats) r04() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e04() }
func (s *Stats) r05() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e05() }
func (s *Stats) r06() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e06() }
func (s *Stats) r07() { s.mu.RLock(); defer s.mu.RUnlock(); _ = s.mu.sub.e07() }
func (s *Stats) r08() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e08() }
func (s *Stats) r09() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e09() }
func (s *Stats) r10() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e10() }
func (s *Stats) r11() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e11() }
func (s *Stats) r12() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e12() }
func (s *Stats) r13() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e13() }
func (s *Stats) r14() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e14() }
func (s *Stats) r15() { s.mu.RLock(); defer s.mu.RUnlock(); _ = s.mu.sub.e15() }
func (s *Stats) r16() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e16() }
func (s *Stats) r17() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e17() }
func (s *Stats) r18() { s.mu.RLock(); defer s.mu.RUnlock(); _ = s.mu.sub.e18() }
func (s *Stats) r19() { s.mu.RLock(); defer s.mu.RUnlock(); _ = s.mu.sub.e19() }
func (s *Stats) r20() { s.mu.RLock(); defer s.mu.RUnlock(); _ = s.mu.sub.e20() }
