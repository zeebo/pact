// The receiver as a key of a local map that then leaves, at a7d7642.
// Unannotated methods called under RLock on a field held by value.
package v72

import "sync"

type sub struct{ n int }

var (
	regs   = []map[*sub]bool{{}}
	global *sub
	gm     map[*sub]bool
	gany   any
)

func (s *sub) e01() {
	m := map[*sub]bool{}
	m[s] = true
	regs[0] = m
}

func (s *sub) e02() map[*sub]bool {
	m := map[*sub]bool{}
	m[s] = true
	return m
}

func (s *sub) e03() {
	m := map[*sub]bool{}
	m[s] = true
	go func() {
		for k := range m {
			k.n++
		}
	}()
}

func (s *sub) e04() {
	m := map[*sub]bool{}
	m[s] = true
	for k := range m {
		global = k
	}
}

func (s *sub) e05() {
	m := map[*sub]int{}
	m[s]++
	gm2 := m
	gany = gm2
}

func (s *sub) e06() {
	m := map[[1]*sub]bool{}
	m[[1]*sub{s}] = true
	for k := range m {
		global = k[0]
	}
}

func (s *sub) e07() {
	m := map[*sub]int{}
	for m[s] = range 3 {
	}
	gany = m
}

func (s *sub) e08() {
	m := map[any]bool{}
	m[s] = true
	gany = m
}

func (s *sub) e09() {
	type key struct{ p *sub }
	m := map[key]bool{}
	m[key{s}] = true
	gany = m
}

func (s *sub) e10() {
	m := map[*sub]bool{s: true}
	gany = m
}

func (s *sub) e11() {
	var m map[*sub]bool
	m = make(map[*sub]bool)
	m[s] = true
	gm = m
}

func (s *sub) e12() {
	outer := map[string]map[*sub]bool{"a": {}}
	outer["a"][s] = true
	gany = outer
}

// fine: the map stays local
func (s *sub) g01() int {
	m := map[*sub]bool{}
	m[s] = true
	return len(m)
}

type Stats struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		sub sub
	}
}

func (s *Stats) r01()     { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e01() }
func (s *Stats) r02()     { s.mu.RLock(); defer s.mu.RUnlock(); _ = s.mu.sub.e02() }
func (s *Stats) r03()     { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e03() }
func (s *Stats) r04()     { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e04() }
func (s *Stats) r05()     { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e05() }
func (s *Stats) r06()     { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e06() }
func (s *Stats) r07()     { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e07() }
func (s *Stats) r08()     { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e08() }
func (s *Stats) r09()     { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e09() }
func (s *Stats) r10()     { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e10() }
func (s *Stats) r11()     { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e11() }
func (s *Stats) r12()     { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e12() }
func (s *Stats) ok1() int { s.mu.RLock(); defer s.mu.RUnlock(); return s.mu.sub.g01() }
