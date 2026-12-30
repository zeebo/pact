// Confined values handed to deferred calls that run after the unlock.
package v85

import "sync"

type item struct{ n int }

func peek(p *item) int { return p.n }

func poke(p *item) { p.n++ }

func sum(xs []int) (t int) {
	for _, x := range xs {
		t += x
	}
	return
}

func zero(xs []int) {
	for i := range xs {
		xs[i] = 0
	}
}

func size(m map[string]int) int { return len(m) }

func (p *item) get() int { return p.n }
func (p *item) inc()     { p.n++ }

type Store struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		//pact:confined
		cur *item
		//pact:confined
		xs []int
		//pact:confined
		m map[string]int
	}
}

func (s *Store) d01() {
	s.mu.RLock()
	defer peek(s.mu.cur) // runs after the RUnlock
	defer s.mu.RUnlock()
}

func (s *Store) d02() {
	s.mu.Lock()
	defer poke(s.mu.cur)
	defer s.mu.Unlock()
}

func (s *Store) d03() {
	s.mu.RLock()
	defer sum(s.mu.xs)
	defer s.mu.RUnlock()
}

func (s *Store) d04() {
	s.mu.Lock()
	defer zero(s.mu.xs)
	defer s.mu.Unlock()
}

func (s *Store) d05() {
	s.mu.RLock()
	defer size(s.mu.m)
	defer s.mu.RUnlock()
}

func (s *Store) d06() {
	s.mu.RLock()
	defer s.mu.cur.get()
	defer s.mu.RUnlock()
}

func (s *Store) d07() {
	s.mu.Lock()
	defer s.mu.cur.inc()
	defer s.mu.Unlock()
}

func (s *Store) d08() {
	s.mu.RLock()
	go peek(s.mu.cur)
	s.mu.RUnlock()
}

func (s *Store) d09() {
	s.mu.Lock()
	defer s.mu.Unlock()
	go zero(s.mu.xs)
}

func (s *Store) d10() {
	s.mu.Lock()
	defer clear(s.mu.m)
	defer s.mu.Unlock()
}

func (s *Store) d11() {
	s.mu.Lock()
	defer delete(s.mu.m, "k")
	defer s.mu.Unlock()
}

func (s *Store) d12() {
	s.mu.Lock()
	xs := s.mu.xs
	defer func() { zero(xs) }()
	defer s.mu.Unlock()
}

// fine: registered after the unlock, so they run first
func (s *Store) ok1() {
	s.mu.RLock()
	defer s.mu.RUnlock()
	defer peek(s.mu.cur)
}

func (s *Store) ok2() {
	s.mu.Lock()
	defer s.mu.Unlock()
	defer zero(s.mu.xs)
}
