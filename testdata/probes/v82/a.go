// The read-lock versions of v81: elements of arrays and confined slices.
package v82

import "sync"

type sub struct{ n int }

var global *sub

func (x *sub) bump()    { x.n++ }
func (x *sub) leak()    { global = x }
func (x *sub) get() int { return x.n }

type Stats struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		sub  sub
		subs [4]sub
		//pact:confined
		items []sub
		//pact:confined
		cur *sub
	}
}

func (s *Stats) b01() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.subs[1].bump() }
func (s *Stats) b02() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.subs[1].leak() }
func (s *Stats) b03() {
	s.mu.RLock()
	defer s.mu.RUnlock()
	if len(s.mu.items) > 0 {
		s.mu.items[0].bump()
	}
}
func (s *Stats) b04() {
	s.mu.RLock()
	defer s.mu.RUnlock()
	if len(s.mu.items) > 0 {
		s.mu.items[0].leak()
	}
}
func (s *Stats) b05() {
	s.mu.RLock()
	defer s.mu.RUnlock()
	if s.mu.cur != nil {
		s.mu.cur.bump()
	}
}
func (s *Stats) b06() func() int {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return s.mu.subs[1].get
}
func (s *Stats) b07() func() int {
	s.mu.RLock()
	defer s.mu.RUnlock()
	if len(s.mu.items) > 0 {
		return s.mu.items[0].get
	}
	return nil
}
func (s *Stats) b08() {
	s.mu.RLock()
	defer s.mu.RUnlock()
	for i := range s.mu.subs {
		s.mu.subs[i].bump()
	}
}
func (s *Stats) b09() {
	s.mu.RLock()
	go s.mu.sub.get()
	s.mu.RUnlock()
}
func (s *Stats) b10() {
	s.mu.RLock()
	defer s.mu.sub.get() // runs after the RUnlock below
	defer s.mu.RUnlock()
}

// fine
func (s *Stats) ok1() int { s.mu.RLock(); defer s.mu.RUnlock(); return s.mu.subs[1].get() }
func (s *Stats) ok2() int {
	s.mu.RLock()
	defer s.mu.RUnlock()
	if len(s.mu.items) > 0 {
		return s.mu.items[0].get()
	}
	return 0
}
func (s *Stats) ok3() int {
	s.mu.RLock()
	defer s.mu.RUnlock()
	if s.mu.cur != nil {
		return s.mu.cur.get()
	}
	return 0
}
