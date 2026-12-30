// Function values kept inside guarded memory, and receivers that escape under
// the write lock. Every b* ends with guarded memory written without its lock.
package v67

import "sync"

type sub struct {
	n    int
	hook func()
	self interface{ bump() }
}

func (x *sub) bump() { x.n++ }

func (x *sub) armSelf() { x.hook = func() { x.n++ } }

func (x *sub) setSelf() { x.self = x }

func (x *sub) getHook() func() { return func() { x.n++ } }

func (x *sub) bumper() func() { return x.bump }

var global *sub

func (x *sub) leak() { global = x }

func arm(x *sub) { x.hook = func() { x.n++ } }

type Stats struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		sub sub
	}
}

// ---- how the callback gets in ----

func b01() *Stats {
	s := &Stats{}
	s.mu.sub.hook = func() { s.mu.sub.n++ }
	return s
}

func b02() *Stats {
	s := &Stats{}
	arm(&s.mu.sub)
	return s
}

func b03() *Stats {
	s := &Stats{}
	s.mu.sub.armSelf()
	return s
}

func (s *Stats) b04() {
	s.mu.Lock()
	defer s.mu.Unlock()
	arm(&s.mu.sub)
}

func (s *Stats) b05() {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.mu.sub.armSelf()
}

func (s *Stats) b06() {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.mu.sub.setSelf()
}

func (s *Stats) b07() {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.mu.sub.leak()
}

func (s *Stats) b08() func() {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.mu.sub.getHook()
}

func (s *Stats) b09() func() {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.mu.sub.bumper()
}

func (s *Stats) b10() func() {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.mu.sub.bump
}

func (s *Stats) b11() {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.mu.sub.hook = s.mu.sub.bump
}

func (s *Stats) b12() {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.mu.sub.hook = func() { s.mu.sub.n++ }
}

func (s *Stats) b13() {
	s.mu.Lock()
	defer s.mu.Unlock()
	p := &s.mu.sub
	s.mu.sub.hook = func() { p.n++ }
}

func (s *Stats) b14() {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.mu.sub.self = &s.mu.sub
}

// ---- how it gets called ----

func (s *Stats) c01() {
	s.mu.RLock()
	defer s.mu.RUnlock()
	s.mu.sub.hook()
}

func (s *Stats) c02() {
	s.mu.RLock()
	h := s.mu.sub.hook
	s.mu.RUnlock()
	h()
}

func (s *Stats) c03() {
	s.mu.RLock()
	b := s.mu.sub.self
	s.mu.RUnlock()
	b.bump()
}

// fine
func (s *Stats) ok1() {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.mu.sub.bump()
}

func (s *Stats) ok2() int {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return s.mu.sub.n
}
