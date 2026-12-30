// Deferred calls that run after the unlock, in the forms pact does model,
// next to the method-call form.
package v83

import "sync"

type sub struct{ n int }

func (x *sub) bump()    { x.n++ }
func (x *sub) get() int { return x.n }

func bumpIt(x *sub) { x.n++ }

type Stats struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		sub sub
	}
}

//pact:writes s.mu
func (s *Stats) bumpLocked() { s.mu.sub.n++ }

// a closure: runs after the Unlock
func (s *Stats) d01() {
	s.mu.Lock()
	defer func() { s.mu.sub.n++ }()
	defer s.mu.Unlock()
}

// a contracted helper: runs after the Unlock
func (s *Stats) d02() {
	s.mu.Lock()
	defer s.bumpLocked()
	defer s.mu.Unlock()
}

// a method on the field: runs after the Unlock
func (s *Stats) d03() {
	s.mu.Lock()
	defer s.mu.sub.bump()
	defer s.mu.Unlock()
}

// the same in a loop body
func (s *Stats) d04() {
	for range 2 {
		func() {
			s.mu.Lock()
			defer s.mu.sub.bump()
			defer s.mu.Unlock()
		}()
	}
}

// go: runs whenever
func (s *Stats) d05() {
	s.mu.Lock()
	defer s.mu.Unlock()
	go s.mu.sub.bump()
}

func (s *Stats) d06() {
	s.mu.Lock()
	defer s.mu.Unlock()
	go func() { s.mu.sub.n++ }()
}

func (s *Stats) d07() {
	s.mu.Lock()
	defer s.mu.Unlock()
	go s.bumpLocked()
}

// fine: registered after the Unlock, so it runs first
func (s *Stats) ok1() {
	s.mu.Lock()
	defer s.mu.Unlock()
	defer s.mu.sub.bump()
}

func (s *Stats) ok2() {
	s.mu.Lock()
	defer s.mu.Unlock()
	defer func() { s.mu.sub.n++ }()
}

func (s *Stats) ok3() {
	s.mu.Lock()
	defer s.mu.Unlock()
	defer s.bumpLocked()
}
