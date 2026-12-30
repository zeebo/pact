// More implicit pointers into guarded memory under the write lock: array
// elements, confined slices and pointers, embedded values.
package v81

import "sync"

type sub struct{ n int }

var global *sub

func (x *sub) bump() { x.n++ }
func (x *sub) leak() { global = x }

type Stats struct {
	//pact:guarded
	mu struct {
		sync.Mutex
		subs [4]sub
		//pact:confined
		items []sub
		//pact:confined
		cur *sub
		//pact:confined
		byName map[string]*sub
		plain  []sub
	}
}

func (s *Stats) b01() { s.mu.Lock(); defer s.mu.Unlock(); s.mu.subs[1].leak() }

func (s *Stats) b02() func() { s.mu.Lock(); defer s.mu.Unlock(); return s.mu.subs[1].bump }

func (s *Stats) b03() {
	s.mu.Lock()
	defer s.mu.Unlock()
	if len(s.mu.items) > 0 {
		s.mu.items[0].leak()
	}
}

func (s *Stats) b04() func() {
	s.mu.Lock()
	defer s.mu.Unlock()
	if len(s.mu.items) > 0 {
		return s.mu.items[0].bump
	}
	return nil
}

func (s *Stats) b05() {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.mu.cur != nil {
		s.mu.cur.leak()
	}
}

func (s *Stats) b06() func() {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.mu.cur != nil {
		return s.mu.cur.bump
	}
	return nil
}

func (s *Stats) b07() {
	s.mu.Lock()
	defer s.mu.Unlock()
	for i := range s.mu.subs {
		s.mu.subs[i].leak()
	}
}

func (s *Stats) b08() {
	s.mu.Lock()
	defer s.mu.Unlock()
	for i := range s.mu.items {
		s.mu.items[i].leak()
	}
}

func (s *Stats) b09() {
	s.mu.Lock()
	defer s.mu.Unlock()
	if p := s.mu.byName["a"]; p != nil {
		p.leak() // the map is confined, what it holds is not
	}
}

// fine
func (s *Stats) ok1() { s.mu.Lock(); defer s.mu.Unlock(); s.mu.subs[1].bump() }

func (s *Stats) ok2() {
	s.mu.Lock()
	defer s.mu.Unlock()
	for i := range s.mu.items {
		s.mu.items[i].bump()
	}
}

func (s *Stats) ok3() {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.mu.cur != nil {
		s.mu.cur.bump()
	}
}
