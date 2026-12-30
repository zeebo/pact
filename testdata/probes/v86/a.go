// Pointers derived from confined values under the write lock.
package v86

import "sync"

type inner struct{ k int }

var kept *inner

func (i *inner) keep() { kept = i }

type sub struct {
	n   int
	in  inner
	arr [4]int
}

var global *sub

func (x *sub) bump() { x.n++ }
func (x *sub) leak() { global = x }

type Stats struct {
	//pact:guarded
	mu struct {
		sync.Mutex
		//pact:confined
		items []sub
		//pact:confined
		cur *sub
		//pact:confined
		ptrs []*sub
	}
}

func (s *Stats) b01() {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.mu.cur != nil {
		(*s.mu.cur).leak()
	}
}

func (s *Stats) b02() {
	s.mu.Lock()
	defer s.mu.Unlock()
	if len(s.mu.items) > 0 {
		s.mu.items[0:1][0].leak()
	}
}

func (s *Stats) b03() {
	s.mu.Lock()
	defer s.mu.Unlock()
	if len(s.mu.items) > 0 {
		s.mu.items[0].in.keep()
	}
}

func (s *Stats) b04() []int {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.mu.cur != nil {
		return s.mu.cur.arr[:]
	}
	return nil
}

func (s *Stats) b05() *int {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.mu.cur != nil {
		return &s.mu.cur.n
	}
	return nil
}

func (s *Stats) b06() {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.mu.cur != nil {
		s.mu.cur.in.keep()
	}
}

func (s *Stats) b07() func() {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.mu.cur != nil {
		return s.mu.cur.in.keep
	}
	return nil
}

func (s *Stats) b08() {
	s.mu.Lock()
	defer s.mu.Unlock()
	x := s.mu.items
	if len(x) > 0 {
		x[0].leak()
	}
}

func (s *Stats) b09() {
	s.mu.Lock()
	defer s.mu.Unlock()
	for i := range s.mu.items {
		it := &s.mu.items[i]
		it.leak()
	}
}

// what the slice holds is not confined
func (s *Stats) ok1() {
	s.mu.Lock()
	defer s.mu.Unlock()
	if len(s.mu.ptrs) > 0 {
		s.mu.ptrs[0].leak()
	}
}
