// What "shallowly confined" leaves out: pointers held as elements.
package v89

import "sync"

type item struct{ n int }

var last *item

type Store struct {
	//pact:guarded
	mu struct {
		sync.Mutex
		//pact:confined
		byName map[string]*item
		//pact:confined
		ptrs []*item
		//pact:confined
		vals []item
	}
}

func (s *Store) e01() {
	s.mu.Lock()
	defer s.mu.Unlock()
	last = s.mu.byName["a"]
}

func (s *Store) e02() *item {
	s.mu.Lock()
	defer s.mu.Unlock()
	if len(s.mu.ptrs) > 0 {
		return s.mu.ptrs[0]
	}
	return nil
}

func (s *Store) e03() *item {
	s.mu.Lock()
	defer s.mu.Unlock()
	if len(s.mu.vals) > 0 {
		return &s.mu.vals[0]
	}
	return nil
}
