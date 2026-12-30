package v33

import "sync"

type Store struct {
	//pact:guarded
	mu struct {
		sync.Mutex
		//pact:confined
		items []int
	}
}

// aliases of a fresh allocation that is then stored in a confined field

func (s *Store) q01() {
	xs := make([]int, 4)
	ys := xs[:2]
	s.mu.Lock()
	s.mu.items = xs
	s.mu.Unlock()
	ys[0] = 1 // guarded memory, no lock
}

func (s *Store) q02() {
	xs := make([]int, 4)
	ys := xs
	s.mu.Lock()
	s.mu.items = xs
	s.mu.Unlock()
	ys[0] = 1
}

func (s *Store) q03() {
	xs := make([]int, 0, 4)
	ys := append(xs, 1)
	s.mu.Lock()
	s.mu.items = ys
	s.mu.Unlock()
	zs := append(xs, 2) // overwrites ys[0], which is now guarded
	_ = zs
}

func (s *Store) q04() {
	xs := make([]int, 4)
	p := &xs[0]
	s.mu.Lock()
	s.mu.items = xs
	s.mu.Unlock()
	*p = 1
}

func (s *Store) q05() []int {
	xs := make([]int, 4)
	ys := xs[1:]
	s.mu.Lock()
	s.mu.items = xs
	s.mu.Unlock()
	return ys // escapes untethered
}

func (s *Store) q06() {
	xs := make([]int, 4)
	f := func() { xs[0] = 1 }
	s.mu.Lock()
	s.mu.items = xs
	s.mu.Unlock()
	f()
}

func (s *Store) q07() {
	xs := make([]int, 4)
	s.mu.Lock()
	s.mu.items = xs
	s.mu.Unlock()
	xs[0] = 1 // the stored name itself
}

// fine
func (s *Store) ok01() {
	xs := make([]int, 0, 4)
	xs = append(xs, 1, 2)
	s.mu.Lock()
	s.mu.items = xs
	s.mu.Unlock()
}

func (s *Store) ok02(v int) {
	s.mu.Lock()
	s.mu.items = append(s.mu.items, v)
	s.mu.Unlock()
}
