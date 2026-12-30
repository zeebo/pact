// Map keys in the other escape checks, at a7d7642. Every b* lets guarded
// memory out of its guard.
package v65

import "sync"

type item struct{ n int }

type Store struct {
	//pact:guarded
	mu struct {
		sync.Mutex
		//pact:confined
		items []item
		//pact:confined
		cur *item
		//pact:confined
		byName map[string]*item
	}
}

type key struct{ p *item }

var (
	seen    = map[*item]bool{}
	seenKey = map[key]int{}
	seenAny = map[any]bool{}
	last    *item
)

func (s *Store) b01() {
	s.mu.Lock()
	defer s.mu.Unlock()
	seen[s.mu.cur] = true
}

func (s *Store) b02() {
	s.mu.Lock()
	defer s.mu.Unlock()
	if len(s.mu.items) > 0 {
		seen[&s.mu.items[0]] = true
	}
}

func (s *Store) b03() {
	s.mu.Lock()
	defer s.mu.Unlock()
	p := s.mu.byName["a"]
	seenKey[key{p}]++
}

func (s *Store) b04() {
	s.mu.Lock()
	defer s.mu.Unlock()
	seenAny[s.mu.cur] = true
}

func (s *Store) b05() map[*item]bool {
	s.mu.Lock()
	defer s.mu.Unlock()
	out := map[*item]bool{}
	out[s.mu.cur] = true
	return out
}

func (s *Store) b06() {
	s.mu.Lock()
	defer s.mu.Unlock()
	m := map[*item]bool{}
	m[s.mu.cur] = true
	for k := range m {
		last = k
	}
}

func (s *Store) b07() {
	s.mu.Lock()
	defer s.mu.Unlock()
	last = s.mu.cur // for comparison: a plain store
}

func (s *Store) b08() map[*item]bool {
	s.mu.Lock()
	defer s.mu.Unlock()
	return map[*item]bool{s.mu.cur: true}
}

func (s *Store) b09() {
	s.mu.Lock()
	defer s.mu.Unlock()
	go func(m map[*item]bool) {
		for k := range m {
			k.n++
		}
	}(map[*item]bool{s.mu.cur: true})
}

// fine
func (s *Store) ok1() int {
	s.mu.Lock()
	defer s.mu.Unlock()
	local := map[*item]int{}
	local[s.mu.cur]++
	return len(local)
}

func (s *Store) ok2() bool {
	s.mu.Lock()
	defer s.mu.Unlock()
	return seen[s.mu.cur] // a lookup
}

var (
	counts  = map[*item]int{}
	lists   = map[*item][]int{}
	seenArr = map[[1]*item]bool{}
	held    = map[string]key{}
	heldArr [1]key
	lastKey key
)

func (s *Store) c01() {
	s.mu.Lock()
	defer s.mu.Unlock()
	counts[s.mu.cur]++
}

func (s *Store) c02() {
	s.mu.Lock()
	defer s.mu.Unlock()
	counts[s.mu.cur] += 2
}

func (s *Store) c03() {
	s.mu.Lock()
	defer s.mu.Unlock()
	seenKey[key{s.mu.cur}] = 1
}

func (s *Store) c04() {
	s.mu.Lock()
	defer s.mu.Unlock()
	seenArr[[1]*item{s.mu.cur}] = true
}

func (s *Store) c05() {
	s.mu.Lock()
	defer s.mu.Unlock()
	lists[s.mu.cur] = append(lists[s.mu.cur], 1)
}

func (s *Store) c06() {
	s.mu.Lock()
	defer s.mu.Unlock()
	k := key{s.mu.cur}
	seenKey[k] = 1
}

// the pointer inside a struct value, stored as a value
func (s *Store) c07() {
	s.mu.Lock()
	defer s.mu.Unlock()
	held["a"] = key{s.mu.cur}
}

func (s *Store) c08() {
	s.mu.Lock()
	defer s.mu.Unlock()
	lastKey = key{s.mu.cur}
}

func (s *Store) c09() {
	s.mu.Lock()
	defer s.mu.Unlock()
	heldArr[0].p = s.mu.cur
}

func (s *Store) c10() key {
	s.mu.Lock()
	defer s.mu.Unlock()
	return key{s.mu.cur}
}

func (s *Store) c11() {
	s.mu.Lock()
	defer s.mu.Unlock()
	for counts[s.mu.cur] = range 3 {
	}
}
