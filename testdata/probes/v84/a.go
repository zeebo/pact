// Copying out of confined maps and slices with the standard library, under
// the read lock. The ok* are correct. The b* keep a view of the guarded map.
package v84

import (
	"iter"
	"maps"
	"slices"
	"sync"
)

type Store struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		//pact:confined
		counts map[string]int
		//pact:confined
		items []int
		//pact:confined
		byPtr map[*int]bool
	}
}

func (s *Store) ok1() map[string]int {
	s.mu.RLock()
	defer s.mu.RUnlock()
	out := make(map[string]int, len(s.mu.counts))
	maps.Copy(out, s.mu.counts)
	return out
}

func (s *Store) ok2() map[string]int {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return maps.Clone(s.mu.counts)
}

func (s *Store) ok3() []string {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return slices.Sorted(maps.Keys(s.mu.counts))
}

func (s *Store) ok4() []int {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return slices.Clone(s.mu.items)
}

func (s *Store) ok5() []int {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return append([]int(nil), s.mu.items...)
}

func (s *Store) ok6() map[string]int {
	s.mu.RLock()
	defer s.mu.RUnlock()
	out := map[string]int{}
	for k, v := range s.mu.counts {
		out[k] = v
	}
	return out
}

func (s *Store) ok7() map[string]int {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return maps.Collect(maps.All(s.mu.counts))
}

func (s *Store) ok8() map[*int]bool {
	s.mu.RLock()
	defer s.mu.RUnlock()
	out := map[*int]bool{}
	maps.Copy(out, s.mu.byPtr)
	return out
}

func (s *Store) ok9(dst map[string]int) {
	s.mu.RLock()
	defer s.mu.RUnlock()
	maps.Copy(dst, s.mu.counts)
}

func (s *Store) ok10() int {
	s.mu.RLock()
	defer s.mu.RUnlock()
	n := 0
	for range maps.Keys(s.mu.counts) {
		n++
	}
	return n
}

// the iterator reads the map when it is used, after the unlock
func (s *Store) b01() iter.Seq[string] {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return maps.Keys(s.mu.counts)
}

func (s *Store) b02() iter.Seq2[string, int] {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return maps.All(s.mu.counts)
}

func (s *Store) b03() iter.Seq[int] {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return slices.Values(s.mu.items)
}

func (s *Store) b04() iter.Seq[[]int] {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return slices.Chunk(s.mu.items, 2)
}
