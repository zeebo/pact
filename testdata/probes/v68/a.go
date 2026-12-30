// Pointers into guarded or owned memory made without writing "&": method
// calls and method values with a pointer receiver on a field held by value.
// Every b* lets such a pointer outlive the access it was made under.
package v68

import "sync"

type inner struct{ k int }

func (i *inner) keep() { kept = i }

type sub struct {
	n   int
	in  inner
	arr [4]int
}

var (
	global *sub
	kept   *inner
	fn     func()
	ints   []int
)

func (x *sub) bump()             { x.n++ }
func (x *sub) get() int          { return x.n }
func (x *sub) leak()             { global = x }
func (x *sub) self() *sub        { return x }
func (x *sub) view() []int       { return x.arr[:] }
func (x *sub) np() *int          { return &x.n }
func (x *sub) later() func()     { return func() { x.n++ } }
func (x *sub) spawn()            { go func() { x.n++ }() }
func (x *sub) send(ch chan *sub) { ch <- x }

func run(f func())   { f() }
func store(f func()) { fn = f }

type Stats struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		sub sub
		arr [4]int
	}
}

type EStats struct {
	//pact:guarded
	mu struct {
		sync.Mutex
		sub
	}
}

//pact:owned
type state struct {
	sub sub
}

// ---- under the write lock ----

func (s *Stats) b01() { s.mu.Lock(); defer s.mu.Unlock(); s.mu.sub.leak() }

func (s *Stats) b02() *sub { s.mu.Lock(); defer s.mu.Unlock(); return s.mu.sub.self() }

func (s *Stats) b03() []int { s.mu.Lock(); defer s.mu.Unlock(); return s.mu.sub.view() }

func (s *Stats) b04() *int { s.mu.Lock(); defer s.mu.Unlock(); return s.mu.sub.np() }

func (s *Stats) b05() func() { s.mu.Lock(); defer s.mu.Unlock(); return s.mu.sub.later() }

func (s *Stats) b06() { s.mu.Lock(); defer s.mu.Unlock(); s.mu.sub.spawn() }

func (s *Stats) b07(ch chan *sub) { s.mu.Lock(); defer s.mu.Unlock(); s.mu.sub.send(ch) }

func (s *Stats) b08() func() { s.mu.Lock(); defer s.mu.Unlock(); return s.mu.sub.bump }

func (s *Stats) b09() { s.mu.Lock(); defer s.mu.Unlock(); fn = s.mu.sub.bump }

func (s *Stats) b10() { s.mu.Lock(); defer s.mu.Unlock(); store(s.mu.sub.bump) }

func (s *Stats) b11() {
	s.mu.Lock()
	go s.mu.sub.bump()
	s.mu.Unlock()
}

func (s *Stats) b12() {
	s.mu.Lock()
	defer s.mu.sub.bump() // runs after the Unlock below
	defer s.mu.Unlock()
}

func (s *Stats) b13() { s.mu.Lock(); defer s.mu.Unlock(); s.mu.sub.in.keep() }

func (s *Stats) b14() []int { s.mu.Lock(); defer s.mu.Unlock(); return s.mu.arr[:] }

func (s *Stats) b15() { s.mu.Lock(); defer s.mu.Unlock(); ints = s.mu.sub.arr[1:] }

func (s *EStats) b16() { s.mu.Lock(); defer s.mu.Unlock(); s.mu.leak() }

func (s *EStats) b17() func() { s.mu.Lock(); defer s.mu.Unlock(); return s.mu.bump }

// ---- under the read lock, with a method that only reads ----

func (s *Stats) b18() func() int { s.mu.RLock(); defer s.mu.RUnlock(); return s.mu.sub.get }

func (s *Stats) b19() {
	s.mu.RLock()
	g := s.mu.sub.get
	s.mu.RUnlock()
	_ = g()
}

// ---- an owned struct ----

//pact:writes st
func b20(st *state) { st.sub.leak() }

//pact:writes st
func b21(st *state) func() { return st.sub.bump }

//pact:reads st
func b22(st *state) func() int { return st.sub.get }

//pact:writes st
func b23(st *state) *sub { return st.sub.self() }

// ---- fine ----

func (s *Stats) ok1() { s.mu.Lock(); defer s.mu.Unlock(); s.mu.sub.bump() }

func (s *Stats) ok2() int { s.mu.RLock(); defer s.mu.RUnlock(); return s.mu.sub.get() }

func (s *Stats) ok3() { s.mu.Lock(); defer s.mu.Unlock(); run(s.mu.sub.bump) }

func (s *Stats) ok4() {
	s.mu.Lock()
	defer s.mu.Unlock()
	defer s.mu.sub.bump()
}

func (s *Stats) ok5() int {
	s.mu.Lock()
	defer s.mu.Unlock()
	v := s.mu.sub.view()
	return len(v)
}

//pact:writes st
func ok6(st *state) { st.sub.bump() }
