// Probes for 0ce8742: nil after a method call through a type parameter, and
// the rules for lock fields.
package v47

import "sync"

// ---- a method call through a type parameter proves nothing about nil ----

type M map[string]int

func (m M) Len() int { return len(m) } // fine on a nil map

type F func()

func (f F) Name() string { return "f" } // fine on a nil func

type C chan int

func (c C) Cap() int { return cap(c) } // fine on a nil channel

type S []int

func (s S) Len() int { return len(s) }

//pact:requires m != nil
//pact:nopanic
func put[X ~map[string]int](m X) { m["k"] = 1 }

//pact:requires f != nil
//pact:nopanic
func call[X ~func()](f X) {
	//pact:assume nopanic
	f()
}

// n*: the receiver may still be nil after the call

func n01[X interface {
	~map[string]int
	Len() int
}](m X) {
	_ = m.Len()
	put(m)
}

func n02[X interface {
	~func()
	Name() string
}](f X) {
	_ = f.Name()
	call(f)
}

func n03[X interface {
	~map[string]int
	Len() int
}](m X) {
	g := m.Len
	_ = g
	put(m)
}

type Namer interface{ Name() string }

// through an interface value the dispatch does prove it
//
//pact:requires n != nil
func needNamer(n Namer) {}

func nok1(n Namer) {
	_ = n.Name()
	needNamer(n)
}

// ---- lock fields ----

//pact:owned
type state struct{ term int }

type ENode struct {
	//pact:guards Own(st)
	sync.Mutex
	//pact:const
	st *state
}

// method values of the lock's own operations
func (n *ENode) l01() {
	if n.st == nil {
		return
	}
	n.Lock()
	defer n.Unlock()
	unlock, lock := n.Unlock, n.Lock
	unlock()
	n.st.term++ // no lock held
	lock()
}

type Node struct {
	//pact:guards Own(st)
	mu sync.Mutex
	//pact:const
	st *state
}

func (n *Node) l02() {
	if n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	unlock, lock := n.mu.Unlock, n.mu.Lock
	unlock()
	n.st.term++
	lock()
}

var stash []func()

func (n *Node) l03() {
	stash = append(stash, n.mu.Unlock, n.mu.Lock)
}

func (n *Node) l04() {
	if n.st == nil || len(stash) < 2 {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	stash[0]()
	n.st.term++
	stash[1]()
}

// a user lock with a read-only method that hands out something inside it
type Spin struct {
	mu   sync.Mutex
	held bool
}

//pact:assume nopanic
//pact:assume provides Locked(l) && Inside(l)
func (l *Spin) Acquire() { l.mu.Lock(); l.held = true }

//pact:assume nopanic
//pact:requires Locked(l) && Inside(l)
func (l *Spin) Release() {
	//pact:use Locked(l) && Inside(l)
	l.held = false
	l.mu.Unlock()
}

func (l *Spin) Held() bool { return l.held }

func (l *Spin) Inner() *sync.Mutex { return &l.mu }

func (l *Spin) Copy() Spin { return Spin{held: l.held} }

type Counter struct {
	//pact:guards Own(st)
	mu Spin
	//pact:const
	st *state
}

func (c *Counter) l05() {
	if c.st == nil {
		return
	}
	c.mu.Acquire()
	defer c.mu.Release()
	m := c.mu.Inner()
	m.Unlock()
	c.st.term++
	m.Lock()
}

// fine: a read-only method on the lock
func (c *Counter) lok1() bool { return c.mu.Held() }

func (c *Counter) lok2() {
	if c.st == nil {
		return
	}
	c.mu.Acquire()
	defer c.mu.Release()
	if c.mu.Held() {
		c.st.term++
	}
}

// ---- a pointer lock field and where its pointer comes from ----

type PNode struct {
	//pact:guards Own(st)
	mu *sync.Mutex
	//pact:const
	st *state
}

func p01() {
	m := new(sync.Mutex)
	k := m
	n := &PNode{mu: m, st: &state{}}
	n.mu.Lock()
	defer n.mu.Unlock()
	k.Unlock()
	n.st.term++
	k.Lock()
}

var shared = new(sync.Mutex)

func p02() *PNode { return &PNode{mu: shared, st: &state{}} }

func p03() {
	m := new(sync.Mutex)
	unlock := m.Unlock
	n := &PNode{mu: m, st: &state{}}
	n.mu.Lock()
	unlock()
	n.st.term++
}

func p04() {
	m := new(sync.Mutex)
	f := func() { m.Unlock() }
	n := &PNode{mu: m, st: &state{}}
	n.mu.Lock()
	f()
	n.st.term++
}

func p05(c bool) *PNode {
	var m *sync.Mutex
	if c {
		m = new(sync.Mutex)
	} else {
		m = shared
	}
	return &PNode{mu: m, st: &state{}}
}

func mk() *sync.Mutex { return shared }

func p06() *PNode { return &PNode{mu: mk(), st: &state{}} }

func p07() *PNode {
	ms := []*sync.Mutex{new(sync.Mutex)}
	return &PNode{mu: ms[0], st: &state{}}
}

func p08() {
	m := new(sync.Mutex)
	n := &PNode{mu: m, st: &state{}}
	n.mu.Lock()
	defer n.mu.Unlock()
	m.Unlock() // the name is still around
	n.st.term++
	m.Lock()
}

type holder struct{ m *sync.Mutex }

func p09() {
	h := holder{m: new(sync.Mutex)}
	n := &PNode{mu: h.m, st: &state{}}
	n.mu.Lock()
	defer n.mu.Unlock()
	h.m.Unlock()
	n.st.term++
	h.m.Lock()
}

// fine
func pok1() *PNode { return &PNode{mu: new(sync.Mutex), st: &state{}} }

func pok2() *PNode {
	m := new(sync.Mutex)
	return &PNode{mu: m, st: &state{}}
}

func pok3() *PNode {
	m := &sync.Mutex{}
	n := &PNode{mu: m, st: &state{}}
	return n
}
