package v02

import "sync"

//pact:owned
type state struct{ term int }

// ---- a user-defined lock with a method that hands out an alias ----

type Spin struct{ held bool }

//pact:assume nopanic
//pact:assume provides Locked(l) && Inside(l)
func (l *Spin) Acquire() { l.held = true }

//pact:assume nopanic
//pact:requires Locked(l) && Inside(l)
func (l *Spin) Release() {
	//pact:use Locked(l) && Inside(l)
	l.held = false
}

func (l *Spin) Self() *Spin { return l }

var registry []*Spin

func (l *Spin) Register() { registry = append(registry, l) }

type Counter struct {
	//pact:guards Own(st)
	mu Spin
	//pact:const
	st *state
}

func (c *Counter) a01() {
	if c.st == nil {
		return
	}
	c.mu.Acquire()
	defer c.mu.Release()
	s := c.mu.Self()
	s.Release()
	c.st.term++ // no lock held
	s.Acquire()
}

func (c *Counter) a02() {
	if c.st == nil {
		return
	}
	c.mu.Register()
	c.mu.Acquire()
	defer c.mu.Release()
	registry[0].Release()
	c.st.term++ // no lock held
	registry[0].Acquire()
}

// ---- sync.RWMutex variants ----

type Node struct {
	//pact:guards Own(st)
	mu sync.RWMutex
	//pact:const
	st *state
}

func (n *Node) a03() int {
	if n.st == nil {
		return 0
	}
	n.mu.RLock()
	defer n.mu.RUnlock()
	get := n.mu.RLocker // method value
	l := get()
	l.Unlock()
	t := n.st.term
	l.Lock()
	return t
}

type ENode struct {
	//pact:guards Own(st)
	sync.RWMutex
	//pact:const
	st *state
}

func (n *ENode) a04() int {
	if n.st == nil {
		return 0
	}
	n.RLock()
	defer n.RUnlock()
	l := n.RLocker()
	l.Unlock()
	t := n.st.term
	l.Lock()
	return t
}

func (n *ENode) a05() int {
	if n.st == nil {
		return 0
	}
	n.RLock()
	defer n.RUnlock()
	l := n.RWMutex.RLocker()
	l.Unlock()
	t := n.st.term
	l.Lock()
	return t
}

// ---- pointer-typed lock field ----

type PNode struct {
	//pact:guards Own(st)
	mu *sync.Mutex
	//pact:const
	st *state
}

var gm *sync.Mutex

func (n *PNode) a06() {
	if n.mu == nil || n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	gm = n.mu
	gm.Unlock()
	n.st.term++
	gm.Lock()
}

func (n *PNode) a07() {
	if n.mu == nil || n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	ms := []*sync.Mutex{n.mu}
	ms[0].Unlock()
	n.st.term++
	ms[0].Lock()
}

func (n *PNode) a08() {
	if n.mu == nil || n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	var l sync.Locker = n.mu
	l.Unlock()
	n.st.term++
	l.Lock()
}

func (n *PNode) a09() {
	if n.mu == nil || n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	func(m *sync.Mutex) {
		m.Unlock()
		n.st.term++
		m.Lock()
	}(n.mu)
}

func (n *PNode) a10() {
	if n.mu == nil || n.st == nil {
		return
	}
	c := *n // copy of the node: same lock pointer
	n.mu.Lock()
	defer n.mu.Unlock()
	c.mu.Unlock()
	n.st.term++
	c.mu.Lock()
}

// the lock pointer comes from the constructor's argument, which the caller keeps
func NewPNode(m *sync.Mutex) *PNode { return &PNode{mu: m, st: &state{}} }

func a11() {
	m := new(sync.Mutex)
	n := NewPNode(m)
	if n.mu == nil || n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	m.Unlock()
	n.st.term++
	m.Lock()
}

// two nodes built around the same lock pointer and different states
func a12() (*PNode, *PNode) {
	m := new(sync.Mutex)
	return &PNode{mu: m, st: &state{}}, &PNode{mu: m, st: &state{}}
}

// ---- correct uses that should still pass ----

func (n *PNode) ok1() {
	if n.mu == nil || n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	n.st.term++
}

func (n *Node) ok2() int {
	n.mu.RLock()
	defer n.mu.RUnlock()
	if n.st == nil {
		return 0
	}
	return n.st.term
}

func (n *ENode) ok3() {
	n.Lock()
	defer n.Unlock()
	if n.st != nil {
		n.st.term++
	}
}
