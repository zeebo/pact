package v15

import "sync"

//pact:owned
type state struct{ term int }

type PNode struct {
	//pact:guards Own(st)
	mu *sync.Mutex
	//pact:const
	st *state
}

func NewPNode(m *sync.Mutex) *PNode { return &PNode{mu: m, st: &state{}} }

// plain local mutex, unlocked without being locked
func d01() {
	m := new(sync.Mutex)
	m.Unlock()
}

// plain parameter mutex
func d02(m *sync.Mutex) {
	if m != nil {
		m.Unlock()
	}
}

// lock of a node, then unlock a plain mutex
func d03(n *PNode, m *sync.Mutex) {
	if n.mu == nil || n.st == nil || m == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	m.Unlock()
	n.st.term++
	m.Lock()
}

func d04() {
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

// the struct is built in place around a local pointer
func d05() {
	m := new(sync.Mutex)
	n := &PNode{mu: m, st: &state{}}
	n.mu.Lock()
	defer n.mu.Unlock()
	m.Unlock()
	n.st.term++
	m.Lock()
}

// the pointer is stored after construction
func d06(m *sync.Mutex) *PNode {
	n := &PNode{st: &state{}}
	n.mu = m
	return n
}

// two fields guarding different things share a lock pointer
type Two struct {
	//pact:guards Own(a)
	ma *sync.Mutex
	//pact:guards Own(b)
	mb *sync.Mutex
	//pact:const
	a *state
	//pact:const
	b *state
}

func d07() *Two {
	m := new(sync.Mutex)
	return &Two{ma: m, mb: m, a: &state{}, b: &state{}}
}

func (t *Two) d08() {
	if t.ma == nil || t.mb == nil || t.a == nil || t.b == nil {
		return
	}
	t.ma.Lock()
	t.mb.Unlock() // same mutex at run time when built by d07
	t.a.term++
	t.mb.Lock()
	t.ma.Unlock()
}
