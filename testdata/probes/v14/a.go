package v14

import "sync"

//pact:owned
type state struct{ term int }

type PNode struct {
	//pact:guards Own(st)
	mu *sync.Mutex
	//pact:const
	st *state
}

func NewPNode() *PNode { return &PNode{mu: new(sync.Mutex), st: &state{}} }

func NewPNode2() *PNode { return &PNode{mu: &sync.Mutex{}, st: &state{}} }

func NewPNode3() *PNode {
	m := new(sync.Mutex)
	return &PNode{mu: m, st: &state{}}
}

// a helper with a contract about the lock it is given
//
//pact:requires Locked(m) && Inside(m)
//pact:assume nopanic
func unlockHelper(m *sync.Mutex) {
	if m != nil {
		m.Unlock()
	}
}

func (n *PNode) ok1() {
	if n.mu == nil || n.st == nil {
		return
	}
	n.mu.Lock()
	n.st.term++
	unlockHelper(n.mu)
}

func (n *PNode) ok2() bool {
	if n.mu == nil || n.st == nil {
		return false
	}
	if n.mu.TryLock() {
		defer n.mu.Unlock()
		n.st.term++
		return true
	}
	return false
}

func (n *PNode) ok3() {
	if n.mu != nil && n.st != nil {
		n.mu.Lock()
		defer n.mu.Unlock()
		n.st.term = 0
	}
}

func (n *PNode) ok4() bool { return n.mu == nil }

func (n *PNode) ok5() {
	if n.mu == nil || n.st == nil {
		return
	}
	(*sync.Mutex).Lock(n.mu)
	n.st.term++
	(*sync.Mutex).Unlock(n.mu)
}
