package lk1

import "sync"

//pact:owned
type state struct{ term int }

type Node struct {
	//pact:guards Own(st)
	mu sync.RWMutex
	//pact:const
	st *state
}

// the read lock is released through RLocker, which pact doesn't follow
func (n *Node) viaRLocker() {
	n.mu.RLock()
	l := n.mu.RLocker()
	l.Unlock()    // really RUnlock
	_ = n.st.term // no lock held
	l.Lock()
	n.mu.RUnlock()
}

// method expression on the value field
func (n *Node) viaMethodExpr() {
	n.mu.Lock()
	(*sync.RWMutex).Unlock(&n.mu)
	n.st.term++
	(*sync.RWMutex).Lock(&n.mu)
	n.mu.Unlock()
}

type PNode struct {
	//pact:guards Own(st)
	mu *sync.Mutex
	//pact:const
	st *state
}

// method expression on a pointer-typed lock field
func (n *PNode) viaMethodExprPtr() {
	n.mu.Lock()
	(*sync.Mutex).Unlock(n.mu)
	n.st.term++
	(*sync.Mutex).Lock(n.mu)
	n.mu.Unlock()
}

// a copy of the lock pointer
func (n *PNode) viaAlias() {
	n.mu.Lock()
	m := n.mu
	m.Unlock()
	n.st.term++
	m.Lock()
	n.mu.Unlock()
}

// a helper that unlocks whatever it is given
func unlockIt(m *sync.Mutex) { m.Unlock() }
func lockIt(m *sync.Mutex)   { m.Lock() }

func (n *PNode) viaHelper() {
	n.mu.Lock()
	unlockIt(n.mu)
	n.st.term++
	lockIt(n.mu)
	n.mu.Unlock()
}

// through the Locker interface
func (n *PNode) viaLocker() {
	n.mu.Lock()
	var l sync.Locker = n.mu
	l.Unlock()
	n.st.term++
	l.Lock()
	n.mu.Unlock()
}

// two nodes sharing one lock and one state
func share(a *PNode) *PNode {
	return &PNode{mu: a.mu, st: a.st}
}
