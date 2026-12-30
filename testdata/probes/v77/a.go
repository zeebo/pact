// Other names for a described lock: RLocker, interface lock fields, sync.Cond,
// and method expressions through interfaces. Every b* is wrong.
package v77

import "sync"

//pact:owned
type state struct{ term int }

type RNode struct {
	//pact:guards Own(st)
	mu sync.RWMutex
	//pact:const
	st *state
}

type INode struct {
	//pact:guards Own(st)
	mu sync.Locker
	//pact:const
	st *state
}

type ERNode struct {
	//pact:guards Own(st)
	sync.RWMutex
	//pact:const
	st *state
}

func (n *RNode) b01() int {
	if n.st == nil {
		return 0
	}
	n.mu.RLock()
	defer n.mu.RUnlock()
	l := n.mu.RLocker()
	l.Unlock()
	t := n.st.term // no lock held
	l.Lock()
	return t
}

func (n *ERNode) b02() int {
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

func (n *INode) b03() {
	if n.st == nil || n.mu == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	u, l := n.mu.Unlock, n.mu.Lock
	u()
	n.st.term++
	l()
}

func (n *INode) b04() {
	if n.st == nil || n.mu == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	sync.Locker.Unlock(n.mu)
	n.st.term++
	sync.Locker.Lock(n.mu)
}

func (n *INode) b05() {
	if n.st == nil || n.mu == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	u, l := sync.Locker.Unlock, sync.Locker.Lock
	u(n.mu)
	n.st.term++
	l(n.mu)
}

func (n *RNode) b06() {
	if n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	c := sync.NewCond(&n.mu)
	c.L.Unlock()
	n.st.term++
	c.L.Lock()
}

func (n *ERNode) b07() {
	if n.st == nil {
		return
	}
	n.Lock()
	defer n.Unlock()
	c := sync.NewCond(n)
	c.L.Unlock()
	n.st.term++
	c.L.Lock()
}

func (n *ERNode) b08() {
	if n.st == nil {
		return
	}
	n.Lock()
	defer n.Unlock()
	u, l := (*ERNode).Unlock, (*ERNode).Lock
	u(n)
	n.st.term++
	l(n)
}

func (n *ERNode) b09() int {
	if n.st == nil {
		return 0
	}
	n.RLock()
	defer n.RUnlock()
	(*ERNode).RUnlock(n)
	t := n.st.term
	(*ERNode).RLock(n)
	return t
}

func (n *ERNode) b10() int {
	if n.st == nil {
		return 0
	}
	n.RLock()
	defer n.RUnlock()
	(*ERNode).RLocker(n).Unlock()
	t := n.st.term
	n.RLock()
	return t
}

// fine
func (n *RNode) ok1() int {
	if n.st == nil {
		return 0
	}
	n.mu.RLock()
	defer n.mu.RUnlock()
	return n.st.term
}

func (n *INode) ok2() {
	if n.st == nil || n.mu == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	n.st.term++
}

func (n *ERNode) ok3() int {
	if n.st == nil {
		return 0
	}
	(*ERNode).RLock(n)
	t := n.st.term
	(*ERNode).RUnlock(n)
	return t
}
