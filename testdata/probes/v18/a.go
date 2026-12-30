package v18

import "sync"

//pact:owned
type state struct {
	term  int
	items []int
}

type Node struct {
	//pact:guards Own(st)
	mu sync.Mutex
	//pact:const
	st *state
}

func (n *Node) e01() {
	if n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	p := &n.mu
	p.Unlock()
	n.st.term++
	p.Lock()
}

//pact:requires m != nil
func unlockIt(m *sync.Mutex) { m.Unlock() }

//pact:requires m != nil
func lockIt(m *sync.Mutex) { m.Lock() }

func (n *Node) e02() {
	if n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	unlockIt(&n.mu)
	n.st.term++
	lockIt(&n.mu)
}

func (n *Node) e03() {
	if n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	var l sync.Locker = &n.mu
	l.Unlock()
	n.st.term++
	l.Lock()
}

func (n *Node) e04() {
	if n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	sync.Locker.Unlock(&n.mu)
	n.st.term++
	sync.Locker.Lock(&n.mu)
}

func (n *Node) e05() {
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

// a condition variable built with the node
type Queue struct {
	//pact:guards Own(st)
	mu sync.Mutex
	//pact:const
	st *state
	//pact:const
	cond *sync.Cond
}

func NewQueue() *Queue {
	q := &Queue{st: &state{}}
	return q
}

//pact:nopanic
func (q *Queue) e06() int {
	if q.st == nil || q.cond == nil {
		return 0
	}
	q.mu.Lock()
	defer q.mu.Unlock()
	if len(q.st.items) > 0 {
		q.cond.Wait() // releases q.mu while waiting, if cond was built on &q.mu
		return q.st.items[0]
	}
	return 0
}

func (q *Queue) e07() {
	if q.st == nil || q.cond == nil {
		return
	}
	q.mu.Lock()
	defer q.mu.Unlock()
	q.cond.L.Unlock()
	q.st.term++
	q.cond.L.Lock()
}

// embedded lock: the outer pointer converts to a Locker
type ENode struct {
	//pact:guards Own(st)
	sync.Mutex
	//pact:const
	st *state
}

func (n *ENode) e08() {
	if n.st == nil {
		return
	}
	n.Lock()
	defer n.Unlock()
	var l sync.Locker = n
	l.Unlock()
	n.st.term++
	l.Lock()
}

func (n *ENode) e09() {
	if n.st == nil {
		return
	}
	n.Lock()
	defer n.Unlock()
	sync.Locker.Unlock(n)
	n.st.term++
	sync.Locker.Lock(n)
}

func (n *ENode) e10() {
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

func (n *ENode) e11() {
	if n.st == nil {
		return
	}
	n.Lock()
	defer n.Unlock()
	unlockIt(&n.Mutex)
	n.st.term++
	lockIt(&n.Mutex)
}

func (n *ENode) e12() {
	if n.st == nil {
		return
	}
	n.Lock()
	defer n.Unlock()
	f := n.Unlock
	f()
	n.st.term++
	n.Lock()
}

func (n *ENode) e13() {
	if n.st == nil {
		return
	}
	n.Lock()
	defer n.Unlock()
	f := (*ENode).Unlock
	f(n)
	n.st.term++
	n.Lock()
}

type unlocker interface{ Unlock() }

func release(u unlocker) { u.Unlock() }

func (n *ENode) e14() {
	if n.st == nil {
		return
	}
	n.Lock()
	defer n.Unlock()
	release(n)
	n.st.term++
	n.Lock()
}
