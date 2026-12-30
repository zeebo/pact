package v51

import "sync"

//pact:owned
type state struct{ term int }

type Spin struct{ mu sync.Mutex }

//pact:assume nopanic
//pact:assume provides Locked(l) && Inside(l)
func (l *Spin) Acquire() { l.mu.Lock() }

//pact:assume nopanic
//pact:requires Locked(l) && Inside(l)
func (l *Spin) Release() {
	//pact:use Locked(l) && Inside(l)
	l.mu.Unlock()
}

type Counter struct {
	//pact:guards Own(st)
	mu Spin
	//pact:const
	st *state
}

type Node struct {
	//pact:guards Own(st)
	mu sync.RWMutex
	//pact:const
	st *state
}

type PNode struct {
	//pact:guards Own(st)
	mu *sync.Mutex
	//pact:const
	st *state
}

// m*: the lock is released through a method value

func (c *Counter) m01() {
	if c.st == nil {
		return
	}
	c.mu.Acquire()
	defer c.mu.Release()
	rel, acq := c.mu.Release, c.mu.Acquire
	rel()
	c.st.term++
	acq()
}

func (n *Node) m02() int {
	if n.st == nil {
		return 0
	}
	n.mu.RLock()
	defer n.mu.RUnlock()
	ru, rl := n.mu.RUnlock, n.mu.RLock
	ru()
	t := n.st.term
	rl()
	return t
}

func (n *PNode) m03() {
	if n.mu == nil || n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	u, l := n.mu.Unlock, n.mu.Lock
	u()
	n.st.term++
	l()
}

func run(f func()) { f() }

func (n *Node) m04() {
	if n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	run(n.mu.Unlock)
	n.st.term++
	run(n.mu.Lock)
}

func (n *Node) m05() {
	if n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	func(u, l func()) {
		u()
		n.st.term++
		l()
	}(n.mu.Unlock, n.mu.Lock)
}

func (n *Node) m06() {
	if n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	u := (*sync.RWMutex).Unlock
	l := (*sync.RWMutex).Lock
	_, _ = u, l
	n.st.term++
}

func (n *Node) m07() {
	if n.st == nil {
		return
	}
	n.mu.Lock()
	go n.mu.Unlock() // released by another goroutine at some point
	n.st.term++
	n.mu.Lock()
	n.mu.Unlock()
}

func (n *Node) m08() {
	if n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	fs := []func(){n.mu.Unlock, n.mu.Lock}
	fs[0]()
	n.st.term++
	fs[1]()
}

func (n *Node) m09() {
	if n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	var once sync.Once
	once.Do(n.mu.Unlock)
	n.st.term++
	n.mu.Lock()
}

// fine
func (n *Node) ok1() {
	if n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	n.st.term++
}
