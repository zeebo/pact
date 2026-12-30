// Ways to change a described lock without calling its methods, and a few
// other lock shapes. Every b* is wrong.
package v64

import "sync"

//pact:owned
type state struct{ term int }

type Node struct {
	//pact:guards Own(st)
	mu sync.Mutex
	//pact:const
	st *state
}

type ENode struct {
	//pact:guards Own(st)
	sync.Mutex
	//pact:const
	st *state
}

type RNode struct {
	//pact:guards Own(st)
	mu sync.RWMutex
	//pact:const
	st *state
}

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

// the lock is replaced by a new, unlocked one while it is held
func (n *Node) b01() {
	if n.st == nil {
		return
	}
	n.mu.Lock()
	n.mu = sync.Mutex{}
	n.st.term++ // anyone can lock n.mu now
	n.mu.Lock()
	n.mu.Unlock()
}

func (n *ENode) b02() {
	if n.st == nil {
		return
	}
	n.Lock()
	n.Mutex = sync.Mutex{}
	n.st.term++
	n.Lock()
	n.Unlock()
}

func (n *Node) b03() {
	if n.st == nil {
		return
	}
	n.mu.Lock()
	*n = Node{st: n.st}
	n.st.term++
}

func (c *Counter) b04() {
	if c.st == nil {
		return
	}
	c.mu.Acquire()
	c.mu = Spin{}
	c.st.term++
	c.mu.Acquire()
	c.mu.Release()
}

func (n *RNode) b05() int {
	if n.st == nil {
		return 0
	}
	n.mu.RLock()
	var zero sync.RWMutex
	n.mu = zero
	t := n.st.term
	return t
}

func (n *Node) b06() {
	if n.st == nil {
		return
	}
	n.mu.Lock()
	var other Node
	n.mu, other.mu = other.mu, n.mu
	n.st.term++
	_ = other
}

// one state behind two locks
func b07() (*Node, *Node) {
	s := &state{}
	return &Node{st: s}, &Node{st: s}
}

func (n *Node) b08() *Node {
	if n.st == nil {
		return nil
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	return &Node{st: n.st}
}

// a flag that no longer says whether the lock is held
func (n *Node) b09() {
	if n.st == nil {
		return
	}
	locked := n.mu.TryLock()
	locked = true
	if locked {
		n.st.term++
		n.mu.Unlock()
	}
}

// correct: c is flipped and then tested the other way round
func (n *Node) ok3(c bool) {
	if n.st == nil {
		return
	}
	if c {
		n.mu.Lock()
	}
	c = !c
	if !c {
		n.st.term++
		n.mu.Unlock()
	}
}

func (n *Node) b10(c bool) {
	if n.st == nil {
		return
	}
	if c {
		n.mu.Lock()
	}
	c = !c
	if c {
		n.st.term++
		n.mu.Unlock()
	}
}

func (n *Node) b11(c bool, d bool) {
	if n.st == nil {
		return
	}
	if c {
		n.mu.Lock()
	}
	c = d
	if c {
		n.st.term++
		n.mu.Unlock()
	}
}

func (n *Node) b12(c bool) {
	if n.st == nil {
		return
	}
	p := &c
	if c {
		n.mu.Lock()
	}
	*p = true
	if c {
		n.st.term++
		n.mu.Unlock()
	}
}

func (n *Node) b13(c bool) {
	if n.st == nil {
		return
	}
	if c {
		n.mu.Lock()
	}
	func() { c = true }()
	if c {
		n.st.term++
		n.mu.Unlock()
	}
}

// fine
func (n *Node) ok1() {
	if n.st == nil {
		return
	}
	if n.mu.TryLock() {
		n.st.term++
		n.mu.Unlock()
	}
}

func ok2() *Node { return &Node{st: &state{}} }
