package main

import (
	"fmt"
	"sync"
)

//pact:owned
type state struct{ term int }

type Node struct {
	//pact:guards Own(st)
	mu sync.RWMutex
	//pact:const
	st *state
}

func NewNode() *Node { return &Node{st: &state{}} }

// The read lock is dropped through RLocker, which pact doesn't follow.
func (n *Node) viaRLocker() int {
	if n.st == nil {
		return 0
	}
	n.mu.RLock()
	defer n.mu.RUnlock()
	l := n.mu.RLocker()
	l.Unlock()     // really RUnlock
	t := n.st.term // no lock held here
	l.Lock()
	return t
}

func (n *Node) Bump() {
	n.mu.Lock()
	defer n.mu.Unlock()
	n.st.term++
}

type PNode struct {
	//pact:guards Own(st)
	mu *sync.Mutex
	//pact:const
	st *state
}

func NewPNode() *PNode { return &PNode{mu: new(sync.Mutex), st: &state{}} }

// The lock is dropped through a copy of the pointer.
func (n *PNode) viaAlias() {
	if n.mu == nil || n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	m := n.mu
	m.Unlock()
	n.st.term++ // no lock held here
	m.Lock()
}

// The lock is dropped by a helper.
//
//pact:requires m != nil
func unlockIt(m *sync.Mutex) { m.Unlock() }

//pact:requires m != nil
func lockIt(m *sync.Mutex) { m.Lock() }

func (n *PNode) viaHelper() {
	if n.mu == nil || n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	unlockIt(n.mu)
	n.st.term++ // no lock held here
	lockIt(n.mu)
}

// Method expression.
func (n *PNode) viaMethodExpr() {
	if n.mu == nil || n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	(*sync.Mutex).Unlock(n.mu)
	n.st.term++ // no lock held here
	(*sync.Mutex).Lock(n.mu)
}

func main() {
	n := NewPNode()
	var wg sync.WaitGroup
	for g := 0; g < 4; g++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := 0; i < 20000; i++ {
				n.viaAlias()
			}
		}()
	}
	wg.Wait()
	n.mu.Lock()
	t := n.st.term
	n.mu.Unlock()
	fmt.Println("term", t, "want", 80000)
}
