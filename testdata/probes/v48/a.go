package v48

import "sync"

//pact:owned
type state struct{ term int }

type PNode struct {
	//pact:guards Own(st)
	mu *sync.Mutex
	//pact:const
	st *state
}

// correct: build, then use the lock in the same function

func ok1() {
	n := &PNode{mu: new(sync.Mutex), st: &state{}}
	n.mu.Lock()
	n.st.term++
	n.mu.Unlock()
}

func ok2() {
	m := new(sync.Mutex)
	n := &PNode{mu: m, st: &state{}}
	n.mu.Lock()
	n.st.term++
	n.mu.Unlock()
}

func ok3() *PNode {
	n := &PNode{mu: &sync.Mutex{}, st: &state{}}
	n.mu.Lock()
	defer n.mu.Unlock()
	n.st.term = 1
	return n
}

func ok4() *PNode {
	m := &sync.Mutex{}
	n := &PNode{mu: m, st: &state{}}
	n.mu.Lock()
	defer n.mu.Unlock()
	n.st.term = 1
	return n
}

type Node struct {
	//pact:guards Own(st)
	mu sync.Mutex
	//pact:const
	st *state
}

func ok5() *Node {
	n := &Node{st: &state{}}
	n.mu.Lock()
	defer n.mu.Unlock()
	n.st.term = 1
	return n
}

func NewPNode() *PNode { return &PNode{mu: new(sync.Mutex), st: &state{}} }

func ok6() {
	n := NewPNode()
	if n.mu == nil || n.st == nil {
		return
	}
	n.mu.Lock()
	n.st.term++
	n.mu.Unlock()
}

type INode struct {
	//pact:guards Own(st)
	mu sync.Locker
	//pact:const
	st *state
}

func ok7() *INode { return &INode{mu: new(sync.Mutex), st: &state{}} }
