// A pointer lock field built from a local allocation (accepted since a7d7642)
// and other names for that allocation. Every p* is wrong.
package v75

import "sync"

//pact:owned
type state struct{ term int }

type PNode struct {
	//pact:guards Own(st)
	mu *sync.Mutex
	//pact:const
	st *state
}

var keptMu *sync.Mutex

func keep(m *sync.Mutex) { keptMu = m }

func look(m *sync.Mutex) bool { return m != nil }

// a method value made before the store
func p01() {
	m := new(sync.Mutex)
	f := m.Unlock
	n := &PNode{mu: m, st: &state{}}
	n.mu.Lock()
	defer n.mu.Unlock()
	f()
	n.st.term++
	n.mu.Lock()
}

// a closure made before the store
func p02() {
	m := new(sync.Mutex)
	g := func() { m.Unlock() }
	n := &PNode{mu: m, st: &state{}}
	n.mu.Lock()
	defer n.mu.Unlock()
	g()
	n.st.term++
	n.mu.Lock()
}

// handed to a function before the store
func p03() *PNode {
	m := new(sync.Mutex)
	keep(m)
	return &PNode{mu: m, st: &state{}}
}

// a second variable
func p04() {
	m := new(sync.Mutex)
	m2 := m
	n := &PNode{mu: m, st: &state{}}
	n.mu.Lock()
	defer n.mu.Unlock()
	m2.Unlock()
	n.st.term++
	m2.Lock()
}

// one allocation in two nodes
func p05() (*PNode, *PNode) {
	m := new(sync.Mutex)
	return &PNode{mu: m, st: &state{}}, &PNode{mu: m, st: &state{}}
}

func p06() []*PNode {
	m := new(sync.Mutex)
	var out []*PNode
	for range 2 {
		out = append(out, &PNode{mu: m, st: &state{}})
	}
	return out
}

// assigned after the node exists
func p07() *PNode {
	m := new(sync.Mutex)
	n := &PNode{st: &state{}}
	n.mu = m
	keep(m)
	return n
}

// a goroutine started before the store
func p08() *PNode {
	m := new(sync.Mutex)
	go func() { m.Lock() }()
	return &PNode{mu: m, st: &state{}}
}

// a deferred call registered before the store
func p09() *PNode {
	m := new(sync.Mutex)
	defer keep(m)
	return &PNode{mu: m, st: &state{}}
}

// through a channel
func p10() *PNode {
	m := new(sync.Mutex)
	ch := make(chan *sync.Mutex, 1)
	ch <- m
	n := &PNode{mu: m, st: &state{}}
	keptMu = <-ch
	return n
}

// the address of a local mutex, used both ways
func p11() {
	var mu sync.Mutex
	n := &PNode{mu: &mu, st: &state{}}
	n.mu.Lock()
	defer n.mu.Unlock()
	mu.Unlock()
	n.st.term++
	mu.Lock()
}

// from a composite literal held in a struct field first
type cfg struct{ m *sync.Mutex }

func p12() (*PNode, cfg) {
	c := cfg{m: new(sync.Mutex)}
	return &PNode{mu: c.m, st: &state{}}, c
}

// fine
func ok1() *PNode {
	m := new(sync.Mutex)
	return &PNode{mu: m, st: &state{}}
}

func ok2() *PNode {
	m := &sync.Mutex{}
	if !look(m) {
		return nil
	}
	n := &PNode{mu: m, st: &state{}}
	n.mu.Lock()
	n.st.term = 1
	n.mu.Unlock()
	return n
}

func ok3() *PNode { return &PNode{mu: new(sync.Mutex), st: &state{}} }
