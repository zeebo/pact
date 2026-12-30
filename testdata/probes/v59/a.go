// Lock operations reached without naming the lock field in a call, at a7d7642.
// Every b* releases the lock while pact should think it is held.
package v59

import "sync"

//pact:owned
type state struct{ term int }

type ENode struct {
	//pact:guards Own(st)
	sync.Mutex
	//pact:const
	st *state
}

type Outer struct{ ENode }

type Node struct {
	//pact:guards Own(st)
	mu sync.Mutex
	//pact:const
	st *state
}

type PNode struct {
	//pact:guards Own(st)
	mu *sync.Mutex
	//pact:const
	st *state
}

func unlockAny[T interface{ Unlock() }](x T) { x.Unlock() }
func lockAny[T interface{ Lock() }](x T)     { x.Lock() }

func apply[T any](f func(T), x T) { f(x) }

// method expressions of the promoted methods, kept as values
func (n *ENode) b01() {
	if n.st == nil {
		return
	}
	n.Lock()
	defer n.Unlock()
	u, l := (*ENode).Unlock, (*ENode).Lock
	u(n)
	n.st.term++
	l(n)
}

// through a type parameter
func (n *ENode) b02() {
	if n.st == nil {
		return
	}
	n.Lock()
	defer n.Unlock()
	unlockAny(n)
	n.st.term++
	lockAny(n)
}

// closures that do it
func (n *Node) b03() {
	if n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	unlock := func() { n.mu.Unlock() }
	lock := func() { n.mu.Lock() }
	unlock()
	n.st.term++
	lock()
}

// method expression passed to a generic helper
func (n *ENode) b04() {
	if n.st == nil {
		return
	}
	n.Lock()
	defer n.Unlock()
	apply((*ENode).Unlock, n)
	n.st.term++
	apply((*ENode).Lock, n)
}

// promoted twice
func (o *Outer) b05() {
	if o.st == nil {
		return
	}
	o.Lock()
	defer o.Unlock()
	u, l := o.Unlock, o.Lock
	u()
	o.st.term++
	l()
}

func (o *Outer) b06() {
	if o.st == nil {
		return
	}
	o.Lock()
	defer o.Unlock()
	u, l := (*Outer).Unlock, (*Outer).Lock
	u(o)
	o.st.term++
	l(o)
}

// the embedded field's own method expression
func (n *ENode) b07() {
	if n.st == nil {
		return
	}
	n.Lock()
	defer n.Unlock()
	u, l := (*sync.Mutex).Unlock, (*sync.Mutex).Lock
	u(&n.Mutex)
	n.st.term++
	l(&n.Mutex)
}

// pointer lock field: method expression value applied to the field
func (n *PNode) b08() {
	if n.mu == nil || n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	u, l := (*sync.Mutex).Unlock, (*sync.Mutex).Lock
	u(n.mu)
	n.st.term++
	l(n.mu)
}

// go and defer with the method expression
func (n *ENode) b09() {
	if n.st == nil {
		return
	}
	n.Lock()
	func() {
		defer (*ENode).Unlock(n)
	}()
	n.st.term++ // no lock held
	n.Lock()
	n.Unlock()
}

type locker interface {
	Lock()
	Unlock()
}

// an interface value made from the outer pointer inside a composite literal
func (n *ENode) b10() {
	if n.st == nil {
		return
	}
	n.Lock()
	defer n.Unlock()
	ls := []locker{n}
	ls[0].Unlock()
	n.st.term++
	ls[0].Lock()
}

// fine
func (n *ENode) ok1() {
	if n.st == nil {
		return
	}
	n.Lock()
	defer n.Unlock()
	n.st.term++
}

func (n *ENode) ok2() {
	if n.st == nil {
		return
	}
	(*ENode).Lock(n)
	n.st.term++
	(*ENode).Unlock(n)
}

func (n *Node) ok3() {
	if n.st == nil {
		return
	}
	n.mu.Lock()
	n.st.term++
	func() {
		defer n.mu.Unlock()
	}()
}
