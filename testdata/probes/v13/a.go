package v13

import (
	"bytes"
	"sync"
)

//pact:owned
type state struct{ term int }

type PNode struct {
	//pact:guards Own(st)
	mu *sync.Mutex
	//pact:const
	st *state
}

// interface method expression: the receiver argument is the lock field
func (n *PNode) x01() {
	if n.mu == nil || n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	sync.Locker.Unlock(n.mu)
	n.st.term++ // no lock held
	sync.Locker.Lock(n.mu)
}

type unlocker interface{ Unlock() }

func (n *PNode) x02() {
	if n.mu == nil || n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	unlocker.Unlock(n.mu)
	n.st.term++ // no lock held
	n.mu.Lock()
}

// a user lock type held by pointer, with a method that returns an alias
type Spin struct{ held bool }

//pact:assume nopanic
//pact:assume provides Locked(l) && Inside(l)
func (l *Spin) Acquire() { l.held = true }

//pact:assume nopanic
//pact:requires Locked(l) && Inside(l)
func (l *Spin) Release() {
	//pact:use Locked(l) && Inside(l)
	l.held = false
}

func (l *Spin) Self() *Spin { return l }

type SNode struct {
	//pact:guards Own(st)
	mu *Spin
	//pact:const
	st *state
}

func (n *SNode) x03() {
	if n.mu == nil || n.st == nil {
		return
	}
	n.mu.Acquire()
	defer n.mu.Release()
	s := n.mu.Self()
	s.Release()
	n.st.term++ // no lock held
	s.Acquire()
}

// ---- escape hatch for read-only pointer methods ----

type sub struct{ y int }

//pact:noescape s
//pact:never write(s)
func (s *sub) get() int { return s.y }

//pact:noescape s
//pact:never write(s)
func (s *sub) lying() int { s.y++; return s.y }

func (s *sub) plain() int { return s.y }

type Stats struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		sub sub
		buf bytes.Buffer
	}
}

func (s *Stats) g01() int { s.mu.RLock(); defer s.mu.RUnlock(); return s.mu.sub.get() }
func (s *Stats) g02() int { s.mu.RLock(); defer s.mu.RUnlock(); return s.mu.sub.plain() }

//pact:assume noescape b
//pact:assume never write(b)
var _ = (*bytes.Buffer).Len

func (s *Stats) g03() int { s.mu.RLock(); defer s.mu.RUnlock(); return s.mu.buf.Len() }
