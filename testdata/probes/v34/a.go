package v34

import "sync"

//pact:owned
type state struct{ term int }

type PNode struct {
	//pact:guards Own(st)
	mu *sync.Mutex
	//pact:const
	st *state
}

// does never.go accept noescape on a parameter that is only locked/unlocked?

//pact:noescape m
func h01(m *sync.Mutex) {
	if m != nil {
		m.Lock()
		m.Unlock()
	}
}

//pact:requires Locked(m) && Inside(m)
//pact:noescape m
func h02(m *sync.Mutex) {
	if m != nil {
		m.Unlock()
		return
	}
	//pact:use Locked(m) && Inside(m)
}

var keep *sync.Mutex

//pact:requires Locked(m) && Inside(m)
//pact:noescape m
func h03(m *sync.Mutex) {
	keep = m
	//pact:use Locked(m) && Inside(m)
}

// a user lock type with noescape on its methods

type Spin struct{ mu sync.Mutex }

//pact:assume nopanic
//pact:assume provides Locked(l) && Inside(l)
//pact:noescape l
func (l *Spin) Acquire() { l.mu.Lock() }

//pact:assume nopanic
//pact:requires Locked(l) && Inside(l)
//pact:noescape l
func (l *Spin) Release() {
	//pact:use Locked(l) && Inside(l)
	l.mu.Unlock()
}

//pact:noescape l
func (l *Spin) Held() bool { return !l.mu.TryLock() }

//pact:noescape l
func (l *Spin) Self() *Spin { return l }
