// A method on a lock type that keeps its receiver as a map key.
package v57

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

var locks = map[*Spin]bool{}

func (l *Spin) Track() { locks[l] = true }

type Counter struct {
	//pact:guards Own(st)
	mu Spin
	//pact:const
	st *state
}

func (c *Counter) k01() { c.mu.Track() }

func (c *Counter) k02() {
	if c.st == nil {
		return
	}
	c.mu.Acquire()
	defer c.mu.Release()
	for l := range locks {
		l.Release()
	}
	c.st.term++ // no lock held
	for l := range locks {
		l.Acquire()
	}
}
