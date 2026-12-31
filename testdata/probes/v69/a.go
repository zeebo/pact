// Method expressions kept as values. The call form (*T).M(x) is checked like
// x.M(); these keep the function first and call it later.
package v69

import "sync"

type Log struct{}

//pact:fact Durable(l *Log, n int)

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

type Replica struct {
	//pact:const
	log *Log
}

//pact:requires Durable(r.log, n)
func (r *Replica) ack(n int) {}

type counter struct{ n int }

func (c *counter) Inc() { c.n++ }

func (c counter) Get() int { return c.n }

//pact:owned
type state struct {
	counter
	term int
}

//pact:writes s
func (s *state) incr() { s.term++ }

type Node struct {
	//pact:guards Own(st)
	mu sync.Mutex
	//pact:const
	st *state
}

type Stats struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		counter
	}
}

type Wrapper struct{ Replica }

func apply[T any](f func(T), x T) { f(x) }

// a promoted method through an owned struct, called with no access
func b01(st *state) {
	f := (*state).Inc
	f(st)
}

func b02(st *state) int {
	f := (*state).Get
	return f(st)
}

func b03(st *state) { apply((*state).Inc, st) }

func (n *Node) b04() {
	if n.st == nil {
		return
	}
	f := (*state).Inc
	f(n.st)
}

// a contracted method
func b05(r *Replica, n int) {
	f := (*Replica).ack
	f(r, n)
}

func b06(w *Wrapper, n int) {
	f := (*Wrapper).ack
	f(w, n)
}

func b07(st *state) {
	f := (*state).incr
	f(st)
}

// the direct forms, for comparison: all need access
func d01(st *state)     { st.Inc() }
func d02(st *state)     { (*state).Inc(st) }
func d03(st *state) int { return st.Get() }
func d04(st *state) {
	f := st.Inc
	f()
}

// fine
//
//pact:writes st
func ok1(st *state) { st.Inc() }

//pact:writes st
func ok2(st *state) { (*state).Inc(st) }

func ok3(c *counter) {
	f := (*counter).Inc
	f(c)
}
