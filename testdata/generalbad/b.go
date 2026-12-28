// Package generalbad misuses the general features.
package generalbad

import (
	"io"
	"os"
	"sync"
)

type Spin struct{}

//pact:assume nopanic
//pact:assume provides Locked(l) && Inside(l)
func (l *Spin) Acquire() {}

//pact:assume nopanic
//pact:requires Locked(l) && Inside(l)
func (l *Spin) Release() {
	//pact:use Locked(l) && Inside(l)
}

//pact:owned
type state struct{ term int }

type Node struct {
	//pact:where Inside(mu) = Own(st)
	mu Spin
	//pact:const
	st *state
}

func (n *Node) forget() {
	n.mu.Acquire()
} // want "Locked.n.mu. is still held"

func (n *Node) bare() {
	n.st.term = 1 // want "writing n.st.term needs Own.n.st."
}

func (n *Node) wrongNode(m *Node) {
	n.mu.Acquire()
	defer n.mu.Release()
	m.st.term = 1 // want "writing m.st.term needs Own.m.st."
}

func (n *Node) twice() {
	n.mu.Acquire()
	n.mu.Release()
	n.mu.Release() // want "requires Locked.n.mu." "requires Own.n.st."
}

func find(ns []*Node) {
	ns[0].mu.Acquire() // want "can't tell which mu this is"
}

type Counter struct {
	//pact:guards Own(st)
	sync.Mutex
	//pact:const
	st *state
}

func (c *Counter) Inc() {
	c.st.term++ // want "needs"
}

func (c *Counter) hide() sync.Locker { // want "would hide who uses what its field Mutex stands for"
	return c
}

type undefined struct{ mu Spin }

//pact:requires Inside(u.mu) // want "says nothing about u.mu|can change"
func needs(u *undefined) {}

type wrongField struct {
	//pact:where Inside(other) = Own(st) // want "want //pact:where Name.mu."
	mu Spin
	//pact:const
	st *state
}

type notPermit struct {
	//pact:where Inside(mu) = Durable(l, n) // want "can only stand for permits"
	mu Spin
	//pact:const
	l *Log
	//pact:const
	n int
}

//pact:on copy never
//pact:on addr never
type once struct{ done bool }

func copies(p *once, list []once) {
	o := once{}
	q := o                   // want "must never be copied"
	take(o)                  // want "must never be copied"
	r := *p                  // want "must never be copied"
	_ = &o                   // want "must never have its address taken"
	for _, x := range list { // want "must never be copied"
		_ = x.done
	}
	_, _ = q.done, r.done
}

func take(o once) {}

//pact:on fly never // want "unknown operation"
type flying struct{}

//pact:on send requires Turn(v) // want "on send is for channel types"
type notChan struct{}

//pact:permit Turn(n int)

//pact:on send requires Turn(v)
//pact:on recv provides Turn(v) if ok
type turns chan int

//pact:requires Turn(n)
func play(n int) {}

func badTurns(c turns, n int) {
	c <- n // want "sending on c requires Turn.n."
	m, ok := <-c
	play(m) // want "holds only if ok == true"
	_ = ok
	k := <-c // want "use v, ok"
	_ = k
}

type Log struct{}

//pact:fact Durable(l *Log, n int)
//pact:rule Durable(l, n) && m <= n gives Durable(l, m)
//pact:rule Durable(l, n) gives Turn(n) // want "can't give the permit"
//pact:rule Turn(n) gives Durable(l, n) // want "only start from facts"

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

//pact:requires Durable(l, n)
func ack(l *Log, n int) {}

func batch(l, other *Log, lo, hi int) {
	if l.Sync(hi) == nil {
		ack(l, lo) // want "requires Durable.l, lo."
		if lo <= hi {
			ack(l, lo)
			ack(other, lo) // want "requires Durable.other, lo."
		}
		if lo >= hi {
			ack(l, lo) // want "requires Durable.l, lo."
		}
	}
}

func noRule(n int) {
	//pact:assume Turn(n)
	//pact:turn Turn(n) into Frozen(n) // want "no rule says|Own is for"
}

type RW struct {
	//pact:guards Own(st)
	mu sync.RWMutex
	//pact:const
	st *state
}

//pact:writes s
func set(s *state) { s.term = 1 }

func (r *RW) writeUnderRead() {
	r.mu.RLock()
	defer r.mu.RUnlock()
	set(r.st) // want "borrows Own.r.st."
}

func (r *RW) wrongUnlock() {
	r.mu.RLock()
	r.mu.Unlock() // want "requires Locked.r.mu." "requires Own.r.st."
} // want "RLocked.r.mu. is still held"

func (r *RW) upgrade() {
	r.mu.RLock()
	defer r.mu.RUnlock() // want "RUnlock requires read Own"
	r.mu.Lock()          // want "read Own.r.st. is already held"
	defer r.mu.Unlock()
}

// ---- never ----

var global []byte

type holder struct{ b []byte }

//pact:noescape p
func stores(h *holder, p []byte) {
	h.b = p        // want "stores it in h.b"
	global = p[1:] // want "stores it in global"
	q := p
	h.b = q[:2] // want "stores it in h.b"
	x := holder{b: p}
	*h = x // want "stores it in .h"
}

//pact:noescape p
func returns(p []byte, c chan []byte) []byte {
	c <- p                // want "sends it on a channel"
	go func() { _ = p }() // want "starts a goroutine with it"
	f := func() byte { return p[0] }
	keep(f)             // want "passes it to keep"
	return append(p, 1) // want "returns it"
}

func keep(f func() byte) {}

//pact:never write(p), addr(p)
func writes(p []byte) {
	p[0] = 1           // want "writes to p.0."
	copy(p, "x")       // want "may write to it with copy"
	_ = append(p, 'x') // want "may write to it with append"
	_ = &p[0]          // want "takes the address"
	os.Stdin.Read(p)   // want "passes it to os.Stdin.Read"
}

//pact:noescape p
func passes(p []byte) {
	io.Discard.Write(p)
	unknown(p) // want "passes it to unknown"
}

func unknown(p []byte) {}

//pact:fn f noescape p
func lend(b []byte, f func(p []byte)) { f(b) }

func lends(b []byte) {
	lend(b, func(p []byte) { global = p }) // want "p is never to be stored"
	lend(b, unknown)                       // want "doesn't promise never"
}

//pact:noescape b
//pact:fn f noescape p
func reassigns(b []byte, f func(p []byte)) {
	f = unknown
	f(b) // want "passes it to f"
}

//pact:never copy(o)
func copyParam(o state2) {
	x := o // want "copies it"
	_ = x
}

type state2 struct{ n int }

// The prelude only assumes this. Saying it here has it checked.
//
//pact:noescape p
var _ = io.Writer.Write

type badWriter struct{ last []byte }

func (w *badWriter) Write(p []byte) (int, error) { w.last = p; return len(p), nil }

func conv() io.Writer { // want "doesn't promise never"
	return &badWriter{}
}

//pact:noreturn // want "noreturn can't be proven"
func forever() {}

//pact:permit Own(x int) // want "already in the prelude"

//pact:permit Blank(e *envelope)
//pact:must Unsealed(e *envelope)

//pact:on new provides Blank(v)
type envelope struct{ n int }

//pact:assume nopanic
//pact:assume provides Unsealed(e)
func (e *envelope) open() {}

//pact:assume nopanic
//pact:requires Unsealed(e)
func (e *envelope) seal() {
	//pact:use Unsealed(e)
}

//pact:requires Blank(e)
func (e *envelope) address() {}

func twoVariables() {
	var a, b envelope
	a.open()
	b.seal() // want "requires Unsealed.&b., which isn't established"
} // want "Unsealed.&a. is still held at this return"

func addressedTwice() {
	var e envelope
	e.address()
	(&e).address() // want "requires Blank.&e."
}

func leftOpenEachTime(n int) {
	for range n { // want "Unsealed.&e. is still held when its value goes out of reach"
		var e envelope
		e.open()
	}
}

func loopVariable(es []envelope) {
	for _, e := range es {
		//pact:assert Blank(&e) // want "e is a new variable each time around"
		_ = e.n
	}
}

type parcel struct{ e envelope }

func twoParcels(p, q *parcel) {
	p.e.open()
	q.e.seal() // want "requires Unsealed.q.e." "Unsealed.p.e. is still held if q being nil panics"
} // want "Unsealed.p.e. is still held at this return"

type tally struct {
	//pact:guards Counted(mu)
	mu sync.Mutex
	n  int
}

//pact:permit Counted(mu sync.Mutex)

func unmade() *tally {
	return &tally{} // want "puts something inside mu, which needs Counted"
}
