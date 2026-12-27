// Package general uses only the general features, with nothing built in. It
// must produce no diagnostics.
package general

import (
	"fmt"
	"io"
	"os"
	"sync"
)

// ---- a lock that pact has never heard of ----

type Spin struct{ held bool }

//pact:assume nopanic
//pact:assume provides Locked(l) && Inside(l)
func (l *Spin) Acquire() {}

//pact:assume nopanic
//pact:requires Locked(l) && Inside(l)
func (l *Spin) Release() {
	//pact:use Locked(l) && Inside(l)
}

//pact:owned
type state struct{ term, vote int }

type Node struct {
	//pact:where Inside(mu) = Own(st)
	mu Spin
	//pact:const
	st *state
}

func NewNode() *Node { return &Node{st: &state{}} }

func (n *Node) Bump() {
	n.mu.Acquire()
	defer n.mu.Release()
	n.st.term++
}

//pact:requires Locked(n.mu) && Inside(n.mu) && n != nil
func (n *Node) finish() {
	defer n.mu.Release()
	n.st.vote = 0
}

func (n *Node) ViaHelper() {
	n.mu.Acquire()
	n.finish()
}

// ---- an embedded mutex ----

type Counter struct {
	//pact:guards Own(st)
	sync.Mutex
	//pact:const
	st *state
}

func (c *Counter) Inc() {
	c.Lock()
	defer c.Unlock()
	c.st.term++
}

// A mutex that nobody described is left alone.
type plain struct {
	mu sync.Mutex
	n  int
}

func (p *plain) cond() *sync.Cond { return sync.NewCond(&p.mu) }
func (p *plain) lockOnly()        { p.mu.Lock() }
func (p *plain) unlock()          { p.mu.Unlock() }

// ---- a new abstract token: a semaphore that hands out slots ----

//pact:abstract Slot(s any)
//pact:permit Disk(p *Pool)

type Sem struct{}

//pact:assume provides Slot(s) if err == nil
func (s *Sem) Take() (err error) { return nil }

//pact:requires Slot(s)
func (s *Sem) Put() {}

type Pool struct {
	//pact:where Slot(sem) = Slots(tab)
	sem Sem
	//pact:const
	tab *Pool
}

//pact:permit Slots(p *Pool)

//pact:borrows Slots(p)
func (p *Pool) write() {}

func (p *Pool) Do() error {
	if err := p.sem.Take(); err != nil {
		return err
	}
	p.tab.write()
	p.sem.Put()
	return nil
}

// ---- rules on operations ----

//pact:permit Writer(j *journal)

//pact:on new provides Writer(v)
//pact:on write borrows Writer(v)
type journal struct {
	n int
}

func makeJournal() int {
	j := &journal{}
	j.n = 1
	return peek(j) // reading needs nothing
}

func peek(j *journal) int { return j.n }

//pact:on copy never
//pact:on addr never
type once struct{ done bool }

func useOnce() bool {
	o := once{}
	return o.done
}

//pact:permit Turn(n int)

//pact:on send requires Turn(v)
//pact:on recv provides Turn(v) if ok
type turns chan int

//pact:requires Turn(n)
func play(n int) {}

func pass(c turns, n int) {
	//pact:assume Turn(n)
	c <- n
	if m, ok := <-c; ok {
		play(m)
	}
	for m := range c {
		play(m)
	}
}

// ---- rules ----

//pact:fact Durable(l *Log, n int)
//pact:rule Durable(l, n) && m <= n gives Durable(l, m)

//pact:fact Applied(l *Log, n int)
//pact:rule Applied(l, n) gives Durable(l, n)

type Log struct{}

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

//pact:assume provides Applied(l, n)
func (l *Log) Apply(n int) {}

//pact:requires Durable(l, n)
func ack(l *Log, n int) {}

func batch(l *Log, lo, hi int) {
	if lo > hi {
		return
	}
	if l.Sync(hi) == nil {
		ack(l, hi)
		ack(l, lo) // follows from lo <= hi
	}
	l.Apply(lo)
	ack(l, lo)
}

//pact:permit Draft(n int)
//pact:fact Published(n int)
//pact:rule Draft(n) becomes Published(n)

//pact:requires Published(n)
func read(n int) {}

func publish(n int) {
	//pact:assume Draft(n)
	//pact:turn Draft(n) into Published(n)
	read(n)
	read(n)
}

func freeze() int {
	s := &state{}
	s.term = 1
	//pact:freeze s
	go func() { fmt.Println(s.term) }()
	return s.term
}

// ---- read-only permits ----

type RW struct {
	//pact:guards Own(st)
	mu sync.RWMutex
	//pact:const
	st *state
}

//pact:borrows read Own(s)
func sum(s *state) int { return s.term + s.vote }

func (r *RW) Sum() int {
	r.mu.RLock()
	defer r.mu.RUnlock()
	return sum(r.st)
}

func (r *RW) Set() int {
	r.mu.Lock()
	defer r.mu.Unlock()
	r.st.term = 1
	return sum(r.st) // the full permit is enough
}

func (r *RW) Try() {
	if r.mu.TryLock() {
		defer r.mu.Unlock()
		r.st.term = 2
	}
}

// ---- never ----

type hash struct{ sum byte }

//pact:noescape p
//pact:never write(p)
func (h *hash) Write(p []byte) (int, error) {
	for _, b := range p {
		h.sum += b
	}
	q := p[1:]
	if len(q) > 0 {
		h.sum ^= q[0]
	}
	s := string(p)
	last = s // a string is a copy
	return len(p), nil
}

var last string

var _ io.Writer = (*hash)(nil)

//pact:noescape b
func tee(f *os.File, w io.Writer, b []byte) error {
	if _, err := f.Write(b); err != nil {
		return err
	}
	_, err := w.Write(b)
	return err
}

//pact:noescape b
func dup(b []byte) []byte { return append([]byte(nil), b...) }

type keeper struct{ last []byte }

func (k *keeper) Write(p []byte) (int, error) { k.last = p; return len(p), nil }

// An assumption about an interface asks nothing of its implementations.
var _ io.Writer = (*keeper)(nil)

// A promise about a function argument can be relied on.
//
//pact:noescape b
//pact:fn f noescape p
func lend(b []byte, f func(p []byte)) { f(b) }

func lends(b []byte) (n int) {
	lend(b, func(p []byte) { n = len(p) })
	return n
}
