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

func inVariable() {
	var e envelope
	e.open()
	p := &e
	p.seal()
	e.open()
	(&e).seal()
	e.address()
}

func eachTime(n int) {
	for range n {
		var e envelope
		e.address()
		e.open()
		if n > 3 {
			e.seal()
			continue
		}
		e.seal()
	}
}

func named() {
	e := envelope{n: 1}
	e.open()
	//pact:assert Unsealed(&e)
	func() { e.seal() }()
}

type parcel struct{ e envelope }

func inField(p *parcel) {
	p.e.open()
	(&p.e).seal()
}

type quiet[T any] interface {
	*T
	//pact:requires recv != nil
	//pact:nopanic
	hush()
}

//pact:requires e != nil
//pact:nopanic
func (e *envelope) hush() { e.n = 0 }

//pact:nopanic
func hushed[T any, P quiet[T]](x T) { P(&x).hush() }

func viaTypeParam() { hushed(envelope{}) }

//pact:nopanic
func boxed[T any](x T, into []any) []any { return append(into, any(x)) }

//pact:assume nopanic
//pact:borrows Unsealed(e)
func (e *envelope) stamp[T any](x T) {}

func stamped() {
	var e envelope
	e.open()
	e.stamp[int](1)
	e.stamp("x")
	e.seal()
}

//pact:permit Counted(mu sync.Mutex)

//pact:on new provides Counted(v.mu)
//pact:on read borrows read Counted(v.mu)
//pact:on write borrows Counted(v.mu)
type tally struct {
	//pact:guards Counted(mu)
	mu sync.Mutex
	n  int
}

func (t *tally) add() {
	t.mu.Lock()
	defer t.mu.Unlock()
	t.n++
}

func tallies() (*tally, *tally) {
	var t tally
	t.add()
	u := new(tally)
	u.add()
	return u, &tally{}
}

//pact:must Ready(n int)

//pact:assume provides Ready(n) if ok && err == nil
func prepare2(n int) (ok bool, err error) { return true, nil }

//pact:requires Ready(n)
func consumeReady(n int) {
	//pact:use Ready(n)
}

func conjunctionGuard(n int) {
	ok, err := prepare2(n)
	if ok && err == nil {
		consumeReady(n)
	}
}

func taggedSwitch(n int) {
	ok, err := prepare2(n)
	switch err {
	case nil:
		switch ok {
		case true:
			consumeReady(n)
		}
	}
}

//pact:requires n >= -1
//pact:provides r >= -2
func negLit(n int) (r int) { return n }

func useNegLit() {
	_ = negLit(-1)
}

func goFuncLitParam(n int) {
	ok, err := prepare2(n)
	if ok && err == nil {
		go func(a int) {
			//pact:requires Ready(a)
			consumeReady(a)
		}(n)
	}
}

//pact:requires s == "http://a or b if c"
func needURL(s string) {}

func passURL() {
	needURL("http://a or b if c")
}

//pact:nopanic
func sliceConstArray() []int {
	var a [4]int
	return a[1:3]
}

//pact:nopanic
func nonNilMutex() {
	m := new(sync.Mutex)
	m.Lock()
	m.Unlock()
}

//pact:requires Ready(n)
func idxOnce(n int) int {
	consumeReady(n)
	return 0
}

func compoundOnce(a []int, n int) {
	ok, err := prepare2(n)
	if ok && err == nil {
		a[idxOnce(n)] += 1
	}
}

type bufHolder struct {
	buf  []byte
	flag bool
}

//pact:never write(buf)
func (h *bufHolder) initStruct(buf []byte) {
	*h = bufHolder{buf: buf, flag: true}
}

//pact:never write(buf)
func (h *bufHolder) initField(buf []byte) {
	h.buf = buf
	h.flag = true
}

//pact:never write(buf)
func storeInSlice(buf []byte) {
	s := [][]byte{buf}
	s[0] = nil
}

//pact:never write(p)
func storePtr(dst **int, p *int) {
	*dst = p
}
