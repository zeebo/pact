// Guards for the fixes in FIXES.md. Every verdict here is right at 6d67920
// and has to stay as it is: the h* functions are wrong and reported, the g*
// functions are fine and accepted.
package v36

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

// ---- append on a slice of Replica: each h* overwrites an element that r points to ----

// two appends on one base
func h01(n int, a, b *Log) {
	rs := make([]Replica, 0, 4)
	x := append(rs, Replica{log: a})
	r := &x[0]
	if r.log.Sync(n) != nil {
		return
	}
	_ = append(rs, Replica{log: b})
	r.ack(n)
}

// an older copy of the slice grows on its own
func h02(n int, a, b *Log) {
	rs := make([]Replica, 0, 4)
	old := rs
	rs = append(rs, Replica{log: a})
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	old = append(old, Replica{log: b})
	r.ack(n)
}

// a reslice past len shows a slot that the next append fills
func h03(n int, a, b *Log) {
	rs := make([]Replica, 0, 4)
	rs = append(rs, Replica{log: a})
	ys := rs[:2]
	r := &ys[1]
	if r.log.Sync(n) != nil {
		return
	}
	rs = append(rs, Replica{log: b})
	r.ack(n)
}

// truncate and refill
func h04(n int, a, b *Log) {
	rs := []Replica{{log: a}}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	rs = rs[:0]
	rs = append(rs, Replica{log: b})
	r.ack(n)
}

// a local that starts as a shorter view of a parameter
func h05(rs []Replica, n int, b *Log) {
	if len(rs) < 2 {
		return
	}
	r := &rs[1]
	if r.log.Sync(n) != nil {
		return
	}
	short := rs[:1]
	short = append(short, Replica{log: b})
	r.ack(n)
}

// the older copy grows inside a closure
func h06(n int, a, b *Log) {
	rs := make([]Replica, 0, 4)
	old := rs
	grow := func(l *Log) { old = append(old, Replica{log: l}) }
	rs = append(rs, Replica{log: a})
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	grow(b)
	r.ack(n)
}

type Group struct{ members []Replica }

// a copied struct shares the backing array of its slice field
func h07(g *Group, n int, a, b *Log) {
	g.members = make([]Replica, 0, 4)
	h := *g
	g.members = append(g.members, Replica{log: a})
	r := &g.members[0]
	if r.log.Sync(n) != nil {
		return
	}
	h.members = append(h.members, Replica{log: b})
	r.ack(n)
}

// the parameter may be a shorter view of the caller's slice
func h08(rs []Replica, b *Log) []Replica { return append(rs, Replica{log: b}) }

// ---- a user lock type used the way the guide shows ----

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

type Counter struct {
	//pact:guards Own(st)
	mu Spin
	//pact:const
	st *state
}

func (c *Counter) g01() {
	if c.st == nil {
		return
	}
	c.mu.Acquire()
	defer c.mu.Release()
	c.st.term++
}

type ECounter struct {
	//pact:guards Own(st)
	Spin
	//pact:const
	st *state
}

func (c *ECounter) g02() {
	if c.st == nil {
		return
	}
	c.Acquire()
	c.st.term++
	c.Release()
}

type PCounter struct {
	//pact:guards Own(st)
	mu *Spin
	//pact:const
	st *state
}

func g03() *PCounter { return &PCounter{mu: new(Spin), st: &state{}} }

func g04() *PCounter { return &PCounter{mu: &Spin{}, st: &state{}} }

func (c *PCounter) g05() {
	if c.mu == nil || c.st == nil {
		return
	}
	c.mu.Acquire()
	defer c.mu.Release()
	c.st.term++
}

// ---- generic code that only touches its own values ----

type Cell[T any] struct{ v T }

func wrap[T any](v T) Cell[T] {
	var c Cell[T]
	c.v = v
	return c
}

func g06(l *Log) Cell[Replica] { return wrap(Replica{log: l}) }

func newCell[T any](v T) *Cell[T] { return &Cell[T]{v: v} }

func g07(l *Log) *Cell[Replica] { return newCell(Replica{log: l}) }

func pair[T any](a, b T) [2]T {
	var out [2]T
	out[0], out[1] = a, b
	return out
}

func g08(l *Log) [2]Replica { return pair(Replica{log: l}, Replica{log: l}) }

func count[S ~[]E, E any](s S) int { return len(s) }

func g09(rs []Replica) int { return count(rs) }

func collect[T any](n int, f func(int) T) []T {
	var out []T
	for i := range n {
		out = append(out, f(i))
	}
	return out
}

func g10(ls []*Log) []Replica {
	return collect(len(ls), func(i int) Replica { return Replica{log: ls[i]} })
}

// ---- a deferred call that can't recover leaves unnamed results alone ----

type Pos struct {
	//pact:invariant v > 0
	v int
}

type Box[T any] struct {
	mu sync.Mutex
	v  T
}

func (b *Box[T]) Get() T {
	b.mu.Lock()
	defer b.mu.Unlock()
	return b.v
}

func g11(b *Box[Pos]) Pos { return b.Get() }

var calls int

func logged[T any](f func() T) T {
	defer func() { calls++ }() // can't recover
	return f()
}

func g12(p Pos) Pos { return logged(func() Pos { return p }) }
