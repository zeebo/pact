// FreshRet and pointer lock fields at a7d7642.
package v60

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

var last *Replica

func (r *Replica) remember() { last = r }

// ---- results that are not the only reference ----

func stash[T any](keep *[]T, s []T) { *keep = s[:cap(s)] }

func f01[T any](keep *[]T) []T {
	buf := make([]T, 1, 4)
	stash(keep, buf)
	return buf
}

func a01(n int, b *Log) {
	var full []Replica
	x := f01(&full)
	r := &full[1]
	if r.log.Sync(n) != nil {
		return
	}
	x = append(x, Replica{log: b})
	r.ack(n)
}

func f02[T any](ch chan []T) []T {
	buf := make([]T, 1, 4)
	ch <- buf
	return buf
}

func a02(n int, b *Log) {
	ch := make(chan []Replica, 1)
	x := f02(ch)
	full := (<-ch)[:2]
	r := &full[1]
	if r.log.Sync(n) != nil {
		return
	}
	x = append(x, Replica{log: b})
	r.ack(n)
}

// a named result, with the longer view stored before returning
func f03[T any](keep *[]T) (out []T) {
	out = make([]T, 1, 4)
	*keep = out[:2]
	return
}

func a03(n int, b *Log) {
	var full []Replica
	x := f03(&full)
	r := &full[1]
	if r.log.Sync(n) != nil {
		return
	}
	x = append(x, Replica{log: b})
	r.ack(n)
}

// fresh if the argument is nil, with the longer view stored
func f04[T any](s []T, keep *[]T) []T {
	if s == nil {
		s = make([]T, 1, 4)
	}
	*keep = s[:cap(s)]
	return s
}

func a04(n int, b *Log) {
	var full []Replica
	x := f04[Replica](nil, &full)
	if len(full) < 2 {
		return
	}
	r := &full[1]
	if r.log.Sync(n) != nil {
		return
	}
	x = append(x, Replica{log: b})
	r.ack(n)
}

// an element pointer made by a method call, then a shorter result
func f05[K comparable](k K) []Replica {
	buf := make([]Replica, 2, 4)
	buf[1].remember()
	buf = append(buf[:1])
	return buf
}

func a05(n int, b *Log) {
	x := f05(0)
	r := last
	if r == nil || r.log.Sync(n) != nil {
		return
	}
	x = append(x, Replica{log: b})
	r.ack(n)
}

// one generic function passes the result of another along and keeps a view
func inner[T any]() []T { return make([]T, 1, 4) }

func f06[T any](keep *[]T) []T {
	x := inner[T]()
	*keep = x[:2]
	return x
}

func a06(n int, b *Log) {
	var full []Replica
	x := f06(&full)
	r := &full[1]
	if r.log.Sync(n) != nil {
		return
	}
	x = append(x, Replica{log: b})
	r.ack(n)
}

// fine: really fresh
func g01[T any](n int) []T { return make([]T, 0, n) }

func ok01(ls []*Log) []Replica {
	x := g01[Replica](len(ls))
	for _, l := range ls {
		x = append(x, Replica{log: l})
	}
	return x
}

// ---- a pointer lock field and names made before it was stored ----

//pact:owned
type state struct{ term int }

type PNode struct {
	//pact:guards Own(st)
	mu *sync.Mutex
	//pact:const
	st *state
}

type holder struct{ m *sync.Mutex }

func p01() {
	m := new(sync.Mutex)
	h := holder{m: m}
	n := &PNode{mu: m, st: &state{}}
	n.mu.Lock()
	defer n.mu.Unlock()
	h.m.Unlock()
	n.st.term++
	h.m.Lock()
}

func p02() {
	m := new(sync.Mutex)
	var l sync.Locker = m
	n := &PNode{mu: m, st: &state{}}
	n.mu.Lock()
	defer n.mu.Unlock()
	l.Unlock()
	n.st.term++
	l.Lock()
}

func p03() {
	m := new(sync.Mutex)
	pp := &m
	n := &PNode{mu: m, st: &state{}}
	n.mu.Lock()
	defer n.mu.Unlock()
	(*pp).Unlock()
	n.st.term++
	(*pp).Lock()
}

func p04() {
	m := new(sync.Mutex)
	arr := [1]*sync.Mutex{m}
	n := &PNode{mu: m, st: &state{}}
	n.mu.Lock()
	defer n.mu.Unlock()
	arr[0].Unlock()
	n.st.term++
	arr[0].Lock()
}

func p05() {
	m := new(sync.Mutex)
	n1 := &PNode{mu: m, st: &state{}}
	n2 := &PNode{mu: n1.mu, st: &state{}}
	n1.mu.Lock()
	defer n1.mu.Unlock()
	n2.mu.Unlock()
	n1.st.term++
	n2.mu.Lock()
}

func p06() {
	m := new(sync.Mutex)
	n := &PNode{mu: m, st: &state{}}
	n.mu.Lock()
	defer n.mu.Unlock()
	m.Unlock()
	n.st.term++
	m.Lock()
}

func p07() (*PNode, *sync.Mutex) {
	m := new(sync.Mutex)
	return &PNode{mu: m, st: &state{}}, m
}

func p08() *PNode {
	m := new(sync.Mutex)
	n := &PNode{mu: m, st: &state{}}
	go func() { m.Lock() }()
	return n
}

// fine
func pok1() *PNode {
	m := new(sync.Mutex)
	n := &PNode{mu: m, st: &state{}}
	n.mu.Lock()
	defer n.mu.Unlock()
	n.st.term = 1
	return n
}
