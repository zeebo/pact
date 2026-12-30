package v09

import (
	"slices"
	"sort"
)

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

// ---- generic containers that hold T by value ----

type Cell[T any] struct{ v T }

func (c *Cell[T]) Set(v T) { c.v = v }
func (c *Cell[T]) Ptr() *T { return &c.v }

type Pair[T any] struct{ a, b T }

func (p *Pair[T]) Swap() { p.a, p.b = p.b, p.a }

type Arr[T any] struct{ xs [2]T }

func (a *Arr[T]) Put(i int, v T) { a.xs[i&1] = v }

func setArr[T any](p *[2]T, v T) { p[0] = v }

func setField[T any](c *Cell[T], v T) { c.v = v }

// c*: r.log changes behind r

func c01(n int, a, b *Log) {
	c := &Cell[Replica]{v: Replica{log: a}}
	r := c.Ptr()
	if r.log.Sync(n) != nil {
		return
	}
	c.Set(Replica{log: b})
	r.ack(n)
}

func c02(n int, a, b *Log) {
	p := &Pair[Replica]{a: Replica{log: a}, b: Replica{log: b}}
	r := &p.a
	if r.log.Sync(n) != nil {
		return
	}
	p.Swap()
	r.ack(n)
}

func c03(n int, a, b *Log) {
	x := &Arr[Replica]{}
	x.Put(0, Replica{log: a})
	r := &x.xs[0]
	if r.log.Sync(n) != nil {
		return
	}
	x.Put(0, Replica{log: b})
	r.ack(n)
}

func c04(n int, a, b *Log) {
	arr := &[2]Replica{{log: a}}
	r := &arr[0]
	if r.log.Sync(n) != nil {
		return
	}
	setArr(arr, Replica{log: b})
	r.ack(n)
}

func c05(n int, a, b *Log) {
	c := &Cell[Replica]{v: Replica{log: a}}
	r := &c.v
	if r.log.Sync(n) != nil {
		return
	}
	setField(c, Replica{log: b})
	r.ack(n)
}

func c06(rs []Replica, n int) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	sort.Slice(rs, func(i, j int) bool { return i > j })
	r.ack(n)
}

func c07(rs []Replica, n int, other *Log) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	rs = slices.Insert(rs, 0, Replica{log: other})
	r.ack(n)
}

func c08(rs []Replica, n int, other *Log) {
	if len(rs) < 2 {
		return
	}
	r := &rs[1]
	if r.log.Sync(n) != nil {
		return
	}
	short := rs[:1]
	_ = append(short, Replica{log: other}) // overwrites rs[1]
	r.ack(n)
}

func c09(rs []Replica, n int, other *Log) {
	if len(rs) < 2 {
		return
	}
	r := &rs[1]
	if r.log.Sync(n) != nil {
		return
	}
	short := rs[:1:2]
	_ = append(short, Replica{log: other}) // cap 2: still overwrites rs[1]
	r.ack(n)
}

// ok*: idiomatic code that changes no existing element

func ok01(ls []*Log) []Replica {
	var rs []Replica
	for _, l := range ls {
		rs = append(rs, Replica{log: l})
	}
	return rs
}

func ok02(ls []*Log) []Replica {
	rs := make([]Replica, 0, len(ls))
	for _, l := range ls {
		rs = append(rs, Replica{log: l})
	}
	return rs
}

func ok03(rs []Replica, l *Log) []Replica {
	return append(rs[:len(rs):len(rs)], Replica{log: l})
}

func ok04(rs []Replica, l *Log) []Replica {
	return append(slices.Clip(rs), Replica{log: l})
}

func ok05(rs []Replica) []Replica { return slices.Clone(rs) }

func ok06(l *Log) *Cell[Replica] { return &Cell[Replica]{v: Replica{log: l}} }

func ok07(rs []Replica, l *Log) []Replica { return append(rs, Replica{log: l}) }

type Group struct{ members []Replica }

func (g *Group) Add(l *Log) { g.members = append(g.members, Replica{log: l}) }
