package cf1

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

// append into the backing array of an element that a pointer still refers to
func viaAppend(rs []Replica, n int, other *Log) {
	if len(rs) == 0 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	rs = append(rs[:0], Replica{log: other})
	r.ack(n)
}

func viaCopy(rs []Replica, n int, other *Log) {
	if len(rs) == 0 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	copy(rs, []Replica{{log: other}})
	r.ack(n)
}

func viaIndex(rs []Replica, n int, other *Log) {
	if len(rs) == 0 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	rs[0] = Replica{log: other}
	r.ack(n)
}

func viaSwap(rs []Replica, n int) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	rs[0], rs[1] = rs[1], rs[0]
	r.ack(n)
}

func viaReverse(rs []Replica, n int) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	slices.Reverse(rs)
	r.ack(n)
}

func viaSort(rs []Replica, n int) {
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

func viaDelete(rs []Replica, n int) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	rs = slices.Delete(rs, 0, 1)
	r.ack(n)
}

func viaRange(rs []Replica, n int, others []Replica) {
	if len(rs) == 0 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	for _, rs[0] = range others {
	}
	r.ack(n)
}

func viaDeref(r *Replica, n int, other *Log) {
	if r.log.Sync(n) != nil {
		return
	}
	*r = Replica{log: other}
	r.ack(n)
}

type Outer struct{ in Replica }

func viaOuter(o *Outer, n int, other *Log) {
	r := &o.in
	if r.log.Sync(n) != nil {
		return
	}
	*o = Outer{in: Replica{log: other}}
	r.ack(n)
}

// array of replicas inside a struct behind a pointer
type Arr struct{ rs [2]Replica }

func viaArrayField(a *Arr, n int, other *Log) {
	r := &a.rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	a.rs = [2]Replica{{log: other}}
	r.ack(n)
}

// channel receive into an element
func viaRecv(rs []Replica, n int, ch chan Replica) {
	if len(rs) == 0 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	rs[0] = <-ch
	r.ack(n)
}

// map values are fine to overwrite, but pointers to const fields via a local copy
func viaLocal(n int, a, b *Log) {
	r := Replica{log: a}
	p := &r
	if p.log.Sync(n) != nil {
		return
	}
	r = Replica{log: b}
	p.ack(n)
}

func viaLocalField(n int, a, b *Log) {
	r := Replica{log: a}
	p := &r
	if p.log.Sync(n) != nil {
		return
	}
	r.log = b
	p.ack(n)
}

// method with value receiver that sets a const field on its copy is fine;
// pointer receiver setting through a helper generic
func setAny[T any](p *T, v T) { *p = v }

func viaGeneric(r *Replica, n int, other *Log) {
	if r.log.Sync(n) != nil {
		return
	}
	setAny(r, Replica{log: other})
	r.ack(n)
}
