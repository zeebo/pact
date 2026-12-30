// Probes for the append rule of 0ce8742 (check/slice.go). Each a* overwrites an
// element that r points to after Durable(r.log, n) was established.
package v42

import "slices"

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

// a generic function that returns the front of a new array and hands out the back
func split[T any](n int, rest *[]T) []T {
	buf := make([]T, 2*n)
	*rest = buf[n:]
	return buf[:n]
}

func a01(n int, b *Log) {
	var rest []Replica
	x := split(1, &rest)
	r := &rest[0]
	if r.log.Sync(n) != nil {
		return
	}
	x = append(x, Replica{log: b}) // writes rest[0]
	r.ack(n)
}

// the same, appending in the call expression
func a02(n int, b *Log) {
	var rest []Replica
	r0 := split(1, &rest)
	_ = r0
	r := &rest[0]
	if r.log.Sync(n) != nil {
		return
	}
	var rest2 []Replica
	_ = append(split(1, &rest2), Replica{log: b})
	r.ack(n)
}

type Arena[T any] struct{ spare []T }

func (a *Arena[T]) Take(n int) []T {
	buf := make([]T, 2*n)
	a.spare = buf[n:]
	return buf[:n]
}

func a03(a *Arena[Replica], n int, b *Log) {
	x := a.Take(1)
	r := &a.spare[0]
	if r.log.Sync(n) != nil {
		return
	}
	x = append(x, Replica{log: b})
	r.ack(n)
}

// a fresh result that is shorter than its own capacity, with a pointer made inside
func front[T any](keep **T) []T {
	buf := make([]T, 2, 4)
	*keep = &buf[1]
	return buf[:1]
}

func a04(n int, b *Log) {
	var r *Replica
	x := front(&r)
	if r == nil || r.log.Sync(n) != nil {
		return
	}
	x = append(x, Replica{log: b})
	r.ack(n)
}

// High and Max are the same text and different values
func a05(rs []Replica, n int, b *Log) {
	if len(rs) < 2 {
		return
	}
	r := &rs[1]
	if r.log.Sync(n) != nil {
		return
	}
	i := 0
	next := func() int { i++; return i }
	_ = append(rs[:next():next()], Replica{log: b}) // rs[:1:2]
	r.ack(n)
}

// a local that is fresh, with a longer view taken before the append
func a06(n int, b *Log) {
	rs := make([]Replica, 1, 4)
	full := rs[:2]
	r := &full[1]
	if r.log.Sync(n) != nil {
		return
	}
	rs = append(rs, Replica{log: b})
	r.ack(n)
}

// the longer view is taken through a call that returns its argument
func whole[T any](s []T) []T { return s[:cap(s)] }

func a07(n int, b *Log) {
	rs := make([]Replica, 1, 4)
	r := &whole(rs)[1]
	if r.log.Sync(n) != nil {
		return
	}
	rs = append(rs, Replica{log: b})
	r.ack(n)
}

// append in a loop; the alias is taken at the end of the body
func a08(n int, ls []*Log) {
	var rs []Replica
	var r *Replica
	for _, l := range ls {
		rs = append(rs, Replica{log: l})
		if r != nil {
			r.ack(n)
		}
		full := rs[:cap(rs)]
		if len(full) > len(rs) {
			r = &full[len(rs)]
			if r.log.Sync(n) != nil {
				return
			}
		}
	}
}

// slices.Grow keeps the array when there is room
func a09(n int, b *Log) {
	rs := make([]Replica, 1, 4)
	ys := slices.Grow(rs, 1)[:2]
	r := &ys[1]
	if r.log.Sync(n) != nil {
		return
	}
	rs = append(rs, Replica{log: b})
	r.ack(n)
}

// tail append in a return, after a longer view was handed out
func a10(n int, b *Log, out *[]Replica) []Replica {
	rs := make([]Replica, 1, 4)
	*out = rs[:2]
	return append(rs, Replica{log: b})
}

// goto makes the alias run before the append
func a11(n int, b *Log) {
	rs := make([]Replica, 1, 4)
	var r *Replica
	first := true
again:
	if !first {
		rs = append(rs, Replica{log: b})
		r.ack(n)
		return
	}
	full := rs[:2]
	r = &full[1]
	if r.log.Sync(n) != nil {
		return
	}
	first = false
	goto again
}

// the alias is made in a deferred call's arguments
func a12(n int, b *Log) {
	rs := make([]Replica, 1, 4)
	hold := func(full []Replica) {}
	defer hold(rs[:2])
	rs = append(rs, Replica{log: b})
}

// fine: ok* build a slice and never show a slot before filling it

func ok01(ls []*Log) []Replica {
	var rs []Replica
	for _, l := range ls {
		rs = append(rs, Replica{log: l})
	}
	return rs
}

func ok02(ls []*Log) (rs []Replica) {
	rs = make([]Replica, 0, len(ls))
	for _, l := range ls {
		rs = append(rs, Replica{log: l})
	}
	return
}

func ok03(ls []*Log, n int) []Replica {
	var rs []Replica
	for _, l := range ls {
		rs = append(rs, Replica{log: l})
		r := &rs[len(rs)-1] // a pointer to an element that exists
		if r.log.Sync(n) == nil {
			r.ack(n)
		}
	}
	return rs
}
