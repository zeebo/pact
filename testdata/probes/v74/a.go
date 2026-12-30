// More results of generic functions that are not the only reference, a7d7642.
// Each a* appends to the result after another reference was used for a fact.
package v74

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

var hook func()

// a method value on an element
func f01[K comparable](k K) []Replica {
	buf := make([]Replica, 2, 4)
	g := buf[1].remember
	g()
	return buf[:1]
}

func f02[K comparable](k K) []Replica {
	buf := make([]Replica, 2, 4)
	defer buf[1].remember()
	return buf[:1]
}

// range with a pointer made from the index
func f03[K comparable](k K) []Replica {
	buf := make([]Replica, 2, 4)
	for i := range buf {
		buf[i].remember()
	}
	return buf[:1]
}

// a second slice variable made before
func f04[T any](keep *[]T) []T {
	var buf, alias []T
	buf = make([]T, 1, 4)
	alias = buf
	*keep = alias[:2]
	return buf
}

// the longer view goes out as the second result
func f05[T any]() ([]T, []T) {
	buf := make([]T, 1, 4)
	return buf, buf[:2]
}

// kept by a closure that runs later
func f06[T any](reg func(func() []T)) []T {
	buf := make([]T, 1, 4)
	reg(func() []T { return buf[:2] })
	return buf
}

// a struct that holds it
type holder[T any] struct{ s []T }

func f07[T any](h *holder[T]) []T {
	buf := make([]T, 1, 4)
	*h = holder[T]{buf}
	return buf
}

// append makes the alias
func f08[T any](keep *[][]T) []T {
	buf := make([]T, 1, 4)
	*keep = append(*keep, buf)
	return buf
}

// the method of a generic type keeps it
type pool[T any] struct{ all [][]T }

func (p *pool[T]) get() []T {
	buf := make([]T, 1, 4)
	p.all = append(p.all, buf)
	return buf
}

// fresh only on one path
func f10[T any](keep *[]T, c bool) []T {
	buf := make([]T, 1, 4)
	if c {
		*keep = buf
	}
	return buf
}

func a01(n int, b *Log) {
	x := f01(0)
	r := last
	if r == nil || r.log.Sync(n) != nil {
		return
	}
	x = append(x, Replica{log: b})
	r.ack(n)
}

func a02(n int, b *Log) {
	x := f02(0)
	r := last
	if r == nil || r.log.Sync(n) != nil {
		return
	}
	x = append(x, Replica{log: b})
	r.ack(n)
}

func a03(n int, b *Log) {
	x := f03(0)
	r := last
	if r == nil || r.log.Sync(n) != nil {
		return
	}
	x = append(x, Replica{log: b})
	r.ack(n)
}

func a04(n int, b *Log) {
	var full []Replica
	x := f04(&full)
	r := &full[1]
	if r.log.Sync(n) != nil {
		return
	}
	x = append(x, Replica{log: b})
	r.ack(n)
}

func a05(n int, b *Log) {
	x, full := f05[Replica]()
	r := &full[1]
	if r.log.Sync(n) != nil {
		return
	}
	x = append(x, Replica{log: b})
	r.ack(n)
}

func a06(n int, b *Log) {
	var get func() []Replica
	x := f06(func(g func() []Replica) { get = g })
	full := get()
	r := &full[1]
	if r.log.Sync(n) != nil {
		return
	}
	x = append(x, Replica{log: b})
	r.ack(n)
}

func a07(n int, b *Log) {
	var h holder[Replica]
	x := f07(&h)
	full := h.s[:2]
	r := &full[1]
	if r.log.Sync(n) != nil {
		return
	}
	x = append(x, Replica{log: b})
	r.ack(n)
}

func a08(n int, b *Log) {
	var all [][]Replica
	x := f08(&all)
	full := all[0][:2]
	r := &full[1]
	if r.log.Sync(n) != nil {
		return
	}
	x = append(x, Replica{log: b})
	r.ack(n)
}

func a09(n int, b *Log) {
	var p pool[Replica]
	x := p.get()
	full := p.all[0][:2]
	r := &full[1]
	if r.log.Sync(n) != nil {
		return
	}
	x = append(x, Replica{log: b})
	r.ack(n)
}

func a10(n int, b *Log) {
	var keep []Replica
	x := f10(&keep, true)
	full := keep[:2]
	r := &full[1]
	if r.log.Sync(n) != nil {
		return
	}
	x = append(x, Replica{log: b})
	r.ack(n)
}
