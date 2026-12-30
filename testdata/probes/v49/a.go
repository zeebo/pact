// Variants for the generic checks of 0ce8742. Every b* must be reported.
package v49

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

//pact:on copy never
type Once struct{ done bool }

type Pos struct {
	//pact:invariant v > 0
	v int
}

type Acker interface{ Ack(n int) }

type impl struct{ l *Log }

//pact:requires Durable(i.l, n)
func (i impl) Ack(n int) {}

// ---- core types ----

type SliceOf[E any] interface{ ~[]E }

type Sized[E any] interface {
	SliceOf[E]
	Len() int
}

func c01[S SliceOf[E], E any](s S, v E) { s[0] = v }

func c02[S Sized[E], E any](s S, v E) { s[0] = v }

func c03[P ~*[4]E, E any](p P, v E) { p[0] = v }

func c04[C ~chan E, E any](c C) E {
	close(c)
	return <-c
}

func c05[A ~[4]E, E any]() A {
	var a A
	return a
}

func c06[S ~[]*E, E any](s S, v E) { *s[0] = v }

type Box[S ~[]E, E any] struct{ s S }

func (b *Box[S, E]) Set(v E) { b.s[0] = v }

func c08[S ~[]E, E any](s S, v E) { []E(s)[0] = v }

func c09[S ~[]E, E any](s S, f func(E)) {
	for _, v := range s {
		f(v)
	}
}

func c10[M ~map[K]V, K comparable, V any](m M) (out []V) {
	for _, v := range m {
		out = append(out, v)
	}
	return
}

func c11[S ~[]E, E any](n int) S { return S(make([]E, n)) }

func c12[S ~[]E, E any](s S) S { return s[:cap(s)] }

type named []Replica

func (n named) Len() int { return len(n) }

func b01(rs []Replica, o Replica)               { c01(rs, o) }
func b02(rs named, o Replica)                   { c02(rs, o) }
func b03(p *[4]Replica, o Replica)              { c03(p, o) }
func b04() Pos                                  { return c04(make(chan Pos)) }
func b05() [4]Pos                               { return c05[[4]Pos]() }
func b06(rs []*Replica, o Replica)              { c06(rs, o) }
func b07(b *Box[[]Replica, Replica], o Replica) { b.Set(o) }
func b08(rs []Replica, o Replica)               { c08(rs, o) }
func b09(os []Once)                             { c09(os, func(Once) {}) }
func b10(m map[string]Once) []Once              { return c10(m) }
func b11() Pos                                  { return c11[[]Pos](1)[0] }
func b12(p Pos) Pos {
	s := make([]Pos, 0, 4)
	s = append(s, p)
	return c12(s)[3]
}

// ---- the summary ----

func swallow() { recover() }

func s01[T any](f func() T) T {
	defer swallow()
	return f()
}

func s02[T any](f func() T) T {
	return func() T {
		defer func() { recover() }()
		return f()
	}()
}

func s03[T any](f func() T) (T, bool) {
	defer func() { recover() }()
	return f(), true
}

func s04[T any](f func() T) [1]T {
	defer func() { recover() }()
	return [1]T{f()}
}

func s05[T any](x any) (t T) {
	switch v := x.(type) {
	case T:
		return v
	}
	panic("no")
}

func to[T any](x any) T { return x.(T) }

func s06[T any](x any) T { return to[T](x) }

type Conv[T any] struct{}

func (Conv[T]) From(x any) T { return any(x).(T) }

type Cell[T any] struct {
	v     T
	inner struct{ v T }
	arr   [2]struct{ v T }
}

func (c *Cell[T]) s08(v T)  { c.inner.v = v }
func (c *Cell[T]) s09(v T)  { c.arr[1].v = v }
func (c *Cell[T]) s10(v T)  { (*c).v = v }
func (c *Cell[T]) s11(v T)  { *(&c.v) = v }
func (c *Cell[T]) s12(v T)  { func() { c.v = v }() }
func (c *Cell[T]) s13(v T)  { defer func() { c.v = v }() }
func (c *Cell[T]) s14() any { return any(c.v) }
func (c *Cell[T]) s15() {
	defer func() { recover() }()
	panic(c.v)
}
func (c *Cell[T]) s16() T {
	p := &c.v
	return *p
}

type Outer[T any] struct{ Cell[T] }

func (o *Outer[T]) s17(v T) { o.v = v }
func (o *Outer[T]) s18(v T) { o.Cell.s10(v) }

func set[T any](p *T, v T) { *p = v }

func (c *Cell[T]) s19(v T) { set(&c.v, v) }

func b21() Pos { return s01(func() Pos { panic("x") }) }
func b22() Pos { return s02(func() Pos { panic("x") }) }
func b23() Pos {
	p, _ := s03(func() Pos { panic("x") })
	return p
}
func b24() Pos { return s04(func() Pos { panic("x") })[0] }
func b25(l *Log, n int) {
	var x any = impl{l}
	s05[Acker](x).Ack(n)
}
func b26(l *Log, n int) {
	var x any = impl{l}
	s06[Acker](x).Ack(n)
}
func b27(l *Log, n int) {
	var x any = impl{l}
	Conv[Acker]{}.From(x).Ack(n)
}
func b28(c *Cell[Replica], o Replica)  { c.s08(o) }
func b29(c *Cell[Replica], o Replica)  { c.s09(o) }
func b30(c *Cell[Replica], o Replica)  { c.s10(o) }
func b31(c *Cell[Replica], o Replica)  { c.s11(o) }
func b32(c *Cell[Replica], o Replica)  { c.s12(o) }
func b33(c *Cell[Replica], o Replica)  { c.s13(o) }
func b34(c *Cell[Once]) any            { return c.s14() }
func b35(c *Cell[Once])                { c.s15() }
func b36(c *Cell[Once]) Once           { return c.s16() }
func b37(o *Outer[Replica], v Replica) { o.s17(v) }
func b38(o *Outer[Replica], v Replica) { o.s18(v) }
func b39(c *Cell[Replica], o Replica)  { c.s19(o) }
