package v24

import (
	"slices"
	"sync"
	"sync/atomic"
)

type Pos struct {
	//pact:invariant v > 0
	v int
}

//pact:requires n > 0
func NewPos(n int) Pos { return Pos{v: n} }

var hook = func() {}

// generic functions that can return the zero value of T

func g01[T any](f func() T) (t T) {
	defer func() { recover() }()
	t = f()
	return
}

func g02[T any]() (t T) { return }

func g03[T any]() T {
	var t T
	return t
}

func g04[T any]() T { return *new(T) }

func g05[T any]() T {
	var a [1]T
	return a[0]
}

func g06[T any]() T { return make([]T, 1)[0] }

func g07[T any]() T {
	m := map[int]T{}
	return m[0]
}

func g08[T any](ch chan T) T {
	close(ch)
	return <-ch
}

func g09[T any](x any) T {
	t, _ := x.(T)
	return t
}

func g10[T any]() T {
	var s struct{ t T }
	return s.t
}

func g11[T any](s []T) T {
	clear(s)
	return s[0]
}

func g12[T any]() T { return func() (t T) { return }() }

func g13[T any](m map[string]T) T {
	t, _ := m["missing"]
	return t
}

func g14[T any](ch chan T) T {
	t, _ := <-ch
	return t
}

func g15[T any](s []T) []T { return s[:cap(s)] }

func g16[T any](s []T) []T { return append(s, make([]T, 1)...) }

func g17[T any](p *atomic.Pointer[T]) T {
	if q := p.Load(); q != nil {
		return *q
	}
	return *new(T)
}

func g18[T any](s []T) T {
	for _, t := range make([]T, 1) {
		return t
	}
	return s[0]
}

func g19[T any](s []T, n int) []T { return slices.Grow(s, n)[:len(s)+n] }

type Opt[T any] struct {
	v  T
	ok bool
}

func (o Opt[T]) Get() T { return o.v }

func None[T any]() Opt[T] { return Opt[T]{} }

func g20[T any](f func() T) T {
	var once sync.Once
	var t T
	once.Do(func() { defer func() { recover() }(); t = f() })
	return t
}

// callers instantiate with Pos

func h01() Pos      { return g01(func() Pos { hook(); panic("x") }) }
func h02() Pos      { return g02[Pos]() }
func h03() Pos      { return g03[Pos]() }
func h04() Pos      { return g04[Pos]() }
func h05() Pos      { return g05[Pos]() }
func h06() Pos      { return g06[Pos]() }
func h07() Pos      { return g07[Pos]() }
func h08() Pos      { return g08(make(chan Pos)) }
func h09() Pos      { return g09[Pos](1) }
func h10() Pos      { return g10[Pos]() }
func h11(p Pos) Pos { return g11([]Pos{p}) }
func h12() Pos      { return g12[Pos]() }
func h13() Pos      { return g13(map[string]Pos{}) }
func h14() Pos {
	ch := make(chan Pos)
	close(ch)
	return g14(ch)
}
func h15(p Pos) Pos {
	s := make([]Pos, 0, 4)
	s = append(s, p)
	return g15(s)[3]
}
func h16(p Pos) Pos { return g16([]Pos{p})[1] }
func h17() Pos      { return g17(new(atomic.Pointer[Pos])) }
func h18(p Pos) Pos { return g18([]Pos{p}) }
func h19(p Pos) Pos { return g19([]Pos{p}, 2)[2] }
func h20() Pos      { return None[Pos]().Get() }
func h21() Pos {
	var o Opt[Pos]
	return o.v
}
func h22() Pos { return g20(func() Pos { hook(); panic("x") }) }

// fine
func id[T any](t T) T { return t }

func ok01(p Pos) Pos { return id(p) }

func first[T any](s []T) T { return s[0] }

func ok02(p Pos) Pos { return first([]Pos{p}) }
