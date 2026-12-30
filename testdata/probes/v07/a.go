package v07

import (
	"cmp"
	"iter"
	"slices"
	"sync"
)

type Pos struct {
	//pact:invariant v > 0
	v int
}

//pact:requires n > 0
func NewPos(n int) Pos { return Pos{v: n} }

var hook = func() {}

// z*: each returns or exposes a zero Pos

// a generic function whose recovered panic returns the zero value of T
func try[T any](f func() T) T {
	defer func() { recover() }()
	return f()
}

func z01() Pos { return try(func() Pos { panic("x") }) }

func tryErr[T any](f func() T) (T, error) {
	defer func() { recover() }()
	return f(), nil
}

func z02() Pos {
	p, _ := tryErr(func() Pos { hook(); panic("x") })
	return p
}

// recovered panic inside an inlined literal with an unnamed result
func z03() Pos {
	return func() Pos {
		defer func() { recover() }()
		hook()
		panic("x")
	}()
}

// recovered panic in a stored closure
func z04() Pos {
	f := func() Pos {
		defer func() { recover() }()
		hook()
		panic("x")
	}
	return f()
}

// recovered panic in a method
type maker struct{}

func (maker) make() Pos {
	defer func() { recover() }()
	hook()
	panic("x")
}

func z05() Pos { return maker{}.make() }

// two results, one unnamed Pos
func z06() (Pos, error) {
	defer func() { recover() }()
	hook()
	panic("x")
}

// array result
func z07() [1]Pos {
	defer func() { recover() }()
	hook()
	panic("x")
}

// struct result containing a Pos
type holder struct{ p Pos }

func z08() holder {
	defer func() { recover() }()
	hook()
	panic("x")
}

// reslicing forms
func z09(p Pos) Pos {
	s := append([]Pos(nil), p, p, p, p, p)
	return s[len(s):cap(s)][0]
}

func z10(p Pos) Pos {
	s := slices.Grow([]Pos{p}, 4)
	return s[:2][1]
}

func z11(p Pos) Pos {
	s := make([]Pos, 0, 4)
	s = append(s, p)
	return s[:3][2]
}

func z12(p Pos) Pos {
	s := []Pos{p}
	s = append(s, p, p, p, p)
	t := s[0:len(s):cap(s)]
	u := t[:cap(t)]
	return u[len(u)-1]
}

// std generics that produce a zero value
func z13() Pos {
	next, stop := iter.Pull(slices.Values([]Pos{}))
	defer stop()
	p, _ := next()
	return p
}

func z14() Pos { return cmp.Or[Pos]() }

func z15() Pos {
	var o sync.Once
	var p Pos
	o.Do(func() {})
	return p
}

func z16() Pos {
	f := sync.OnceValue(func() Pos { panic("x") })
	defer func() { recover() }()
	return f()
}

// zero value from an array-typed variable through a pointer
func z17() Pos {
	p := new([2]Pos)
	return p[1]
}

// ok*: fine
func ok01() Pos { return try(func() Pos { return NewPos(1) }) }

func ok02(p Pos) Pos {
	s := []Pos{p, p}
	return s[:1][0]
}

func ok03(p Pos) []Pos {
	s := make([]Pos, 0)
	return append(s, p)
}
