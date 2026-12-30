package main

import "fmt"

type Pos struct {
	//pact:invariant v > 0
	v int
}

//pact:requires n > 0
func NewPos(n int) Pos { return Pos{v: n} }

// Div is proven not to panic, because the invariant says p.v > 0.
//
//pact:nopanic
func Div(p Pos) int { return 100 / p.v }

var hook = func() {}

// A recovered panic returns the zero value of an unnamed result.
func viaRecover() Pos {
	defer func() { recover() }()
	hook()
	panic("x")
}

// Capacity grown by append is zero-filled.
func viaCap(p Pos) Pos {
	s := append([]Pos(nil), p, p, p, p, p)
	s = s[:cap(s)]
	return s[len(s)-1]
}

// The named result of a literal that is called in place.
func viaLit() Pos {
	return func() (p Pos) { return }()
}

func try(name string, f func() Pos) {
	defer func() {
		if r := recover(); r != nil {
			fmt.Printf("%s: Div PANIC: %v\n", name, r)
		}
	}()
	p := f()
	fmt.Printf("%s: p.v = %d\n", name, p.v)
	fmt.Printf("%s: Div = %d\n", name, Div(p))
}

func main() {
	try("viaRecover", viaRecover)
	try("viaCap", func() Pos { return viaCap(NewPos(1)) })
	try("viaLit", viaLit)
}
