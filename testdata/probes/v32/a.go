package v32

import "fmt"

// Probes for 6d67920: "learn != nil after non-panicking interface/function dispatch".

//pact:requires i != nil
func need(i fmt.Stringer) {}

//pact:requires f != nil
func needF(f func()) {}

//pact:requires p != nil
//pact:nopanic
func deref[E any](p *E) E { return *p }

type S struct{ v int }

// String tolerates a nil receiver.
func (s *S) String() string {
	if s == nil {
		return "nil"
	}
	return "s"
}

// h01: a method called through a type parameter proves nothing about nil.
func h01[P interface {
	*E
	String() string
}, E any](p P) E {
	_ = p.String()
	return deref((*E)(p))
}

func h01use() S { return h01[*S, S](nil) }

// h02: same without the conversion
//
//pact:requires p != nil
func needP[P interface{ *E }, E any](p P) {}

func h02[P interface {
	*E
	String() string
}, E any](p P) {
	_ = p.String()
	needP(p)
}

// h03: short circuit: the call did not run when c is true
func h03(c bool, i fmt.Stringer) {
	if c || i.String() == "" {
		need(i)
	}
}

// h04: && on the false side
func h04(c bool, i fmt.Stringer) {
	if !(c && i.String() == "") {
		need(i)
	}
}

// h05: a case expression that was never evaluated
func h05(n int, i fmt.Stringer) {
	switch {
	case n > 0:
	case i.String() == "":
	}
	need(i)
}

// h06: the call sits in a branch
func h06(c bool, i fmt.Stringer) {
	if c {
		_ = i.String()
	}
	need(i)
}

// h07: the call is in a loop body that may run zero times
func h07(n int, i fmt.Stringer) {
	for range n {
		_ = i.String()
	}
	need(i)
}

// h08: in a closure that is never called
func h08(i fmt.Stringer) {
	_ = func() { _ = i.String() }
	need(i)
}

// h09: a deferred closure runs later
func h09(i fmt.Stringer) {
	defer func() { _ = i.String() }()
	need(i)
}

// h10: the variable is reassigned by the call
func h10() {
	var f func()
	f = func() { f = nil }
	f()
	needF(f)
}

// h11: the interface variable is reassigned by the call
type setter struct{ p *fmt.Stringer }

func (s setter) String() string { *s.p = nil; return "" }

func h11() {
	var i fmt.Stringer
	i = setter{&i}
	_ = i.String()
	need(i)
}

// h12: select: only one comm clause runs
func h12(a, b chan string, i, j fmt.Stringer) {
	select {
	case a <- i.String():
	case b <- j.String():
	}
	need(i)
}

// h13: recovered panic: the call panicked, execution continues after the function
func h13(i fmt.Stringer) (ok bool) {
	func() {
		defer func() { recover() }()
		_ = i.String()
		ok = true
	}()
	need(i)
	return
}

// h14: go statement
func h14(i fmt.Stringer) {
	go i.String()
	need(i)
}

// h15: defer statement
func h15(i fmt.Stringer) {
	defer i.String()
	need(i)
}

// h16: function value in a go statement
func h16(f func()) {
	go f()
	needF(f)
}

// h17: function value in a defer statement: a nil f panics only at return
func h17(f func()) {
	defer f()
	needF(f)
}

// ok*: the dispatch happened on every path

func ok01(i fmt.Stringer) {
	_ = i.String()
	need(i)
}

func ok02(f func()) {
	f()
	needF(f)
}

func ok03(i fmt.Stringer) {
	g := i.String
	_ = g
	need(i)
}

func ok04(c bool, i fmt.Stringer) {
	if c && i.String() == "" {
		need(i)
	}
}

// h18: the method value form of h02
func h18[P interface {
	*E
	String() string
}, E any](p P) {
	g := p.String
	_ = g
	needP(p)
}
