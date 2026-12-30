package v16

import "unsafe"

// ---- statement-level assume nopanic ----

// the closure body sits inside the span; the call is outside it
func s01(xs []int) int {
	var g func() int
	//pact:assume nopanic
	g = func() int { return xs[5] }
	return g()
}

//pact:nopanic
func s01caller(xs []int) int { return s01(xs) }

//pact:nopanic
func s02(xs []int) int {
	var g func() int
	//pact:assume nopanic
	g = func() int { return xs[5] }
	return g()
}

// the span is on the statement before the one that panics
//
//pact:nopanic
func s03(xs []int) int {
	//pact:assume nopanic
	n := len(xs)
	return xs[n]
}

// same line
//
//pact:nopanic
func s04(xs []int) int {
	a := xs[0] //pact:assume nopanic
	b := xs[1]
	return a + b
}

// a span on a declaration inside one function must not leak into the next
func s05(xs []int) int {
	//pact:assume nopanic
	return xs[0]
}

//pact:nopanic
func s06(xs []int) int { return xs[0] }

// a deferred closure declared in a span, run at exit
//
//pact:nopanic
func s07(xs []int) {
	//pact:assume nopanic
	defer func() { _ = xs[3] }()
}

// a goroutine started in a span
func s08(xs []int) {
	//pact:assume nopanic
	go func() { _ = xs[3] }()
}

// the span covers an if: is the else branch covered too?
//
//pact:nopanic
func s09(xs []int, c bool) int {
	//pact:assume nopanic
	if c {
		return xs[0]
	} else {
		return xs[1]
	}
}

// labeled statement
//
//pact:nopanic
func s10(xs []int) int {
	//pact:assume nopanic
L:
	for i := range xs {
		if xs[i+1] > 0 {
			break L
		}
	}
	return xs[2]
}

// must tokens still checked in a span
//
//pact:token linear Open(v int)

var next int

//pact:assume provides Open(v)
//pact:assume nopanic
func mk() (v int) { next++; return next }

//pact:requires Open(v)
//pact:assume nopanic
func done(v int) {
	//pact:use Open(v)
}

var hook func()

func s11() {
	v := mk()
	//pact:assume nopanic
	hook()
	done(v)
}

func s12() {
	//pact:assume nopanic
	v := mk()
	_ = v
}

// ---- unsafe.Pointer nil facts ----

type A struct{ x int }
type B struct{ y int }

//pact:nopanic
func u01(a *A) int {
	if a == nil {
		return 0
	}
	return (*B)(unsafe.Pointer(a)).y
}

//pact:nopanic
func u02(a *A) int { return (*B)(unsafe.Pointer(a)).y }

//pact:nopanic
func u03(a *A) int {
	if a == nil {
		return 0
	}
	p := unsafe.Pointer(a)
	p = nil
	return (*B)(p).y
}

//pact:nopanic
func u04(a *A) int {
	if a == nil {
		return 0
	}
	p := unsafe.Pointer(uintptr(unsafe.Pointer(a)) &^ 0xfff)
	return (*B)(p).y
}

//pact:nopanic
func u05(a *A, off uintptr) int {
	if a == nil {
		return 0
	}
	return (*B)(unsafe.Add(unsafe.Pointer(a), off)).y
}

//pact:nopanic
func u06(a *A, c bool) int {
	if a == nil {
		return 0
	}
	p := unsafe.Pointer(a)
	if c {
		p = unsafe.Pointer(nil)
	}
	return (*B)(p).y
}

//pact:nopanic
func u07(a **A) int {
	if a == nil {
		return 0
	}
	// *a may be nil: only a itself is known non-nil
	return (*(**B)(unsafe.Pointer(a))).y
}

//pact:nopanic
func u08(s []A) int {
	p := unsafe.Pointer(unsafe.SliceData(s))
	return (*B)(p).y
}
