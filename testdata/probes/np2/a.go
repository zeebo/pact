package np2

import "slices"

// H: slices.Concat(xs...) learns len(xs) <= len(r)
//
//pact:nopanic
func concatSpread(xs [][]int) int {
	r := slices.Concat(xs...)
	if len(xs) > 0 {
		return r[0]
	}
	return 0
}

// H8a: fn argument passed through a multi-value call
//
//pact:fn f nopanic
//pact:nopanic
func run(n int, f func()) { f() }

func mk() (int, func()) { return 0, func() { panic("boom") } }

//pact:nopanic
func tupleFn() { run(mk()) }

// H8b: method expression shifts fn argument index
type F func()

//pact:fn g nopanic
//pact:nopanic
func (f F) Run(g func()) { g() }

func safe() {}

//pact:nopanic
func methodExprFn() { F.Run(safe, func() { panic("x") }) }

// method value on a nil interface panics when evaluated
//
//pact:nopanic
func nilIfaceMethodValue(e error) func() string { return e.Error }

// make with a huge element type
type big [1 << 28]int64

//pact:nopanic
func makeBig() int { return len(make([]big, 1<<20)) }

// nil fn passed where fn nopanic is demanded
//
//pact:fn f nopanic
//pact:nopanic
func quietly(f func()) { f() }

//pact:nopanic
func passNil() { quietly(nil) }

//pact:nopanic
func passNilVar() {
	var g func()
	quietly(g)
}
