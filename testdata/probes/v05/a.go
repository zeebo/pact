package v05

//pact:fn f nopanic
//pact:nopanic
func run(n int, f func()) { f() }

//pact:fn f nopanic
//pact:nopanic
func runFirst(f func(), n int) { f() }

func mk() (int, func())  { return 0, func() { panic("boom") } }
func mkF() (func(), int) { return func() { panic("boom") }, 0 }

type F func()

//pact:fn g nopanic
//pact:nopanic
func (f F) Run(g func()) { g() }

type T struct{}

//pact:fn g nopanic
//pact:nopanic
func (t *T) Run(n int, g func()) { g() }

func safe() {}
func boom() { panic("boom") }

func mkT() (*T, int, func()) { return &T{}, 0, boom }

//pact:fn f nopanic
//pact:nopanic
func runG[X any](x X, f func()) { f() }

// b*: the function argument can panic

//pact:nopanic
func b01() { runFirst(mkF()) }

//pact:nopanic
func b02() { defer run(mk()) }

func b03() { go run(mk()) }

//pact:nopanic
func b04() { defer F.Run(safe, func() { panic("x") }) }

func b05() { go F.Run(safe, func() { panic("x") }) }

//pact:nopanic
func b06(t *T) { (*T).Run(t, 1, boom) }

//pact:nopanic
func b07(t *T) { (*T).Run(t, 1, func() { panic("x") }) }

//pact:nopanic
func b08() { (*T).Run(mkT()) }

//pact:nopanic
func b09() { runG(1, boom) }

//pact:nopanic
func b10() { runG[int](1, func() { panic("x") }) }

//pact:nopanic
func b11(t *T) {
	g := (*T).Run
	g(t, 1, boom)
}

//pact:nopanic
func b12(t *T) {
	g := t.Run
	g(1, boom)
}

//pact:nopanic
func b13() { F(safe).Run(boom) }

//pact:nopanic
func b14() { F.Run(F(safe), boom) }

//pact:nopanic
func b15() { (F).Run(safe, boom) }

// ok*: fine

//pact:nopanic
func ok01() { run(1, safe) }

//pact:nopanic
func ok02() { F.Run(safe, safe) }

//pact:nopanic
func ok03(t *T) {
	if t != nil {
		(*T).Run(t, 1, func() {})
	}
}

//pact:nopanic
func ok04() { runG("x", func() {}) }
