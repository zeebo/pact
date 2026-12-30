package v04

//pact:requires len(xs) >= 2
//pact:nopanic
func second(xs ...string) string { return xs[1] }

type T struct{}

//pact:requires len(xs) >= 2
//pact:nopanic
func (T) Second(xs ...string) string { return xs[1] }

//pact:requires len(xs) >= 2
//pact:nopanic
func (*T) PSecond(pre int, xs ...string) string { return xs[1] }

func two() (string, string) { return "a", "b" }
func one() string           { return "ab" }
func pre1() (int, string)   { return 0, "ab" }

type I interface {
	//pact:requires len(xs) >= 2
	Second(xs ...string) string
}

// b* must be reported: one variadic argument, or none

//pact:nopanic
func b01() { defer second("ab") }

func b02() { go second("ab") }

//pact:nopanic
func b03(t T) string { return t.Second("ab") }

//pact:nopanic
func b04(t T) string { return T.Second(t, "ab") }

//pact:nopanic
func b05(t *T) string { return t.PSecond(1, "ab") }

//pact:nopanic
func b06(t *T) string { return (*T).PSecond(t, 1, "ab") }

//pact:nopanic
func b07() string { return second(one()) }

//pact:nopanic
func b08(t *T) string { return t.PSecond(pre1()) }

//pact:nopanic
func b09() string { return second() }

func b10(i I) string { return i.Second("ab") }

func b11(i I) string { return I.Second(i, "ab") }

//pact:nopanic
func b12() string {
	f := second
	_ = f
	return ""
}

//pact:nopanic
func b13(s []string) string { return second(s...) }

//pact:nopanic
func b14() string { return second([]string{"ab"}...) }

// ok* are correct calls

//pact:nopanic
func ok01() string { return second("a", "b") }

//pact:nopanic
func ok02(t T) string { return T.Second(t, "a", "b") + t.Second("a", "b", "c") }

//pact:nopanic
func ok03(t *T) string { return (*T).PSecond(t, 1, "a", "b") + t.PSecond(1, "a", "b") }

//pact:nopanic
func ok04() string { return second(two()) }

//pact:nopanic
func ok05(s []string) string {
	if len(s) >= 2 {
		return second(s...)
	}
	return ""
}

//pact:nopanic
func ok06() string { return second([]string{"a", "b"}...) }

func ok07(i I) string { return i.Second("a", "b") }

//pact:nopanic
func ok08() { defer second("a", "b") }

// inferred conditions through the same call forms
func third(xs ...[]int) []int { return xs[2] }

//pact:nopanic
func b20(a []int) []int {
	if len(a) >= 3 {
		return third(a, a)
	}
	return nil
}

//pact:nopanic
func ok20(a []int) []int { return third(a, a, a) }

// provides about the variadic parameter
//
//pact:provides len(xs) >= 1 if ok
func nonEmpty(xs ...string) (ok bool) { return len(xs) >= 1 }

//pact:nopanic
func b21(s, t string) byte {
	if nonEmpty(s, t) {
		return t[0]
	}
	return 0
}

// a variadic of function values with an fn line
//
//pact:fn f nopanic
//pact:nopanic
func runAll(f func(), rest ...func()) { f() }

//pact:nopanic
func ok22() { runAll(func() {}, func() { panic("never called") }) }

//pact:nopanic
func b22() { runAll(func() { panic("x") }) }
