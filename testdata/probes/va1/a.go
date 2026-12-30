package va1

//pact:requires len(xs) >= 2
//pact:nopanic
func second(xs ...string) string { return xs[1] }

// one argument of length 2: the requires line is checked against the string
//
//pact:nopanic
func caller() string { return second("ab") }

//pact:nopanic
func callerOK() string { return second("a", "b") } // correct, but rejected?

//pact:nopanic
func callerSpread(xs []string) string {
	if len(xs) >= 2 {
		return second(xs...)
	}
	return ""
}

// provides about a variadic parameter
//
//pact:provides len(xs) >= 1 if ok
func nonEmpty(xs ...string) (ok bool) { return len(xs) >= 1 }

//pact:nopanic
func useProvides(s string) byte {
	if nonEmpty(s) {
		return s[0] // pact learns len(s) >= 1 from a call that says len(xs) >= 1
	}
	return 0
}
