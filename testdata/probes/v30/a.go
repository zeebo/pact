package v30

// nopanic claims inside generic bodies whose operands have type-parameter types
// with a core type. Each c* can panic.

//pact:nopanic
func c01[S ~[]E, E any](s S) E { return s[0] }

//pact:nopanic
func c02[P ~*E, E any](p P) E { return *p }

//pact:nopanic
func c03[M ~map[K]V, K comparable, V any](m M, k K, v V) { m[k] = v }

//pact:nopanic
func c04[N ~int](a, b N) N { return a / b }

//pact:nopanic
func c05[S ~[]E, E any](s S, i, j int) S { return s[i:j] }

//pact:nopanic
func c06[S ~[]E, E any](n int) S { return make(S, n) }

//pact:nopanic
func c07[F ~func()](f F) { f() }

//pact:nopanic
func c08[C ~chan E, E any](c C) { close(c) }

//pact:nopanic
func c09[S ~[]E, E any](s S) *E { return &s[len(s)] }

//pact:nopanic
func c10[A ~[4]E, E any](a A, i int) E { return a[i] }

//pact:nopanic
func c11[P ~*[4]E, E any](p P) E { return p[0] }

//pact:nopanic
func c12[S ~[]E, E any](s S) E {
	for i := range s {
		return s[i+1]
	}
	var z E
	return z
}

//pact:nopanic
func c13[T ~[]byte | ~string](t T) byte { return t[0] }

//pact:nopanic
func c14[P interface {
	*E
	M()
}, E any](p P) {
	p.M()
}

//pact:nopanic
func c15[S ~[]E, E any](s S) [2]E { return [2]E(s) }

//pact:nopanic
func c16[I any](x any) I { return x.(I) }

// fine

//pact:nopanic
func ok01[S ~[]E, E any](s S) int { return len(s) }

//pact:nopanic
func ok02[S ~[]E, E any](s S) (e E) {
	if len(s) > 0 {
		return s[0]
	}
	return
}

//pact:nopanic
func ok03[P ~*E, E any](p P) (e E) {
	if p != nil {
		return *p
	}
	return
}

//pact:nopanic
func ok04[S ~[]E, E any](s S) (n int) {
	for i := range s {
		_ = s[i]
		n++
	}
	return
}
