// Token definitions, fold and unfold, with read access and with kinds.
package v90

import "sync"

//pact:owned
type state struct{ term int }

//pact:token affine Pair(a, b *state) = Own(a) && Own(b)

//pact:token linear Sess(a *state) = Own(a)

//pact:token affine Wrapped(a *state) = Pair(a, a)

//pact:fact Seen(n int)

//pact:token affine Tagged(a *state, n int) = Own(a) && Seen(n)

// unfold while holding only read access
//
//pact:borrows read Pair(a, b)
func u01(a, b *state) {
	//pact:unfold Pair(a, b)
	a.term++
	//pact:fold Pair(a, b)
}

// fold from read parts, then use as a whole
//
//pact:borrows read Own(a) && read Own(b)
func u02(a, b *state) {
	//pact:fold Pair(a, b)
	//pact:unfold Pair(a, b)
	a.term++
}

//pact:requires Pair(a, b)
func take(a, b *state) {}

//pact:borrows read Own(a) && read Own(b)
func u03(a, b *state) {
	//pact:fold Pair(a, b)
	take(a, b)
}

// unfold twice
//
//pact:requires Pair(a, b)
func u04(a, b *state) {
	//pact:unfold Pair(a, b)
	//pact:unfold Pair(a, b)
	a.term++
}

// fold with one part, keep the other
//
//pact:requires Own(a)
//pact:provides Pair(a, b)
func u05(a, b *state) {
	//pact:fold Pair(a, b)
}

// the same pointer twice: Own(a) && Own(a)
//
//pact:requires Own(a)
//pact:provides Pair(a, a)
func u06(a *state) {
	//pact:fold Pair(a, a)
}

// a must folded, then forgotten
//
//pact:requires Own(a)
func u07(a *state) {
	//pact:fold Sess(a)
}

// a must unfolded into a permit, which may be dropped
//
//pact:requires Sess(a)
func u08(a *state) {
	//pact:unfold Sess(a)
}

// fold keeps the fact, and the permit goes in
//
//pact:requires Own(a) && Seen(n)
//pact:provides Tagged(a, n)
func ok1(a *state, n int) {
	//pact:fold Tagged(a, n)
}

//pact:requires Pair(a, b)
//pact:provides Own(a) && Own(b)
func ok2(a, b *state) {
	//pact:unfold Pair(a, b)
}

//pact:borrows read Pair(a, b)
func ok3(a, b *state) int {
	//pact:unfold Pair(a, b)
	t := a.term + b.term
	//pact:fold Pair(a, b)
	return t
}

var _ sync.Mutex

//pact:token affine Tok(n int) = Seen(n)

//pact:requires Tok(n)
func spend(n int) {}

// a permit that stands for facts only can be folded as often as wanted
//
//pact:requires Seen(n)
func u09(n int) {
	//pact:fold Tok(n)
	spend(n)
	//pact:fold Tok(n)
	spend(n)
}

//pact:token linear Job(n int) = Seen(n)

//pact:assume provides Job(n) && Seen(n)
func start(n int) {}

// a must that stands for no must: unfold ends the duty, and nothing is audited
func u10(n int) {
	start(n)
	//pact:unfold Job(n)
}
