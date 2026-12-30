package v28

type Log struct{}

//pact:fact Durable(l *Log, n int)

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

type Replica struct {
	//pact:const
	log *Log
	id  int
}

//pact:requires Durable(r.log, n)
func (r *Replica) ack(n int) {}

//pact:owned
type msg struct{ body string }

//pact:on copy never
type Once struct{ done bool }

//pact:on addr never
type Pinned struct{ x int }

type Pos struct {
	//pact:invariant v > 0
	v int
}

// generic helpers written with the S ~[]E idiom

func copyS[S ~[]E, E any](dst, src S) { copy(dst, src) }

func swapS[S ~[]E, E any](s S, i, j int) { s[i], s[j] = s[j], s[i] }

func setS[S ~[]E, E any](s S, i int, v E) { s[i] = v }

func firstS[S ~[]E, E any](s S) E { return s[0] }

func ptrS[S ~[]E, E any](s S) *E { return &s[0] }

func eachS[S ~[]E, E any](s S, f func(E)) {
	for _, v := range s {
		f(v)
	}
}

func growS[S ~[]E, E any](s S) S { return append(s, make(S, 2)...) }

func makeS[S ~[]E, E any](n int) S { return make(S, n) }

func resliceS[S ~[]E, E any](s S) S { return s[:cap(s)] }

func derefP[P ~*E, E any](p P) E { return *p }

func storeP[P ~*E, E any](p P, v E) { *p = v }

func setM[M ~map[K]V, K comparable, V any](m M, k K) V { return m[k] }

// u*: each breaks a rule of the element type

func u01(rs, other []Replica, n int) {
	if len(rs) < 1 || len(other) < 1 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	copyS(rs, other)
	r.ack(n)
}

func u02(rs []Replica, n int) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	swapS(rs, 0, 1)
	r.ack(n)
}

func u03(rs []Replica, n int, o Replica) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	setS(rs, 0, o)
	r.ack(n)
}

func u04(os []Once) Once { return firstS(os) }

func u05(ps []Pinned) *Pinned { return ptrS(ps) }

func u06(os []Once) { eachS(os, func(Once) {}) }

func u07(p Pos) Pos { return growS([]Pos{p})[2] }

func u08() Pos { return makeS[[]Pos](1)[0] }

func u09(p Pos) Pos {
	s := make([]Pos, 0, 4)
	s = append(s, p)
	return resliceS(s)[3]
}

func u10(m *msg) msg { return derefP(m) }

func u11(a *msg, b msg) { storeP(a, b) }

func u12(r *Replica, n int, o Replica) {
	if r.log.Sync(n) != nil {
		return
	}
	storeP(r, o)
	r.ack(n)
}

func u13() Pos { return setM(map[string]Pos{}, "x") }

func u14(o *Once) Once { return derefP(o) }
