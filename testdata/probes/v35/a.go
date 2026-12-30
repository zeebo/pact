package v35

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

type Pos struct {
	//pact:invariant v > 0
	v int
}

// Generic bodies whose type parameter has a fixed core type. Nothing depends
// on a type argument, so the body itself has to be checked.

func k01[P ~*msg](p P) msg { return *p } // reads owned memory, no Own

func k02[P ~*msg](p P, v msg) { *p = v } // writes owned memory, no Own

func k04[S ~[]Replica](s S, v Replica) { s[0] = v } // overwrites const fields

func k05[P ~*Replica](p P, v Replica) { *p = v }

func k07[P ~*Once](p P) Once { return *p } // copies a Once

func k08[S ~[]Once](s S) Once { return s[0] }

func k09[S ~[]Pos](n int) S { return make(S, n) } // zero Pos values

func k10[M ~map[string]Pos](m M) Pos { return m["x"] }

func k11[S ~[]Replica](s S, v Replica) S { return append(s[:0], v) }

func k12[S ~[]Replica](dst, src S) { copy(dst, src) }

func k14[P ~*Pos](p P) { *p = Pos{} }

// the same with ordinary parameter types, for comparison

func n01(p *msg) msg             { return *p }
func n04(s []Replica, v Replica) { s[0] = v }
func n07(p *Once) Once           { return *p }
func n09(n int) []Pos            { return make([]Pos, n) }
func n13(p *Pos)                 { p.v = 0 }

func n02(p *msg, v msg)                    { *p = v }
func n10(m map[string]Pos) Pos             { return m["x"] }
func n11(s []Replica, v Replica) []Replica { return append(s[:0], v) }
func n12(dst, src []Replica)               { copy(dst, src) }
