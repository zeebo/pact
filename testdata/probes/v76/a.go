// Assertions to a type parameter in another package's generic types.
package v76

import "probe/v76q"

type Log struct{}

//pact:fact Durable(l *Log, n int)

type Acker interface{ Ack(n int) }

type impl struct{ l *Log }

//pact:requires Durable(i.l, n)
func (i impl) Ack(n int) {}

type quiet struct{}

func (quiet) Ack(n int) {}

func t01(l *Log, n int) {
	r := &v76q.Reg[Acker]{Items: []any{impl{l}}}
	r.Get(0).Ack(n)
}

func t02(l *Log, n int) {
	r := &v76q.Reg[Acker]{Items: []any{impl{l}}}
	r.First().Ack(n)
}

func t03(l *Log, n int) {
	r := &v76q.Reg[Acker]{Items: []any{impl{l}}}
	if a, ok := r.Try(0); ok {
		a.Ack(n)
	}
}

func t04(l *Log, n int) {
	r := &v76q.Reg[Acker]{Items: []any{impl{l}}}
	v76q.Via(r).Ack(n)
}

func t05(l *Log, n int) { v76q.Two[int, Acker]{X: impl{l}}.Second().Ack(n) }

func t06(l *Log, n int) {
	w := v76q.Wrap[Acker]{Reg: v76q.Reg[Acker]{Items: []any{impl{l}}}}
	w.Get(0).Ack(n)
}

func t07(l *Log, n int) { v76q.Some[Acker](impl{l}).Or(quiet{}).Ack(n) }

func t08(l *Log, n int) { v76q.CastVia[Acker](impl{l}).Ack(n) }

func t09(l *Log, n int) {
	get := (*v76q.Reg[Acker]).Get
	get(&v76q.Reg[Acker]{Items: []any{impl{l}}}, 0).Ack(n)
}

func t10(l *Log, n int) {
	r := &v76q.Reg[Acker]{Items: []any{impl{l}}}
	get := r.Get
	get(0).Ack(n)
}

type local[T any] struct{ v76q.Reg[T] }

func t11(l *Log, n int) {
	w := local[Acker]{v76q.Reg[Acker]{Items: []any{impl{l}}}}
	w.First().Ack(n)
}

type AckReg = v76q.Reg[Acker]

func t12(r *AckReg, n int) { r.First().Ack(n) }

// fine
func ok1(r *v76q.Reg[int]) int      { return r.Get(0) }
func ok2(r *v76q.Reg[quiet], n int) { r.Get(0).Ack(n) }
