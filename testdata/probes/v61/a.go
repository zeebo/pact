// Assertions to a type parameter of a generic type, at a7d7642.
package v61

type Log struct{}

//pact:fact Durable(l *Log, n int)

type Acker interface{ Ack(n int) }

type impl struct{ l *Log }

//pact:requires Durable(i.l, n)
func (i impl) Ack(n int) {}

type Reg[T any] struct{ items []any }

func (r *Reg[T]) Get(i int) T { return r.items[i].(T) }

func (r *Reg[T]) Each(f func(T)) {
	for _, x := range r.items {
		if t, ok := x.(T); ok {
			f(t)
		}
	}
}

func (r *Reg[T]) Find() (t T) {
	for _, x := range r.items {
		switch v := x.(type) {
		case T:
			return v
		}
	}
	return
}

func (r *Reg[T]) Lazy() func() T { return func() T { return r.items[0].(T) } }

func NewReg[T any](xs ...any) *Reg[T] { return &Reg[T]{items: xs} }

type Wrap struct{ Reg[Acker] }

type Outer[U any] struct{ *Reg[U] }

type AckReg = Reg[Acker]

type Pair[A, B any] struct{ x any }

func (p Pair[A, B]) Second() B { return p.x.(B) }

func t01(l *Log, n int) {
	w := Wrap{Reg[Acker]{items: []any{impl{l}}}}
	w.Get(0).Ack(n)
}

func t02(l *Log, n int) {
	o := Outer[Acker]{&Reg[Acker]{items: []any{impl{l}}}}
	o.Get(0).Ack(n)
}

func t03(l *Log, n int) {
	r := &AckReg{items: []any{impl{l}}}
	r.Get(0).Ack(n)
}

func t04(l *Log, n int) { NewReg[Acker](impl{l}).Get(0).Ack(n) }

func t05(l *Log, n int) {
	r := NewReg[Acker](impl{l})
	r.Each(func(a Acker) { a.Ack(n) })
}

func t06(l *Log, n int) { NewReg[Acker](impl{l}).Find().Ack(n) }

func t07(l *Log, n int) { NewReg[Acker](impl{l}).Lazy()().Ack(n) }

func t08(l *Log, n int) { Pair[int, Acker]{x: impl{l}}.Second().Ack(n) }

func t09(r *Reg[Acker], n int) { r.Get(0).Ack(n) }

type holder struct{ r *Reg[Acker] }

func t10(h holder, n int) { h.r.Get(0).Ack(n) }

// fine: the type argument is not an interface with a strict implementation
type Namer interface{ Name() string }

func ok1(r *Reg[Namer]) string { return r.Get(0).Name() }

func ok2(r *Reg[int]) int { return r.Get(0) }
