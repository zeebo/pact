package v50

type Log struct{}

//pact:fact Durable(l *Log, n int)

type Acker interface{ Ack(n int) }

type impl struct{ l *Log }

//pact:requires Durable(i.l, n)
func (i impl) Ack(n int) {}

type Conv[T any] struct{}

func (Conv[T]) A(x any) T  { return x.(T) }
func (*Conv[T]) B(x any) T { return x.(T) }
func (c Conv[T]) C(x any) T {
	t, _ := x.(T)
	return t
}

func viaConv[T any](x any) T { return any(x).(T) }

type Reg[T any] struct{ items []any }

func (r *Reg[T]) Get(i int) T { return r.items[i].(T) }

func t01(l *Log, n int) {
	var x any = impl{l}
	Conv[Acker]{}.A(x).Ack(n)
}

func t02(l *Log, n int) {
	var x any = impl{l}
	c := &Conv[Acker]{}
	c.B(x).Ack(n)
}

func t03(l *Log, n int) {
	var x any = impl{l}
	Conv[Acker]{}.C(x).Ack(n)
}

func t04(l *Log, n int) {
	var x any = impl{l}
	viaConv[Acker](x).Ack(n)
}

func t05(l *Log, n int) {
	r := &Reg[Acker]{items: []any{impl{l}}}
	r.Get(0).Ack(n)
}

func t06(l *Log, n int) {
	var x any = impl{l}
	var c Conv[Acker]
	f := c.A
	f(x).Ack(n)
}

func t07(l *Log, n int) {
	var x any = impl{l}
	f := Conv[Acker].A
	f(Conv[Acker]{}, x).Ack(n)
}
