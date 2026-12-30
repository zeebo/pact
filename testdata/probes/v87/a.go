// A generic type with a strict method, instantiated only inside generic code,
// so the instance never appears as the type of an expression in this package.
package v87

type Log struct{}

//pact:fact Durable(l *Log, n int)

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

type Opt[T any] struct {
	v T
	//pact:const
	l *Log
}

//pact:requires Durable(o.l, n)
func (o Opt[T]) Put(x T, n int) {}

//pact:requires Durable(o.l, n)
func (o Opt[T]) Ack(n int) {}

func mk[T any](v T, l *Log) any { return Opt[T]{v, l} }

func mkp[T any](v T, l *Log) any { return &Opt[T]{v, l} }

// the method's signature mentions T
func t01(l *Log, n int) {
	x := mk(7, l)
	if p, ok := x.(interface{ Put(int, int) }); ok {
		p.Put(1, n)
	}
}

func t02(l *Log, n int) {
	x := mkp("s", l)
	if p, ok := x.(interface{ Put(string, int) }); ok {
		p.Put("a", n)
	}
}

// the method's signature doesn't mention T
func t03(l *Log, n int) {
	x := mk(7, l)
	if p, ok := x.(interface{ Ack(int) }); ok {
		p.Ack(n)
	}
}

// for comparison: the instance is written out
func t04(l *Log, n int) {
	var x any = Opt[int]{7, l}
	if p, ok := x.(interface{ Put(int, int) }); ok {
		p.Put(1, n)
	}
}

// fine
func ok1(l *Log, n int) {
	if l.Sync(n) != nil {
		return
	}
	Opt[int]{7, l}.Put(1, n)
}
