package v70q

type Log struct{}

//pact:fact Durable(l *Log, n int)

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

type other struct{}

func (other) Name() string { return "x" }

// 1: an unnamed struct that embeds the strict type
type a1 struct {
	//pact:const
	l *Log
}

//pact:requires Durable(x.l, n)
func (x a1) M1(n int) {}

func Get1(l *Log) any { return struct{ a1 }{a1{l}} }

// 2: the same, behind a pointer
type a2 struct {
	//pact:const
	l *Log
}

//pact:requires Durable(x.l, n)
func (x a2) M2(n int) {}

func Get2(l *Log) any { return &struct{ a2 }{a2{l}} }

// 3: a type declared inside a function, with the name of a package-level type
type a3 struct {
	//pact:const
	l *Log
}

//pact:requires Durable(x.l, n)
func (x a3) M3(n int) {}

type shadow struct{}

func Get3(l *Log) any {
	type shadow struct{ a3 }
	return shadow{a3{l}}
}

// 4: a composite literal inside generic code
type a4 struct {
	//pact:const
	l *Log
}

//pact:requires Durable(x.l, n)
func (x a4) M4(n int) {}

type Cell struct{ V any }

func Put[T any](v T) Cell { return Cell{V: v} }

func Get4(l *Log) Cell { return Put(a4{l}) }

// 5: a generic slice conversion
type a5 struct {
	//pact:const
	l *Log
}

//pact:requires Durable(x.l, n)
func (x a5) M5(n int) {}

func ToAny[T any](xs []T) []any {
	out := make([]any, 0, len(xs))
	for _, x := range xs {
		out = append(out, x)
	}
	return out
}

func Get5(l *Log) []any { return ToAny([]a5{{l}}) }

// 6: a pointer made inside generic code
type a6 struct {
	//pact:const
	l *Log
}

//pact:requires Durable(x.l, n)
func (x *a6) M6(n int) {}

func Ptr[T any](v T) any { return &v }

func Get6(l *Log) any { return Ptr(a6{l}) }

// 7: a type argument given explicitly, converted by a method of a generic type
type a7 struct {
	//pact:const
	l *Log
}

//pact:requires Durable(x.l, n)
func (x a7) M7(n int) {}

type Slot[T any] struct{ v T }

func (s Slot[T]) Any() any { return s.v }

func Get7(l *Log) any { return Slot[a7]{a7{l}}.Any() }

// 8: a channel of the type parameter drained into interfaces
type a8 struct {
	//pact:const
	l *Log
}

//pact:requires Durable(x.l, n)
func (x a8) M8(n int) {}

func Drain[T any](ch chan T, out chan any) { out <- <-ch }

func Get8(l *Log) any {
	ch, out := make(chan a8, 1), make(chan any, 1)
	ch <- a8{l}
	Drain(ch, out)
	return <-out
}

// 9: a named type, for comparison
type a9 struct {
	//pact:const
	l *Log
}

//pact:requires Durable(x.l, n)
func (x a9) M9(n int) {}

func Get9(l *Log) any { return a9{l} }
