package v62q

type Log struct{}

//pact:fact Durable(l *Log, n int)

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

// each type reaches an interface in a different way

type a1 struct {
	//pact:const
	l *Log
}

//pact:requires Durable(x.l, n)
func (x a1) M1(n int) {}

func box[T any](v T) any { return v }

func Get1(l *Log) any { return box(a1{l}) } // through a generic function

type a2 struct {
	//pact:const
	l *Log
}

//pact:requires Durable(x.l, n)
func (x a2) M2(n int) {}

func Get2(l *Log) []any { return append([]any(nil), a2{l}) } // through append

type a3 struct {
	//pact:const
	l *Log
}

//pact:requires Durable(x.l, n)
func (x a3) M3(n int) {}

func Get3(l *Log) map[string]any {
	m := map[string]any{}
	m["k"] = a3{l}
	return m
}

type a4 struct {
	//pact:const
	l *Log
}

//pact:requires Durable(x.l, n)
func (x a4) M4(n int) {}

func Get4(l *Log, yield func(any)) { yield(a4{l}) }

type a5 struct {
	//pact:const
	l *Log
}

//pact:requires Durable(x.l, n)
func (x a5) M5(n int) {}

func Get5(l *Log) (out any) {
	out = a5{l}
	return
}

type a6 struct {
	//pact:const
	l *Log
}

//pact:requires Durable(x.l, n)
func (x a6) M6(n int) {}

type Box struct{ V any }

func Get6(l *Log) Box { return Box{a6{l}} }

type a7 struct {
	//pact:const
	l *Log
}

//pact:requires Durable(x.l, n)
func (x a7) M7(n int) {}

func Get7(l *Log) <-chan any {
	ch := make(chan any, 1)
	ch <- a7{l}
	return ch
}

type a8 struct {
	//pact:const
	l *Log
}

//pact:requires Durable(x.l, n)
func (x *a8) M8(n int) {}

var Global any = &a8{}

type a9 struct {
	//pact:const
	l *Log
}

//pact:requires Durable(x.l, n)
func (x a9) M9(n int) {}

func Get9(l *Log) any {
	x := []a9{{l}}
	var out any
	for _, v := range x {
		out = v
	}
	return out
}

type a10 struct {
	//pact:const
	l *Log
}

//pact:requires Durable(x.l, n)
func (x a10) M10(n int) {}

func Get10(l *Log) func() any { return func() any { return a10{l} } }

type a11 struct {
	//pact:const
	l *Log
}

//pact:requires Durable(x.l, n)
func (x a11) M11(n int) {}

func pass[T any](v T) T { return v }

func Get11(l *Log) any { return pass[any](a11{l}) } // the conversion is at the call

type a12 struct {
	//pact:const
	l *Log
}

//pact:requires Durable(x.l, n)
func (x a12) M12(n int) {}

type Opt[T any] struct{ v T }

func (o Opt[T]) Any() any { return o.v }

func Get12(l *Log) any { return Opt[a12]{a12{l}}.Any() } // through a generic method
