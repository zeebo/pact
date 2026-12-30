package v79q

type Log struct{}

//pact:fact Durable(l *Log, n int)

// 1: a two-value return passed straight on
type a1 struct{ l *Log }

//pact:requires Durable(x.l, n)
func (x a1) M1(n int) {}

func get1(l *Log) (a1, error) { return a1{l}, nil }

func Get1(l *Log) (any, error) { return get1(l) }

// 2: a two-value assignment
type a2 struct{ l *Log }

//pact:requires Durable(x.l, n)
func (x a2) M2(n int) {}

func get2(l *Log) (a2, error) { return a2{l}, nil }

func Get2(l *Log) any {
	var x any
	var err error
	x, err = get2(l)
	_ = err
	return x
}

// 3: a two-value call argument
type a3 struct{ l *Log }

//pact:requires Durable(x.l, n)
func (x a3) M3(n int) {}

func get3(l *Log) (a3, error) { return a3{l}, nil }

var Kept any

func take(x any, err error) { Kept = x }

func Set3(l *Log) { take(get3(l)) }

// 4: range into an interface variable
type a4 struct{ l *Log }

//pact:requires Durable(x.l, n)
func (x a4) M4(n int) {}

func Get4(l *Log) any {
	var x any
	for _, x = range []a4{{l}} {
	}
	return x
}

// 5: receive into an interface variable
type a5 struct{ l *Log }

//pact:requires Durable(x.l, n)
func (x a5) M5(n int) {}

func Get5(l *Log) any {
	ch := make(chan a5, 1)
	ch <- a5{l}
	var x any
	select {
	case x = <-ch:
	}
	return x
}

// 6: a map lookup with comma-ok into an interface variable
type a6 struct{ l *Log }

//pact:requires Durable(x.l, n)
func (x a6) M6(n int) {}

func Get6(l *Log) any {
	m := map[int]a6{0: {l}}
	var x any
	var ok bool
	x, ok = m[0]
	_ = ok
	return x
}

// 7: var declaration with two values
type a7 struct{ l *Log }

//pact:requires Durable(x.l, n)
func (x a7) M7(n int) {}

func get7(l *Log) (a7, error) { return a7{l}, nil }

func Get7(l *Log) any {
	var x, err any = get7(l)
	_ = err
	return x
}

// 8: the default value of a struct field set through an embedded literal
type a8 struct{ l *Log }

//pact:requires Durable(x.l, n)
func (x a8) M8(n int) {}

type Opts struct{ Hook any }

func Get8(l *Log) []Opts { return []Opts{{a8{l}}} }

// 9: an iterator that yields interfaces
type a9 struct{ l *Log }

//pact:requires Durable(x.l, n)
func (x a9) M9(n int) {}

func All9(l *Log) func(yield func(any) bool) {
	return func(yield func(any) bool) { yield(a9{l}) }
}

// 10: a method value of the strict method itself is not a conversion, but
// the receiver in a func stored as any is
type a10 struct{ l *Log }

//pact:requires Durable(x.l, n)
func (x a10) M10(n int) {}

func Get10(l *Log) any {
	var out any
	func(v any) { out = v }(a10{l})
	return out
}
