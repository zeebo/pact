package v80q

type Log struct{}

//pact:fact Durable(l *Log, n int)

type a1 struct{ l *Log }

//pact:requires Durable(x.l, n)
func (x a1) M1(n int) {}

// Shadow at package level is harmless and exported.
type Shadow struct{}

// The type converted here is a different Shadow, declared in the function.
func Get1(l *Log) any {
	type Shadow struct{ a1 }
	return Shadow{a1{l}}
}

type a2 struct{ l *Log }

//pact:requires Durable(x.l, n)
func (x a2) M2(n int) {}

// for comparison: a local type with a name of its own
func Get2(l *Log) any {
	type wrapped struct{ a2 }
	return wrapped{a2{l}}
}
