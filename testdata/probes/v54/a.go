// The any-assertion check with pointer-receiver methods, in one package.
package v54

type Log struct{}

//pact:fact Durable(l *Log, n int)

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

type Acker interface{ Ack(n int) }

type pimpl struct{ l *Log }

//pact:requires Durable(i.l, n)
func (i *pimpl) Ack(n int) {}

type vimpl struct{ l *Log }

//pact:requires Durable(i.l, n)
func (i vimpl) Ack(n int) {}

// direct calls and conversions, for comparison
func d01(l *Log, n int) { (&pimpl{l}).Ack(n) }

func d02(l *Log, n int) Acker { return &pimpl{l} }

// through any
func t01(l *Log, n int) {
	var x any = &pimpl{l}
	x.(Acker).Ack(n)
}

func t02(l *Log, n int) {
	var x any = &pimpl{l}
	if a, ok := x.(Acker); ok {
		a.Ack(n)
	}
}

func t03(l *Log, n int) {
	var x any = &pimpl{l}
	switch a := x.(type) {
	case Acker:
		a.Ack(n)
	}
}

func t04(l *Log, n int) {
	var x any = &vimpl{l}
	x.(Acker).Ack(n)
}

func t05(l *Log, n int) {
	var x any = vimpl{l}
	x.(Acker).Ack(n)
}

func get(l *Log) any { return &pimpl{l} }

func t06(l *Log, n int) { get(l).(Acker).Ack(n) }
