package me1

type Log struct{}

//pact:fact Durable(l *Log, n int)
//pact:token linear Open(v int)
//pact:token affine Tick(v int)

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

type impl struct{ l *Log }

//pact:requires Durable(i.l, n)
func (i impl) Ack(n int) {}

//pact:requires Durable(i.l, n)
func (i *impl) PAck(n int) {}

// each of these must be reported: nothing was synced
func meValue(l *Log, n int)   { impl.Ack(impl{l}, n) }
func mePtr(l *Log, n int)     { (*impl).PAck(&impl{l}, n) }
func mePtrVal(l *Log, n int)  { (*impl).Ack(&impl{l}, n) }
func parenCall(l *Log, n int) { (impl{l}.Ack)(n) }

type wrap struct{ impl }
type pwrap struct{ *impl }

func promoted(l *Log, n int)  { wrap{impl{l}}.Ack(n) }
func promotedP(l *Log, n int) { pwrap{&impl{l}}.PAck(n) }
func meWrap(l *Log, n int)    { wrap.Ack(wrap{impl{l}}, n) }

// swapped arguments through a method expression: synced n on l1, acked on l2
func meSwap(l1, l2 *Log, n int) {
	if (*Log).Sync(l1, n) == nil {
		impl.Ack(impl{l2}, n)
	}
}

// correct uses, which should pass
func okME(l *Log, n int) {
	if (*Log).Sync(l, n) == nil {
		impl.Ack(impl{l}, n)
	}
}

// permits through method expressions
type T struct{}

//pact:requires Tick(v)
func (T) Spend(v int) {}

//pact:requires Tick(v)
func twice(v int) {
	T.Spend(T{}, v)
	T.Spend(T{}, v) // second must be reported
}

// variadic with requires on the fixed part
//
//pact:requires Durable(l, n)
func ackAll(l *Log, n int, rest ...int) {}

func variadicCalls(l *Log, n int, xs []int) {
	ackAll(l, n)
	ackAll(l, n, 1, 2)
	ackAll(l, n, xs...)
}

func pair(l *Log, n int) (*Log, int) { return l, n }

//pact:requires Durable(l, n)
func ack(l *Log, n int) {}

func tupleCall(l *Log, n int) { ack(pair(l, n)) }
