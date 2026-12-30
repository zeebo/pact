package tk1

type Log struct{}

//pact:fact Durable(l *Log, n int)

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

//pact:requires Durable(l, n)
func ack(l *Log, n int) {}

// ---- interface laundering ----

type Acker interface{ Ack(n int) }

type impl struct{ l *Log }

//pact:requires Durable(i.l, n)
func (i impl) Ack(n int) {}

// direct conversion: expected to be rejected
func direct(l *Log, n int) {
	var a Acker = impl{l}
	a.Ack(n)
}

// via any + type assertion
func viaAny(l *Log, n int) {
	var x any = impl{l}
	x.(Acker).Ack(n)
}

// via any + type switch
func viaSwitch(l *Log, n int) {
	var x any = impl{l}
	switch v := x.(type) {
	case Acker:
		v.Ack(n)
	}
}

// via generic any
func viaGeneric[T any](t T, n int) {
	if a, ok := any(t).(Acker); ok {
		a.Ack(n)
	}
}

func useGeneric(l *Log, n int) { viaGeneric(impl{l}, n) }

// via constraint
func viaConstraint[T interface{ Ack(int) }](t T, n int) { t.Ack(n) }

func useConstraint(l *Log, n int) { viaConstraint(impl{l}, n) }

// via embedding in a struct converted to the interface
type wrap struct{ impl }

func viaEmbed(l *Log, n int) {
	var a Acker = wrap{impl{l}}
	a.Ack(n)
}

// via method value / method expression
func viaMethodValue(l *Log, n int) {
	f := impl{l}.Ack
	f(n)
}

func viaMethodExpr(l *Log, n int) {
	f := impl.Ack
	f(impl{l}, n)
}

// via func value of plain function
func viaFuncValue(l *Log, n int) {
	f := ack
	f(l, n)
}

// via struct field holding the func
type holder struct{ f func(*Log, int) }

func viaField(l *Log, n int) {
	h := holder{f: ack}
	h.f(l, n)
}

// via return
func getAck() func(*Log, int) { return ack }

// via composite / map / slice / chan
func viaSlice(l *Log, n int) {
	fs := []func(*Log, int){ack}
	fs[0](l, n)
}

// via interface holding a func
func viaAnyFunc(l *Log, n int) {
	var x any = ack
	x.(func(*Log, int))(l, n)
}

// via generic instantiation
func apply[F any](f F) F { return f }

func viaGenericFunc(l *Log, n int) {
	apply(ack)(l, n)
}

// via defer / go
func viaDefer(l *Log, n int) {
	defer ack(l, n)
}

func viaGo(l *Log, n int) {
	go ack(l, n)
}
