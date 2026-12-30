package v03

import (
	"errors"
	"fmt"

	"probe/v03q"
)

type Acker interface{ Ack(n int) }

// the concrete type lives in another package and is never named here
func crossPkg(l *v03q.Log, n int) {
	v03q.Get(l).(Acker).Ack(n)
}

func crossPkgHidden(l *v03q.Log, n int) {
	if a, ok := v03q.GetHidden(l).(Acker); ok {
		a.Ack(n)
	}
}

// same package, through a generic assertion helper
type Log struct{}

//pact:fact Durable(l *Log, n int)

type impl struct{ l *Log }

//pact:requires Durable(i.l, n)
func (i impl) Ack(n int) {}

func (i impl) String() string { return "impl" }

func (i impl) Error() string { return "impl" }

func to[T any](x any) T { return x.(T) }

func viaGenericAssert(l *Log, n int) {
	var x any = impl{l}
	to[Acker](x).Ack(n)
}

func as[T any](x any) (T, bool) {
	t, ok := x.(T)
	return t, ok
}

func viaGenericAssertOK(l *Log, n int) {
	var x any = impl{l}
	if a, ok := as[Acker](x); ok {
		a.Ack(n)
	}
}

// from a non-empty interface
func viaStringer(l *Log, n int) {
	var s fmt.Stringer = impl{l}
	s.(Acker).Ack(n)
}

// errors.AsType asserts to its type argument
type AckErr interface {
	error
	Ack(n int)
}

func viaAsType(l *Log, n int) {
	var err error = impl{l}
	if a, ok := errors.AsType[AckErr](err); ok {
		a.Ack(n)
	}
}

// errors.As uses reflection
func viaErrorsAs(l *Log, n int) {
	var err error = impl{l}
	var a AckErr
	if errors.As(err, &a) {
		a.Ack(n)
	}
}

// an interface value stored in a struct field of interface type with more methods
type both interface {
	fmt.Stringer
	Ack(n int)
}

func viaAnonIface(l *Log, n int) {
	var x any = impl{l}
	x.(interface{ Ack(int) }).Ack(n)
}

func viaBoth(l *Log, n int) {
	var x any = impl{l}
	x.(both).Ack(n)
}

// type switch with several cases
func viaSwitchMulti(l *Log, n int) {
	var x any = impl{l}
	switch v := x.(type) {
	case fmt.Stringer:
		_ = v
	case error, Acker:
		_ = v
	}
	switch v := x.(type) {
	case nil:
	case interface{ Ack(int) }:
		v.Ack(n)
	}
}

// assertions that can't reach impl.Ack should pass
func okAssert(x any) string {
	if s, ok := x.(fmt.Stringer); ok {
		return s.String()
	}
	return ""
}
