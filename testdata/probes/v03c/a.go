package v03c

import "probe/v03q"

type Acker interface{ Ack(n int) }

// Here the type is named once, in an unrelated place.
var _ = v03q.Impl{}

func crossPkgNamed(l *v03q.Log, n int) {
	v03q.Get(l).(Acker).Ack(n)
}
