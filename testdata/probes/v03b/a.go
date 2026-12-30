package v03b

import "probe/v03q"

type Acker interface{ Ack(n int) }

// The concrete type (v03q.Impl, whose Ack requires Durable) is never named here.
func crossPkg(l *v03q.Log, n int) {
	v03q.Get(l).(Acker).Ack(n)
}

func crossPkgHidden(l *v03q.Log, n int) {
	if a, ok := v03q.GetHidden(l).(Acker); ok {
		a.Ack(n)
	}
}

func crossPkgSwitch(l *v03q.Log, n int) {
	switch v := v03q.Get(l).(type) {
	case Acker:
		v.Ack(n)
	}
}
