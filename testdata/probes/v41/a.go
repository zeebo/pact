package v41

import "probe/v41q"

type Acker interface{ Ack(n int) }

func viaUnexported(l *v41q.Log, n int) {
	if a, ok := v41q.Get(l).(Acker); ok {
		a.Ack(n) // hidden.Ack requires Durable(h.l, n)
	}
}
