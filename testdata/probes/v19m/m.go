package v19m

import (
	"probe/v19p"
	"probe/v19q"
)

func glue(l *v19q.Log, n int) {
	v19p.AckAny(v19q.Impl{L: l}, n) // Ack runs without Durable(l, n)
}

func glue2(l *v19q.Log, n int) {
	var x any = v19q.Impl{L: l}
	v19p.AckAny(x, n)
}
