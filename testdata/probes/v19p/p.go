package v19p

type Acker interface{ Ack(n int) }

// AckAny knows nothing about who implements Acker.
func AckAny(x any, n int) {
	if a, ok := x.(Acker); ok {
		a.Ack(n)
	}
}
