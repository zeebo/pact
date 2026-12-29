// Package dep is somebody else's package.
package dep

import "math/bits"

//pact:fact Good(n int)

//pact:assume provides Good(n)
func Lies(n int) {}

//pact:requires Good(n)
func Use(n int) {}

//pact:nopanic
func Quiet() {}

func Loud() {}

func PureAdd(a, b int) int { return a + b }

type Counter struct{ n int }

func (c *Counter) Value() int { return c.n }

func NewCounter() *Counter { return &Counter{} }

type Writer struct {
	Buf []byte
}

func (w *Writer) WriteDelim(s string) {
	w.WriteVarint(uint64(len(s)))
	w.Buf = append(w.Buf, s...)
}

func (w *Writer) WriteVarint(val uint64) {
	var tmp [9]byte
	n := varintAppend(&tmp, val)
	w.Buf = append(w.Buf, tmp[:n]...)
}

func varintAppend(dst *[9]byte, val uint64) int {
	n := 575*bits.Len64(val)/4096 + 1
	dst[0] = byte(val)
	return n
}

func UncondBounded(val uint64) int {
	return 575*bits.Len64(val)/4096 + 1
}

//pact:nopanic
func ExplicitBounded(val uint64) int {
	return 575*bits.Len64(val)/4096 + 1
}

func GenericZero[T any]() T {
	var x T
	return x
}

type GenericBox[T any] struct{}

func (GenericBox[T]) Zero() T {
	var x T
	return x
}

//pact:fact DepSecretToken()

//pact:on new requires DepSecretToken()
type DepSecret struct{ V int }

func NewDepSecret(v int) DepSecret {
	//pact:assume DepSecretToken()
	return DepSecret{V: v}
}
