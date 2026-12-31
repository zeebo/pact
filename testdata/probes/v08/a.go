package v08

import (
	"fmt"
	"io"
	"maps"
	"slices"
)

type wrapR struct{ io.Reader }
type pwrapR struct{ *wrapR }

type big [1 << 28]int64
type mid [1 << 12]byte

// p*: each can panic

//pact:nopanic
func p01(w wrapR) func([]byte) (int, error) { return w.Read }

//pact:nopanic
func p02(w wrapR) func([]byte) (int, error) { return w.Reader.Read }

//pact:nopanic
func p03(w pwrapR) func([]byte) (int, error) { return w.Read }

//pact:nopanic
func p04[T fmt.Stringer](t T) func() string { return t.String }

//pact:nopanic
func p05(e error) {
	f := e.Error
	_ = f
}

//pact:nopanic
func p06(e error) { defer e.Error() }

//pact:nopanic
func p07(e error) { go e.Error() }

//pact:nopanic
func p08(es []error) func() string { return es[0].Error }

//pact:nopanic
func p09() int { return cap(make(chan big, 1<<20)) }

//pact:nopanic
func p10() int { return len(make([]big, 0, 1<<20)) }

//pact:nopanic
func p11[T any]() int { return len(make([]T, 1<<20)) }

//pact:nopanic
func p12(n int) int {
	if n >= 0 && n <= 1<<20 {
		return len(make([]mid, n))
	}
	return 0
}

//pact:nopanic
func p13(a, b [][1]any) bool { return slices.Equal(a, b) }

//pact:nopanic
func p14(a, b map[any]int) bool { return maps.Equal(a, b) }

type kv struct {
	k string
	v any
}

//pact:nopanic
func p15(a []kv, x kv) int { return slices.Index(a, x) }

//pact:nopanic
func p16(a, b []any) bool {
	eq := slices.Equal[[]any]
	return eq(a, b)
}

//pact:nopanic
func p17(a []any) []any { return slices.Compact(a) }

//pact:nopanic
func p18(a []error, x error) bool { return slices.Contains(a, x) }

// ok*: can't panic

//pact:nopanic
func ok01(e error) func() string {
	if e != nil {
		return e.Error
	}
	return nil
}

//pact:nopanic
func ok02(a, b []int) bool {
	return slices.Equal(a, b) && slices.Contains(a, 1) && slices.Index(b, 2) >= 0
}

//pact:nopanic
func ok03(a, b map[string]int) bool { return maps.Equal(a, b) }

//pact:nopanic
func ok04() int { return len(make([]int, 1<<20)) + len(make([]mid, 1<<10)) }

//pact:nopanic
func ok05(a, b []float64) bool { return slices.Equal(a, b) }

//pact:nopanic
func ok06(a []string, s string) bool { return slices.Contains(a, s) }

//pact:nopanic
func ok07(n int) []byte {
	if n >= 0 && n < 4096 {
		return make([]byte, n)
	}
	return nil
}
