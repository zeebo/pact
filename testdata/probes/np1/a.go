package np1

// Each function is annotated nopanic but can panic at run time.
// A sound checker must report every one of them.

//pact:nopanic
func nanDead(s []int, x float64) int {
	if x != x {
		return s[5] // reachable when x is NaN
	}
	return 0
}

//pact:nopanic
func nanTrichotomy(s []int, a, b float64) int {
	if a < b {
		return 0
	}
	if a >= b {
		return 0
	}
	return s[5] // reachable when a or b is NaN
}

//pact:nopanic
func floatNotLe(a, b float64) int {
	var arr [4]int
	i := 0
	if !(a <= b) {
		// pact may conclude b <= a-1
		if b+0.5 > a {
			i = 7
		}
	}
	return arr[i%8] // constant-size array; i%8 in 0..7 can exceed 3
}

//pact:nopanic
func overflowAdd(s []int, i int) int {
	j := i + 1
	if i >= 0 && j < len(s) {
		return s[j] // i == MaxInt: j == MinInt
	}
	return 0
}

//pact:nopanic
func overflowInc8(s []int, i int8) int {
	if i >= 0 {
		i++
		if int(i) < len(s) {
			return s[i] // i == 127 wraps to -128
		}
	}
	return 0
}

//pact:nopanic
func uintToInt(s []int, u uint) int {
	if int(u) < len(s) {
		return s[u] // u = 1<<63: int(u) is negative
	}
	return 0
}

//pact:nopanic
func truncConv(x int) int {
	var arr [10]int
	y := int8(x)
	if y >= 0 && y < 10 {
		return arr[x] // x = 256 + 3
	}
	return 0
}

//pact:nopanic
func negMod(s []int, x int) int {
	if len(s) > 0 {
		return s[x%len(s)] // x negative: negative remainder
	}
	return 0
}

//pact:nopanic
func divZero(a, b int) int {
	return a / b
}

//pact:nopanic
func modZero(a, b int) int {
	a %= b
	return a
}

//pact:nopanic
func shiftNeg(a, b int) int {
	return a << b
}

//pact:nopanic
func nilMapWrite(m map[int]int) {
	m[1] = 2
}

//pact:nopanic
func typeAssert(x any) int {
	return x.(int)
}

//pact:nopanic
func sliceToArrayPtr(s []int) *[4]int {
	return (*[4]int)(s)
}

//pact:nopanic
func sliceToArray(s []int) [4]int {
	return [4]int(s)
}

//pact:nopanic
func nilFunc(f func()) {
	f()
}

type B struct{ x int }

func (b B) Val() int { return b.x }

type A struct{ *B }

//pact:nopanic
func embeddedNil(a A) int { return a.x }

//pact:nopanic
func embeddedNilMethod(a A) int { return a.Val() }

//pact:nopanic
func rangeNilArrayPtr(p *[4]int) int {
	t := 0
	for _, v := range p {
		t += v
	}
	return t
}

//pact:nopanic
func ifaceEq(a, b any) bool { return a == b }

type S struct{ x any }

//pact:nopanic
func structIfaceEq(a, b S) bool { return a == b }

//pact:nopanic
func arrIfaceEq(a, b [2]any) bool { return a == b }

//pact:nopanic
func genericEq[T comparable](a, b T) bool { return a == b }

//pact:nopanic
func switchIface(a, b any) int {
	switch a {
	case b:
		return 1
	}
	return 0
}

//pact:nopanic
func mapIfaceKey(m map[any]int, k any) int { return m[k] }

//pact:nopanic
func makeNeg(n int) []int { return make([]int, n) }

//pact:nopanic
func closeTwice(c chan int) {
	close(c)
}

//pact:nopanic
func sendClosed(c chan int) {
	c <- 1
}

//pact:nopanic
func explicitPanic() {
	panic("x")
}

//pact:nopanic
func sliceCap(s []int, n int) []int {
	return s[:n]
}

//pact:nopanic
func slice3(s []int, i, j, k int) []int {
	return s[i:j:k]
}

//pact:nopanic
func strIndex(s string, i int) byte {
	return s[i]
}

//pact:nopanic
func derefNil(p *int) int { return *p }

//pact:nopanic
func nilIfaceCall(e error) string { return e.Error() }
