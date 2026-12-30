package ow1

import "bytes"

//pact:owned
type msg struct {
	body  string
	arr   [4]int
	buf   bytes.Buffer
	inner struct{ x int }
}

type plain struct {
	body  string
	arr   [4]int
	buf   bytes.Buffer
	inner struct{ x int }
}

// none of these functions hold Own(m)

func convWrite(m *msg) { (*plain)(m).body = "x" }

func convRead(m *msg) string { return (*plain)(m).body }

func sliceArr(m *msg) []int { return m.arr[:] }

func elemWrite(m *msg) { m.arr[0] = 1 }

func innerWrite(m *msg) { m.inner.x = 1 }

func methodOnField(m *msg) { m.buf.Reset() }

func copyOut(m *msg) msg { return *m }

func overwrite(m *msg) { *m = msg{} }

func rangeArr(m *msg) int {
	t := 0
	for _, v := range m.arr {
		t += v
	}
	return t
}

func rangeArrIdx(m *msg) int {
	t := 0
	for i := range m.arr {
		t += m.arr[i]
	}
	return t
}

func viaAny(m *msg) {
	var x any = m
	x.(*msg).body = "y"
}

func compare(m, o *msg) bool { return m.body == o.body }

func incr(m *msg) { m.arr[1]++ }

func addrElem(m *msg) *int { return &m.arr[2] }

type genericBox[T any] struct{ p *T }

func (g genericBox[T]) set(v T) { *g.p = v }

func viaGeneric(m *msg) { genericBox[msg]{m}.set(msg{}) }

func setAny[T any](p *T, v T) { *p = v }

func viaGenericFn(m *msg) { setAny(m, msg{body: "z"}) }

// ---- copy never ----

//pact:on copy never
type Once struct{ done bool }

type onceTwin struct{ done bool }

func copyConv(o *Once) onceTwin { return onceTwin(*o) }

func copyGeneric[T any](p *T) T { return *p }

func copyViaGeneric(o *Once) Once { return copyGeneric(o) }

func copyIface(o *Once) any { return *o }

func copyArr(o *[2]Once) [2]Once { return *o }

func copyStructField(h *struct{ o Once }) Once { return h.o }

func copyRange(os []Once) bool {
	for _, o := range os {
		if o.done {
			return true
		}
	}
	return false
}

func copyAppend(os []Once, o *Once) []Once { return append(os, *o) }

func copyAppendSpread(a, b []Once) []Once { return append(a, b...) }

func copyBuiltin(a, b []Once) { copy(a, b) }

func copyChan(ch chan Once, o *Once) { ch <- *o }

func copyRecv(ch chan Once) Once { return <-ch }

func copyMap(m map[int]Once) Once { return m[0] }

func copyClosure(o *Once) func() Once { return func() Once { return *o } }

func copyStructWhole(h *struct{ o Once }) struct{ o Once } { return *h }
