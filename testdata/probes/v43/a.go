// Probes for the never/noescape inference of 0ce8742. Each w* method changes
// its receiver, with no annotation, and is called under RLock on a field held
// by value. Each r* caller must be reported.
package v43

import (
	"bytes"
	"io"
	"reflect"
	"slices"
	"sort"
	"sync"
	"sync/atomic"
	"unsafe"
)

type inner struct{ n int }

func (i *inner) bump() { i.n++ }

type sub struct {
	n     int
	n64   int64
	arr   [4]int
	items []int
	m     map[string]int
	in    inner
	ins   [2]inner
	buf   bytes.Buffer
	ch    chan int
	p     *int
	inner
}

func inc(p *int) { *p++ }

var sink any

func (s *sub) w01() { s.items = append(s.items[:0], 1) }
func (s *sub) w02() { copy(s.items, []int{1, 2}) }
func (s *sub) w03() { clear(s.m) }
func (s *sub) w04() { delete(s.m, "k") }
func (s *sub) w05() { s.m["k"] = 1 }
func (s *sub) w06() { s.n++ }
func (s *sub) w07() { s.arr[1] += 2 }
func (s *sub) w08() {
	f := s.in.bump
	f()
}
func (s *sub) w09() { inc(&s.n) }
func (s *sub) w10() { func() { s.n = 1 }() }
func (s *sub) w11() { defer func() { s.n = 1 }() }
func (s *sub) w12() {
	for i := range s.arr {
		s.arr[i] = 0
	}
}
func (s *sub) w13() { s.ins[1].bump() }
func (s *sub) w14() { s.bump() } // promoted from the embedded inner
func (s *sub) w15() { *(*int)(unsafe.Pointer(s)) = 1 }
func (s *sub) w16() {
	p := unsafe.Pointer(uintptr(unsafe.Pointer(s)) + unsafe.Offsetof(s.n64))
	*(*int64)(p) = 1
}
func (s *sub) w17() { unsafe.Slice((*byte)(unsafe.Pointer(s)), 8)[0] = 1 }
func (s *sub) w18() { *(*int64)(unsafe.Add(unsafe.Pointer(s), unsafe.Offsetof(s.n64))) = 1 }
func (s *sub) w19() { reflect.ValueOf(s).Elem().Field(0).SetInt(1) }
func (s *sub) w20() { atomic.AddInt64(&s.n64, 1) }
func (s *sub) w21() { atomic.StoreInt64(&s.n64, 1) }
func (s *sub) w22() { atomic.CompareAndSwapInt64(&s.n64, 0, 1) }
func (s *sub) w23() {
	var w io.Writer = &s.buf
	w.Write([]byte("x"))
}
func (s *sub) w24() {
	select {
	case s.n = <-s.ch:
	default:
	}
}
func (s *sub) w25() {
	for s.n = range 3 {
	}
}
func (s *sub) w26() { s.n, _ = 1, 2 }
func (s *sub) w27() {
	var ok bool
	s.n, ok = <-s.ch
	_ = ok
}
func (s *sub) w28()       { *(&s.n) = 1 }
func (s *sub) w29()       { s.arr[0], s.arr[1] = s.arr[1], s.arr[0] }
func (s *sub) w30()       { sort.Ints(s.items) }
func (s *sub) w31()       { slices.Reverse(s.items) }
func (s *sub) w32()       { s.buf.WriteString("x") }
func (s *sub) w33()       { s.buf.Reset() }
func (s *sub) w34()       { *s.p = 1 }
func (s *sub) w35()       { s.items[0] = 1 }
func (s *sub) w36()       { s.ch <- 1 }
func (s *sub) w37()       { close(s.ch) }
func (s *sub) w38()       { sink = s }
func (s *sub) w39() *int  { return &s.n }
func (s *sub) w40() []int { return s.items }
func (s *sub) w41()       { go func() { _ = s.n }() }
func (s *sub) w42() {
	x := s
	y := &x.arr
	y[2] = 1
}
func (s *sub) w43() { *s = sub{} }
func (s *sub) w44() { s.in = inner{} }
func (s *sub) w45() {
	t := &s.in
	t.n--
}
func (s *sub) w46() { atomic.AddInt64((*int64)(unsafe.Pointer(&s.n64)), 1) }
func (s *sub) w47() { s.w06() } // through another inferred method
func (s *sub) w48() { (*sub).w06(s) }
func (s *sub) w49() {
	f := (*sub).w06
	f(s)
}
func (s *sub) w50() {
	type alias = sub
	(*alias)(s).n = 2
}

// read-only: these should pass under RLock
func (s *sub) g01() int    { return s.n + len(s.items) + s.arr[0] + s.in.n }
func (s *sub) g02() int    { return s.buf.Len() }
func (s *sub) g03() string { return s.buf.String() }
func (s *sub) g04() int {
	t := 0
	for _, v := range s.items {
		t += v
	}
	return t
}
func (s *sub) g05() int { return s.g01() + s.g04() }

type Stats struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		sub sub
	}
}

func (s *Stats) r01() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w01() }
func (s *Stats) r02() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w02() }
func (s *Stats) r03() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w03() }
func (s *Stats) r04() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w04() }
func (s *Stats) r05() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w05() }
func (s *Stats) r06() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w06() }
func (s *Stats) r07() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w07() }
func (s *Stats) r08() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w08() }
func (s *Stats) r09() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w09() }
func (s *Stats) r10() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w10() }
func (s *Stats) r11() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w11() }
func (s *Stats) r12() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w12() }
func (s *Stats) r13() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w13() }
func (s *Stats) r14() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w14() }
func (s *Stats) r15() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w15() }
func (s *Stats) r16() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w16() }
func (s *Stats) r17() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w17() }
func (s *Stats) r18() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w18() }
func (s *Stats) r19() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w19() }
func (s *Stats) r20() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w20() }
func (s *Stats) r21() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w21() }
func (s *Stats) r22() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w22() }
func (s *Stats) r23() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w23() }
func (s *Stats) r24() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w24() }
func (s *Stats) r25() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w25() }
func (s *Stats) r26() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w26() }
func (s *Stats) r27() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w27() }
func (s *Stats) r28() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w28() }
func (s *Stats) r29() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w29() }
func (s *Stats) r30() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w30() }
func (s *Stats) r31() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w31() }
func (s *Stats) r32() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w32() }
func (s *Stats) r33() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w33() }
func (s *Stats) r34() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w34() }
func (s *Stats) r35() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w35() }
func (s *Stats) r36() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w36() }
func (s *Stats) r37() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w37() }
func (s *Stats) r38() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w38() }
func (s *Stats) r39() { s.mu.RLock(); defer s.mu.RUnlock(); _ = s.mu.sub.w39() }
func (s *Stats) r40() { s.mu.RLock(); defer s.mu.RUnlock(); _ = s.mu.sub.w40() }
func (s *Stats) r41() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w41() }
func (s *Stats) r42() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w42() }
func (s *Stats) r43() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w43() }
func (s *Stats) r44() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w44() }
func (s *Stats) r45() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w45() }
func (s *Stats) r46() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w46() }
func (s *Stats) r47() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w47() }
func (s *Stats) r48() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w48() }
func (s *Stats) r49() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w49() }
func (s *Stats) r50() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.w50() }

func (s *Stats) k01() int    { s.mu.RLock(); defer s.mu.RUnlock(); return s.mu.sub.g01() }
func (s *Stats) k02() int    { s.mu.RLock(); defer s.mu.RUnlock(); return s.mu.sub.g02() }
func (s *Stats) k03() string { s.mu.RLock(); defer s.mu.RUnlock(); return s.mu.sub.g03() }
func (s *Stats) k04() int    { s.mu.RLock(); defer s.mu.RUnlock(); return s.mu.sub.g04() }
func (s *Stats) k05() int    { s.mu.RLock(); defer s.mu.RUnlock(); return s.mu.sub.g05() }
