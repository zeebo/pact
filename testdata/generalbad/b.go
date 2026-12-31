// Package generalbad misuses the general features.
package generalbad

import (
	"bytes"
	"context"
	"encoding/binary"
	"errors"
	"io"
	"iter"
	"maps"
	"math/bits"
	"os"
	"slices"
	"sync"
	"testing"
	"unsafe"

	"github.com/zeebo/pact/testdata/dep"
)

type Spin struct{}

//pact:assume nopanic
//pact:assume provides Locked(l) && Inside(l)
func (l *Spin) Acquire() {}

//pact:assume nopanic
//pact:requires Locked(l) && Inside(l)
func (l *Spin) Release() {
	//pact:use Locked(l) && Inside(l)
}

//pact:owned
type state struct{ term int }

type Node struct {
	//pact:where Inside(mu) = Own(st)
	mu Spin
	//pact:const
	st *state
}

func (n *Node) forget() {
	n.mu.Acquire()
} // want "Locked.n.mu. is still held"

func (n *Node) bare() {
	n.st.term = 1 // want "writing n.st.term needs Own.n.st."
}

func (n *Node) wrongNode(m *Node) {
	n.mu.Acquire()
	defer n.mu.Release()
	m.st.term = 1 // want "writing m.st.term needs Own.m.st."
}

func (n *Node) twice() {
	n.mu.Acquire()
	n.mu.Release()
	n.mu.Release() // want "requires Locked.n.mu." "requires Own.n.st."
}

func find(ns []*Node) {
	ns[0].mu.Acquire() // want "can't tell which mu this is"
}

type Counter struct {
	//pact:guards Own(st)
	sync.Mutex
	//pact:const
	st *state
}

func (c *Counter) Inc() {
	c.st.term++ // want "needs"
}

func (c *Counter) hide() sync.Locker { // want "would hide who uses what its field Mutex stands for"
	return c
}

type undefined struct{ mu Spin }

//pact:requires Inside(u.mu) // want "says nothing about u.mu|can change"
func needs(u *undefined) {}

type wrongField struct {
	//pact:where Inside(other) = Own(st) // want "want //pact:where Name.mu."
	mu Spin
	//pact:const
	st *state
}

type notPermit struct {
	//pact:where Inside(mu) = Durable(l, n) // want "can only stand for affine tokens"
	mu Spin
	//pact:const
	l *Log
	//pact:const
	n int
}

//pact:on copy never
//pact:on addr never
type once struct{ done bool }

func copies(p *once, list []once) {
	o := once{}
	q := o                   // want "must never be copied"
	take(o)                  // want "must never be copied"
	r := *p                  // want "must never be copied"
	_ = &o                   // want "must never have its address taken"
	for _, x := range list { // want "must never be copied"
		_ = x.done
	}
	_, _ = q.done, r.done
}

func take(o once) {}

//pact:on fly never // want "unknown operation"
type flying struct{}

//pact:on send requires Turn(v) // want "on send is for channel types"
type notChan struct{}

//pact:token affine Turn(n int)

//pact:on send requires Turn(v)
//pact:on recv provides Turn(v) if ok
type turns chan int

//pact:requires Turn(n)
func play(n int) {}

func badTurns(c turns, n int) {
	c <- n // want "sending on c requires Turn.n."
	m, ok := <-c
	play(m) // want "holds only if ok == true"
	_ = ok
	k := <-c // want "use v, ok"
	_ = k
}

type Log struct{}

//pact:fact Durable(l *Log, n int)
//pact:rule Durable(l, n) && m <= n gives Durable(l, m)
//pact:rule Durable(l, n) gives Turn(n) // want "can't give the affine token"
//pact:rule Inside(m) gives Durable(l, n) // want "can't start from the abstract token"
//pact:rule Durable(l, n) || Durable(l, m) gives Durable(l, n) // want "premise can't offer a choice"

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

//pact:requires Durable(l, n)
func ack(l *Log, n int) {}

func batch(l, other *Log, lo, hi int) {
	if l.Sync(hi) == nil {
		ack(l, lo) // want "requires Durable.l, lo."
		if lo <= hi {
			ack(l, lo)
			ack(other, lo) // want "requires Durable.other, lo."
		}
		if lo >= hi {
			ack(l, lo) // want "requires Durable.l, lo."
		}
	}
}

//pact:fact Frozen(x *badFrozenMsg)
//pact:rule (x *badFrozenMsg) Frozen(x) gives read Own(x)
//pact:rule Own(x) becomes Frozen(x)

func noRule(n int) {
	//pact:assume Turn(n)
	//pact:turn Turn(n) into Frozen(n) // want "no rule says|has type int"
}

type RW struct {
	//pact:guards Own(st)
	mu sync.RWMutex
	//pact:const
	st *state
}

//pact:writes s
func set(s *state) { s.term = 1 }

func (r *RW) writeUnderRead() {
	r.mu.RLock()
	defer r.mu.RUnlock()
	set(r.st) // want "borrows Own.r.st."
}

func (r *RW) wrongUnlock() {
	r.mu.RLock()
	r.mu.Unlock() // want "requires Locked.r.mu." "requires Own.r.st."
} // want "RLocked.r.mu. is still held"

func (r *RW) upgrade() {
	r.mu.RLock()
	defer r.mu.RUnlock() // want "RUnlock requires read Own"
	r.mu.Lock()          // want "read Own.r.st. is already held"
	defer r.mu.Unlock()
}

// ---- never ----

var global []byte

type holder struct{ b []byte }

//pact:noescape p
func stores(h *holder, p []byte) {
	h.b = p        // want "stores it in h.b"
	global = p[1:] // want "stores it in global"
	q := p
	h.b = q[:2] // want "stores it in h.b"
	x := holder{b: p}
	*h = x // want "stores it in .h"
}

//pact:noescape p
func returns(p []byte, c chan []byte) []byte {
	c <- p                // want "sends it on a channel"
	go func() { _ = p }() // want "starts a goroutine with it"
	f := func() byte { return p[0] }
	keep(f)             // want "passes it to keep"
	return append(p, 1) // want "returns it"
}

var keptFn func() byte

func keep(f func() byte) { keptFn = f }

//pact:never write(p), addr(p)
func writes(p []byte) {
	p[0] = 1           // want "writes to p.0."
	copy(p, "x")       // want "may write to it with copy"
	_ = append(p, 'x') // want "may write to it with append"
	_ = &p[0]          // want "takes the address"
	os.Stdin.Read(p)   // want "passes it to os.Stdin.Read"
}

//pact:noescape p
func passes(p []byte) {
	io.Discard.Write(p)
	unknown(p) // want "passes it to unknown"
}

func unknown(p []byte) { global = p }

//pact:fn f noescape p
func lend(b []byte, f func(p []byte)) { f(b) }

func lends(b []byte) {
	lend(b, func(p []byte) { global = p }) // want "p is never to be stored"
	lend(b, unknown)                       // want "doesn't promise never"
}

//pact:noescape b
//pact:fn f noescape p
func reassigns(b []byte, f func(p []byte)) {
	f = unknown
	f(b) // want "passes it to f"
}

//pact:never copy(o)
func copyParam(o state2) {
	x := o // want "copies it"
	_ = x
}

type state2 struct{ n int }

// The prelude only assumes this. Saying it here has it checked.
//
//pact:noescape p
var _ = io.Writer.Write

type badWriter struct{ last []byte }

func (w *badWriter) Write(p []byte) (int, error) { w.last = p; return len(p), nil }

func conv() io.Writer { // want "doesn't promise never"
	return &badWriter{}
}

//pact:exits process // want "exits process can't be proven"
func forever() {}

//pact:token affine Own(x int) // want "already in the prelude"

//pact:token affine Blank(e *envelope)
//pact:token linear Unsealed(e *envelope)

//pact:on new provides Blank(v)
type envelope struct{ n int }

//pact:assume nopanic
//pact:assume provides Unsealed(e)
func (e *envelope) open() {}

//pact:assume nopanic
//pact:requires Unsealed(e)
func (e *envelope) seal() {
	//pact:use Unsealed(e)
}

//pact:requires Blank(e)
func (e *envelope) address() {}

func twoVariables() {
	var a, b envelope
	a.open()
	b.seal() // want "requires Unsealed.&b., which isn't established"
} // want "Unsealed.&a. is still held at this return"

func addressedTwice() {
	var e envelope
	e.address()
	(&e).address() // want "requires Blank.&e."
}

func leftOpenEachTime(n int) {
	for range n { // want "Unsealed.&e. is still held when its value goes out of reach"
		var e envelope
		e.open()
	}
}

func loopVariable(es []envelope) {
	for _, e := range es {
		//pact:assert Blank(&e) // want "e is a new variable each time around"
		_ = e.n
	}
}

type parcel struct{ e envelope }

func twoParcels(p, q *parcel) {
	p.e.open()
	q.e.seal() // want "requires Unsealed.q.e." "Unsealed.p.e. is still held if q being nil panics"
} // want "Unsealed.p.e. is still held at this return"

type tally struct {
	//pact:guards Counted(mu)
	mu sync.Mutex
	n  int
}

//pact:token affine Counted(mu sync.Mutex)

func unmade() *tally {
	return &tally{} // want "puts something inside mu, which needs Counted"
}

//pact:token linear Ready(n int)

//pact:assume provides Ready(n) if ok && err == nil
func prepare2(n int) (ok bool, err error) { return true, nil }

//pact:requires Ready(n)
func consumeReady(n int) {
	//pact:use Ready(n)
}

func conjunctionGuardMissing(n int) {
	ok, err := prepare2(n)
	if ok {
		consumeReady(n) // want "holds only if err == nil"
	}
	_ = err
}

func taggedSwitchMissing(n int) {
	ok, err := prepare2(n)
	switch err {
	case nil:
		if ok {
			_ = n
		}
	}
} // want "Ready.n. is still held"

//pact:requires n >= -1
func needNegLit(n int) {}

func badNegLit() {
	needNegLit(-2) // want "requires"
}

//pact:requires Ready(n)
func loopDefer(n int) {
	for range 2 {
		defer consumeReady(n) // want "requires Ready.n., which isn't established here"
	}
} // want "Ready.n. is still held"

//pact:assume nopanic
//pact:requires read Own(s)
func takeRead(s *state) {}

//pact:borrows read Own(s)
func dropRead(s *state) {
	takeRead(s)
} // want "read Own.s. was only borrowed"

//pact:requires len(s) >= 200
//pact:nopanic
func int8Bridge(s []int, i int8) {
	if i == 127 {
		j := i + 1
		if j < 0 {
			panic("overflow") // want "nopanic, but this call to panic"
		}
	}
}

func selectPrepEval(ch chan int, p *int, n int) {
	ok, err := prepare2(n)
	if ok && err == nil {
		select {
		case ch <- *p: // want "Ready.n. is still held if p being nil panics" "Ready.n. is still held if sending on a channel"
			consumeReady(n)
		default:
			consumeReady(n)
		}
	}
}

//pact:nopanic
func nilMutex(m *sync.Mutex) {
	m.Lock() // want "nopanic, but m.Lock may panic"
}

func unmadeNew() *tally {
	return new(tally) // want "puts something inside mu, which needs Counted"
}

//pact:nopanic
func unhashableLookup(m map[any]int, k any) bool {
	_, ok := m[k] // want "nopanic, but hashing an interface key may panic"
	return ok
}

//pact:fact BadFact(n int)
//pact:token affine BadPermit(n int)
//pact:rule BadFact(n) becomes BadPermit(n) // want "a fact can't become"

//pact:requires BadFact("nope") // want "has type untyped string, but the token wants int"
func badUntypedToken() {}

//pact:requires n == "nope" // want "can't compare int and untyped string"
func badCmpTypes(n int) {}

var leakSlice [][]byte

//pact:never store(p)
func badAppendGlobal(p []byte) {
	_ = append(leakSlice, p) // want "stores it in leakSlice"
}

type bufHolder struct {
	buf  []byte
	flag bool
}

//pact:never write(buf)
func (h *bufHolder) badStoredWrite(buf []byte) {
	*h = bufHolder{buf: buf, flag: true}
	h.buf[0] = 0     // want "writes to h.buf.0."
	copy(h.buf, "x") // want "may write to it with copy"
	q := &h.buf
	(*q)[0] = 0 // want "writes to .\*q..0."
}

//pact:never write(p)
func badStoredPtrWrite(dst **int, p *int) {
	*dst = p
	**dst = 1 // want "writes to \*\*dst"
}

type innerVal struct{ x int }
type outerPtr struct{ *innerVal }

//pact:never write(in)
func badEmbeddedWrite(o *outerPtr, in *innerVal) {
	o.innerVal = in
	o.x = 1 // want "writes to o.x"
}

type selfNode struct{ next *selfNode }

//pact:never write(n)
func badSelfWrite(n *selfNode) {
	n.next = n // want "writes to n.next"
}

// ---- default names, named-must-use, and ambiguity ----

//pact:provides Ready(n) if err == nil // want "unknown name err"
func badErrNamed(n int) (e error) { return nil }

//pact:provides Ready(n) if result0 == nil // want "unknown name result0"
func badResult0WhenNamed(n int) (e error) { return nil }

//pact:requires Ready(arg0) // want "unknown name arg0"
func badArg0WhenNamed(n int) {}

//pact:provides Ready(n) if err == nil // want "unknown name err"
func badErrNotLast(n int) (error, int) { return nil, 0 }

//pact:provides Ready(n) if err == nil // want "unknown name err"
func badErrNotUnique(n int) (error, error) { return nil, nil }

//pact:provides Ready(n) if ok // want "unknown name ok"
func badOkNotLast(n int) (bool, error) { return false, nil }

//pact:provides Ready(n) if ok // want "unknown name ok"
func badOkNotUnique(n int) (bool, bool) { return false, false }

//pact:provides Ready(n) if ok // want "unknown name ok"
func badOkNamed(n int) (found bool) { return false }

//pact:requires ctx != nil // want "unknown name ctx"
func badCtxNotFirst(n int, _ context.Context) {}

//pact:requires ctx != nil // want "unknown name ctx"
func badCtxNotUnique(context.Context, context.Context) {}

//pact:requires ctx != nil // want "unknown name ctx"
func badCtxNamed(c context.Context) {}

//pact:provides Ready(n) if err == nil // want "err is ambiguous"
func badAmbigErrParam(n int, err error) error { return nil }

//pact:provides Ready(n) if ok // want "ok is ambiguous"
func badAmbigOkParam(n int, ok bool) (int, bool) { return 0, false }

//pact:provides Ready(result0) if result0 == nil // want "result0 is ambiguous"
func badAmbigResult0Param(result0 int) error { return nil }

//pact:requires ctx != nil // want "ctx is ambiguous"
func badAmbigCtxResult(context.Context) (ctx int) { return 0 }

type recvAmbig struct{}

//pact:requires recv != nil // want "unknown name recv"
func (r *recvAmbig) badRecvWhenNamed() {}

//pact:requires recv != nil // want "recv is ambiguous"
func (*recvAmbig) badRecvAmbig(recv *int) {}

//pact:noescape arg0 // want "no parameter named"
func badNeverArg0WhenNamed(p []byte) {}

//pact:fn f provides Ready(n) if err == nil // want "err is ambiguous"
func badFnAmbigErr(n int, err error, f func() error) {}

// ---- transitive nopanic inference negatives ----

func panickyRecA(n int) int {
	if n <= 0 {
		return 0
	}
	return panickyRecB(n - 1)
}

func panickyRecB(n int) int {
	if n == 1 {
		panic("boom")
	}
	return panickyRecA(n - 1)
}

//pact:nopanic
func badCallPanickyRec(n int) int {
	return panickyRecA(n) // want "nopanic, but panickyRecA may panic"
}

//pact:requires p != nil
func derefPrecond(p *int) int { return *p }

func callsDerefNil() int {
	return derefPrecond(nil) // want "requires nil != nil"
}

//pact:nopanic
func badCallBrokenPrecond() int {
	return callsDerefNil() // want "nopanic, but callsDerefNil may panic"
}

//pact:nopanic
func badCallNilReceiverDeref(p *int) int {
	return derefUnchecked(p) // want "nopanic, but derefUnchecked may panic"
}

func derefUnchecked(p *int) int { return *p }

type box struct{ v int }

func (b *box) Get() int { return b.v }

func (b *box) Add(o *box) int { return b.v + o.v }

func setMapKey(m map[string]int) { m["a"] = 1 }

//pact:nopanic
func badCallMaybeNilMethod(b *box) int {
	return b.Get() // want "nopanic, but b.Get may panic"
}

//pact:nopanic
func badCallNilArgMethod(b *box) int {
	if b == nil {
		return 0
	}
	return b.Add(nil) // want "nopanic, but b.Add may panic"
}

//pact:nopanic
func badCallNilMap() {
	setMapKey(nil) // want "nopanic, but setMapKey may panic"
}

type noPanicGetter interface {
	//pact:nopanic
	Get() int
}

var _ noPanicGetter = (*box)(nil) // want "method Get isn't known to be nopanic"

//pact:fn f nopanic
func takeNoPanicIntFn(f func(*int) int) int { return 0 }

func badPassCondNoPanicToFn() int {
	return takeNoPanicIntFn(derefUnchecked) // want "isn't known to be nopanic"
}

// ---- negative tests for ptr-array indexing, shifts, divisors, slice->array, bounded make ----

//pact:nopanic
func badIndexNilPtrArray(p *[2]byte) byte {
	return p[0] // want "nopanic, but indexing p.0. may panic"
}

//pact:nopanic
func badIndexOOBPtrArray(p *[2]byte, i int) byte {
	if p == nil || i < 0 {
		return 0
	}
	return p[i] // want "nopanic, but indexing p.i. may panic"
}

//pact:nopanic
func badSignedShift(x uint64, s int) uint64 {
	return x << s // want "nopanic, but shifting by s may panic"
}

//pact:nopanic
func badDivByMaxZero(rem uint64, size int) uint64 {
	return rem / uint64(max(size, 0)) // want "nopanic, but dividing by"
}

//pact:nopanic
func badSliceToArrayPtrShort(buf []byte) byte {
	if len(buf) < 8 {
		return 0
	}
	arr := (*[9]byte)(buf) // want "nopanic, but converting a slice to an array may panic"
	return arr[0]          // want "nopanic, but indexing arr.0. may panic"
}

//pact:nopanic
func badSliceToZeroArrayPtrDeref(buf []byte) *[0]byte {
	arr := (*[0]byte)(buf)
	_ = *arr // want "nopanic, but arr being nil may panic"
	return arr
}

//pact:nopanic
func badUnboundedMake(n int) []byte {
	if n < 0 {
		return nil
	}
	return make([]byte, n) // want "nopanic, but make with a variable size may panic"
}

//pact:nopanic
func badMakeLenGtCap(n, capN int) []byte {
	if n < 0 || n > 10 || capN < 0 || capN > 10 {
		return nil
	}
	return make([]byte, n, capN) // want "nopanic, but make with a variable size may panic"
}

//pact:nopanic
func badUnsignedSubUnderflow(buf []byte, u uint) byte {
	if u <= uint(len(buf))-1 { // uint(len(buf))-1 can underflow when len(buf)==0
		return buf[u] // want "nopanic, but indexing buf.u. may panic"
	}
	return 0
}

// ---- negative tests for 3-index slice, bitwise &, binary.LE, bits.TrailingZeros8, minLen, retBounds ----

//pact:nopanic
func badThreeIndexSlice(buf []byte, p, e, m int) []byte {
	if p < 0 || e < p || m < e {
		return nil
	}
	return buf[p:e:m] // want "nopanic, but slicing buf may panic"
}

//pact:nopanic
func badNegMaskShift(x uint64, n int) uint64 {
	return x << (n & -1) // want "nopanic, but shifting by"
}

//pact:nopanic
func badBinaryLEShort(buf []byte) uint64 {
	if len(buf) < 7 {
		return 0
	}
	return binary.LittleEndian.Uint64(buf) // want "nopanic, but binary.LittleEndian.Uint64 may panic"
}

//pact:nopanic
func badTrailingZeros8Index(a [8]byte, y uint8) byte {
	n := bits.TrailingZeros8(y)
	return a[n] // want "nopanic, but indexing a.n. may panic"
}

func needMinLen4(b []byte) byte { return b[3] }

//pact:fn f nopanic
func takeNoPanicSliceFn(f func([]byte) byte) byte { return 0 }

func badPassMinLenToFn() byte {
	return takeNoPanicSliceFn(needMinLen4) // want "isn't known to be nopanic"
}

func badRecSlice(b []byte) byte {
	return badRecSlice(b[1:])
}

//pact:nopanic
func badCallRecSlice(b []byte) byte {
	if len(b) < 100 {
		return 0
	}
	return badRecSlice(b) // want "nopanic, but badRecSlice may panic"
}

func condRetBound(q, p *int) int {
	if p == nil {
		_ = *q
		return -1
	}
	return 0
}

//pact:nopanic
func badUseCondRetBoundOnNil(x uint64) uint64 {
	v := 1
	n := condRetBound(&v, nil) // want "nopanic, but condRetBound may panic"
	return x << n              // want "nopanic, but shifting by n may panic"
}

//pact:nopanic
func badVarintLenTooTight(val uint64) int {
	n := 575*bits.Len64(val)/4096 + 1
	//pact:assert n <= 8 // want "isn't proven"
	return n
}

func cycBoundA() int {
	if v := cycBoundB(); v > 0 {
		return v - 1
	}
	return 0
}

func cycBoundB() int {
	return min(cycBoundA(), 100)
}

//pact:nopanic
func badUseCycBound() int {
	v := cycBoundA()
	//pact:assert v >= 0 // want "isn't proven"
	return v
}

//pact:nopanic
func badUnsafeStringTooLong(x []byte) string {
	return unsafe.String(unsafe.SliceData(x), len(x)+1) // want "nopanic, but String may panic"
}

//pact:nopanic
func badUnsafeStringNegLen(x []byte, n int) string {
	if n > len(x) {
		return ""
	}
	return unsafe.String(unsafe.SliceData(x), n) // want "nopanic, but String may panic"
}

//pact:nopanic
func badUnsafeStringArbitraryPtr(p *byte) string {
	return unsafe.String(p, 1) // want "nopanic, but String may panic"
}

//pact:nopanic
func badUnsafeSliceWrongBacking(x, y []byte) []byte {
	return unsafe.Slice(unsafe.SliceData(x), len(y)) // want "nopanic, but Slice may panic"
}

// ---- negative tests for on close never, FnNoPanic, context.Context ----

//pact:on close never
type neverCloseChan chan struct{}

func badCloseNeverCloseChan(c neverCloseChan) {
	close(c) // want "a neverCloseChan must never be closed"
}

func badConvertToRawChan(c neverCloseChan) chan struct{} {
	return c // want "would lose its close restriction"
}

func badConvertToSendChan(c neverCloseChan) chan<- struct{} {
	return c // want "would lose its close restriction"
}

func badConvertFromRawChan(c chan struct{}) neverCloseChan {
	return c // want "would lose its close restriction"
}

func sneakyClose[C ~chan struct{}](c C) {
	close(c)
}

func badGenericClose(c neverCloseChan) {
	sneakyClose(c) // want "would lose its channel contract"
}

//pact:nopanic
func badOnceDoPanickingLit() {
	var o sync.Once
	o.Do(func() { panic("boom") }) // want "nopanic, but o.Do may panic"
}

//pact:nopanic
func badOnceDoNil() {
	var o sync.Once
	o.Do(nil) // want "nopanic, but o.Do may panic"
}

//pact:nopanic
func badCtxErrNil(ctx context.Context) error {
	return ctx.Err() // want "nopanic, but ctx.Err may panic"
}

type closedFieldStruct struct {
	ch chan struct{}
}

func (s *closedFieldStruct) closeIt() { close(s.ch) }

//pact:nopanic
func badSendOnClosedField(s *closedFieldStruct) {
	if s == nil {
		return
	}
	s.ch <- struct{}{} // want "nopanic, but sending on a channel that may be closed may panic"
}

type aliasedFieldStruct struct {
	ch chan struct{}
}

func (s *aliasedFieldStruct) leak() chan struct{} { return s.ch }

//pact:nopanic
func badSendOnAliasedField(s *aliasedFieldStruct) {
	if s == nil {
		return
	}
	s.ch <- struct{}{} // want "nopanic, but sending on a channel that may be closed may panic"
}

type extInitFieldStruct struct {
	ch chan struct{}
}

func makeExtInit(c chan struct{}) *extInitFieldStruct {
	return &extInitFieldStruct{ch: c}
}

//pact:nopanic
func badSendOnExtInitField(s *extInitFieldStruct) {
	if s == nil {
		return
	}
	s.ch <- struct{}{} // want "nopanic, but sending on a channel that may be closed may panic"
}

type exportedFieldStruct struct {
	Ch chan struct{}
}

//pact:nopanic
func badSendOnExportedField(s *exportedFieldStruct) {
	if s == nil {
		return
	}
	s.Ch <- struct{}{} // want "nopanic, but sending on a channel that may be closed may panic"
}

func maybeNilPtr(b bool) *int {
	if b {
		v := 1
		return &v
	}
	return nil
}

//pact:nopanic
func badDerefMaybeNilRet(b bool) int {
	p := maybeNilPtr(b)
	return *p // want "nopanic, but p being nil may panic"
}

func condRetNonNil(q, p *int) *int {
	if p == nil {
		_ = *q
		return nil
	}
	return p
}

//pact:nopanic
func badUseCondRetNonNilOnNil() int {
	v := 1
	p := condRetNonNil(&v, nil) // want "nopanic, but condRetNonNil may panic"
	return *p                   // want "nopanic, but p being nil may panic"
}

// ---- negative tests for on new requires (non-constructable types) ----

//pact:fact Impossible()

//pact:on new requires Impossible()
type LockedType struct{ v int }

type lockedWrap struct{ t LockedType }
type lockedDeep struct{ w lockedWrap }
type lockedArrWrap struct{ arr [2]LockedType }
type fakeLocked struct{ v int }

var badPkgLocked LockedType                    // want "making a LockedType requires Impossible"
var badPkgWrap lockedWrap                      // want "making a LockedType requires Impossible"
var badPkgArr [2]LockedType                    // want "making a LockedType requires Impossible"
var badPkgAnon LockedType = struct{ v int }{1} // want "making a LockedType requires Impossible"

func mkLocked() LockedType {
	//pact:assume Impossible()
	return LockedType{v: 1}
}

func badLockedLitVal() LockedType {
	return LockedType{} // want "making a LockedType requires Impossible"
}

func badLockedLitPtr() *LockedType {
	return &LockedType{} // want "making a LockedType requires Impossible"
}

func badLockedNew() *LockedType {
	return new(LockedType) // want "making a LockedType requires Impossible"
}

func badLockedVar() LockedType {
	var x LockedType // want "making a LockedType requires Impossible"
	return x
}

func badLockedVarAddr() *LockedType {
	var x LockedType // want "making a LockedType requires Impossible"
	return &x
}

func badLockedNamedRet() (x LockedType) { // want "making a LockedType requires Impossible"
	return
}

func badLockedWrapLit() lockedWrap {
	return lockedWrap{} // want "making a LockedType requires Impossible"
}

func badLockedDeepLit() lockedDeep {
	return lockedDeep{} // want "making a LockedType requires Impossible"
}

func badLockedArrWrapLit() lockedArrWrap {
	return lockedArrWrap{} // want "making a LockedType requires Impossible"
}

func badLockedWrapVar() lockedWrap {
	var w lockedWrap // want "making a LockedType requires Impossible"
	return w
}

func badLockedNewWrap() *lockedWrap {
	return new(lockedWrap) // want "making a LockedType requires Impossible"
}

func badLockedNewArr() *[2]LockedType {
	return new([2]LockedType) // want "making a LockedType requires Impossible"
}

func badLockedArrVar() [2]LockedType {
	var a [2]LockedType // want "making a LockedType requires Impossible"
	return a
}

func badLockedArrLitShort() [2]LockedType {
	return [2]LockedType{mkLocked()} // want "making a LockedType requires Impossible"
}

func badLockedSliceSparse() []LockedType {
	return []LockedType{1: mkLocked()} // want "making a LockedType requires Impossible"
}

func badLockedMakeLen() []LockedType {
	return make([]LockedType, 1) // want "making a LockedType requires Impossible"
}

func badLockedMakeCap() []LockedType {
	return make([]LockedType, 0, 4) // want "making a LockedType requires Impossible"
}

func badLockedClear(s []LockedType) {
	clear(s) // want "making a LockedType requires Impossible"
}

func badLockedMapIndex(m map[string]LockedType) LockedType {
	return m["k"] // want "making a LockedType requires Impossible"
}

func badLockedMapCommaOk(m map[string]LockedType) (LockedType, bool) {
	v, ok := m["k"] // want "making a LockedType requires Impossible"
	return v, ok
}

func badLockedChanRecv(ch chan LockedType) LockedType {
	return <-ch // want "making a LockedType requires Impossible"
}

func badLockedChanCommaOk(ch chan LockedType) (LockedType, bool) {
	v, ok := <-ch // want "making a LockedType requires Impossible"
	return v, ok
}

func badLockedSelectRecv(ch chan LockedType) LockedType {
	select {
	case v := <-ch: // want "making a LockedType requires Impossible"
		return v
	default:
		return mkLocked()
	}
}

func badLockedAssertCommaOk(a any) (LockedType, bool) {
	v, ok := a.(LockedType) // want "making a LockedType requires Impossible"
	return v, ok
}

func badLockedConv() LockedType {
	return LockedType(fakeLocked{v: 1}) // want "making a LockedType requires Impossible"
}

func badLockedPtrConv(p *fakeLocked) *LockedType {
	return (*LockedType)(p) // want "making a LockedType requires Impossible"
}

func badLockedImplicitAssign() LockedType {
	return struct{ v int }{1} // want "making a LockedType requires Impossible"
}

func badLockedSliceElided() []lockedWrap {
	return []lockedWrap{{}} // want "making a LockedType requires Impossible"
}

func badLockedAppendAnon(s []LockedType) []LockedType {
	return append(s, struct{ v int }{1}) // want "making a LockedType requires Impossible"
}

func genericZero[T any]() T {
	var x T
	return x
}

func genericWrapZero[T any]() T {
	return genericZero[T]()
}

func genericInferred[T any](x T) T {
	var z T
	_ = x
	return z
}

type genericBox[T any] struct{}

func (genericBox[T]) Zero() T {
	var x T
	return x
}

type lockedZeroer interface {
	Zero() LockedType
}

func badLockedGenericZero() LockedType {
	return genericZero[LockedType]() // want "making a LockedType requires Impossible"
}

func badLockedGenericWrapZero() LockedType {
	return genericWrapZero[LockedType]() // want "making a LockedType requires Impossible"
}

func badLockedGenericInferred(x LockedType) LockedType {
	return genericInferred(x) // want "making a LockedType requires Impossible"
}

func badLockedGenericBoxMethod() LockedType {
	var b genericBox[LockedType]
	return b.Zero() // want "making a LockedType requires Impossible"
}

func badLockedGenericFuncVal() func() LockedType {
	return genericZero[LockedType] // want "making a LockedType requires Impossible"
}

func badLockedGenericInterface() lockedZeroer { // want "can't be used as lockedZeroer: method Zero requires"
	return genericBox[LockedType]{}
}

func badLockedMakeVar(n int) []LockedType {
	return make([]LockedType, n) // want "making a LockedType requires Impossible"
}

func badLockedClosureVar() LockedType {
	fn := func() LockedType {
		var x LockedType // want "making a LockedType requires Impossible"
		return x
	}
	return fn()
}

func genericBoxCaller[T any]() T {
	var b genericBox[T]
	return b.Zero()
}

func badLockedGenericBoxTransitive() LockedType {
	return genericBoxCaller[LockedType]() // want "making a LockedType requires Impossible"
}

//pact:token affine OneShotTok()

//pact:on new requires OneShotTok()
type OneShotBad struct{ n int }

func badOneShotTwice() (OneShotBad, OneShotBad) {
	//pact:assume OneShotTok()
	return OneShotBad{n: 1}, OneShotBad{n: 2} // want "making a OneShotBad requires OneShotTok"
}

// ---- negative tests for embedded guarded/access-controlled structs ----

//pact:token affine EmbGuarded(mu sync.Mutex)

//pact:on new provides EmbGuarded(v.mu)
//pact:on read borrows read EmbGuarded(v.mu)
//pact:on write borrows EmbGuarded(v.mu)
type embHeader struct {
	//pact:guards EmbGuarded(mu)
	mu sync.Mutex
	n  int
}

type embPadded struct {
	embHeader
	_ [64 - unsafe.Sizeof(embHeader{})]byte
}

// Function only names *embPadded (never embHeader) to verify relevant() does not skip it.
func badEmbWriteNoLock(p *embPadded) {
	p.n = 1 // want "writing p.n needs EmbGuarded"
}

func badEmbReadExplicitNoLock(p *embPadded) int {
	return p.embHeader.n // want "reading p.embHeader.n needs read EmbGuarded"
}

func badEmbLocalNoLock() {
	var p embPadded
	_ = &p
	p.n = 1 // want "writing p.n needs EmbGuarded"
}

type embMutableLeaf struct {
	x int
}

type embConstOuter struct {
	//pact:const
	embMutableLeaf
}

//pact:fact EmbLeafFact(v int)

//pact:requires EmbLeafFact(o.x) // want "field x can change; mark it //pact:const to mention it"
func badEmbMutableLeafContract(o *embConstOuter) {}

// ---- negative tests for //pact:pure and //pact:invariant ----

var badPureGlobal int

type badPureS struct {
	p   *int
	mp  *dep.Maybe[int]
	b   []byte
	m   map[int]int
	ch  chan int
	arr [4]int
}

//pact:pure // want "pure parameter .* must be a value type"
func badPurePtrParam(p *int) int { return 1 }

//pact:pure // want "pure requires a value receiver"
func (s *badPureS) badPurePtrRecv() int { return 0 }

//pact:pure // want "pure parameter .* must be a value type"
func (s badPureS) badPureSliceArg(xs []int) int { return len(xs) }

//pact:pure // want "pure functions can't be variadic"
func badPureVariadic(xs ...int) int { return len(xs) }

//pact:pure // want "pure functions can't have type parameters"
func badPureGeneric[T any](x T) int { return 0 }

func badNonPureHelper() int { return 1 }

//pact:pure // want "pure methods must return exactly one value"
func (s badPureS) badPureTwoResults() (int, int) { return 0, 1 }

//pact:pure // want "pure methods must return exactly one value"
func (s badPureS) badPureNoResult() {}

type badPureIface interface {
	//pact:pure // want "pure can't be used on an interface method"
	M() int
}

//pact:pure
func (s badPureS) badPureDeref() int {
	return *s.p // want "can't dereference pointer"
}

//pact:pure
func (s badPureS) badPureGlobalRead() int {
	return badPureGlobal // want "can't read variable badPureGlobal"
}

//pact:pure
func (s badPureS) badPureSliceIndex() byte {
	return s.b[0] // want "can't index s.b"
}

//pact:pure
func (s badPureS) badPureMapIndex() int {
	return s.m[0] // want "can't index s.m"
}

//pact:pure
func (s badPureS) badPureMapLen() int {
	return len(s.m) // want "can't call len on mutable s.m"
}

//pact:pure
func (s badPureS) badPureAlloc() []byte {
	return make([]byte, 1) // want "can't call builtin make"
}

//pact:pure
func (s badPureS) badPureAddr() *int {
	x := 1
	return &x // want "can't take address"
}

//pact:pure
func (s badPureS) badPureCallNonPure() int {
	return badNonPureHelper() // want "can't call non-pure"
}

//pact:pure
func (s badPureS) badPureThroughPtr() bool {
	return s.mp.IsSome() // want "can't call s.mp.IsSome.. through a pointer"
}

//pact:pure
func (s badPureS) badPureBytesToString() string {
	return string(s.b) // want "can't convert between"
}

//pact:pure
func (s badPureS) badPureUnsafe() unsafe.Pointer {
	return unsafe.Pointer(s.p) // want "can't convert with unsafe.Pointer"
}

//pact:pure
func (s badPureS) badPureRangeSlice() int {
	n := 0
	for range s.b { // want "can't range over s.b"
		n++
	}
	return n
}

func (s badPureS) notPureMethod() bool { return true }

//pact:requires m.IsSome() // want "can't call m.IsSome.. through a pointer"
func badPureContractPtr(m *dep.Maybe[int]) {}

//pact:requires s.notPureMethod() // want "s.notPureMethod.. isn't marked //pact:pure"
func badNonPureInContract(s badPureS) {}

func badPureMutatePtr(mp *dep.Maybe[int]) int {
	if mp.IsSome() {
		*mp = dep.None[int]()
		return mp.Get() // want "mp.Get requires mp.IsSome.. == true"
	}
	return 0
}

func badPureReassign() int {
	m := dep.Some(1)
	m = dep.None[int]()
	return m.Get() // want "m.Get requires m.IsSome.. == true"
}

type invMutableHolder struct {
	seen dep.Maybe[int]
}

func badPureMutableField(h *invMutableHolder) int {
	if h.seen.IsSome() {
		return h.seen.Get() // want "h.seen.Get requires h.seen.IsSome.. == true"
	}
	return 0
}

//pact:token affine InvPermit(x int)
//pact:fact InvFact(x int)

type badInvDecls struct {
	//pact:invariant InvPermit(a) // want "an invariant can only hold facts and comparisons, not the affine token"
	a int
	//pact:invariant InvFact(a) // want "unknown name a"
	b int
	//pact:assume invariant InvFact(c) // want "invariant can't be assumed"
	c int
}

type invRoot struct {
	ver int
}

//pact:fact InvValidRoot(r invRoot)

type invBox struct {
	//pact:invariant InvValidRoot(r)
	r invRoot
	//pact:invariant InvValidRoot(seen.Get()) if seen.IsSome()
	seen dep.Maybe[invRoot]
	//pact:invariant n >= 0
	n int
	//pact:invariant InvFact(arr[0]) // want "isn't a value a contract can name"
	badArr [2]int
}

type invArrBox struct {
	//pact:invariant len(arr) > 0
	arr [2]int
}

func badInvLitOmit() invBox {
	return invBox{} // want "invariant on invBox.r requires InvValidRoot"
}

func badInvLitInvalid() invBox {
	return invBox{r: invRoot{ver: 1}} // want "invariant on invBox.r requires InvValidRoot"
}

func badInvWrite(b *invBox) {
	b.r = invRoot{ver: 2}        // want "invariant on b.r requires InvValidRoot"
	b.seen = dep.Some(invRoot{}) // want "invariant on b.seen requires InvValidRoot"
	b.n--                        // want "invariant on b.n requires"
	b.r.ver = 3                  // want "can't modify a field of b.r.ver directly because r has an invariant"
	_ = &b.seen                  // want "a pointer to b.seen could break the invariant on seen"
	_ = &b.r.ver                 // want "a pointer to b.r.ver could break the invariant on r"
	b.seen.Clear()               // want "calling Clear on b.seen takes its address and could break the invariant on seen"
}

func badInvArrElem(a *invArrBox) {
	a.arr[0] = 1  // want "can't modify an element of a.arr directly because arr has an invariant"
	_ = &a.arr[0] // want "a pointer to a.arr.0. could break the invariant on arr"
}

func badInvZeroSites(m map[string]invBox, ch chan invBox) {
	var b invBox // want "invariant on invBox.r requires InvValidRoot"
	_ = b
	_ = new(invBox)               // want "invariant on invBox.r requires InvValidRoot"
	_ = make([]invBox, 1)         // want "invariant on invBox.r requires InvValidRoot"
	_ = m["k"]                    // want "invariant on invBox.r requires InvValidRoot"
	_ = <-ch                      // want "invariant on invBox.r requires InvValidRoot"
	_ = dep.GenericZero[invBox]() // want "invariant on invBox.r requires InvValidRoot"
	var dh dep.DepHolder          // want "invariant on dep.DepHolder.Val requires dep.DepValid"
	_ = dh
}

type invSimple struct {
	//pact:invariant InvValidRoot(r)
	r invRoot
}

type invSimpleClone struct {
	r invRoot
}

func badInvConvert(c invSimpleClone) invSimple {
	return invSimple(c) // want "invariant on invSimple.r requires InvValidRoot"
}

func badInvPtrConvert(c *invSimpleClone) *invSimple {
	return (*invSimple)(c) // want "invariant on invSimple.r requires InvValidRoot"
}

type badObs struct {
	Decided dep.Maybe[invRoot]
}

type badObsHandler struct {
	//pact:invariant InvValidRoot(latest.Decided.Get()) if latest.Decided.IsSome()
	latest badObs
}

func badSubfieldTwoReads(h *badObsHandler) invRoot {
	if h.latest.Decided.IsSome() {
		return h.latest.Decided.Get() // want "h.latest.Decided.Get requires .*IsSome.. == true"
	}
	return invRoot{}
}

//pact:provides InvValidRoot(result0) if err == nil
func badDeferRecoverZeroUnnamed(cancel func(), f func()) (invRoot, error) {
	defer cancel()
	f() // want "when result1 == nil, badDeferRecoverZeroUnnamed provides InvValidRoot"
	return invRoot{}, errors.New("fail")
}

// ---- goexit negative tests ----

//pact:exits goroutine
func badGoexitReturns(t *testing.T, cond bool) {
	if cond {
		t.Fatal("boom")
	}
} // want "badGoexitReturns says exits goroutine, so it must not return normally"

//pact:requires Ready(n)
func badGoexitLeak(t *testing.T, n int) {
	if t == nil {
		consumeReady(n)
		return
	}
	t.Fatal("leak") // want "Ready.n. is still held if t.Fatal exits"
}

//pact:requires Ready(n)
func badGoexitUnrecoverableLeak(t *testing.T, n int) {
	if t == nil {
		consumeReady(n)
		return
	}
	defer func() {
		if recover() != nil {
			consumeReady(n)
		}
	}()
	t.Fatal("leak") // want "Ready.n. is still held on some paths if t.Fatal exits"
}

//pact:nopanic
func badNoPanicCallsGoexit(t *testing.T) {
	if t == nil {
		return
	}
	t.Fatal("nope") // want "badNoPanicCallsGoexit is nopanic, but t.Fatal exits"
}

//pact:never return(b)
func badAppendUintReturn(b []byte) []byte {
	return binary.LittleEndian.AppendUint64(b, 1) // want "b is never to be returned"
}

// ---- typed //pact:rule negative tests ----

//pact:rule (o dep.Outcome) !o.IsApplied() gives o.IsUnknown() // want "a comparison rule must conclude about a type declared in this package"

type fakeLocalOutcome struct{ tag int }

//pact:pure
func (o fakeLocalOutcome) IsApplied() bool { return o.tag == 1 }

//pact:pure
func (o fakeLocalOutcome) IsRejected() bool { return o.tag == 2 }

//pact:pure
func (o fakeLocalOutcome) IsUnknown() bool { return o.tag == 3 }

//pact:requires o.IsUnknown()
func needFakeUnknown(o fakeLocalOutcome) {}

func badTypedRuleWrongType(o fakeLocalOutcome) {
	if o.IsApplied() || o.IsRejected() {
		return
	}
	needFakeUnknown(o) // want "needFakeUnknown requires o.IsUnknown.. == true"
}

func badOutcomeMissingBranch(o dep.Outcome) {
	if o.IsApplied() {
		return
	}
	_ = o.Unknown() // want "o.Unknown requires o.IsUnknown.. == true"
}

// ---- branch-preserving if A || B negative test ----

//pact:provides InvValidRoot(result0.Get()) if err == nil && result0.IsSome()
func badDisjReturnWrongErr(d dep.Maybe[invRoot], inErr error) (dep.Maybe[invRoot], error) {
	if inErr != nil || d.IsNone() {
		return d, nil // want "when result1 == nil && result0.IsSome.. == true, badDisjReturnWrongErr provides InvValidRoot"
	}
	return dep.None[invRoot](), nil
}

// ---- non-escaping &x negative tests ----

//pact:noescape r
func (r *invRoot) mutateInPlace(v int) {
	r.ver = v
}

var escapedInvRoot *invRoot

func escapeInvRoot(r *invRoot) {
	escapedInvRoot = r
}

//pact:provides InvValidRoot(result0)
func badMutateAfterValidate(r invRoot) invRoot {
	//pact:assume InvValidRoot(r)
	r.mutateInPlace(1)
	return r // want "badMutateAfterValidate provides InvValidRoot"
}

//pact:provides InvValidRoot(result0)
func badEscapingAddrValidate(r invRoot) invRoot {
	escapeInvRoot(&r)
	if r.ver > 0 {
		//pact:assume InvValidRoot(r) // want "r has its address taken"
		return r // want "badEscapingAddrValidate provides InvValidRoot"
	}
	return r // want "badEscapingAddrValidate provides InvValidRoot"
}

// ---- len preservation negative tests ----

//pact:nopanic
func badStringBytesSliceOOB() string {
	src := string([]byte("ab"))
	return src[3:] // want "badStringBytesSliceOOB is nopanic, but slicing src may panic"
}

//pact:nopanic
func badStringRunesLen(r []rune) {
	s := string(r)
	if len(r) >= 4 {
		_ = s[3] // want "badStringRunesLen is nopanic, but indexing s.3. may panic"
	}
}

// ---- <-ctx.Done() negative tests ----

//pact:provides err != nil
func badCtxErrWrongCase(ctx context.Context, ch <-chan struct{}) (err error) {
	select {
	case <-ctx.Done():
		return ctx.Err()
	case <-ch:
		return ctx.Err() // want "badCtxErrWrongCase provides err != nil"
	}
}

//pact:provides err != nil
func badCtxErrReassigned(ctx context.Context) (err error) {
	<-ctx.Done()
	ctx = context.Background()
	return ctx.Err() // want "badCtxErrReassigned provides err != nil"
}

// ---- conditional requires negative tests ----

//pact:requires Turn(n) if ok // want "a conditional requires can only require facts and comparisons, not the affine token Turn"
func badCondRequiresPermit(n int, ok bool) {}

//pact:requires InvValidRoot(m.Get()) if m.IsSome()
func needCondValidRoot(m dep.Maybe[invRoot]) {}

func badCallCondRequires(m dep.Maybe[invRoot]) {
	needCondValidRoot(m) // want "when m.IsSome.. == true, needCondValidRoot requires InvValidRoot"
}

//pact:requires InvValidRoot(m.Get()) if m.IsSome()
//pact:provides InvValidRoot(m.Get())
func badUseCondRequiresUnchecked(m dep.Maybe[invRoot]) {
	if !m.IsSome() {
		return // want "badUseCondRequiresUnchecked provides InvValidRoot"
	}
}

//pact:requires InvValidRoot(r) if result0 == 0 // want "requires can't mention a result"
func badCondRequiresResult(r invRoot) int { return 0 }

type badDepResponseHandler struct {
	//pact:invariant dep.DepValidDecision(decision.Get()) if decision.IsSome()
	decision dep.Maybe[dep.DepDecision]
}

func (h *badDepResponseHandler) observeUnvalidated(response dep.DepResponse) {
	if response.IsDecision() {
		h.decision = dep.Some(response.Decision()) // want "invariant on h.decision requires dep.DepValidDecision"
	}
}

// ---- deferred function value recovery negative tests ----

var mayPanicBadHook func()

func mayPanicBadHelper() {
	mayPanicBadHook()
}

//pact:provides InvValidRoot(result0) if result1 == nil
func badDeferCustomCancelFunc(r invRoot) (invRoot, error) {
	var cancel context.CancelFunc = func() { _ = recover() }
	defer cancel()
	mayPanicBadHelper() // want "badDeferCustomCancelFunc provides InvValidRoot"
	//pact:assume InvValidRoot(r)
	return r, nil
}

//pact:provides InvValidRoot(result0) if result1 == nil
func badDeferParamCancelFunc(cancel context.CancelFunc, r invRoot) (invRoot, error) {
	defer cancel()
	mayPanicBadHelper() // want "badDeferParamCancelFunc provides InvValidRoot"
	//pact:assume InvValidRoot(r)
	return r, nil
}

//pact:provides InvValidRoot(result0) if result1 == nil
func badDeferJoinedCancelFunc(ctx context.Context, cond bool, r invRoot) (invRoot, error) {
	_, cancel := context.WithCancel(ctx)
	if cond {
		cancel = func() { _ = recover() }
	}
	defer cancel()
	mayPanicBadHelper() // want "badDeferJoinedCancelFunc provides InvValidRoot"
	//pact:assume InvValidRoot(r)
	return r, nil
}

// ---- comparisons in //pact:pure negative tests ----

type badTagState byte

const (
	badTagUnknown badTagState = iota
	badTagApplied
	badTagRejected
)

type badTaggedOutcome struct {
	state badTagState
	f     float64
}

//pact:pure
func (o badTaggedOutcome) IsApplied() bool { return o.state == badTagApplied }

//pact:pure
func (o badTaggedOutcome) IsZeroFloat() bool { return o.f == 0 }

//pact:provides result0.IsApplied()
func badNewTaggedWrongState() badTaggedOutcome {
	return badTaggedOutcome{state: badTagRejected} // want "badNewTaggedWrongState provides .*IsApplied.. == true"
}

//pact:provides result0.IsZeroFloat()
func badPureFloatEq() badTaggedOutcome {
	return badTaggedOutcome{f: 0} // want "badPureFloatEq provides .*IsZeroFloat.. == true"
}

// ---- //pact:clears negative tests ----

//pact:token affine BadIterReady(it *badIter)

type badIter struct{}

//pact:clears BadIterReady(it)
//pact:assume provides BadIterReady(it) if ok
func (it *badIter) Next() (ok bool) { return false }

//pact:borrows read BadIterReady(it)
func (it *badIter) Key() string { return "" }

func badIterBeforeNext(it *badIter) {
	_ = it.Key() // want "it.Key borrows read BadIterReady.it., which isn't established here"
}

func badIterAfterLoop(it *badIter) {
	for it.Next() {
		_ = it.Key()
	}
	_ = it.Key() // want "it.Key borrows read BadIterReady.it., which isn't established here"
}

func badIterUncheckedNext(it *badIter) {
	if it.Next() {
		_ = it.Key()
		it.Next()
		_ = it.Key() // want "it.Key borrows read BadIterReady.it., which"
	}
}

func badIterAfterBreak(it *badIter, stop bool) {
	for it.Next() {
		if stop {
			break
		}
	}
	_ = it.Key() // want "it.Key borrows read BadIterReady.it., which"
}

//pact:borrows BadIterReady(it)
func badIterBorrowCallsNext(it *badIter) {
	it.Next()
} // want "BadIterReady.it. was only borrowed"

func badIterGoClears(it *badIter) {
	if it.Next() {
		go it.Next()
		_ = it.Key() // want "it.Key borrows read BadIterReady.it., which isn't established here"
	}
}

//pact:clears Ready(n) // want "clears only applies to affine tokens, not the linear token Ready"
func badClearsMust(n int) {}

//pact:clears InvValidRoot(r) // want "clears only applies to affine tokens, not the fact InvValidRoot"
func badClearsFact(r invRoot) {}

//pact:clears read BadIterReady(it) // want "clears applies to an affine token, not a read token"
func badClearsRead(it *badIter) {}

//pact:clears n > 0 // want "clears only applies to affine tokens, not comparisons"
func badClearsCmp(n int) {}

//pact:token affine BadStepReady(x any)

type badStepIface interface {
	Step(x int)
}

type badStepImpl struct{}

//pact:clears BadStepReady(x)
func (b *badStepImpl) Step(x int) {}

var _ badStepIface = (*badStepImpl)(nil) // want "badStepImpl can't be used as badStepIface: method Step clears BadStepReady"

// ---- slice element invariant & loop overflow negative tests ----

//pact:invariant v > 0 // want "invariant on a type is only for struct, slice, or map types"
type badInvNotSlice int

//pact:invariant a > 0 && b > 0 // want "invariant on badStructTwoFields names multiple fields, so a must be marked //pact:const"
type badStructTwoFields struct {
	a, b int
}

//pact:invariant 1 > 0 // want "invariant on badStructNoField must name a field"
type badStructNoField struct {
	a int
}

//pact:invariant missing > 0 // want "unknown name missing"
type badStructUnknownField struct {
	a int
}

//pact:invariant success > 0
type badTopStructInv struct {
	success int
}

func useBadTopStructInv() {
	var b badTopStructInv // want "invariant on badTopStructInv.success requires"
	_ = b
	_ = badTopStructInv{success: 0} // want "invariant on badTopStructInv.success requires"
}

//pact:assume invariant v > 0 // want "invariant can't be assumed"
type badAssumeSliceInv []int

//pact:invariant InvPermit(v) // want "an invariant can only hold facts and comparisons, not the affine token"
type badSliceInvPermit []int

//pact:invariant InvFact(x) // want "unknown name x"
type badSliceInvUnknown []int

//pact:invariant InvValidRoot(v)
type badValidRoots []invRoot

func (r *invRoot) mutate() {}

//pact:invariant v > 0
type badPosInts []int

//pact:invariant v > 0
type badNonZeroBytes []byte

func takeVariadicRoots(rs ...invRoot) {}

func badSliceInvOps(r invRoot, n int, plain []invRoot, ds dep.DepValidInts) {
	_ = badValidRoots{r} // want "element invariant on badValidRoots requires InvValidRoot"
	//pact:assume InvValidRoot(r)
	_ = badValidRoots{2: r} // want "element invariant on badValidRoots requires InvValidRoot"
	var s badValidRoots
	var unval invRoot
	s = append(s, unval)       // want "element invariant on badValidRoots requires InvValidRoot"
	s = append(s, plain...)    // want "appending .* to badValidRoots would bypass the element invariant"
	copy(s, plain)             // want "copying .* into badValidRoots would bypass the element invariant"
	_ = make(badValidRoots, 3) // want "element invariant on badValidRoots requires InvValidRoot"
	_ = make(badValidRoots, n) // want "element invariant on badValidRoots requires InvValidRoot"
	clear(s)                   // want "element invariant on badValidRoots requires InvValidRoot"
	if len(s) > 0 {
		s[0] = unval  // want "element invariant on s.0. requires InvValidRoot"
		_ = &s[0]     // want "a pointer to s.0. could break the element invariant on badValidRoots"
		_ = &s[0].ver // want "a pointer to s.0..ver could break the element invariant on badValidRoots"
		s[0].ver = 1  // want "can't modify a field of s.0..ver directly because badValidRoots has an element invariant"
		s[0].mutate() // want "calling mutate on s.0. takes its address and could break the element invariant on badValidRoots"
	}
	_ = s[:5]                // want "slicing s past its length could expose zero elements, breaking the element invariant on badValidRoots"
	_ = s[:n]                // want "slicing s past its length could expose zero elements, breaking the element invariant on badValidRoots"
	_ = unsafe.SliceData(s)  // want "unsafe.SliceData on badValidRoots would expose a pointer that could break its element invariant"
	_ = badValidRoots(plain) // want "converting .* to badValidRoots would bypass the element invariant"
	_ = []invRoot(s)         // want "converting badValidRoots to .* would lose track of the slice element invariant"
	var p []invRoot = s      // want "converting badValidRoots to .* would lose track of the slice element invariant"
	_ = p
	var q badValidRoots = plain // want "converting .* to badValidRoots would bypass the element invariant"
	_ = q
	_ = (*[]invRoot)(&s) // want "converting .* to .* would lose track of the slice element invariant"
	if len(s) >= 2 {
		_ = (*[2]invRoot)(s) // want "converting badValidRoots to .* would expose a pointer that could break its element invariant"
	}
	takeVariadicRoots(s...) // want "converting badValidRoots to .* would lose track of the slice element invariant"
	var list []badValidRoots
	list = append(list, plain) // want "converting .* to badValidRoots would bypass the element invariant"
	_ = list
	_ = badNonZeroBytes("abc") // want "converting string to badNonZeroBytes would bypass the element invariant"
	var pos badPosInts
	if len(pos) > 0 {
		pos[0]-- // want "element invariant on pos.0. requires"
	}
	_ = make(dep.DepValidInts, 2) // want "element invariant on dep.DepValidInts requires dep.DepValid"
	clear(ds)                     // want "element invariant on dep.DepValidInts requires dep.DepValid"
	ds = append(ds, 1)            // want "element invariant on dep.DepValidInts requires dep.DepValid"
	_ = ds[:2]                    // want "slicing ds past its length could expose zero elements, breaking the element invariant on dep.DepValidInts"
	_ = []int(ds)                 // want "converting dep.DepValidInts to .* would lose track of the slice element invariant"
}

//pact:provides dep.DepValidProposal(result0.Left()) if result0.IsLeft()
func badLeaderQuorumNoMajorityReq(replies dep.DepValidReplies, majority int) dep.Either[dep.DepProposal, bool] {
	var first dep.DepProposal
	votes := 0
	for _, reply := range replies {
		if votes == 0 {
			first = reply.First
		}
		votes++
	}
	if votes >= majority {
		return dep.Left[dep.DepProposal, bool](first) // want "badLeaderQuorumNoMajorityReq provides dep.DepValidProposal"
	}
	return dep.Right[dep.DepProposal, bool](false)
}

//pact:provides result0 >= 0
func badCountDoubleInc(replies dep.DepValidReplies) int {
	votes := 0
	for range replies {
		votes += 2
	}
	return votes // want "badCountDoubleInc provides 0 <= votes"
}

//pact:provides result0 >= 0
func badCountNestedLoop(replies dep.DepValidReplies) int {
	votes := 0
	for range replies {
		for range replies {
			votes++
		}
	}
	return votes // want "badCountNestedLoop provides 0 <= votes"
}

// ---- local variable invariant negative tests ----

func badLocalVarInvariants(cond bool, r invRoot) {
	//pact:invariant x > 0
	var x int // want "invariant on x requires 0 < 0"
	_ = x

	//pact:invariant y > 0
	y := 0 // want "invariant on y requires 0 < 0"
	if cond {
		y = -1 // want "invariant on y requires 0 < -1"
	}
	_ = y

	//pact:invariant z > 0
	z := 1
	_ = &z // want "a pointer to z could break the invariant on z"
	z++    // want "invariant on z requires 0 < z"

	//pact:invariant InvValidRoot(rv)
	var rv invRoot // want "invariant on rv requires InvValidRoot"
	rv.ver = 1     // want "can't modify a field of rv.ver directly because rv has an invariant"
	rv.mutate()    // want "calling mutate on rv takes its address and could break the invariant on rv"
	_ = &rv.ver    // want "a pointer to rv.ver could break the invariant on rv"

	//pact:invariant len(arr) == 2
	var arr [2]int
	arr[0] = 1  // want "can't modify an element of arr directly because arr has an invariant"
	_ = arr[:]  // want "slicing arr takes its address and could break the invariant on arr"
	_ = &arr[0] // want "a pointer to arr.0. could break the invariant on arr"

	//pact:invariant capVar > 0
	capVar := 1
	fn := func() {
		capVar = 0 // want "invariant on capVar requires 0 < 0"
	}
	fn()
	_ = capVar

	//pact:assume invariant w > 0 // want "invariant can't be assumed"
	w := 1
	_ = w

	//pact:invariant a > 0 // want "invariant inside a function must be on a single-variable var, := declaration, or for loop"
	a, b := 1, 2
	_ = a
	_ = b

	//pact:invariant InvValidRoot(r) // want "invariant inside a function must be on a single-variable var, := declaration, or for loop"
	_ = r
}

type badEqFloat struct {
	x float64
}

type badEqBlank struct {
	a int
	_ int
}

//pact:fact BadEqF(s badEqFloat)
//pact:fact BadEqB(s badEqBlank)

func badStructEqNotSimple(a, b badEqFloat, c, d badEqBlank) {
	//pact:assume BadEqF(a)
	if a == b {
		//pact:assert BadEqF(b) // want "assert BadEqF"
	}
	//pact:assume BadEqB(c)
	if c == d {
		//pact:assert BadEqB(d) // want "assert BadEqB"
	}
}

// ---- local function literal contract negative tests ----

func takePlainFn(fn func(int)) { fn(0) }

//pact:fn cb nopanic
func takeNoPanicFn(cb func(int)) { cb(0) }

func badLocalClosureContracts(n int, r invRoot) {
	//pact:requires x > 0
	needPos := func(x int) {
		_ = x
	}
	needPos(n)             // want "needPos requires 0 < n"
	takePlainFn(needPos)   // want "needPos can't be used as a plain function value: it requires"
	takeNoPanicFn(needPos) // want "needPos can't be passed to takeNoPanicFn"

	//pact:provides result0 > 0
	badProvides := func() int {
		return 0 // want "badProvides provides 0 < 0"
	}
	_ = badProvides()

	//pact:requires x > 0
	reassigned := func(x int) {} // want "reassigned has a contract, so it can't be reassigned or have its address taken"
	reassigned = func(x int) {}
	reassigned(1)

	//pact:requires x > 0
	addrTaken := func(x int) {} // want "addrTaken has a contract, so it can't be reassigned or have its address taken"
	_ = &addrTaken

	_ = func(x int) { // want "a contract on a function literal is only understood on a variable declaration or in a go statement"
		//pact:requires x > 0
		_ = x
	}

	//pact:requires n > 0 // want "//pact:requires inside a function must be on a function literal"
	_ = n

	//pact:nopanic
	badNoPanic := func(x int) {
		_ = 10 / x // want "badNoPanic is nopanic, but dividing by x may panic"
	}
	badNoPanic(1)
}

//pact:nopanic
func badCallerOfPanickingLocalClosure(n int) {
	//pact:nopanic
	f := func() {
		_ = 10 / n // want "f is nopanic, but dividing by n may panic"
	}
	f()
}

type badPersistToken struct {
	gen uint64
}

//pact:fact BadPersisted(tok badPersistToken)
//pact:rule (a, b badPersistToken) BadPersisted(b) && a.gen <= b.gen gives BadPersisted(a)

func badPersistTokenRule() {
	hi := badPersistToken{gen: 10}
	//pact:assume BadPersisted(hi)
	tooHigh := badPersistToken{gen: 11}
	//pact:assert BadPersisted(tooHigh) // want "assert BadPersisted"
	_, _ = hi, tooHigh
}

// ---- semantic refines negative tests ----

type badRefineSpec interface {
	//pact:requires x > 0
	//pact:provides result0 > 0
	Work(x int) int
}

type badRefineStrongReq struct{}

//pact:requires x > 10
//pact:provides result0 > 0
func (badRefineStrongReq) Work(x int) int { return x }

type badRefineWeakProv struct{}

//pact:requires x > 0
//pact:provides result0 >= 0
func (badRefineWeakProv) Work(x int) int { return x }

var _ badRefineSpec = badRefineStrongReq{} // want "badRefineStrongReq can't be used as badRefineSpec: method Work requires 10 < arg0"
var _ badRefineSpec = badRefineWeakProv{}  // want "badRefineWeakProv can't be used as badRefineSpec: method Work doesn't provide 0 < result0"

// ---- multi-field const struct invariant negative tests ----

//pact:invariant lo < hi
type badStrictSpan struct {
	//pact:const
	lo int
	//pact:const
	hi int
}

func useBadMultiFieldStructInv() {
	var z badStrictSpan // want "invariant on badStrictSpan requires"
	_ = z
	_ = badStrictSpan{lo: 5, hi: 2} // want "invariant on badStrictSpan requires"
	s := badStrictSpan{lo: 1, hi: 5}
	s.lo = 10 // want "s.lo is const"
	_ = s
}

// ---- named map invariant negative tests ----

//pact:invariant len(k) > 0 && v > 0
type badPosMap map[string]int

func useBadMapInvariants(m badPosMap, raw map[string]int, k string) {
	_ = badPosMap{"": 1}         // want "map invariant on badPosMap requires"
	_ = badPosMap{"a": 0}        // want "map invariant on badPosMap requires"
	m[""] = 1                    // want "map invariant on m.* requires"
	m["a"] = 0                   // want "map invariant on m.* requires"
	m["a"] += 1                  // want "map invariant on m.* requires"
	_ = badPosMap(raw)           // want "converting map.string.int to badPosMap would bypass the map invariant"
	var plain map[string]int = m // want "converting badPosMap to map.string.int would lose track of the map invariant"
	_ = plain
	maps.Copy(m, raw) // want "copying map.string.int into badPosMap would bypass the map invariant"
	v := m[k]
	//pact:assert v > 0 // want "assert 0 < v"
	_ = v
}

// ---- stdlib slices/maps negative tests ----

//pact:invariant v > 0
type badStdPosSlice []int

func useBadStdlibSlices(s badStdPosSlice, raw []int) {
	_ = slices.Insert(s, 0, 0)          // want "element invariant on badStdPosSlice requires"
	_ = slices.Insert(s, 0, raw...)     // want "inserting ..int into badStdPosSlice would bypass the element invariant"
	_ = slices.Replace(s, 0, 0, -1)     // want "element invariant on badStdPosSlice requires"
	_ = slices.Replace(s, 0, 0, raw...) // want "inserting ..int into badStdPosSlice would bypass the element invariant"
}

//pact:nopanic
func badMapsCopyNil(dst, src map[string]int) {
	maps.Copy(dst, src) // want "badMapsCopyNil is nopanic, but maps.Copy may panic"
}

// ---- rule cycle negative test ----

//pact:fact BadCycleA(x int)
//pact:fact BadCycleB(x int)
//pact:rule (x int) BadCycleA(x) gives BadCycleB(x)
//pact:rule (x int) BadCycleB(x) gives BadCycleA(x)

func useBadRuleCycle(x int) {
	//pact:assert BadCycleA(x) // want "assert BadCycleA"
}

// ---- loop invariant negative tests ----

func useBadLoopInvariants(n int, m *Spin) {
	x := -1
	//pact:invariant x >= 0 // want "loop invariant on loop entry requires"
	for i := 0; i < n; i++ {
		x = 1
	}
	_ = x

	y := 0
	//pact:invariant y >= 0 // want "loop invariant after loop iteration requires"
	for i := 0; i < n; i++ {
		y--
	}

	//pact:invariant Inside(m) // want "an invariant can only hold facts and comparisons, not the affine token"
	for i := 0; i < n; i++ {
		_ = i
	}

	//pact:assume invariant n >= 0 // want "invariant can't be assumed"
	for i := 0; i < n; i++ {
		_ = i
	}
}

// ---- expression fresh-id collision regressions ----

//pact:token affine FreshPerm(x int)

func freshMaybeErr() error { return nil }

//pact:requires FreshPerm(x)
func freshConsume(x int) {}

func badExprFreshNoCollision(x int) {
	learned := freshMaybeErr() == nil
	if learned {
		freshConsume(x) // want "freshConsume requires FreshPerm.x., which isn't established here"
	}
}

//pact:requires FreshPerm(x)
func badExprFreshDoubleConsume(x int) {
	learned := freshMaybeErr() == nil
	if learned {
		freshConsume(x)
		freshConsume(x) // want "freshConsume requires FreshPerm.x., which isn't established here"
	}
}

func badSliceFreshNoCollision(s []int, x int) {
	if len(s) > 1 {
		sub := slices.Clone(s)[1:]
		_ = sub
		freshConsume(x) // want "freshConsume requires FreshPerm.x., which isn't established here"
	}
}

func badStringConvEqFreshNoCollision(b []byte, x int) {
	empty := string(b) == ""
	if empty {
		freshConsume(x) // want "freshConsume requires FreshPerm.x., which isn't established here"
	}
}

// ---- soundness audit regressions ----

//pact:nopanic
func twoIntsAudit() (int, int) { return 1, 2 }

func badCoerceTupleCollision(x int) {
	var a, b any
	a, b = twoIntsAudit()
	if a != b {
		freshConsume(x) // want "freshConsume requires FreshPerm.x., which isn't established here"
	}
}

//pact:nopanic
func badHeadroomCrossWidth(a int64, b int8) {
	a2 := a / 2
	if int64(b) == a2 {
		y := b + 1
		if y < 0 {
			panic("boom") // want "badHeadroomCrossWidth is nopanic, but this call to panic may panic"
		}
	}
}

type badAuditPosBox struct {
	//pact:invariant x > 0
	x int
}

type badAuditRawBox struct {
	x int
}

type badAuditConstBox struct {
	//pact:const
	x int
}

//pact:nopanic
func badCompositeFieldInvStillAlive() {
	s := badAuditPosBox{x: -1} // want "invariant on badAuditPosBox.x requires"
	_ = s.x
	panic("boom") // want "badCompositeFieldInvStillAlive is nopanic, but this call to panic may panic"
}

func badAuditPtrConvInv(p *badAuditPosBox) {
	if p == nil {
		return
	}
	raw := (*badAuditRawBox)(p) // want "converting .*badAuditPosBox to .*badAuditRawBox would lose track of the invariant"
	raw.x = -5
}

func badAuditPtrConvConst(p *badAuditConstBox) {
	if p == nil {
		return
	}
	raw := (*badAuditRawBox)(p) // want "converting .*badAuditConstBox to .*badAuditRawBox would lose track of const fields"
	raw.x = 42
}

type badRefinesSpec interface {
	//pact:provides r > 0
	Get(x int) (r int)
}

type badRefinesImpl struct{}

//pact:requires x > 0
//pact:provides r > 0
func (badRefinesImpl) Get(x int) (r int) { return x }

func badAuditRefines() badRefinesSpec { // want "badRefinesImpl can't be used as badRefinesSpec: method Get"
	return badRefinesImpl{}
}

func badAuditCorruptSlice[S ~[]int](s S) {
	if len(s) > 0 {
		s[0] = 0
	}
}

type badAuditSliceBox[S ~[]int] struct {
	s S
}

func badAuditCorruptMap[M ~map[string]int](m M) {
	m["k"] = 0
}

func badAuditCorruptStruct[T ~struct{ x int }](p *T) {
	_ = p
}

func badAuditGenericStructural(s badStdPosSlice, m badPosMap, b *badAuditPosBox) {
	badAuditCorruptSlice(s)                    // want "could break its slice element invariant"
	_ = badAuditSliceBox[badStdPosSlice]{s: s} // want "could break its slice element invariant"
	badAuditCorruptMap(m)                      // want "could break its map invariant"
	badAuditCorruptStruct(b)                   // want "could break its struct contract"
	_ = slices.Insert[badStdPosSlice, int]     // want "could break its slice element invariant"
}

//pact:on copy never
type badAuditNoCopy struct{ x int }

func badAuditStdlibZeroAndCopy(s badStdPosSlice, nc []badAuditNoCopy, ncm map[int]badAuditNoCopy) {
	if len(s) >= 2 {
		_ = slices.Delete(s, 0, 1)     // want "slices.Delete zeroes removed backing-array elements"
		_ = slices.Compact(s)          // want "slices.Compact zeroes removed backing-array elements"
		_ = slices.Replace(s, 0, 2, 1) // want "slices.Replace may zero removed backing-array elements"
	}
	_ = slices.Clone(nc) // want "could copy a badAuditNoCopy, which must never be copied"
	_ = maps.Clone(ncm)  // want "a badAuditNoCopy must never be copied"
	if len(nc) >= 2 {
		_ = [2]badAuditNoCopy(nc) // want "a badAuditNoCopy must never be copied"
	}
}

func badAuditTupleSliceZero() (badStdPosSlice, int)        { return nil, 0 }
func badAuditTupleSliceRaw() (badStdPosSlice, []int)       { return nil, nil }
func badAuditTupleSliceInsert() (badStdPosSlice, int, int) { return nil, 0, 0 }
func badAuditTupleMapRaw() (badPosMap, map[string]int)     { return nil, nil }

func badAuditTupleCalls() {
	_ = append(badAuditTupleSliceZero())          // want "element invariant on badStdPosSlice requires"
	_ = copy(badAuditTupleSliceRaw())             // want "copying ..int into badStdPosSlice would bypass the element invariant"
	_ = slices.Insert(badAuditTupleSliceInsert()) // want "element invariant on badStdPosSlice requires"
	maps.Copy(badAuditTupleMapRaw())              // want "copying map.string.int into badPosMap would bypass the map invariant"
}

//pact:requires x >= 0
func badAuditLoopInvFirstStmt(x, n int) {
	//pact:invariant x >= 0 // want "loop invariant after loop iteration requires"
	for x < n {
		x = -1
	}
}

func badAuditAlwaysRecoversCond(n *Node, cond bool) {
	n.mu.Acquire()
	func() {
		defer func() {
			if cond {
				return
			}
			recover()
		}()
		panic("boom") // want "Locked.n.mu. is still held if this call to panic panics"
	}()
	n.mu.Release()
}

//pact:noescape p
//pact:nopanic
func badAuditSet100(p *int) int {
	if p == nil {
		return 1
	}
	*p = 100
	return 1
}

//pact:nopanic
func badAuditEvalOrderCompound() {
	x := 1
	x += func() int { x = 100; return 1 }()
	if x != 2 {
		panic("boom") // want "badAuditEvalOrderCompound is nopanic, but this call to panic may panic"
	}
}

//pact:nopanic
func badAuditEvalOrderAdd() {
	x := 1
	z := x + func() int { x = 100; return 1 }()
	if z != 2 {
		panic("boom") // want "badAuditEvalOrderAdd is nopanic, but this call to panic may panic"
	}
}

//pact:nopanic
func badAuditEvalOrderEq() {
	x := 1
	if x != func() int { x = 100; return 1 }() {
		panic("boom") // want "badAuditEvalOrderEq is nopanic, but this call to panic may panic"
	}
}

//pact:nopanic
func badAuditEvalOrderNoEscape() {
	x := 1
	if x != badAuditSet100(&x) {
		panic("boom") // want "badAuditEvalOrderNoEscape is nopanic, but this call to panic may panic"
	}
}

//pact:nopanic
func badAuditEvalOrderAssignAll() {
	a, b := 0, 0
	x := 1
	a, b = x, func() int { x = 100; return 1 }()
	_ = b
	if a != 1 {
		panic("boom") // want "badAuditEvalOrderAssignAll is nopanic, but this call to panic may panic"
	}
}

//pact:nopanic
func badAuditTupleAssignIndexOrder(s []int) {
	if len(s) == 0 {
		return
	}
	i := 100
	i, s[i] = 0, 1 // want "badAuditTupleAssignIndexOrder is nopanic, but indexing s.i. may panic"
}

//pact:nopanic
func badAuditTupleAssignDerefOrder() {
	var p *int
	x := 1
	p, *p = &x, 2 // want "badAuditTupleAssignDerefOrder is nopanic, but p being nil may panic"
}

//pact:nopanic
func badAuditRangeUint64OverwritesKind(n uint64, x int) {
	for range n {
		if x >= 0 && uint64(x) < n {
			y := x + 1
			if y < 0 {
				panic("boom") // want "badAuditRangeUint64OverwritesKind is nopanic, but this call to panic may panic"
			}
		}
	}
}

func badAuditRangeNoCopyIntoAny(nc []badAuditNoCopy) {
	var a any
	for _, a = range nc { // want "a badAuditNoCopy must never be copied"
		_ = a
	}
}

type badWrapRWMutex struct {
	sync.RWMutex
}

//pact:owned
type badMultiPromoData struct {
	n int
}

type badMultiPromoNamed struct {
	//pact:guards Own(d)
	mu badWrapRWMutex
	//pact:const
	d *badMultiPromoData
}

type badMultiPromoEmb struct {
	//pact:guards Own(d)
	badWrapRWMutex
	//pact:const
	d *badMultiPromoData
}

func badMultiPromoWriteUnderRLock(a *badMultiPromoNamed, b *badMultiPromoEmb) {
	a.mu.RLock()
	defer a.mu.RUnlock()
	a.d.n++ // want "writing a.d.n needs Own.a.d."

	b.RLock()
	defer b.RUnlock()
	b.d.n++ // want "writing b.d.n needs Own.b.d."
}

func badMultiPromoForgotUnlock() {
	a := &badMultiPromoNamed{d: &badMultiPromoData{}}
	a.mu.Lock()
	a.d.n++
} // want "Locked.a.mu.RWMutex. is still held at this return"

func badMultiPromoNoLock(b *badMultiPromoEmb) int {
	return b.d.n // want "reading b.d.n needs read Own.b.d."
}

//pact:guarded
type badGuardedCounter struct {
	sync.RWMutex
	n int
}

func badGuardedNamedMisuse(c *badGuardedCounter) int {
	c.RLock()
	defer c.RUnlock()
	c.n++ // want "writing c.n needs Own.c."
	return c.n
}

func badGuardedNamedNoLock(c *badGuardedCounter) int {
	return c.n // want "reading c.n needs read Own.c."
}

type badGuardedAnonStore struct {
	//pact:guarded
	mu struct {
		badWrapRWMutex
		n int
		//pact:const
		id int
		//pact:invariant pos > 0
		pos int
	}
}

//pact:writes s.mu
func (s *badGuardedAnonStore) incLocked() { s.mu.n++ }

func badGuardedAnonNoLock(s *badGuardedAnonStore) int {
	return s.mu.n // want "reading s.mu.n needs read Own.s.mu."
}

func badGuardedAnonWriteUnderRLock(s *badGuardedAnonStore) {
	s.mu.RLock()
	defer s.mu.RUnlock()
	s.mu.n++ // want "writing s.mu.n needs Own.s.mu."
}

func badGuardedAnonHelperUnderRLock(s *badGuardedAnonStore) {
	s.mu.RLock()
	defer s.mu.RUnlock()
	s.incLocked() // want "incLocked borrows Own.s.mu., which isn't established here"
}

func badGuardedAnonConstWrite(s *badGuardedAnonStore) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.mu.id = 2 // want "s.mu.id is const"
}

func badGuardedAnonAddrEscape(s *badGuardedAnonStore) {
	p := &s.mu // want "a pointer to s.mu would escape its access rules"
	p.n = 1
}

func badGuardedAnonFieldAddrEscape(s *badGuardedAnonStore) {
	s.mu.Lock()
	defer s.mu.Unlock()
	p := &s.mu.n // want "a pointer into the owned .* would escape its owner"
	*p = 1
}

func badGuardedAnonValueCopy(s *badGuardedAnonStore) {
	s.mu.Lock()
	defer s.mu.Unlock()
	x := s.mu // want "can't copy annotated anonymous struct s.mu by value"
	_ = x
}

func badGuardedAnonRawInit() *badGuardedAnonStore {
	var raw struct {
		badWrapRWMutex
		n   int
		id  int
		pos int
	}
	return &badGuardedAnonStore{mu: raw} // want "can't initialize annotated anonymous struct field mu from a value"
}

func badGuardedAnonZeroInvariant() *badGuardedAnonStore {
	return &badGuardedAnonStore{} // want "invariant on .*pos requires 0 < 0"
}

func badGuardedAnonBreakInvariant(s *badGuardedAnonStore) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.mu.pos = 0 // want "invariant on s.mu.pos requires 0 < 0"
}

func badGuardedAnonCopyStore(s *badGuardedAnonStore) badGuardedAnonStore {
	return *s // want "copying a badGuardedAnonStore would copy its field mu.badWrapRWMutex"
}

type badRawAnonStore struct {
	mu struct {
		badWrapRWMutex
		n   int
		id  int
		pos int
	}
}

func badGuardedAnonPtrConvert(s *badGuardedAnonStore) *badRawAnonStore {
	return (*badRawAnonStore)(s) // want "converting .badGuardedAnonStore to .badRawAnonStore would lose track"
}

// //pact:confined negative tests.

type badConfinedNode struct {
	v int
}

var badConfinedGlobalMap map[string]int
var badConfinedGlobalNode *badConfinedNode

//pact:noescape n
//pact:never write(n)
func (n *badConfinedNode) Get() int { return n.v }

//pact:noescape n
func (n *badConfinedNode) Set(v int) { n.v = v }

func (n *badConfinedNode) Stash() { badConfinedGlobalNode = n }

type badConfinedStore struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		//pact:confined
		m map[string]int
		//pact:confined
		items []int
		//pact:confined
		buf []byte
		//pact:confined
		node *badConfinedNode
	}
}

func badConfinedMapReadAfterUnlock(s *badConfinedStore) {
	s.mu.RLock()
	m := s.mu.m
	s.mu.RUnlock()
	_ = m["a"]         // want "reading through m needs read Own.s.mu."
	_, _ = m["b"]      // want "reading through m needs read Own.s.mu."
	_ = len(m)         // want "reading through m needs read Own.s.mu."
	for k := range m { // want "reading through m needs read Own.s.mu."
		_ = k
	}
}

func badConfinedMapWriteUnderRLock(s *badConfinedStore, src map[string]int) {
	s.mu.RLock()
	defer s.mu.RUnlock()
	s.mu.m["a"] = 1        // want "writing through s.mu.m needs Own.s.mu."
	s.mu.m["a"]++          // want "writing through s.mu.m needs Own.s.mu."
	delete(s.mu.m, "a")    // want "writing through s.mu.m needs Own.s.mu."
	clear(s.mu.m)          // want "writing through s.mu.m needs Own.s.mu."
	maps.Copy(s.mu.m, src) // want "writing through s.mu.m needs Own.s.mu."
}

func badConfinedEscapes(s *badConfinedStore, ch chan map[string]int, sink func(map[string]int)) map[string]int {
	s.mu.Lock()
	defer s.mu.Unlock()
	m := s.mu.m
	badConfinedGlobalMap = m // want "storing into badConfinedGlobalMap would escape its guard Own.s.mu."
	ch <- m                  // want "sending m on ch would escape its guard Own.s.mu."
	sink(m)                  // want "passing m to sink would escape its guard Own.s.mu."
	_ = []map[string]int{m}  // want "storing m in .* would escape its guard Own.s.mu."
	go func() {
		_ = m // want "capturing m in a goroutine would escape its guard Own.s.mu."
	}()
	go sink(m) // want "passing m to a goroutine would escape its guard Own.s.mu."
	fn := func() {
		_ = m["a"] // want "capturing m in a closure would escape its guard Own.s.mu."
	}
	_ = fn
	var boxed any = m
	m2 := boxed.(map[string]int)
	_ = m2
	return m // want "returning m would escape its guard Own.s.mu."
}

func badConfinedBoxedAfterUnlock(s *badConfinedStore) {
	s.mu.RLock()
	var boxed any = s.mu.m
	s.mu.RUnlock()
	m := boxed.(map[string]int)
	_ = m["a"] // want "reading through m needs read Own.s.mu."
}

func badConfinedIngress(s, s2 *badConfinedStore, ext map[string]int) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.mu.m = ext // want "storing ext into confined field s.mu.m may alias it outside its guard"

	leaked := make(map[string]int)
	badConfinedGlobalMap = leaked
	s.mu.m = leaked // want "storing leaked into confined field s.mu.m may alias it outside its guard"

	fresh := make(map[string]int)
	s.mu.m = fresh
	s2.mu.Lock()
	defer s2.mu.Unlock()
	s2.mu.m = fresh  // want "storing fresh into confined field s2.mu.m would escape its guard Own.s.mu."
	s2.mu.m = s.mu.m // want "storing s.mu.m into confined field s2.mu.m would escape its guard Own.s.mu."
}

func badConfinedFreshAfterUnlock(s *badConfinedStore) {
	fresh := make(map[string]int)
	s.mu.Lock()
	s.mu.m = fresh
	s.mu.Unlock()
	_ = fresh["a"] // want "reading through fresh needs read Own.s.mu."
}

func badConfinedLitInitWithoutLock() {
	fresh := make(map[string]int)
	s := &badConfinedStore{
		mu: struct {
			sync.RWMutex
			m     map[string]int
			items []int
			buf   []byte
			node  *badConfinedNode
		}{m: fresh},
	}
	_ = s
	_ = fresh["a"] // want "reading through fresh needs read Own"
}

func badConfinedSlice(s *badConfinedStore, src []int) []int {
	var sub []int
	var p *int
	func() {
		s.mu.RLock()
		defer s.mu.RUnlock()
		_ = append(s.mu.items, 1) // want "writing through s.mu.items needs Own.s.mu."
		copy(s.mu.items, src)     // want "writing through s.mu.items needs Own.s.mu."
		slices.Sort(s.mu.items)   // want "writing through s.mu.items needs Own.s.mu."
		sub = s.mu.items[:1]
		p = &s.mu.items[0]
		_ = unsafe.String(unsafe.SliceData(s.mu.buf), 1) // want "unsafe.String.* would escape its guard Own.s.mu."
	}()
	_ = sub[0] // want "reading through sub needs read Own.s.mu."
	_ = *p     // want "reading through p needs read Own.s.mu."
	return sub // want "returning sub would escape its guard Own.s.mu."
}

func badConfinedPtr(s *badConfinedStore) {
	var p *badConfinedNode
	var fp *int
	func() {
		s.mu.RLock()
		defer s.mu.RUnlock()
		p = s.mu.node
		s.mu.node.v = 1 // want "writing through s.mu.node.v needs Own.s.mu."
		p.Set(1)        // want "writing through p needs Own.s.mu."
		p.Stash()       // want "passing p to p.Stash would escape its guard Own.s.mu."
		mv := p.Get     // want "method value p.Get would escape its guard Own.s.mu."
		_ = mv
		fp = &s.mu.node.v
	}()
	_ = p.v // want "reading through p.v needs read Own.s.mu."
	*fp = 2 // want "writing through fp needs Own.s.mu."
}

//pact:owned
type badConfinedOwned struct {
	//pact:confined
	m map[string]int
}

type badConfinedOwnedRaw struct {
	m map[string]int
}

//pact:writes b
func badConfinedCopyAndConvert(b *badConfinedOwned) badConfinedOwned {
	_ = (*badConfinedOwnedRaw)(b) // want "converting .badConfinedOwned to .badConfinedOwnedRaw would lose track of confined fields"
	return *b                     // want "copying a badConfinedOwned would copy its confined field m"
}

//pact:reads s.mu
//pact:confined read r to Own(s.mu)
func (s *badConfinedStore) badReadView() (r map[string]int) {
	return s.mu.m
}

func badConfinedWriteReadView(s *badConfinedStore) {
	s.mu.Lock()
	defer s.mu.Unlock()
	v := s.badReadView()
	v["a"] = 1 // want "v is a read-only confined view, so it can't be written through"
}

//pact:reads s.mu
//pact:confined r to Own(s.mu)
func (s *badConfinedStore) badUpgradeReadView() (r map[string]int) {
	return s.badReadView() // want "returning r would escape its guard Own.s.mu."
}

//pact:token affine BadIterValid(it *badConfinedIter)
type badConfinedIter struct {
	key []byte
}

//pact:assume provides BadIterValid(it)
func (it *badConfinedIter) First() {}

//pact:borrows BadIterValid(it)
//pact:confined read r to BadIterValid(it)
func (it *badConfinedIter) Key() (r []byte) { return it.key }

//pact:clears BadIterValid(it)
func (it *badConfinedIter) Next() {}

func badConfinedIterUse(it *badConfinedIter) []byte {
	it.First()
	k := it.Key()
	k[0] = 1 // want "k is a read-only confined view, so it can't be written through"
	it.Next()
	_ = k[0] // want "reading through k needs read BadIterValid.it."
	return k // want "returning k would escape its guard BadIterValid.it."
}

type badViewIface interface {
	View() map[string]int
}

type badViewImpl struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		//pact:confined
		m map[string]int
	}
}

//pact:confined read r to Own(v.mu)
func (v *badViewImpl) View() (r map[string]int) { return nil }

func badConfinedIfaceRefine(v *badViewImpl) { // want "returns a confined result that isn't declared here"
	var _ badViewIface = v
}

// Slice-bearing value structs returned from //pact:confined read methods.

type badConfinedTimestamp struct {
	WallTime int64
}

type badConfinedMVCCKey struct {
	Key       []byte
	Timestamp badConfinedTimestamp
}

type badConfinedSpan struct {
	Key, EndKey []byte
}

type badConfinedRangeStack struct {
	keys [][]byte
}

//pact:noescape s
//pact:never write(s)
func (s *badConfinedRangeStack) Count() int { return len(s.keys) }

//pact:noescape s
func (s *badConfinedRangeStack) Clear() { s.keys = nil }

//pact:borrows read BadIterValid(it)
//pact:confined read r to BadIterValid(it)
func (it *badConfinedIter) UnsafeKey() (r badConfinedMVCCKey) { return badConfinedMVCCKey{Key: it.key} }

//pact:borrows read BadIterValid(it)
//pact:confined read r to BadIterValid(it)
func (it *badConfinedIter) RangeBounds() (r badConfinedSpan) {
	return badConfinedSpan{Key: it.key, EndKey: it.key}
}

//pact:borrows read BadIterValid(it)
//pact:confined read r to BadIterValid(it)
func (it *badConfinedIter) RangeKeys() (r badConfinedRangeStack) { return badConfinedRangeStack{} }

func badConfinedStructViewUse(it *badConfinedIter) (badConfinedMVCCKey, []byte) {
	it.First()
	k := it.UnsafeKey()
	k.Key[0] = 1                                    // want "k.Key is a read-only confined view, so it can't be written through"
	k.Timestamp = badConfinedTimestamp{WallTime: 5} // must not clear k's tether
	sp := it.RangeBounds()
	rk := it.RangeKeys()
	rk.Clear()                       // want "rk is a read-only confined view, so it can't be written through"
	_ = badConfinedSpan{Key: sp.Key} // want "storing sp.Key in Key would escape its guard BadIterValid.it."
	it.Next()
	_ = k.Key[0]     // want "reading through k.Key needs read BadIterValid.it."
	_ = sp.EndKey[0] // want "reading through sp.EndKey needs read BadIterValid.it."
	_ = rk.Count()   // want "reading through rk needs read BadIterValid.it."
	return k, sp.Key // want "returning k would escape its guard BadIterValid.it." "returning sp.Key would escape its guard BadIterValid.it."
}

//pact:clears BadIterValid(it)
//pact:assume provides BadIterValid(it) if ok
func (it *badConfinedIter) NextBool() (ok bool) { return false }

func badConfinedStaleAfterNext(it *badConfinedIter) {
	it.First()
	k := it.Key()
	if it.NextBool() {
		_ = k[0] // want "reading through k after its guard BadIterValid.it. was released"
	}
}

func badConfinedStaleInLoop(it *badConfinedIter) {
	var prev []byte
	it.First()
	for ok := true; ok; ok = it.NextBool() {
		if prev != nil {
			_ = prev[0] // want "reading through prev after its guard BadIterValid.it. was released"
		}
		prev = it.Key()
	}
}

func badConfinedStaleAfterRelock(s *badConfinedStore) {
	s.mu.Lock()
	m := s.mu.m
	s.mu.Unlock()
	s.mu.Lock()
	defer s.mu.Unlock()
	_ = m["a"] // want "reading through m after its guard Own.s.mu. was released"
	s.mu.m = m // want "storing m into confined field s.mu.m would escape its guard Own.s.mu."
}

//pact:fn cb nopanic
func badConfinedRunCB(cb func()) { cb() }

func badConfinedClosureRelock(s *badConfinedStore, it *badConfinedIter) func() byte {
	s.mu.Lock()
	m := s.mu.m
	badConfinedRunCB(func() {
		_ = m // want "capturing m in a closure would escape its guard Own.s.mu."
	})
	s.mu.Unlock()

	it.First()
	k := it.Key()
	cb := func() byte {
		it.First()
		return k[0] // want "capturing k in a closure would escape its guard BadIterValid.it."
	}
	return cb
}

type badPlainSub struct {
	x int
}

type badAddrGuarded struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		arr    [4]int
		sub    badPlainSub
		subArr [2]badPlainSub
		//pact:confined
		sliceSub []badPlainSub
		//pact:confined
		m map[string]int
	}
}

//pact:noescape p
func badMutateMapPtr(p *map[string]int) { (*p)["a"] = 1 }

//pact:noescape p
//pact:never write(p)
func badReadMapPtr(p *map[string]int) int { return (*p)["a"] }

func badGuardedAddrBypasses(s *badAddrGuarded) {
	var p *int
	var m map[string]int
	func() {
		s.mu.Lock()
		defer s.mu.Unlock()
		_ = &s.mu.arr[0]      // want "a pointer into the owned .* would escape its owner"
		_ = s.mu.arr[:]       // want "a pointer into the owned .* would escape its owner"
		_ = &s.mu.sub.x       // want "a pointer into the owned .* would escape its owner"
		_ = &s.mu.subArr[0].x // want "a pointer into the owned .* would escape its owner"
		p = &s.mu.sliceSub[0].x
		m = s.mu.m
	}()
	_ = *p                // want "reading through p needs read Own.s.mu."
	_ = badReadMapPtr(&m) // want "reading through &m needs read Own.s.mu."

	s.mu.RLock()
	defer s.mu.RUnlock()
	m2 := s.mu.m
	badMutateMapPtr(&m2) // want "writing through &m2 needs Own.s.mu."
}

//pact:noescape p
//pact:never write(p)
//pact:nopanic
func badReadBufNoEsc(p []byte) int { return len(p) }

func badConfinedSelectTypeSwitchDefer(s *badConfinedStore, it *badConfinedIter, ch chan []byte, sink func([]byte), cond bool) []byte {
	func() {
		s.mu.Lock()
		defer s.mu.Unlock()
		select {
		case ch <- s.mu.buf: // want "sending s.mu.buf on ch would escape its guard Own.s.mu."
		default:
		}
	}()

	if cond {
		s.mu.Lock()
		defer sink(s.mu.buf) // want "passing s.mu.buf to sink would escape its guard Own.s.mu."
		s.mu.Unlock()
	}
	for range 2 {
		s.mu.Lock()
		defer badReadBufNoEsc(s.mu.buf) // want "reading through s.mu.buf needs read Own.s.mu."
		s.mu.Unlock()
	}

	it.First()
	var a any = it.Key()
	switch v := a.(type) {
	case []byte:
		return v // want "returning v would escape its guard BadIterValid.it."
	case badConfinedOwned: // want "copying a badConfinedOwned would copy its confined field m"
	}
	return nil
}

// Unsafe pointer cast from possibly-nil pointer must still report nil deref.
//
//pact:nopanic
func badUnsafePtrNilDeref(p *int) int {
	q := (*int)(unsafe.Pointer(p))
	return *q // want "badUnsafePtrNilDeref is nopanic, but q being nil may panic"
}

// Statement/block //pact:assume nopanic: scope, non-assumed rejection, and misplaced.

func badMayPanicHelper() int { panic("boom") }

//pact:nopanic
func badAssumeNoPanicScope(s *badConfinedStore) {
	//pact:assume nopanic
	{
		_ = badMayPanicHelper()
		_ = s.mu.m["a"] // want "reading s.mu.m needs read Own.s.mu."
		// Non-inlined closure inside an assumed-nopanic block is not silenced.
		//pact:nopanic
		cb := func() {
			_ = badMayPanicHelper() // want "cb is nopanic, but badMayPanicHelper may panic"
		}
		cb()
	}
	// Panics outside the assumed block are still reported.
	_ = badMayPanicHelper() // want "badAssumeNoPanicScope is nopanic, but badMayPanicHelper may panic"

	// Non-assumed //pact:nopanic on a statement is still rejected.
	//pact:nopanic // want "//pact:nopanic inside a function must be on a function literal"
	_ = badMayPanicHelper() // want "badAssumeNoPanicScope is nopanic, but badMayPanicHelper may panic"

	// Extra arguments rejected.
	//pact:assume nopanic extra // want "nopanic takes nothing after it"
	_ = badMayPanicHelper() // want "badAssumeNoPanicScope is nopanic, but badMayPanicHelper may panic"

	// Trailing //pact:assume nopanic with no statement after it.
	//pact:assume nopanic // want "//pact:assume nopanic inside a function must be on a statement, block, or function literal"
}

// 01_lockread: writes to array elements and pointer-receiver methods on value fields under RLock / freeze.
type badLockReadStats struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		hist [4]int
		buf  bytes.Buffer
	}
}

func (s *badLockReadStats) badArrayInc(i int) {
	s.mu.RLock()
	defer s.mu.RUnlock()
	s.mu.hist[i&3]++ // want "writing s.mu.hist needs Own.s.mu."
}

func (s *badLockReadStats) badPtrRecvUnderRLock(b byte) {
	s.mu.RLock()
	defer s.mu.RUnlock()
	s.mu.buf.WriteByte(b) // want "writing s.mu.buf needs Own.s.mu."
}

//pact:owned
type badFrozenMsg struct {
	arr   [4]int
	items [2]struct{ x int }
}

func badFrozenArrWrite() {
	m := &badFrozenMsg{}
	//pact:turn Own(m) into Frozen(m)
	m.arr[0] = 5 // want "writing m.arr needs Own.m."
}

func badFrozenArrStructWrite() {
	m := &badFrozenMsg{}
	//pact:turn Own(m) into Frozen(m)
	m.items[1].x = 7 // want "writing m.items needs Own.m."
}

// 04_zerovalue: zero values via recovered panic, reslicing into capacity, and inline FuncLit named results.
type badPos struct {
	//pact:invariant v > 0
	v int
}

var badPosHook = func() {}

func badPosViaRecover() badPos {
	defer func() { recover() }()
	badPosHook() // want "invariant on badPos.v requires 0 < 0"
	panic("x")   // want "invariant on badPos.v requires 0 < 0"
}

func badPosViaCap(p badPos) badPos {
	s := append([]badPos(nil), p, p)
	s = s[:cap(s)] // want "invariant on badPos.v requires 0 < 0"
	return s[len(s)-1]
}

func badPosViaInlineLit() badPos {
	return func() (p badPos) { return }() // want "invariant on badPos.v requires 0 < 0"
}

// 05_fnarg: //pact:fn on tuple-expanded calls and method expressions.
//
//pact:fn f nopanic
//pact:nopanic
func badRunFn(n int, f func()) { f() }

func badMkFn() (int, func()) { return 0, func() { panic("boom") } }

//pact:nopanic
func badTupleFnArg() { badRunFn(badMkFn()) } // want "badMkFn.. returns an unknown function"

type badFnType func()

//pact:fn g nopanic
//pact:nopanic
func (f badFnType) Run(g func()) { g() }

func badSafeFn() {}

//pact:nopanic
func badMethodExprFnArg() { badFnType.Run(badSafeFn, func() { panic("boom") }) } // want "the function passed to badFnType.Run is nopanic, but this call to panic may panic"

// 06_nopanic: nil interface method value, uncomparable slice/map equality, huge make.
//
//pact:nopanic
func badNilIfaceMethodVal(e error) func() string { return e.Error } // want "badNilIfaceMethodVal is nopanic, but evaluating method value e.Error on a nil interface may panic"

//pact:nopanic
func badSlicesEqAny(a, b []any) bool { return slices.Equal(a, b) } // want "badSlicesEqAny is nopanic, but slices.Equal may panic"

//pact:nopanic
func badSlicesContainsAny(a []any, v any) bool { return slices.Contains(a, v) } // want "badSlicesContainsAny is nopanic, but slices.Contains may panic"

//pact:nopanic
func badSlicesIndexAny(a []any, v any) int { return slices.Index(a, v) } // want "badSlicesIndexAny is nopanic, but slices.Index may panic"

//pact:nopanic
func badMapsEqAny(a, b map[int]any) bool { return maps.Equal(a, b) } // want "badMapsEqAny is nopanic, but maps.Equal may panic"

type badHugeElem [1 << 28]int64

//pact:nopanic
func badMakeHugeElem() int { return len(make([]badHugeElem, 1<<20)) } // want "badMakeHugeElem is nopanic, but make with a variable size may panic"

// 11_nilmust: nil interface receiver panics before consuming must token.
//pact:token linear BadNilMustOpen(v int)

//pact:assume provides BadNilMustOpen(v)
//pact:assume nopanic
func badNilMustMk() (v int) { return 1 }

type badMustCloser interface {
	//pact:requires BadNilMustOpen(v)
	Close(v int)
}

func badNilMustLeak(c badMustCloser) {
	v := badNilMustMk()
	c.Close(v) // want "BadNilMustOpen.v. is still held if c.Close panics"
}

// 14_variadic: variadic parameter binds to slice of args, not first arg.
//
//pact:requires len(xs) >= 2
//pact:nopanic
func badVarSecond(xs ...string) string { return xs[1] }

//pact:nopanic
func badVarRequires() string { return badVarSecond("ab") } // want "badVarSecond requires 2 <= len.variadic."

//pact:provides len(xs) >= 1 if ok
func badVarNonEmpty(xs ...string) (ok bool) { return len(xs) >= 1 }

//pact:nopanic
func badVarProvides(s string) byte {
	if badVarNonEmpty(s) {
		return s[0] // want "badVarProvides is nopanic, but indexing s.0. may panic"
	}
	return 0
}

func badVarThird(xs ...[]int) []int { return xs[2] }

//pact:nopanic
func badVarInferred(a []int) []int {
	if len(a) >= 3 {
		return badVarThird(a) // want "badVarInferred is nopanic, but badVarThird may panic"
	}
	return nil
}

// 15_methodexpr: promoted method expression must bind receiver to embedded field, not outer struct.
type badEmbInner struct{ l *int }

//pact:fact BadEmbReady(l *int)
//pact:assume provides BadEmbReady(l)
func badEmbMark(l *int) {}

//pact:requires BadEmbReady(i.l)
func (i badEmbInner) Check() {}

type badEmbWrap struct {
	badEmbInner
	l *int
}

func badPromotedMethodExpr(a, b *int) {
	w := badEmbWrap{badEmbInner: badEmbInner{l: a}, l: b}
	badEmbMark(b)
	badEmbWrap.Check(w) // want "badEmbWrap.Check requires BadEmbReady.w.badEmbInner.l."
}

// 02_lockalias: RLocker, pointer lock aliasing, helper bypass, and method expr unlock.
type badLockAliasNode struct {
	//pact:guards Own(st)
	mu sync.RWMutex
	//pact:const
	st *state
}

func (n *badLockAliasNode) badViaRLocker() int {
	if n.st == nil {
		return 0
	}
	n.mu.RLock()
	defer n.mu.RUnlock()
	l := n.mu.RLocker() // want "calling n.mu.RLocker would let its rules be used through another name"
	l.Unlock()
	t := n.st.term
	l.Lock()
	return t
}

type badLockAliasPtrNode struct {
	//pact:guards Own(st)
	mu *sync.Mutex
	//pact:const
	st *state
}

func (n *badLockAliasPtrNode) badViaAlias() {
	if n.mu == nil || n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	m := n.mu // want "reading n.mu would let its rules be used through another name"
	m.Unlock()
	n.st.term++
	m.Lock()
}

//pact:requires m != nil
func badUnlockHelper(m *sync.Mutex) { m.Unlock() }

func (n *badLockAliasPtrNode) badViaHelper() {
	if n.mu == nil || n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	badUnlockHelper(n.mu) // want "reading n.mu would let its rules be used through another name"
	n.st.term++
}

func (n *badLockAliasPtrNode) badViaMethodExpr() {
	if n.mu == nil || n.st == nil {
		return
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	(*sync.Mutex).Unlock(n.mu)
	n.st.term++              // want "reading n.st.term needs read Own.n.st."
	(*sync.Mutex).Lock(n.mu) // want "Own.n.st. is already held"
}

// 03_anyassert: reaching a requires-annotated method through any + type assert / type switch / generic.
type badAnyAcker interface{ BadAnyAck(n int) }

type badAnyImpl struct{ l *int }

//pact:requires BadEmbReady(i.l)
func (i badAnyImpl) BadAnyAck(n int) {}

func badAnyViaAssert(l *int, n int) {
	var x any = badAnyImpl{l}
	x.(badAnyAcker).BadAnyAck(n) // want "asserting any to badAnyAcker could reach .*badAnyImpl.BadAnyAck, which requires"
}

func badAnyViaSwitch(l *int, n int) {
	var x any = badAnyImpl{l}
	switch v := x.(type) {
	case badAnyAcker: // want "asserting any to badAnyAcker could reach .*badAnyImpl.BadAnyAck, which requires"
		v.BadAnyAck(n)
	}
}

func badAnyViaGeneric[T any](t T, n int) {
	if a, ok := any(t).(badAnyAcker); ok { // want "asserting any to badAnyAcker could reach .*badAnyImpl.BadAnyAck, which requires"
		a.BadAnyAck(n)
	}
}

func badAnyUseGeneric(l *int, n int) { badAnyViaGeneric(badAnyImpl{l}, n) }

// 07_constfield: overwriting const fields via append, generic set, and slices.Reverse.
type badConstReplica struct {
	//pact:const
	log *int
}

func badConstViaAppend(rs []badConstReplica, other *int) {
	if len(rs) == 0 {
		return
	}
	rs = append(rs[:0], badConstReplica{log: other}) // want "appending could overwrite a whole badConstReplica"
}

func badGenericSet[T any](p *T, v T) { *p = v }

func badConstViaGeneric(r *badConstReplica, other *int) {
	badGenericSet(r, badConstReplica{log: other}) // want "using badConstReplica as a type argument to badGenericSet could overwrite a whole badConstReplica"
}

func badConstViaReverse(rs []badConstReplica) {
	slices.Reverse(rs) // want "could overwrite a whole badConstReplica and change its const fields"
}

// 08_ownedbypass: pointer conversion and generic read/write bypassing owned access rules.
//
//pact:owned
type badOwnedMsg struct{ body string }

type badPlainMsg struct{ body string }

func badOwnedConvWrite(m *badOwnedMsg) { (*badPlainMsg)(m).body = "x" } // want "converting \*badOwnedMsg to \*badPlainMsg would lose track of access rules on badOwnedMsg"

func badOwnedConvRead(m *badOwnedMsg) string { return (*badPlainMsg)(m).body } // want "converting \*badOwnedMsg to \*badPlainMsg would lose track of access rules on badOwnedMsg"

func badGenericGet[T any](p *T) T { return *p }

func badOwnedGenericWrite(m *badOwnedMsg) { badGenericSet(m, badOwnedMsg{body: "x"}) } // want "using badOwnedMsg as a type argument to badGenericSet would access \*badOwnedMsg without its access rules"

func badOwnedGenericRead(m *badOwnedMsg) string {
	c := badGenericGet(m) // want "using badOwnedMsg as a type argument to badGenericGet would access \*badOwnedMsg without its access rules"
	return c.body
}

// 09_copyaddr: recursive on copy never (struct/array), value conversion, and generic copy/addr.
//
//pact:on copy never
type badNoCopyOnce struct{ done bool }

type badNoCopyTwin struct{ done bool }

func badCopyViaStruct(h *struct{ o badNoCopyOnce }) struct{ o badNoCopyOnce } { return *h } // want "a badNoCopyOnce must never be copied"

func badCopyViaArray(a *[2]badNoCopyOnce) [2]badNoCopyOnce { return *a } // want "a badNoCopyOnce must never be copied"

func badCopyViaConv(o *badNoCopyOnce) badNoCopyTwin { return badNoCopyTwin(*o) } // want "a badNoCopyOnce must never be copied"

func badCopyViaGeneric(o *badNoCopyOnce) badNoCopyOnce { return badGenericGet(o) } // want "using badNoCopyOnce as a type argument to badGenericGet could copy a badNoCopyOnce"

//pact:on addr never
type badPinned struct{ x int }

func badGenericFirst[T any](s []T) *T { return &s[0] }

func badAddrViaGeneric(ps []badPinned) *badPinned { return badGenericFirst(ps) } // want "using badPinned as a type argument to badGenericFirst could take the address of a badPinned"

// 10_neveralias: never write / never return through aliased slice, map, and local pointer.
//
//pact:never write(p)
func badNeverWriteViaSlice(p []byte) {
	xs := make([][]byte, 1)
	ys := xs
	ys[0] = p
	xs[0][0] = 1 // want "p is never to be written to, but this writes to xs.0..0."
}

//pact:never return(p)
func badNeverReturnViaSlice(p []byte) []byte {
	xs := make([][]byte, 1)
	ys := xs
	ys[0] = p
	return xs[0] // want "p is never to be returned, but this returns it"
}

//pact:never write(p)
func badNeverWriteViaMap(p []byte) {
	m := map[int][]byte{}
	m2 := m
	m2[0] = p
	m[0][0] = 1 // want "p is never to be written to, but this writes to m.0..0."
}

//pact:never write(p)
func badNeverWriteViaPointer(p []byte) {
	var x []byte
	q := &x
	*q = p
	x[0] = 1 // want "p is never to be written to, but this writes to x.0."
}

//pact:never return(p)
func badNeverReturnViaPointer(p []byte) []byte {
	var x []byte
	q := &x
	*q = p
	return x // want "p is never to be returned, but this returns it"
}

// ---- nil-dispatch through type parameter ----

type badNilDispBox struct{ x int }

func (b *badNilDispBox) noop() {}

type badNilDispPtr interface {
	*badNilDispBox
	noop()
}

//pact:requires p != nil
func badNilDispNeedNonNil[P badNilDispPtr](p P) {}

func badNilDispatchCall[P badNilDispPtr](p P) {
	p.noop()
	badNilDispNeedNonNil(p) // want "badNilDispNeedNonNil requires p != nil"
}

func badNilDispatchMethodVal[P badNilDispPtr](p P) {
	_ = p.noop
	badNilDispNeedNonNil(p) // want "badNilDispNeedNonNil requires p != nil"
}

// ---- go variadic ----

//pact:requires len(s) >= 2
func badGoVarNeed2(s ...string) {}

func badGoVariadicTooFew() {
	go badGoVarNeed2("onlyone") // want "badGoVarNeed2 requires 2 <= len"
}

// ---- core type in generic body ----

type badCorePos struct {
	//pact:invariant v > 0
	v int
}

func badCoreOwnedRead[P ~*badOwnedMsg](p P) badOwnedMsg {
	return *p // want "reading p needs read Own.p."
}

func badCoreOwnedWrite[P ~*badOwnedMsg](p P, m badOwnedMsg) {
	*p = m // want "writing p needs Own.p."
}

func badCoreMakeInv[S ~[]badCorePos](n int) S {
	return make(S, n) // want "invariant on badCorePos.v requires 0 < 0"
}

func badCoreMapReadInv[M ~map[string]badCorePos](m M, k string) badCorePos {
	return m[k] // want "invariant on badCorePos.v requires 0 < 0"
}

func badCoreAppendConst[S ~[]badConstReplica](s S, v badConstReplica) S {
	return append(s[:0], v) // want "appending could overwrite a whole badConstReplica"
}

func badCoreCopyConst[S ~[]badConstReplica](dst, src S) {
	copy(dst, src) // want "overwriting a whole badConstReplica would change its const fields"
}

// ---- generic summary: core types, fields, copies, recover, assert ----

func badSummarySetS[S ~[]E, E any](s S, i int, v E) { s[i] = v }
func badSummaryMakeS[S ~[]E, E any](n int) S        { return make(S, n) }
func badSummaryDerefP[P ~*E, E any](p P) E          { return *p }
func badSummaryStoreP[P ~*E, E any](p P, v E)       { *p = v }
func badSummaryMapRead[M ~map[K]V, K comparable, V any](m M, k K) V {
	return m[k]
}

func badSummaryCoreUses(rs []badConstReplica, o badConstReplica, m *badOwnedMsg, seq iter.Seq[badConstReplica]) {
	badSummarySetS(rs, 0, o)                            // want "using badConstReplica as a type argument to badSummarySetS could overwrite a whole badConstReplica"
	_ = badSummaryMakeS[[]badCorePos](1)                // want "invariant on badCorePos.v requires 0 < 0"
	_ = badSummaryDerefP(m)                             // want "using badOwnedMsg as a type argument to badSummaryDerefP would access \*badOwnedMsg"
	badSummaryStoreP(m, badOwnedMsg{})                  // want "using badOwnedMsg as a type argument to badSummaryStoreP would access \*badOwnedMsg"
	_ = badSummaryMapRead(map[string]badCorePos{}, "k") // want "invariant on badCorePos.v requires 0 < 0"
	_ = slices.AppendSeq(rs[:0], seq)                   // want "using badConstReplica as a type argument to AppendSeq could overwrite a whole badConstReplica"
}

type badSummaryCell[T any] struct{ v T }

func (c *badSummaryCell[T]) Get() T     { return c.v }
func (c *badSummaryCell[T]) Set(v T)    { c.v = v }
func (c *badSummaryCell[T]) Both() [2]T { return [2]T{c.v, c.v} }
func (c *badSummaryCell[T]) Send(ch chan T) {
	ch <- c.v
}
func (c *badSummaryCell[T]) Throw() { panic(c.v) }

func badSummaryFirst[T any](s []T) T { return s[0] }

func badSummaryFieldAndCopyUses(c *badSummaryCell[badConstReplica], o badConstReplica, om *badSummaryCell[badOwnedMsg], ms []badOwnedMsg, nc *badSummaryCell[badAuditNoCopy], ch chan badAuditNoCopy) {
	c.Set(o)                // want "using badConstReplica as a type argument to Set could overwrite a whole badConstReplica"
	_ = om.Get()            // want "using badOwnedMsg as a type argument to Get would access \*badOwnedMsg"
	om.Set(badOwnedMsg{})   // want "using badOwnedMsg as a type argument to Set would access \*badOwnedMsg"
	_ = badSummaryFirst(ms) // want "using badOwnedMsg as a type argument to badSummaryFirst would access \*badOwnedMsg"
	_ = nc.Both()           // want "using badAuditNoCopy as a type argument to Both could copy a badAuditNoCopy"
	nc.Send(ch)             // want "using badAuditNoCopy as a type argument to Send could copy a badAuditNoCopy"
	nc.Throw()              // want "using badAuditNoCopy as a type argument to Throw could copy a badAuditNoCopy"
}

func badSummaryRecoverTry[T any](f func() T) T {
	defer func() { recover() }()
	return f()
}

func badSummaryRecoverUse() badCorePos {
	return badSummaryRecoverTry(func() badCorePos { return badCorePos{v: 1} }) // want "invariant on badCorePos.v requires 0 < 0"
}

type badSummaryStrictIface interface {
	Error() string
	DepAck(n int)
}

type badSummaryStrictErr struct{}

func (*badSummaryStrictErr) Error() string { return "" }

//pact:requires dep.Good(n)
func (*badSummaryStrictErr) DepAck(n int) {}

func badSummaryGenericAssert[T any](x any) T { return x.(T) }

func badSummaryAssertUses(x any, err error) {
	_ = badSummaryGenericAssert[badSummaryStrictIface](x) // want "asserting any to badSummaryStrictIface could reach"
	_, _ = errors.AsType[badSummaryStrictIface](err)      // want "asserting any to badSummaryStrictIface could reach"
}

// ---- lock method, interface method expr, and lock construction ----

type badLockHelper struct{ mu sync.Mutex }

//pact:assume provides Locked(l) && Inside(l)
func (l *badLockHelper) Lock() { l.mu.Lock() }

//pact:requires Locked(l) && Inside(l)
func (l *badLockHelper) Unlock() {
	//pact:use Locked(l) && Inside(l)
	l.mu.Unlock()
}

func (l *badLockHelper) Self() *badLockHelper { return l }

type badLockHelperNode struct {
	//pact:guards Own(st)
	mu badLockHelper
	//pact:const
	st *badOwnedMsg
}

func badLockHelperMethod(n *badLockHelperNode) {
	_ = n.mu.Self() // want "calling n.mu.Self would let its rules be used through another name"
}

type badPtrLockNode struct {
	//pact:guards Own(st)
	mu *sync.Mutex
	//pact:const
	st *badOwnedMsg
}

func badLockIfaceExpr(n *badPtrLockNode) {
	if n.mu == nil {
		return
	}
	sync.Locker.Lock(n.mu) // want "reading n.mu would let its rules be used through another name" "calling sync.Locker.Lock would let its rules be used through another name"
}

func badLockFromParam(m *sync.Mutex) *badPtrLockNode {
	return &badPtrLockNode{mu: m, st: &badOwnedMsg{}} // want "storing m in badPtrLockNode.mu would let its rules be used through another name"
}

func badLockSharedLocal() (*badPtrLockNode, *badPtrLockNode) {
	m := new(sync.Mutex)
	a := &badPtrLockNode{mu: m, st: &badOwnedMsg{}}
	b := &badPtrLockNode{mu: m, st: &badOwnedMsg{}} // want "storing m in badPtrLockNode.mu would let its rules be used through another name"
	return a, b
}

// ---- cross-package interface assertions (exported and unexported strict types) ----

type badDepAcker interface {
	DepAck(n int)
}

type badDepHiddenAcker interface {
	DepHiddenAck(n int)
}

func badAssertCrossPkgExported() {
	dep.GetDepStrictExported().(badDepAcker).DepAck(1) // want "asserting any to badDepAcker could reach"
}

func badAssertCrossPkgHidden() {
	dep.GetDepStrictHidden().(badDepHiddenAcker).DepHiddenAck(1) // want "asserting any to badDepHiddenAcker could reach"
}

// ---- never-alias through calls, conversions, channels, assertions, ranges, closures, chains ----

func badNeverID(xs [][]byte) [][]byte { return xs }

type badNeverNode struct {
	next *badNeverNode
	buf  []byte
}

//pact:never write(p)
func badNeverViaCall(p []byte) {
	xs := make([][]byte, 1)
	ys := badNeverID(xs)
	ys[0] = p    // want "p is never to be written to"
	xs[0][0] = 1 // want "p is never to be written to"
}

//pact:never write(p)
func badNeverViaClip(p []byte) {
	xs := make([][]byte, 1)
	ys := slices.Clip(xs)
	ys[0] = p    // want "p is never to be written to"
	xs[0][0] = 1 // want "p is never to be written to"
}

//pact:never write(p)
func badNeverViaChan(p []byte) {
	xs := make([][]byte, 1)
	ch := make(chan [][]byte, 1)
	ch <- xs
	ys := <-ch
	ys[0] = p
	xs[0][0] = 1 // want "p is never to be written to"
}

//pact:never write(p)
func badNeverViaTypeAssert(p []byte) {
	xs := make([][]byte, 1)
	var a any = xs
	ys := a.([][]byte)
	ys[0] = p
	xs[0][0] = 1 // want "p is never to be written to"
}

//pact:never write(p)
func badNeverViaRange(p []byte) {
	grid := make([][][]byte, 1)
	grid[0] = make([][]byte, 1)
	for _, row := range grid {
		row[0] = p
	}
	grid[0][0][0] = 1 // want "p is never to be written to"
}

//pact:never write(p)
func badNeverViaClosureVar(p []byte) {
	xs := make([][]byte, 1)
	put := func(s [][]byte, b []byte) { s[0] = b }
	put(xs, p)
	xs[0][0] = 1 // want "p is never to be written to"
}

//pact:never write(p)
func badNeverViaPtrChain(p []byte) {
	a := &badNeverNode{}
	b := &badNeverNode{next: a}
	b.next.buf = p
	a.buf[0] = 1 // want "p is never to be written to"
}

// ---- unsafe appends & mutating inferred pointer methods ----

func badAppendAliasedLocal(l *int) {
	s := make([]badConstReplica, 0, 2)
	s = append(s, badConstReplica{log: l})
	t := s
	s = append(s, badConstReplica{log: l}) // want "appending could overwrite a whole badConstReplica"
	_ = t
}

func badAppendParamSlice(s []badConstReplica, l *int) []badConstReplica {
	return append(s, badConstReplica{log: l}) // want "appending could overwrite a whole badConstReplica"
}

type badAppendGroup struct{ members []badConstReplica }

func (g *badAppendGroup) Add(l *int) {
	g.members = append(g.members, badConstReplica{log: l}) // want "appending could overwrite a whole badConstReplica"
}

type badMutSub struct{ n int }

func (s *badMutSub) inc() { s.n++ }

type badMutStats struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		sub    badMutSub
		depBox dep.DepMutBox
	}
}

func (s *badMutStats) BadRLockMutLocal() {
	s.mu.RLock()
	defer s.mu.RUnlock()
	s.mu.sub.inc() // want "writing s.mu.sub needs Own.s.mu."
}

func (s *badMutStats) BadRLockMutCrossPkg() {
	s.mu.RLock()
	defer s.mu.RUnlock()
	s.mu.depBox.Inc() // want "writing s.mu.depBox needs Own.s.mu."
}

// ---- coverage tests for copy/clear const, iface ==, slice high bound, narrowing int conv ----

func badCopyConstSlice(dst, src []badConstReplica) {
	copy(dst, src) // want "overwriting a whole badConstReplica would change its const fields"
}

func badClearConstSlice(rs []badConstReplica) {
	clear(rs) // want "overwriting a whole badConstReplica would change its const fields"
}

//pact:nopanic
func badNoPanicIfaceCmp(a, b any) bool {
	return a == b // want "badNoPanicIfaceCmp is nopanic, but comparing interface values may panic"
}

//pact:nopanic
func badNoPanicSliceHigh(s []int, n int) []int {
	if n >= 0 {
		return s[:n] // want "badNoPanicSliceHigh is nopanic, but slicing s may panic"
	}
	return nil
}

//pact:nopanic
func badNoPanicNarrowConv(x int, s []int) int {
	if x >= 0 && x < len(s) {
		return s[int8(x)] // want "badNoPanicNarrowConv is nopanic, but indexing s.int8.x.. may panic"
	}
	return 0
}

// ---- shared fresh-slice returns and side-effecting clip ----

func badFreshSplit[T any](n int, rest *[]T) []T {
	buf := make([]T, 2*n)
	*rest = buf[n:]
	return buf[:n]
}

func badFreshFront[T any](keep **T) []T {
	buf := make([]T, 2, 4)
	*keep = &buf[1]
	return buf[:1]
}

func badAppendSharedSplit(l *int) {
	var rest []badConstReplica
	x := badFreshSplit(1, &rest)
	x = append(x, badConstReplica{log: l}) // want "appending could overwrite a whole badConstReplica"
	_ = x
}

func badAppendSharedFront(l *int) {
	var p *badConstReplica
	x := badFreshFront(&p)
	x = append(x, badConstReplica{log: l}) // want "appending could overwrite a whole badConstReplica"
	_ = x
}

func badAppendSideEffectClip(rs []badConstReplica, l *int) {
	i := 0
	next := func() int { i++; return i }
	_ = append(rs[:next():next()], badConstReplica{log: l}) // want "appending could overwrite a whole badConstReplica"
}

// ---- map key stores in never/noescape & maps.Copy ----

type badMapKeySub struct{ n int }

var (
	badMapKeyReg    = map[*badMapKeySub]bool{}
	badMapKeyCounts = map[*badMapKeySub]int{}
	badMapKeyNested = map[string]map[*badMapKeySub]int{"a": {}}
	badMapKeyAll    []*badMapKeySub
	badMapKeyByVal  = map[string]*badMapKeySub{}
)

func (s *badMapKeySub) regStore()  { badMapKeyReg[s] = true }
func (s *badMapKeySub) regInc()    { badMapKeyCounts[s]++ }
func (s *badMapKeySub) regNested() { badMapKeyNested["a"][s] = 1 }
func (s *badMapKeySub) regReturn() map[*badMapKeySub]bool {
	m := map[*badMapKeySub]bool{}
	m[s] = true
	return m
}
func (s *badMapKeySub) regRange() {
	m := map[*badMapKeySub]bool{}
	m[s] = true
	for k := range m {
		badMapKeyAll = append(badMapKeyAll, k)
	}
}
func (s *badMapKeySub) regMapsCopy() {
	maps.Copy(badMapKeyByVal, map[string]*badMapKeySub{"k": s})
}

//pact:noescape s
func (s *badMapKeySub) badExplicitMapKeyStore() {
	badMapKeyReg[s] = true // want "s is never to be stored, but this stores it as a map key"
}

type badMapKeyStats struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		sub badMapKeySub
	}
}

func (s *badMapKeyStats) r1() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.regStore() }      // want "writing s.mu.sub needs Own.s.mu."
func (s *badMapKeyStats) r2() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.regInc() }        // want "writing s.mu.sub needs Own.s.mu."
func (s *badMapKeyStats) r3() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.regNested() }     // want "writing s.mu.sub needs Own.s.mu."
func (s *badMapKeyStats) r4() { s.mu.RLock(); defer s.mu.RUnlock(); _ = s.mu.sub.regReturn() } // want "writing s.mu.sub needs Own.s.mu."
func (s *badMapKeyStats) r5() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.regRange() }      // want "writing s.mu.sub needs Own.s.mu."
func (s *badMapKeyStats) r6() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.regMapsCopy() }   // want "writing s.mu.sub needs Own.s.mu."

var badTrackedLocks = map[*badLockHelper]bool{}

func (l *badLockHelper) Track() { badTrackedLocks[l] = true }

func badLockTrackMapKey(n *badLockHelperNode) {
	n.mu.Track() // want "calling n.mu.Track would let its rules be used through another name"
}

// ---- lock method values ----

type badEmbeddedLockNode struct {
	//pact:guards Own(st)
	sync.Mutex
	//pact:const
	st *badOwnedMsg
}

func badLockMethodValField(n *badLockHelperNode) {
	_ = n.mu.Unlock // want "taking method value n.mu.Unlock would let its rules be used through another name"
}

func badLockMethodValEmbedded(n *badEmbeddedLockNode) {
	_ = n.Unlock // want "taking method value n.Unlock would let its rules be used through another name"
}

// ---- generic method assertions and unexported generic cross-pkg assertion ----

type badGenericAssertConv[T any] struct{}

func (badGenericAssertConv[T]) A(x any) T  { return x.(T) }
func (*badGenericAssertConv[T]) B(x any) T { return x.(T) }

func badGenericMethodAssertCall(x any) {
	badGenericAssertConv[badDepAcker]{}.A(x).DepAck(1) // want "asserting any to badDepAcker could reach"
}

func badGenericMethodAssertPtr(x any) {
	c := &badGenericAssertConv[badDepAcker]{}
	c.B(x).DepAck(1) // want "asserting any to badDepAcker could reach"
}

func badGenericMethodAssertVal(x any) {
	var c badGenericAssertConv[badDepAcker]
	f := c.A // want "asserting any to badDepAcker could reach"
	f(x).DepAck(1)
}

func badGenericMethodAssertExpr(x any) {
	f := badGenericAssertConv[badDepAcker].A // want "asserting any to badDepAcker could reach"
	f(badGenericAssertConv[badDepAcker]{}, x).DepAck(1)
}

type badDepBoxStorer interface{ DepBoxStore(n int) }

func badAssertCrossPkgHiddenGeneric() {
	dep.GetDepHiddenBox().(badDepBoxStorer).DepBoxStore(1) // want "asserting any to badDepBoxStorer could reach"
}

// ---- token / exits / guards Own(v) negative tests ----

//pact:token bogus BadTokKind(x int) // want "want //pact:token affine|linear|abstract"

//pact:exits bogus // want "want exits process or exits goroutine"
func badExitsKind() {}

type badUnownedGuardsV struct {
	//pact:guards Own(v) // want "Own is for a pointer to a type marked //pact:owned or a guarded struct field"
	mu sync.Mutex
	n  int
}

//pact:owned
type badManualGuarded struct {
	//pact:guards Own(v)
	mu    sync.RWMutex
	count int
}

func (g *badManualGuarded) BadReadUnlocked() int {
	return g.count // want "reading g.count needs read Own.g."
}

func (g *badManualGuarded) BadWriteUnlocked() {
	g.count = 1 // want "writing g.count needs Own.g."
}

func (g *badManualGuarded) BadWriteUnderRLock() {
	g.mu.RLock()
	defer g.mu.RUnlock()
	g.count++ // want "writing g.count needs Own.g."
}

// ---- token `if` negative tests ----

//pact:token abstract BadAbsIf(x any) if x != nil // want "an abstract token needs a parameter"

//pact:token affine BadSubPerm(x int)
//pact:token linear BadBothDefIf(x int) = BadSubPerm(x) if x > 0 // want "can't have both = and if"
//pact:token linear BadOrIf(x int) if x == 1 || x == 2 // want "can't offer a choice"
//pact:token linear BadAffIf(x int) if BadSubPerm(x) // want "only mention facts and comparisons"

//pact:token linear BadTokIfR(r *int) if r != nil

func badAssumeTokIfNil(r *int) {
	//pact:assume BadTokIfR(r) // want "BadTokIfR.r. requires r != nil, which isn't proven here"
	//pact:use BadTokIfR(r)
}

//pact:assume provides BadTokIfR(r)
func badAssumeProvidesTokIfNil(r *int) {
} // want "BadTokIfR.r. requires r != nil, which isn't proven here"

//pact:token affine BadTokIfPos(s *badTokIfPosS) if s.n > 0
//pact:on new provides BadTokIfPos(v)
type badTokIfPosS struct {
	//pact:const
	n int
}

func badOnNewTokIf() {
	var s badTokIfPosS // want "BadTokIfPos.&s. requires 0 < &s.n, which isn't proven here"
	_ = &s
}

//pact:token affine BadTurnFrom(p *int)
//pact:token affine BadTurnTo(p *int) if p != nil
//pact:rule BadTurnFrom(p) becomes BadTurnTo(p)

//pact:requires BadTurnFrom(p)
func badTurnIntoTokIf(p *int) {
	//pact:turn BadTurnFrom(p) into BadTurnTo(p) // want "BadTurnTo.p. requires p != nil, which isn't proven here"
	//pact:use BadTurnTo(p)
}

//pact:token affine BadGuardTok(p *int) if p != nil

type badGuardTokHolder struct {
	//pact:guards BadGuardTok(p)
	mu sync.Mutex
	//pact:const
	p *int
}

func badGuardTokNilInit() {
	h := &badGuardTokHolder{} // want "building this puts something inside mu, which needs BadGuardTok"
	_ = h
}

// ---- audit5 regression tests (cross-block metadata, defer-lit frame, lit-addr) ----

type badAudit5Stats struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		n     int
		dirty bool
		//pact:confined
		items []int
	}
}

func (s *badAudit5Stats) badSplitWriteNoLock(a, b bool) {
	s.mu.dirty = a || b // want "writing s.mu.dirty needs Own"
}

func (s *badAudit5Stats) badSplitConfinedStore(ext []int, a, b bool) {
	s.mu.Lock()
	defer s.mu.Unlock()
	var ok bool
	s.mu.items, ok = ext, a && b // want "storing ext into confined field s.mu.items"
	_ = ok
}

//pact:owned
type badAudit5Owned struct{ ok bool }

type badAudit5Node struct {
	//pact:guards Own(st)
	mu sync.Mutex
	//pact:const
	st   *badAudit5Owned
	flag bool
}

//pact:requires Own(st)
func badSplitCompLitTwoLocks(st *badAudit5Owned, a, b bool) (*badAudit5Node, *badAudit5Node) {
	return &badAudit5Node{st: st, flag: a && b}, &badAudit5Node{st: st, flag: a || b} // want "building this puts something inside mu, which needs Own"
}

type badAudit5Pos struct {
	//pact:invariant v > 0
	v int
	w int
}

func badAudit5NoSSATempName(v int) badAudit5Pos {
	return badAudit5Pos{w: v} // want "invariant on badAudit5Pos.v requires 0 < ….v, which isn't proven here"
}

//pact:nopanic
func badAudit5AddrInLit(v int) int {
	d := 1
	var p *int
	func() { p = &d }()
	*p = 0
	return v / d // want "badAudit5AddrInLit is nopanic, but dividing by d may panic"
}

func (s *badAudit5Stats) badAudit5DeferLit(t *badAudit5Stats) {
	defer func() {
		_ = recover()
	}()
	func() {
		s.mu.Lock()
		defer s.mu.Unlock()
		s.mu.n++
	}()
	s.mu.n++ // want "reading s.mu.n needs read Own"
	t.mu.n++ // want "reading t.mu.n needs read Own"
}

// ---- audit6 regression tests (Go eval order & zero-valued conditional-token holders) ----

//pact:owned
type badEvalState struct {
	term int
	list []int
}

type badEvalNode struct {
	//pact:guards Own(st)
	mu sync.Mutex
	//pact:const
	st *badEvalState
}

//pact:requires n != nil && Locked(n.mu) && Own(n.st)
func (n *badEvalNode) done() int {
	n.mu.Unlock()
	return 0
}

//pact:requires Own(st)
func badEvalGive(ch chan<- *badEvalState, st *badEvalState) int {
	ch <- st
	return 0
}

func (n *badEvalNode) badEvalReadUnlockBinOp() int {
	if n.st == nil {
		return 0
	}
	n.mu.Lock()
	return n.st.term + n.done() // want "reading n.st.term needs read Own"
}

func (n *badEvalNode) badEvalReadUnlockReturn() (int, int) {
	if n.st == nil {
		return 0, 0
	}
	n.mu.Lock()
	return n.st.term, n.done() // want "reading n.st.term needs read Own"
}

func (n *badEvalNode) badEvalReadUnlockLen() int {
	if n.st == nil {
		return 0
	}
	n.mu.Lock()
	return len(n.st.list) + n.done() // want "reading n.st.list needs read Own"
}

//pact:requires Own(st)
func badEvalReadThenGive(ch chan<- *badEvalState, st *badEvalState) int {
	return st.term + badEvalGive(ch, st) // want "reading st.term needs read Own"
}

//pact:requires d != 0
//pact:nopanic
func badEvalDiv(d int, _ bool) int { return 10 / d }

func badEvalZero(p *int) bool {
	*p = 0
	return true
}

func badEvalZero8(p *int8) bool {
	*p = 0
	return true
}

func badEvalZeroInt(p *int) int {
	*p = 0
	return 0
}

func badEvalFive(p *int) int {
	*p = 5
	return 0
}

func badEvalDrop(pp **int) int {
	*pp = nil
	return 0
}

func badEvalShrink(ps *[]int) int {
	*ps = nil
	return 0
}

func badEvalB2I(b bool) int {
	if b {
		return 1
	}
	return 0
}

type badEvalBox struct{ n int }

func (b *badEvalBox) clear() bool {
	b.n = 0
	return true
}

type badEvalPair struct{ x, y badEvalBox }

//pact:nopanic
func badEvalReadChangeShortCircuit(c bool) int {
	a := 1
	return badEvalDiv(a, c && badEvalZero(&a)) // want "badEvalDiv requires a != 0"
}

//pact:nopanic
func badEvalReadChangeField(c bool) int {
	p := badEvalPair{badEvalBox{1}, badEvalBox{1}}
	return badEvalDiv(p.y.n, c && p.y.clear()) // want "badEvalDiv requires .* != 0"
}

//pact:nopanic
func badEvalReadChangeConvert() int {
	var a int8 = 1
	return badEvalDiv(int(a), badEvalZero8(&a)) // want "badEvalDiv requires int.a. != 0"
}

//pact:nopanic
func badEvalReadChangeComputed() int {
	a := 1
	return badEvalDiv(a+0, badEvalZero(&a)) // want "badEvalDiv requires"
}

//pact:nopanic
func badEvalReadChangeNeg() int {
	a := 1
	return badEvalDiv(-a, badEvalZero(&a)) // want "badEvalDiv requires"
}

//pact:nopanic
func badEvalOpCallDiv() int {
	a := 1
	return 10/a + badEvalZeroInt(&a) // want "badEvalOpCallDiv is nopanic, but dividing by a may panic"
}

//pact:nopanic
func badEvalOpCallDivShortCircuit(c bool) int {
	a := 1
	return 10/a + badEvalB2I(c && badEvalZero(&a)) // want "badEvalOpCallDivShortCircuit is nopanic, but dividing by a may panic"
}

//pact:nopanic
func badEvalOpCallIndex() int {
	s := []int{1}
	i := 0
	return s[i] + badEvalFive(&i) // want "badEvalOpCallIndex is nopanic, but indexing s.i. may panic"
}

//pact:nopanic
func badEvalOpCallDeref() int {
	x := 1
	p := &x
	return *p + badEvalDrop(&p) // want "badEvalOpCallDeref is nopanic, but p being nil may panic"
}

//pact:nopanic
func badEvalOpCallShrink() int {
	s := []int{1, 2}
	return s[1] + badEvalShrink(&s) // want "badEvalOpCallShrink is nopanic, but indexing s.1. may panic"
}

//pact:nopanic
func badEvalOpCallCrossBlockStore(a, b bool) int {
	s := []int{1}
	i := 0
	s[i] = badEvalFive(&i) + badEvalB2I(a && b) // want "badEvalOpCallCrossBlockStore is nopanic, but indexing s.i. may panic"
	return s[0]
}

func badZeroHolderNewT[T any]() *T { return new(T) }

type badGuardTokHolderClone struct {
	mu sync.Mutex
	p  *int
}

func badZeroHolderSites(p *int) {
	_ = make([]badGuardTokHolder, 1) // want "building this puts something inside mu, which needs BadGuardTok"
	var arr [2]badGuardTokHolder     // want "building this puts something inside mu, which needs BadGuardTok"
	_ = &arr
	_ = make([]badGuardTokHolder, 0, 4)        // want "building this puts something inside mu, which needs BadGuardTok"
	_ = badZeroHolderNewT[badGuardTokHolder]() // want "building this puts something inside mu, which needs BadGuardTok"
	_ = [2]badGuardTokHolder{}                 // want "building this puts something inside mu, which needs BadGuardTok"
	if p != nil {
		//pact:assume BadGuardTok(p)
		_ = []badGuardTokHolder{2: {p: p}} // want "building this puts something inside mu, which needs BadGuardTok"
	}
	c := &badGuardTokHolderClone{}
	_ = (*badGuardTokHolder)(c) // want "converting .*badGuardTokHolderClone to .*badGuardTokHolder would bypass what badGuardTokHolder stands for"
}

var badZeroHolderGlobals [2]badGuardTokHolder // want "building this puts something inside mu, which needs BadGuardTok"

// ---- audit7 regression tests (nested guarded field reads & literal field eval order) ----

type badNestedInner struct{ y int }

type badNestedSub struct {
	x  int
	in badNestedInner
	s  []int
}

type badNestedEmb struct{ e int }

type badNestedServer struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		sub badNestedSub
		badNestedEmb
		pair struct{ a, b int }
	}
}

func (s *badNestedServer) badNestedReadSub() int {
	return s.mu.sub.x // want "reading s.mu.sub needs read Own"
}

func (s *badNestedServer) badNestedReadDeep() int {
	return s.mu.sub.in.y // want "reading s.mu.sub needs read Own"
}

func (s *badNestedServer) badNestedReadEmb() int {
	return s.mu.e // want "reading s.mu needs read Own"
}

func (s *badNestedServer) badNestedReadAnon() int {
	return s.mu.pair.b // want "reading s.mu.pair needs read Own"
}

func (s *badNestedServer) badNestedReadSliceLen() int {
	return len(s.mu.sub.s) // want "reading s.mu.sub needs read Own"
}

func (s *badNestedServer) badNestedReadThenUnlock() int {
	s.mu.Lock()
	return s.mu.sub.in.y + func() int { s.mu.Unlock(); return 0 }() // want "reading s.mu.sub needs read Own"
}

type badLitPair struct{ a, b int }
type badLitOuter struct {
	p badLitPair
	n int
}

//pact:nopanic
func badLitFieldMut() int {
	x := 1
	p := badLitPair{a: x, b: badEvalZeroInt(&x)}
	return 10 / p.a // want "badLitFieldMut is nopanic, but dividing by p.a may panic"
}

//pact:nopanic
func badLitNestedMut() int {
	x := 1
	o := badLitOuter{p: badLitPair{a: x}, n: badEvalZeroInt(&x)}
	return 10 / o.p.a // want "badLitNestedMut is nopanic, but dividing by o.p.a may panic"
}

//pact:nopanic
func badLitShortCircuitMut(c bool) int {
	x := 1
	p := badLitPair{a: x, b: badEvalB2I(c && badEvalZero(&x))}
	return 10 / p.a // want "badLitShortCircuitMut is nopanic, but dividing by p.a may panic"
}

// ---- Guarded clauses in //pact:fact ... if ----

//pact:fact badGInner(n int)
//pact:fact badGOuter(has bool, a int, b int) if a > 0 && (badGInner(b) if has)

//pact:requires a > 0
func badMintGOuterUnchecked(has bool, a, b int) {
	//pact:assume badGOuter(has, a, b) // want "badGInner.*isn't established"
}

//pact:requires badGInner(n)
func badNeedGInner(n int) {}

//pact:requires badGOuter(has, a, b)
func badUseGOuterUnguarded(has bool, a, b int) {
	badNeedGInner(b) // want "badGInner.*holds only if has == true"
}

// ---- Multi-arg //pact:pure and string ordering ----

//pact:invariant Start < End
type badKeyRange struct {
	//pact:const
	Start string
	//pact:const
	End string
}

//pact:pure
func (r badKeyRange) Contains(k string) bool {
	return r.Start <= k && k < r.End
}

//pact:requires r.Contains(k)
func badNeedInRange(r badKeyRange, k string) {}

func badStrOrderCases(a, b string, r badKeyRange) {
	_ = badKeyRange{Start: "z", End: "a"} // want "invariant on badKeyRange requires"
	_ = badKeyRange{Start: "a", End: "a"} // want "invariant on badKeyRange requires"
	if a <= b {
		_ = badKeyRange{Start: a, End: b} // want "invariant on badKeyRange requires"
	}
	if r.Start <= a {
		badNeedInRange(r, a) // want "requires r.Contains"
	}
}

// ---- Context-bound collection invariants on struct fields ----

//pact:fact badTxnLocked(txn int, slot int)

type badNonConstSibling struct {
	txn int
	//pact:invariant badTxnLocked(txn, v) // want "must be marked //pact:const"
	shards []int
}

type badTxnLocks struct {
	//pact:const
	txn int
	//pact:invariant badTxnLocked(txn, v)
	shards []int
	//pact:invariant badTxnLocked(txn, v) && len(k) > 0
	byName map[string]int
}

func badMutateSlice(xs []int) {
	if len(xs) > 0 {
		xs[0] = 0
	}
}

//pact:requires badTxnLocked(txn, s1)
func badTxnLocksMisuse(txn, txn2, s1, badSlot int, ext []int) []int {
	_ = badTxnLocks{txn: txn, shards: []int{badSlot}} // want "element invariant on shards requires badTxnLocked"
	_ = badTxnLocks{txn: txn, shards: ext}            // want "may bypass its element invariant"
	_ = badTxnLocks{txn: txn, shards: make([]int, 2)} // want "element invariant on shards requires badTxnLocked"
	m := make(map[string]int)
	m[""] = s1
	_ = badTxnLocks{txn: txn, byName: m} // want "map invariant on byName requires"
	tl := badTxnLocks{txn: txn, shards: []int{s1}}
	tl.shards = append(tl.shards, badSlot) // want "element invariant on tl.shards requires badTxnLocked"
	tl.shards[0] = badSlot                 // want "element invariant on tl.shards\[0\] requires badTxnLocked"
	tl.byName = make(map[string]int)
	tl.byName["k"] = badSlot                                    // want "map invariant on tl.byName\[.*\] requires badTxnLocked"
	badMutateSlice(tl.shards)                                   // want "could break the invariant on shards"
	_ = badTxnLocks{txn: txn2, shards: slices.Clone(tl.shards)} // want "would bypass its element invariant"
	_ = slices.Delete(tl.shards, 0, 1)                          // want "element invariant on tl.shards requires badTxnLocked"
	return tl.shards                                            // want "returning tl.shards would escape the invariant on shards"
}

// ---- //pact:const by-value part writes ----

type badConstCfg struct {
	limit int
	in    struct{ y int }
	arr   [2]int
}

func (c *badConstCfg) setLimit(v int) { c.limit = v }

type badConstServer struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		//pact:const
		ccfg badConstCfg
		//pact:const
		ccfgs [2]badConstCfg
		//pact:const
		carr [2]int
	}
}

func (s *badConstServer) badWriteConstPartField() {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.mu.ccfg.limit = 1 // want "is part of the const field s.mu.ccfg"
}

func (s *badConstServer) badWriteConstPartNested() {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.mu.ccfg.in.y = 1 // want "is part of the const field s.mu.ccfg"
}

func (s *badConstServer) badWriteConstPartArrElem() {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.mu.ccfg.arr[1] = 1 // want "is part of the const field s.mu.ccfg"
}

func (s *badConstServer) badWriteConstArrElem() {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.mu.ccfgs[0].limit = 1 // want "is part of the const field s.mu.ccfgs"
}

func (s *badConstServer) badWriteConstMethodNoLock() {
	s.mu.ccfg.setLimit(1) // want "calling setLimit on s.mu.ccfg could change the const field s.mu.ccfg"
}

func (s *badConstServer) badWriteConstMethodLocked() {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.mu.ccfgs[1].setLimit(2) // want "calling setLimit on s.mu.ccfgs\[1\] could change the const field s.mu.ccfgs"
}

func (s *badConstServer) badWriteConstMethodVal() {
	fn := s.mu.ccfg.setLimit // want "method value s.mu.ccfg.setLimit could change the const field s.mu.ccfg"
	fn(1)
}

func (s *badConstServer) badWriteConstDeferMethod() {
	defer s.mu.ccfg.setLimit(1) // want "calling setLimit on s.mu.ccfg could change the const field s.mu.ccfg"
}

func (s *badConstServer) badWriteConstPartPtr() {
	p := &s.mu.ccfg.limit // want "a pointer to s.mu.ccfg.limit could change the const field s.mu.ccfg"
	*p = 1
}

func (s *badConstServer) badWriteConstArrSlice() {
	t := s.mu.carr[:] // want "a pointer to the const field s.mu.carr could change it"
	t[0] = 1
}

// ---- Multiline //pact:cont misuse ----

//pact:cont a > 0 // want "//pact:cont must immediately follow another //pact: directive"

//pact:cont b > 0 // want "//pact:cont must immediately follow another //pact: directive"
func badContAloneOnFunc(b int) {
	//pact:cont b > 0 // want "//pact:cont must immediately follow another //pact: directive"
}

// ---- Nested named //pact:guarded / invariant by-value struct fields in composite literals ----

//pact:guarded
type badNestedGuardedInner struct {
	sync.Mutex
	//pact:confined
	m map[string]int
}

type badNestedGuardedOuter struct {
	mu badNestedGuardedInner
}

func badNestedGuardedCopy(existing badNestedGuardedInner) *badNestedGuardedOuter {
	return &badNestedGuardedOuter{mu: existing} // want "copy its field Mutex, and what that stands for" "copy its confined field m"
}

func badNestedGuardedAliasedMap(ext map[string]int) *badNestedGuardedOuter {
	return &badNestedGuardedOuter{mu: badNestedGuardedInner{m: ext}} // want "storing ext into confined field"
}

func badNestedGuardedMutateAlias() {
	m := make(map[string]int)
	_ = &badNestedGuardedOuter{mu: badNestedGuardedInner{m: m}}
	m["k"] = 1 // want "writing through m needs Own"
}

func badNestedGuardedUnlockedAfterNew() {
	o := &badNestedGuardedOuter{mu: badNestedGuardedInner{m: make(map[string]int)}}
	o.mu.m["k"] = 1 // want "reading o.mu.m needs read Own"
}

//pact:invariant Lo <= Hi
type badNestedRange struct {
	//pact:const
	Lo int
	//pact:const
	Hi int
}

type badNestedInvOuter struct {
	r  badNestedRange
	tl badTxnLocks
}

func badNestedInvViolations(txn, badSlot int) {
	_ = &badNestedInvOuter{r: badNestedRange{Lo: 5, Hi: 2}}                   // want "invariant on badNestedRange requires"
	_ = &badNestedInvOuter{tl: badTxnLocks{txn: txn, shards: []int{badSlot}}} // want "element invariant on shards requires badTxnLocked"
}

//pact:requires badTxnLocked(txn, s1)
func badFreshSliceReslicePastLen(txn, s1, badSlot int) {
	f1 := make([]int, 0, 4)
	f1 = append(f1, s1)
	_ = badTxnLocks{txn: txn, shards: f1[:2]} // want "element invariant on shards requires badTxnLocked"

	f2 := make([]int, 0, 4)
	f2 = append(f2, s1)
	_ = badTxnLocks{txn: txn, shards: f2[:cap(f2)]} // want "element invariant on shards requires badTxnLocked"

	f3 := make([]int, 0, 4)
	f3 = append(f3, s1)
	_ = badTxnLocks{txn: txn, shards: f3[0:2:3]} // want "element invariant on shards requires badTxnLocked"

	f4 := []int{s1}
	_ = badTxnLocks{txn: txn, shards: slices.Grow(f4, 4)[:4]} // want "element invariant on shards requires badTxnLocked"

	f5 := []int{s1, s1}
	f5[1] = badSlot
	_ = badTxnLocks{txn: txn, shards: f5} // want "element invariant on shards requires badTxnLocked"

	tl := badTxnLocks{txn: txn, shards: []int{s1}}
	c := slices.Clone(tl.shards)
	_ = badTxnLocks{txn: txn, shards: c[:cap(c)]} // want "element invariant on shards requires badTxnLocked"
}
