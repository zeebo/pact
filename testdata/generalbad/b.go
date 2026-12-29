// Package generalbad misuses the general features.
package generalbad

import (
	"context"
	"encoding/binary"
	"io"
	"math/bits"
	"os"
	"sync"
	"unsafe"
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
	//pact:where Inside(mu) = Durable(l, n) // want "can only stand for permits"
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

//pact:permit Turn(n int)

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
//pact:rule Durable(l, n) gives Turn(n) // want "can't give the permit"
//pact:rule Turn(n) gives Durable(l, n) // want "only start from facts"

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

func noRule(n int) {
	//pact:assume Turn(n)
	//pact:turn Turn(n) into Frozen(n) // want "no rule says|Own is for"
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

func keep(f func() byte) {}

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

func unknown(p []byte) {}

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

//pact:noreturn // want "noreturn can't be proven"
func forever() {}

//pact:permit Own(x int) // want "already in the prelude"

//pact:permit Blank(e *envelope)
//pact:must Unsealed(e *envelope)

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

//pact:permit Counted(mu sync.Mutex)

func unmade() *tally {
	return &tally{} // want "puts something inside mu, which needs Counted"
}

//pact:must Ready(n int)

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
//pact:permit BadPermit(n int)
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

var badPkgLocked LockedType             // want "making a LockedType requires Impossible"
var badPkgWrap lockedWrap               // want "making a LockedType requires Impossible"
var badPkgArr [2]LockedType             // want "making a LockedType requires Impossible"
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

//pact:permit OneShotTok()

//pact:on new requires OneShotTok()
type OneShotBad struct{ n int }

func badOneShotTwice() (OneShotBad, OneShotBad) {
	//pact:assume OneShotTok()
	return OneShotBad{n: 1}, OneShotBad{n: 2} // want "making a OneShotBad requires OneShotTok"
}

// ---- negative tests for embedded guarded/access-controlled structs ----

//pact:permit EmbGuarded(mu sync.Mutex)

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
