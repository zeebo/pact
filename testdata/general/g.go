// Package general uses only the general features, with nothing built in. It
// must produce no diagnostics.
package general

import (
	"bytes"
	"container/list"
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	goiter "iter"
	"maps"
	"math/bits"
	"os"
	"runtime"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
	"unsafe"

	"github.com/zeebo/pact/testdata/dep"
)

// ---- a lock that pact has never heard of ----

type Spin struct{ held bool }

//pact:assume nopanic
//pact:assume provides Locked(l) && Inside(l)
func (l *Spin) Acquire() {}

//pact:assume nopanic
//pact:requires Locked(l) && Inside(l)
func (l *Spin) Release() {
	//pact:use Locked(l) && Inside(l)
}

//pact:owned
type state struct{ term, vote int }

type Node struct {
	//pact:where Inside(mu) = Own(st)
	mu Spin
	//pact:const
	st *state
}

func NewNode() *Node { return &Node{st: &state{}} }

func (n *Node) Bump() {
	n.mu.Acquire()
	defer n.mu.Release()
	n.st.term++
}

//pact:requires Locked(n.mu) && Inside(n.mu) && n != nil
func (n *Node) finish() {
	defer n.mu.Release()
	n.st.vote = 0
}

func (n *Node) ViaHelper() {
	n.mu.Acquire()
	n.finish()
}

// ---- an embedded mutex ----

type Counter struct {
	//pact:guards Own(st)
	sync.Mutex
	//pact:const
	st *state
}

func (c *Counter) Inc() {
	c.Lock()
	defer c.Unlock()
	c.st.term++
}

// A mutex that nobody described is left alone.
type plain struct {
	mu sync.Mutex
	n  int
}

func (p *plain) cond() *sync.Cond { return sync.NewCond(&p.mu) }
func (p *plain) lockOnly()        { p.mu.Lock() }
func (p *plain) unlock()          { p.mu.Unlock() }

// ---- a new abstract token: a semaphore that hands out slots ----

//pact:token abstract Slot(s any)
//pact:token affine Disk(p *Pool)

type Sem struct{}

//pact:assume provides Slot(s) if err == nil
func (s *Sem) Take() (err error) { return nil }

//pact:requires Slot(s)
func (s *Sem) Put() {}

type Pool struct {
	//pact:where Slot(sem) = Slots(tab)
	sem Sem
	//pact:const
	tab *Pool
}

//pact:token affine Slots(p *Pool)

//pact:borrows Slots(p)
func (p *Pool) write() {}

func (p *Pool) Do() error {
	if err := p.sem.Take(); err != nil {
		return err
	}
	p.tab.write()
	p.sem.Put()
	return nil
}

// ---- rules on operations ----

//pact:token affine Writer(j *journal)

//pact:on new provides Writer(v)
//pact:on write borrows Writer(v)
type journal struct {
	n int
}

func makeJournal() int {
	j := &journal{}
	j.n = 1
	return peek(j) // reading needs nothing
}

func peek(j *journal) int { return j.n }

//pact:on copy never
//pact:on addr never
type once struct{ done bool }

func useOnce() bool {
	o := once{}
	return o.done
}

//pact:token affine Turn(n int)

//pact:on send requires Turn(v)
//pact:on recv provides Turn(v) if ok
type turns chan int

//pact:requires Turn(n)
func play(n int) {}

func pass(c turns, n int) {
	//pact:assume Turn(n)
	c <- n
	if m, ok := <-c; ok {
		play(m)
	}
	for m := range c {
		play(m)
	}
}

// ---- rules ----

//pact:fact Durable(l *Log, n int)
//pact:rule Durable(l, n) && m <= n gives Durable(l, m)

//pact:fact Applied(l *Log, n int)
//pact:rule Applied(l, n) gives Durable(l, n)

type Log struct{}

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

//pact:assume provides Applied(l, n)
func (l *Log) Apply(n int) {}

//pact:requires Durable(l, n)
func ack(l *Log, n int) {}

func batch(l *Log, lo, hi int) {
	if lo > hi {
		return
	}
	if l.Sync(hi) == nil {
		ack(l, hi)
		ack(l, lo) // follows from lo <= hi
	}
	l.Apply(lo)
	ack(l, lo)
}

//pact:token affine Draft(n int)
//pact:fact Published(n int)
//pact:rule Draft(n) becomes Published(n)

//pact:requires Published(n)
func read(n int) {}

func publish(n int) {
	//pact:assume Draft(n)
	//pact:turn Draft(n) into Published(n)
	read(n)
	read(n)
}

//pact:fact Frozen(x *state)
//pact:rule (x *state) Frozen(x) gives read Own(x)
//pact:rule Own(x) becomes Frozen(x)

func freeze() int {
	s := &state{}
	s.term = 1
	//pact:turn Own(s) into Frozen(s)
	go func() { fmt.Println(s.term) }()
	return s.term
}

// ---- read-only permits ----

type RW struct {
	//pact:guards Own(st)
	mu sync.RWMutex
	//pact:const
	st *state
}

//pact:borrows read Own(s)
func sum(s *state) int { return s.term + s.vote }

func (r *RW) Sum() int {
	r.mu.RLock()
	defer r.mu.RUnlock()
	return sum(r.st)
}

func (r *RW) Set() int {
	r.mu.Lock()
	defer r.mu.Unlock()
	r.st.term = 1
	return sum(r.st) // the full permit is enough
}

func (r *RW) Try() {
	if r.mu.TryLock() {
		defer r.mu.Unlock()
		r.st.term = 2
	}
}

// ---- never ----

type hash struct{ sum byte }

//pact:noescape p
//pact:never write(p)
func (h *hash) Write(p []byte) (int, error) {
	for _, b := range p {
		h.sum += b
	}
	q := p[1:]
	if len(q) > 0 {
		h.sum ^= q[0]
	}
	s := string(p)
	last = s // a string is a copy
	return len(p), nil
}

var last string

var _ io.Writer = (*hash)(nil)

//pact:noescape b
func tee(f *os.File, w io.Writer, b []byte) error {
	if _, err := f.Write(b); err != nil {
		return err
	}
	_, err := w.Write(b)
	return err
}

//pact:noescape b
func dup(b []byte) []byte { return append([]byte(nil), b...) }

type keeper struct{ last []byte }

func (k *keeper) Write(p []byte) (int, error) { k.last = p; return len(p), nil }

// An assumption about an interface asks nothing of its implementations.
var _ io.Writer = (*keeper)(nil)

// A promise about a function argument can be relied on.
//
//pact:noescape b
//pact:fn f noescape p
func lend(b []byte, f func(p []byte)) { f(b) }

func lends(b []byte) (n int) {
	lend(b, func(p []byte) { n = len(p) })
	return n
}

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

func inVariable() {
	var e envelope
	e.open()
	p := &e
	p.seal()
	e.open()
	(&e).seal()
	e.address()
}

func eachTime(n int) {
	for range n {
		var e envelope
		e.address()
		e.open()
		if n > 3 {
			e.seal()
			continue
		}
		e.seal()
	}
}

func named() {
	e := envelope{n: 1}
	e.open()
	//pact:assert Unsealed(&e)
	func() { e.seal() }()
}

type parcel struct{ e envelope }

func inField(p *parcel) {
	p.e.open()
	(&p.e).seal()
}

type quiet[T any] interface {
	*T
	//pact:requires recv != nil
	//pact:nopanic
	hush()
}

//pact:requires e != nil
//pact:nopanic
func (e *envelope) hush() { e.n = 0 }

//pact:nopanic
func hushed[T any, P quiet[T]](x T) { P(&x).hush() }

func viaTypeParam() { hushed(envelope{}) }

//pact:nopanic
func boxed[T any](x T, into []any) []any { return append(into, any(x)) }

//pact:assume nopanic
//pact:borrows Unsealed(e)
func (e *envelope) stamp[T any](x T) {}

func stamped() {
	var e envelope
	e.open()
	e.stamp[int](1)
	e.stamp("x")
	e.seal()
}

//pact:token affine Counted(mu sync.Mutex)

//pact:on new provides Counted(v.mu)
//pact:on read borrows read Counted(v.mu)
//pact:on write borrows Counted(v.mu)
type tally struct {
	//pact:guards Counted(mu)
	mu sync.Mutex
	n  int
}

func (t *tally) add() {
	t.mu.Lock()
	defer t.mu.Unlock()
	t.n++
}

func tallies() (*tally, *tally) {
	var t tally
	t.add()
	u := new(tally)
	u.add()
	return u, &tally{}
}

//pact:token linear Ready(n int)

//pact:assume provides Ready(n) if ok && err == nil
func prepare2(n int) (ok bool, err error) { return true, nil }

//pact:requires Ready(n)
func consumeReady(n int) {
	//pact:use Ready(n)
}

func conjunctionGuard(n int) {
	ok, err := prepare2(n)
	if ok && err == nil {
		consumeReady(n)
	}
}

func taggedSwitch(n int) {
	ok, err := prepare2(n)
	switch err {
	case nil:
		switch ok {
		case true:
			consumeReady(n)
		}
	}
}

//pact:requires n >= -1
//pact:provides r >= -2
func negLit(n int) (r int) { return n }

func useNegLit() {
	_ = negLit(-1)
}

func goFuncLitParam(n int) {
	ok, err := prepare2(n)
	if ok && err == nil {
		go func(a int) {
			//pact:requires Ready(a)
			consumeReady(a)
		}(n)
	}
}

//pact:requires s == "http://a or b if c"
func needURL(s string) {}

func passURL() {
	needURL("http://a or b if c")
}

//pact:nopanic
func sliceConstArray() []int {
	var a [4]int
	return a[1:3]
}

//pact:nopanic
func nonNilMutex() {
	m := new(sync.Mutex)
	m.Lock()
	m.Unlock()
}

//pact:requires Ready(n)
func idxOnce(n int) int {
	consumeReady(n)
	return 0
}

func compoundOnce(a []int, n int) {
	ok, err := prepare2(n)
	if ok && err == nil {
		a[idxOnce(n)] += 1
	}
}

type bufHolder struct {
	buf  []byte
	flag bool
}

//pact:never write(buf)
func (h *bufHolder) initStruct(buf []byte) {
	*h = bufHolder{buf: buf, flag: true}
}

//pact:never write(buf)
func (h *bufHolder) initField(buf []byte) {
	h.buf = buf
	h.flag = true
}

//pact:never write(buf)
func storeInSlice(buf []byte) {
	s := [][]byte{buf}
	s[0] = nil
}

//pact:never write(p)
func storePtr(dst **int, p *int) {
	*dst = p
}

// ---- default names for unnamed parameters and results ----

//pact:fact CtxReady(c context.Context)

//pact:assume provides Ready(n) if err == nil
func defaultErrSingle(n int) error { return nil }

//pact:assume provides Ready(result0) if err == nil
func defaultErrLast(n int) (int, error) { return n, nil }

//pact:assume provides Ready(n) if err == nil
func defaultErrBlank(n int) (v int, _ error) { return n, nil }

//pact:assume provides Ready(n) if ok
func defaultOkSingle(n int) bool { return true }

//pact:assume provides Ready(result0) if ok
func defaultOkLast(n int) (int, bool) { return n, true }

//pact:assume provides Ready(n) if ok
func defaultOkBlank(n int) (v int, _ bool) { return n, true }

//pact:assume provides Ready(n) if err == nil
func defaultBoolAndErr(n int) (bool, error) { return true, nil }

//pact:assume provides CtxReady(ctx)
//pact:noescape ctx
func defaultCtxFirst(context.Context, int) {}

//pact:assume provides CtxReady(ctx)
func defaultCtxBlank(_ context.Context, x int) {}

//pact:assume provides Ready(result1) if result0 == nil
func swappedResultNames() (result1 int, result0 error) { return 0, nil }

type namedRecvType struct{}

//pact:requires r != nil && recv > 0
func (r *namedRecvType) recvParam(recv int) {}

//pact:assume provides Ready(n) if err == nil
func paramNamedResult0UseErr(result0 int, n int) error { return nil }

//pact:fn f provides Ready(arg0) if err == nil
func fnDefaultErr(f func(int) error) {
	if err := f(1); err == nil {
		consumeReady(1)
	}
}

func useDefaults(c context.Context) {
	if defaultErrSingle(1) == nil {
		consumeReady(1)
	}
	if n, err := defaultErrLast(2); err == nil {
		consumeReady(n)
	}
	if _, err := defaultErrBlank(3); err == nil {
		consumeReady(3)
	}
	if defaultOkSingle(4) {
		consumeReady(4)
	}
	if n, ok := defaultOkLast(5); ok {
		consumeReady(n)
	}
	if _, ok := defaultOkBlank(6); ok {
		consumeReady(6)
	}
	if _, err := defaultBoolAndErr(7); err == nil {
		consumeReady(7)
	}
	if paramNamedResult0UseErr(0, 8) == nil {
		consumeReady(8)
	}
	defaultCtxFirst(c, 1)
	defaultCtxBlank(c, 1)
	//pact:assert CtxReady(c)
	if n, err := swappedResultNames(); err == nil {
		consumeReady(n)
	}
	var nr namedRecvType
	nr.recvParam(1)
	fnDefaultErr(defaultErrSingle)
}

func goFuncReturnDoesNotShadowOuterErr() {
	var err error
	if defaultErrSingle(9) == nil {
		go func() error {
			//pact:requires Ready(9) && err == nil
			consumeReady(9)
			return err
		}()
	}
}

// ---- transitive nopanic inference ----

type BlobName [16]byte

//pact:nopanic
func (n BlobName) Compare(o BlobName) int { return bytes.Compare(n[:], o[:]) }

//pact:nopanic
func (n BlobName) Equal(o BlobName) bool { return bytes.Equal(n[:], o[:]) }

func inferredLeaf(a, b int) int { return a + b }

func inferredChain(a, b int) int { return inferredLeaf(a, b) + 1 }

func inferredRecA(n int) int {
	if n <= 0 {
		return 0
	}
	return inferredRecB(n - 1)
}

func inferredRecB(n int) int {
	if n <= 0 {
		return 0
	}
	return inferredRecA(n - 1)
}

//pact:requires p != nil
func inferredWithPrecond(p *int) int { return *p }

//pact:nopanic
func callInferred(a, b int, n, o BlobName) int {
	x := 42
	if n.Equal(o) {
		return inferredChain(a, b) + inferredRecA(a) + inferredWithPrecond(&x)
	}
	return n.Compare(o)
}

//pact:fn f nopanic
func runNoPanicFn(f func(int, int) int) int { return f(1, 2) }

//pact:nopanic
func passInferredToFn() int { return runNoPanicFn(inferredChain) }

func (n BlobName) EqualUnannotated(o BlobName) bool { return bytes.Equal(n[:], o[:]) }

type noPanicIface interface {
	//pact:nopanic
	EqualUnannotated(BlobName) bool
}

var _ noPanicIface = BlobName{}

// ---- conditional non-nil nopanic inference ----

type box struct{ v int }

func (b *box) Get() int { return b.v }

func (b *box) Add(o *box, unused *int) int { return b.v + o.v }

type outerBox struct{ in *box }

func (o *outerBox) Get() int {
	in := o.in
	if in == nil {
		return 0
	}
	return in.Get()
}

type wrapBox struct{ box }

func derefInt(p *int) int { return *p }

func setMapKey(m map[string]int) { m["a"] = 1 }

//pact:nopanic
func useConditionalNoPanic(b *box, o *outerBox, w *wrapBox) int {
	var local box
	sum := local.Get()
	p := &box{v: 1}
	sum += p.Add(&local, nil)
	if b != nil {
		sum += b.Get()
		sum += b.Add(p, nil)
	}
	if o != nil {
		sum += o.Get()
	}
	var lw wrapBox
	sum += lw.Get()
	if w != nil {
		sum += w.Get()
	}
	x := 10
	sum += derefInt(&x)
	m := make(map[string]int)
	setMapKey(m)
	return sum
}

// ---- pointer-to-array indexing, shifts, divisors, min/max, conversions, slice len, bounded make, slices.Clone ----

//pact:requires p != nil
//pact:nopanic
func indexPtrArray(p *[2]byte) byte {
	return p[0] + p[1]
}

//pact:nopanic
func callIndexPtrArray() byte {
	var a [2]byte
	return indexPtrArray(&a)
}

//pact:nopanic
func divByMaxUint64(rem uint64, size int) uint64 {
	return rem / uint64(max(size, 1))
}

//pact:nopanic
func sliceByMin(buf []byte, n int) []byte {
	if n < 0 {
		return nil
	}
	return buf[:min(n, len(buf))]
}

//pact:nopanic
func signedNonNegShift(x uint64, b *[9]byte) uint64 {
	if b == nil {
		return 0
	}
	var out uint64
	for i := 0; i < 9; i++ {
		out |= uint64(b[i]&0x7f) << (i * 7)
	}
	return out
}

//pact:nopanic
func sliceToArrayPtr(buf []byte, p int) byte {
	if p < 0 || p > len(buf)-9 {
		return 0
	}
	arr := (*[9]byte)(buf[p:])
	return arr[0] + arr[8]
}

//pact:nopanic
func sliceExactLenToArray(buf []byte, p int) [4]byte {
	if p < 0 || p > len(buf)-4 {
		return [4]byte{}
	}
	sub := buf[p : p+4]
	return [4]byte(sub)
}

//pact:nopanic
func unsignedIndex(buf []byte, i uint) byte {
	if int(i) < 0 { // unsigned i is >= 0 even without check
		return 0
	}
	if i < uint(len(buf)) {
		return buf[i]
	}
	return 0
}

//pact:nopanic
func boundedMake(n int) []byte {
	if n < 0 || n > 1024 {
		return nil
	}
	b := make([]byte, n)
	if n > 0 {
		b[0] = 1
	}
	return b
}

//pact:nopanic
func boundedMakeCap(n, capN int) []byte {
	if n < 0 || capN < n || capN > 1024 {
		return nil
	}
	return make([]byte, n, capN)
}

//pact:nopanic
func cloneBytes(b []byte) []byte {
	return slices.Clone(b)
}

// ---- 3-index slices, a <= b && a != b, bitwise &, math/bits, binary.LittleEndian, minLen & retBounds ----

//pact:nopanic
func threeIndexSlice(buf []byte, p, e int) []byte {
	if p < 0 || e < p || e > len(buf) {
		return nil
	}
	sub := buf[p:e:e]
	return slices.Clone(sub)
}

//pact:nopanic
func nonEmptyByNe(buf []byte) byte {
	if len(buf) == 0 {
		return 0
	}
	return buf[0]
}

//pact:nopanic
func nonZeroCount(buf []byte) byte {
	rem := len(buf)
	if rem == 0 {
		return 0
	}
	return buf[0]
}

//pact:nopanic
func maskedSignedShift(x uint64, n int) uint64 {
	return x << ((8*n - n) & 63)
}

//pact:nopanic
func useMathBits(x uint64, y uint8, buf []byte) uint64 {
	n := bits.TrailingZeros8(y)
	v := x >> n
	if len(buf) >= 8 {
		_ = buf[:n]
	}
	v += uint64(bits.TrailingZeros16(uint16(x)))
	v += uint64(bits.TrailingZeros32(uint32(x)))
	v += uint64(bits.TrailingZeros64(x))
	v += uint64(bits.LeadingZeros64(x))
	v += uint64(bits.OnesCount64(x))
	v += uint64(bits.Len64(x))
	v = bits.RotateLeft64(v, n)
	return v
}

//pact:nopanic
func useBinaryLE(buf []byte) uint64 {
	if len(buf) < 8 {
		return 0
	}
	a := binary.LittleEndian.Uint64(buf)
	b := uint64(binary.LittleEndian.Uint32(buf[:4]))
	c := uint64(binary.LittleEndian.Uint16(buf[4:6]))
	binary.LittleEndian.PutUint64(buf, a+b+c)
	return a + b + c
}

func readSecondU32(b []byte) uint32 {
	return binary.LittleEndian.Uint32(b[4:])
}

type byteView []byte

func (v byteView) firstFour() [4]byte {
	return [4]byte(v)
}

//pact:nopanic
func callLocalMinLen(buf []byte) uint32 {
	if len(buf) < 8 {
		return 0
	}
	_ = byteView(buf).firstFour()
	return readSecondU32(buf)
}

func smallDigit(x uint8) int {
	return int(x & 7)
}

//pact:nopanic
func indexByInferredBound(a [8]byte, x uint8) byte {
	return a[smallDigit(x)]
}

//pact:nopanic
//pact:provides 1 <= result0 && result0 <= 9
func varintLenFromBits(val uint64) int {
	n := 575*bits.Len64(val)/4096 + 1
	//pact:assert 1 <= n && n <= 9
	var buf [9]byte
	_ = buf[:n]
	return n
}

//pact:nopanic
//pact:provides 0 <= result0 && result0 <= 64
func leadingZeros64Bound(val uint64) int {
	return bits.LeadingZeros64(val)
}

type bufWriter struct {
	buf []byte
}

// Callers placed before callees in file order to exercise post-order Bounds propagation during inferNoPanic.
func (w *bufWriter) writeDelim(s string) {
	w.writeVarint(uint64(len(s)))
	w.buf = append(w.buf, s...)
}

func (w *bufWriter) writeVarint(val uint64) {
	var tmp [9]byte
	n := varintAppendHelper(&tmp, val)
	w.buf = append(w.buf, tmp[:n]...)
}

func varintAppendHelper(dst *[9]byte, val uint64) int {
	n := 575*bits.Len64(val)/4096 + 1
	dst[0] = byte(val)
	return n
}

//pact:nopanic
func callInferredVarintWriter(s string) []byte {
	var w bufWriter
	w.writeDelim(s)
	return w.buf
}

func sliceByUncondLen(val uint64) []byte {
	var tmp [9]byte
	n := uncondVarintLen(val)
	return append([]byte(nil), tmp[:n]...)
}

func uncondVarintLen(val uint64) int {
	return 575*bits.Len64(val)/4096 + 1
}

func sliceByExplicitNoPanicLen(val uint64) []byte {
	var tmp [9]byte
	n := explicitNoPanicVarintLen(val)
	return append([]byte(nil), tmp[:n]...)
}

//pact:nopanic
func explicitNoPanicVarintLen(val uint64) int {
	return 575*bits.Len64(val)/4096 + 1
}

//pact:nopanic
func callUncondAndExplicitBounded(val uint64) []byte {
	_ = sliceByUncondLen(val)
	return sliceByExplicitNoPanicLen(val)
}

func bytesToString(x []byte) string {
	return unsafe.String(unsafe.SliceData(x), len(x))
}

func stringToBytes(s string) []byte {
	p := unsafe.StringData(s)
	return unsafe.Slice(p, len(s))
}

//pact:nopanic
func useUnsafeConversions(x []byte, s string) (string, []byte) {
	a := bytesToString(x)
	b := stringToBytes(s)
	_ = unsafe.String(nil, 0)
	_ = unsafe.Slice((*byte)(nil), 0)
	if len(x) >= 4 {
		c := unsafe.String(unsafe.SliceData(x), 4)
		//pact:assert len(c) == 4
		_ = c[3]
	}
	return a, b
}

// ---- on close never, sync.Once.Do (FnNoPanic), context.Context.Err/Done ----

//pact:on close never
type lockChan chan struct{}

type ctxMutex struct {
	on sync.Once
	ch lockChan
}

//pact:assume provides Locked(s) && Inside(s)
func (s *ctxMutex) WaitLock() {
	s.on.Do(func() {
		s.ch = make(lockChan, 1)
	})
	s.ch <- struct{}{}
}

//pact:assume provides Locked(s) && Inside(s) if err == nil
func (s *ctxMutex) Lock(ctx context.Context) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	s.on.Do(func() {
		s.ch = make(lockChan, 1)
	})
	select {
	case s.ch <- struct{}{}:
		return nil
	case <-ctx.Done():
		return ctx.Err()
	}
}

//pact:requires Locked(s) && Inside(s)
func (s *ctxMutex) Unlock() {
	//pact:use Locked(s) && Inside(s)
	<-s.ch
}

//pact:nopanic
func useCtxMutex(ctx context.Context) error {
	var m ctxMutex
	m.WaitLock()
	m.Unlock()
	if ctx == nil {
		return nil
	}
	if err := m.Lock(ctx); err != nil {
		return err
	}
	m.Unlock()
	return nil
}

func runCallback(f func()) { f() }

// Non-nopanic callers can still pass panicking callbacks to sync.Once.Do / runCallback.
func normalCallerPanickingOnce(o *sync.Once) {
	o.Do(func() { panic("allowed in non-nopanic caller") })
	runCallback(func() { panic("allowed") })
}

func nopFunc() {}

//pact:nopanic
func nopanicHigherOrder() {
	var o sync.Once
	o.Do(nopFunc)
	runCallback(nopFunc)
	runCallback(func() {})
}

func recvOnlyView(c lockChan) <-chan struct{} {
	return c
}

func equalComparable[T comparable](a, b T) bool {
	return a == b
}

// ---- inferred never-closed unexported channel field & package var (zero annotations) ----

type plainCtxMutex struct {
	on sync.Once
	ch chan struct{}
}

//pact:assume provides Locked(s) && Inside(s)
func (s *plainCtxMutex) WaitLock() {
	s.on.Do(func() {
		s.ch = make(chan struct{}, 1)
	})
	s.ch <- struct{}{}
}

//pact:assume provides Locked(s) && Inside(s) if err == nil
func (s *plainCtxMutex) Lock(ctx context.Context) error {
	if ctx == nil {
		ctx = context.Background()
	}
	if err := ctx.Err(); err != nil {
		return err
	}
	s.on.Do(func() {
		s.ch = make(chan struct{}, 1)
	})
	select {
	case s.ch <- struct{}{}:
		return nil
	case <-ctx.Done():
		return ctx.Err()
	}
}

//pact:requires Locked(s) && Inside(s)
func (s *plainCtxMutex) Unlock() {
	//pact:use Locked(s) && Inside(s)
	<-s.ch
}

func newPlainCtxMutex() *plainCtxMutex {
	return &plainCtxMutex{}
}

var unclosedPkgChan = make(chan struct{}, 1)

//pact:nopanic
func usePlainCtxMutex(ctx context.Context) error {
	m := newPlainCtxMutex()
	m.WaitLock()
	m.Unlock()
	unclosedPkgChan <- struct{}{}
	<-unclosedPkgChan
	if err := m.Lock(ctx); err != nil {
		return err
	}
	m.Unlock()
	return nil
}

func useLockChanComparable(a, b lockChan) bool {
	_ = recvOnlyView(a)
	return equalComparable(a, b)
}

// ---- on new requires (non-constructable types) ----

//pact:fact CanMakeSecret()

//pact:on new requires CanMakeSecret()
type Secret struct{ v int }

type secretWrap struct{ s Secret }

//pact:on close never
type secretNeverCloseChan chan Secret

func newSecret(v int) Secret {
	//pact:assume CanMakeSecret()
	return Secret{v: v}
}

func newSecretPtr(v int) *Secret {
	//pact:assume CanMakeSecret()
	return &Secret{v: v}
}

//pact:requires CanMakeSecret()
func namedReturnWithToken() (s Secret) {
	return s
}

func identityGeneric[T any](x T) T { return x }

func useSecretAllowed(a any, m map[string]Secret, ch chan Secret, safeCh secretNeverCloseChan) {
	var p *Secret
	var s []Secret
	var arr0 [0]Secret
	var m0 map[string]Secret
	var ch0 chan Secret
	var fn func() Secret
	_ = (*Secret)(nil)
	_, _, _, _, _, _ = p, s, arr0, m0, ch0, fn

	x := newSecret(1)
	px := &x // taking address of already-constructed local doesn't construct a new Secret
	_ = *px
	q := newSecretPtr(2)
	_ = *q
	_ = identityGeneric(x)
	_ = []Secret{}
	_ = []Secret{x}
	_ = make([]Secret, 0)
	_ = make([]Secret, 0, 0)
	_ = append(s, x)
	_ = [2]Secret{x, x}
	_ = [2]Secret{1: x, 0: x}
	_ = []Secret{0: x, 1: x}
	_ = secretWrap{s: x}
	_ = map[string]Secret{"k": x}
	for _, v := range m {
		_ = v
	}
	for v := range ch {
		_ = v
	}
	<-ch
	_, _ = <-ch
	_, _ = m["k"]
	_, _ = a.(Secret)
	_ = a.(Secret)
	switch v := a.(type) {
	case Secret:
		_ = v
	}
	select {
	case <-ch:
	case _, ok := <-ch:
		_ = ok
	case v := <-safeCh:
		_ = v
	default:
	}
	_ = <-safeCh
	if v, ok := <-safeCh; ok {
		_ = v
	}
}

//pact:nopanic
func useSecretNoPanic() Secret {
	return newSecret(3)
}

//pact:token affine BuildOnce()

//pact:on new requires BuildOnce()
type OneShot struct{ n int }

func newOneShot() OneShot {
	//pact:assume BuildOnce()
	return OneShot{n: 1}
}

// ---- embedded guarded/access-controlled structs ----

type paddedTally struct {
	tally
	_ [64 - unsafe.Sizeof(tally{})]byte
}

func (p *paddedTally) incPromoted() {
	p.mu.Lock()
	defer p.mu.Unlock()
	p.n++
}

func (p *paddedTally) incExplicit() {
	p.tally.mu.Lock()
	defer p.tally.mu.Unlock()
	p.tally.n++
}

//pact:borrows read Counted(p.mu)
func (p *paddedTally) readPromoted() int {
	return p.n
}

func (p *paddedTally) useReadPromoted() int {
	p.mu.Lock()
	defer p.mu.Unlock()
	return p.readPromoted()
}

func usePaddedTallyLocal() {
	var p paddedTally
	p.mu.Lock()
	p.n++
	p.mu.Unlock()
	p.add()
	p.tally.add()
	u := &paddedTally{}
	u.incPromoted()
	u.incExplicit()
	_ = u.useReadPromoted()
}

// ---- pure methods and field invariants ----

type fakeRoot struct {
	version uint64
}

//pact:fact ValidRoot(r fakeRoot)

//pact:assume provides ValidRoot(r) if err == nil
func (r fakeRoot) Validate() (err error) { return nil }

//pact:token affine FenceGuarded(mu sync.Mutex)

//pact:on new provides FenceGuarded(v.mu)
//pact:on read borrows read FenceGuarded(v.mu)
//pact:on write borrows FenceGuarded(v.mu)
type fakeFence struct {
	//pact:const
	//pact:invariant ValidRoot(initial)
	initial fakeRoot

	//pact:guards FenceGuarded(mu)
	mu sync.Mutex
	//pact:invariant ValidRoot(seen.Get()) if seen.IsSome()
	seen dep.Maybe[fakeRoot]
}

//pact:requires ValidRoot(init)
func newFakeFence(init fakeRoot) *fakeFence {
	return &fakeFence{initial: init}
}

//pact:provides ValidRoot(root) if ok
func (f *fakeFence) snapshot() (root fakeRoot, ok bool) {
	f.mu.Lock()
	seen := f.seen
	f.mu.Unlock()
	if seen.IsSome() {
		return seen.Get(), true
	}
	return f.initial, true
}

//pact:requires ValidRoot(r)
func (f *fakeFence) learn(r fakeRoot) {
	f.mu.Lock()
	defer f.mu.Unlock()
	if seen := f.seen; seen.IsNone() || r.version > seen.Get().version {
		f.seen = dep.Some(r)
	}
}

//pact:provides ValidRoot(result0.Get()) if result0.IsSome()
func maybeValidRoot(r fakeRoot, ok bool) dep.Maybe[fakeRoot] {
	if !ok {
		return dep.None[fakeRoot]()
	}
	if err := r.Validate(); err != nil {
		return dep.None[fakeRoot]()
	}
	return dep.Some(r)
}

func (f *fakeFence) storeMaybe(r fakeRoot, ok bool) {
	m := maybeValidRoot(r, ok)
	f.mu.Lock()
	defer f.mu.Unlock()
	f.seen = m
}

func (f *fakeFence) resetSeen() {
	f.mu.Lock()
	defer f.mu.Unlock()
	var empty dep.Maybe[fakeRoot]
	f.seen = empty
	f.seen = dep.None[fakeRoot]()
}

//pact:fn change requires ValidRoot(current)
//pact:fn change provides ValidRoot(result0.Get()) if result1 == nil && result0.IsSome()
//pact:provides ValidRoot(root) if err == nil
func (f *fakeFence) commit(change func(current fakeRoot) (dep.Maybe[fakeRoot], error)) (root fakeRoot, err error) {
	cur := f.initial
	changed, err := change(cur)
	if err != nil {
		return fakeRoot{}, err
	}
	if changed.IsNone() {
		return cur, nil
	}
	next := changed.Get()
	f.mu.Lock()
	f.seen = dep.Some(next)
	f.mu.Unlock()
	return next, nil
}

//pact:provides ValidRoot(root) if err == nil
func useFakeFenceCommit(f *fakeFence) (root fakeRoot, err error) {
	return f.commit(func(current fakeRoot) (dep.Maybe[fakeRoot], error) {
		if current.version == 0 {
			return dep.None[fakeRoot](), nil
		}
		next := fakeRoot{version: current.version + 1}
		if err := next.Validate(); err != nil {
			return dep.None[fakeRoot](), err
		}
		return dep.Some(next), nil
	})
}

func useDepPureAndInvariants() {
	dep.MarkDepValid(42)
	h := dep.DepHolder{Val: 42}
	_ = h.Val
	var z dep.DepZeroSafeHolder
	if z.Opt.IsSome() {
		_ = z.Opt.Get()
	}
	r := dep.NewReply(7)
	if r.IsReply() {
		//pact:assert r.Reply() == 7
		_ = r.Reply()
	}
	e := dep.Right[int, string]("ok")
	if !e.IsLeft() {
		//pact:assert e.Right() == "ok"
		_ = e.Right()
	}
}

type nonNegCounter struct {
	//pact:invariant n >= 0
	n int
	//pact:invariant ValidRoot(buf.Get()) if buf.IsSome()
	buf dep.Maybe[fakeRoot]
}

func useNonNegCounter() int {
	var c nonNegCounter
	c.n++
	n := c.n
	//pact:assert n >= 0
	return n
}

type fakeObs struct {
	Decided dep.Maybe[fakeRoot]
}

type fakeHandler struct {
	//pact:invariant ValidRoot(latest.Decided.Get()) if latest.Decided.IsSome()
	latest fakeObs
}

// 1. Reading subfield h.latest.Decided directly triggers latest's invariant.
// 2. Unnamed result0.Get() in provides with defer cancel() uses zero value on recover.
// 3. Returning dep.Left(latest.Decided) propagates result.Left().IsSome() back to latest.Decided.IsSome().
//
//pact:provides ValidRoot(result0.Get()) if err == nil && result0.IsSome()
func readSubfieldWithDefer(h *fakeHandler, cancel func()) (dep.Maybe[fakeRoot], error) {
	defer cancel()
	d := h.latest.Decided
	if d.IsSome() {
		return dep.Some(d.Get()), nil
	}
	return dep.None[fakeRoot](), nil
}

//pact:provides ValidRoot(result.Left().Get()) if err == nil && result.IsLeft() && result.Left().IsSome()
func returnEitherDirect(h *fakeHandler) (result dep.Either[dep.Maybe[fakeRoot], int], err error) {
	return dep.Left[dep.Maybe[fakeRoot], int](h.latest.Decided), nil
}

// ---- goexit and prelude additions ----

//pact:exits goroutine
func mustFail(t testing.TB, msg string) {
	t.Helper()
	t.Fatal(msg)
}

func useTestingGoexit(t *testing.T, b *testing.B, tb testing.TB, n *Node, err error, m dep.Maybe[int]) int {
	if n == nil {
		return 0
	}
	n.mu.Acquire()
	defer n.mu.Release()
	if err != nil {
		t.Fatal(err)
	}
	//pact:assert err == nil
	if !m.IsSome() {
		b.Fatal("empty")
	}
	if m.Get() < 0 {
		tb.SkipNow()
	}
	if m.Get() == 0 {
		mustFail(t, "zero")
	}
	return m.Get()
}

func useRuntimeGoexit(n *Node, err error) {
	if n == nil {
		return
	}
	n.mu.Acquire()
	defer n.mu.Release()
	if err != nil {
		runtime.Goexit()
	}
	//pact:assert err == nil
}

//pact:nopanic
//pact:noescape a, b
//pact:never write(a), write(b)
func usePreludeHelpers(a, b []byte, s string, err1, err2 error) []byte {
	_ = errors.Join(err1, err2)
	ctx1 := context.Background()
	ctx2 := context.TODO()
	//pact:assert ctx1 != nil
	//pact:assert ctx2 != nil
	_, _ = ctx1, ctx2
	_ = bytes.Equal(a, b)
	c := bytes.Clone(a)
	_ = strings.Clone(s)
	sc := slices.Clone(a)
	sc = slices.Clip(sc)
	_ = sc
	slices.Reverse(c)
	t0 := time.Now()
	_ = time.Since(t0)
	_ = time.Until(t0)
	c = binary.LittleEndian.AppendUint16(c, 1)
	c = binary.LittleEndian.AppendUint32(c, 2)
	c = binary.LittleEndian.AppendUint64(c, 3)
	c = binary.BigEndian.AppendUint16(c, 4)
	c = binary.BigEndian.AppendUint32(c, 5)
	c = binary.BigEndian.AppendUint64(c, 6)
	return c
}

// ---- cross-package typed //pact:rule ----

func useOutcomeCrossPkg(o dep.Outcome) int {
	if o.IsApplied() {
		return o.Applied()
	}
	if o.IsRejected() {
		if m := o.Rejected(); m.IsSome() {
			return m.Get()
		}
		return 0
	}
	if m := o.Unknown(); m.IsSome() {
		return m.Get()
	}
	return 0
}

// ---- branch-preserving if A || B { <exits> } ----

//pact:provides ValidRoot(decision.Get()) if err == nil && decision.IsSome()
func readDisjReturn(h *fakeHandler, cancel func()) (decision dep.Maybe[fakeRoot], err error) {
	decision, err = readSubfieldWithDefer(h, cancel)
	if err != nil || decision.IsNone() {
		return decision, err
	}
	return decision, nil
}

//pact:provides ValidRoot(decision.Get()) if err == nil && decision.IsSome()
func readNegConjReturn(h *fakeHandler, cancel func()) (decision dep.Maybe[fakeRoot], err error) {
	decision, err = readSubfieldWithDefer(h, cancel)
	if !(err == nil && decision.IsSome()) {
		return decision, err
	}
	return decision, nil
}

// ---- non-escaping &x ----

//pact:noescape r
func (r *fakeRoot) decodeInPlace(v uint64) {
	r.version = v
}

//pact:noescape r
//pact:never write(r)
func (r *fakeRoot) inspectInPlace() uint64 {
	return r.version
}

//pact:provides ValidRoot(root) if err == nil
func useNonEscapingMethod(v uint64) (root fakeRoot, err error) {
	var decoded fakeRoot
	decoded.decodeInPlace(v)
	if err := decoded.Validate(); err != nil {
		return fakeRoot{}, err
	}
	// Read-only noescape preserves ValidRoot(decoded).
	_ = decoded.inspectInPlace()
	return decoded, nil
}

//pact:fn change noescape next
//pact:provides ValidRoot(result0) if err == nil
func useNonEscapingFnInClosure(f *fakeFence, change func(next *fakeRoot)) (fakeRoot, error) {
	return f.commit(func(current fakeRoot) (dep.Maybe[fakeRoot], error) {
		next := current
		next.version++
		change(&next)
		if err := next.Validate(); err != nil {
			return dep.None[fakeRoot](), err
		}
		return dep.Some(next), nil
	})
}

// ---- len preservation through string([]byte) and []byte(string) ----

//pact:nopanic
func useStringBytesLen(s string, b []byte) (string, []byte) {
	src := string([]byte("abcdef"))
	_ = src[2:]
	lit := "abcdef"
	bLit := []byte(lit)
	_ = bLit[5]
	b2 := []byte(s)
	//pact:assert len(b2) == len(s)
	s2 := string(b)
	//pact:assert len(s2) == len(b)
	return s2, b2
}

// ---- <-ctx.Done() implies ctx.Err() != nil ----

//pact:provides err != nil
func waitCtxSelect(ctx context.Context, ch <-chan struct{}) (err error) {
	for {
		select {
		case <-ctx.Done():
			err = ctx.Err()
			//pact:assert err != nil
			return err
		case <-ch:
		}
	}
}

//pact:provides err != nil
func waitCtxDirect(ctx context.Context) (err error) {
	<-ctx.Done()
	return ctx.Err()
}

//pact:provides err != nil
func waitCtxSaved(ctx context.Context) (err error) {
	done := ctx.Done()
	<-done
	return ctx.Err()
}

// ---- conditional requires (facts and comparisons) ----

//pact:requires ValidRoot(m.Get()) if m.IsSome()
func (f *fakeFence) storeMaybeDirect(m dep.Maybe[fakeRoot]) {
	f.mu.Lock()
	defer f.mu.Unlock()
	f.seen = m
}

//pact:requires ValidRoot(o.Decided.Get()) if o.Decided.IsSome()
func (h *fakeHandler) observeDirect(o fakeObs) {
	h.latest = o
}

func useCondRequires(f *fakeFence, h *fakeHandler, r fakeRoot, ok bool) {
	m := maybeValidRoot(r, ok)
	f.storeMaybeDirect(m)
	f.storeMaybeDirect(dep.None[fakeRoot]())
	h.observeDirect(fakeObs{Decided: m})
	h.observeDirect(fakeObs{})
	go func(x dep.Maybe[fakeRoot]) {
		//pact:requires ValidRoot(x.Get()) if x.IsSome()
		f.storeMaybeDirect(x)
	}(m)
}

type depResponseHandler struct {
	//pact:const
	key string
	//pact:invariant dep.DepValidDecision(decision.Get()) if decision.IsSome()
	decision dep.Maybe[dep.DepDecision]
}

func (h *depResponseHandler) observeResp(response dep.DepResponse) {
	if !response.ValidFor(h.key) {
		return
	}
	if response.IsDecision() {
		// ‹Some›.Get() is shorter than ‹response›.Decision(), so termBetter orients
		// ‹response›.Decision() -> ‹Some›.Get(); unifyAll must still find ‹response›.Decision().
		h.decision = dep.Some(response.Decision())
	}
}

//pact:requires r1.Decision() == r2.Decision()
func (h *depResponseHandler) observeEquivResp(r1, r2 dep.DepResponse) {
	if !r2.ValidFor(h.key) || !r1.IsDecision() || !r2.IsDecision() {
		return
	}
	// Two equivalent .Decision() terms where only r2 is valid; unifyAll backtracks.
	h.decision = dep.Some(r1.Decision())
}

// ---- non-recovering deferred function values ----

var mayPanicHook func()

func mayPanicHelper() {
	mayPanicHook()
}

//pact:provides ValidRoot(result0) if result1 == nil
func deferWithCancelNoRecover(ctx context.Context, r fakeRoot) (fakeRoot, error) {
	subCtx, cancel := context.WithCancel(ctx)
	defer cancel()
	_ = subCtx
	mayPanicHelper()
	//pact:assume ValidRoot(r)
	return r, nil
}

//pact:provides ValidRoot(result0) if result1 == nil
func deferWithTimeoutNoRecover(ctx context.Context, r fakeRoot) (fakeRoot, error) {
	_, cancel := context.WithTimeout(ctx, time.Second)
	defer cancel()
	mayPanicHelper()
	//pact:assume ValidRoot(r)
	return r, nil
}

//pact:provides ValidRoot(result0) if result1 == nil
func deferWithCancelCauseNoRecover(ctx context.Context, r fakeRoot) (fakeRoot, error) {
	_, cancel := context.WithCancelCause(ctx)
	defer cancel(nil)
	mayPanicHelper()
	//pact:assume ValidRoot(r)
	return r, nil
}

//pact:provides ValidRoot(result0) if result1 == nil
func deferNonRecoveringClosureVar(r fakeRoot) (fakeRoot, error) {
	cleanup := func() {}
	defer cleanup()
	mayPanicHelper()
	//pact:assume ValidRoot(r)
	return r, nil
}

//pact:provides ValidRoot(result0) if result1 == nil
func deferCancelThenReassign(ctx context.Context, r fakeRoot) (fakeRoot, error) {
	_, cancel := context.WithCancel(ctx)
	defer cancel() // evaluates non-recovering cancel here
	cancel = func() { _ = recover() }
	_ = cancel
	mayPanicHelper()
	//pact:assume ValidRoot(r)
	return r, nil
}

// ---- comparisons in //pact:pure defining equations ----

type tagState byte

const (
	tagUnknown tagState = iota
	tagApplied
	tagRejected
)

type taggedOutcome struct {
	decision dep.Maybe[int]
	state    tagState
}

//pact:pure
func (o taggedOutcome) IsApplied() bool { return o.state == tagApplied }

//pact:pure
func (o taggedOutcome) IsRejected() bool { return o.state == tagRejected }

//pact:pure
func (o taggedOutcome) IsUnknown() bool { return o.state != tagApplied && o.state != tagRejected }

//pact:pure
func (o taggedOutcome) IsResolved() bool { return o.state == tagApplied || o.state == tagRejected }

//pact:pure
//pact:requires o.IsApplied()
func (o taggedOutcome) Applied() dep.Maybe[int] { return o.decision }

//pact:provides result0.IsApplied() && !result0.IsRejected() && !result0.IsUnknown() && result0.IsResolved()
func newTaggedApplied(v int) taggedOutcome {
	return taggedOutcome{decision: dep.Some(v), state: tagApplied}
}

//pact:provides !result0.IsApplied() && result0.IsRejected() && !result0.IsUnknown() && result0.IsResolved()
func newTaggedRejected() taggedOutcome {
	return taggedOutcome{state: tagRejected}
}

//pact:provides !result0.IsApplied() && !result0.IsRejected() && result0.IsUnknown() && !result0.IsResolved()
func newTaggedUnknown() taggedOutcome {
	return taggedOutcome{}
}

func useTaggedOutcome(o taggedOutcome) int {
	if o.IsApplied() {
		//pact:assert !o.IsRejected()
		//pact:assert !o.IsUnknown()
		//pact:assert o.IsResolved()
		if m := o.Applied(); m.IsSome() {
			return m.Get()
		}
		return 1
	} else if o.IsRejected() {
		//pact:assert !o.IsUnknown()
		//pact:assert o.IsResolved()
		return -1
	} else {
		//pact:assert o.IsUnknown()
		//pact:assert !o.IsResolved()
		return 0
	}
}

type boundedRange struct {
	n int
}

//pact:pure
func (b boundedRange) Valid() bool { return b.n > 0 && b.n <= 10 }

//pact:provides result0.Valid()
func makeBoundedRange() boundedRange { return boundedRange{n: 5} }

//pact:provides result0 > 0 && result0 <= 10
func readBoundedRange(b boundedRange) int {
	if !b.Valid() {
		return 1
	}
	return b.n
}

// ---- loop guarded token preservation (Client.Write pattern) ----

type taggedDecOutcome struct {
	decision dep.DepDecision
	state    tagState
}

//pact:pure
func (o taggedDecOutcome) IsApplied() bool { return o.state == tagApplied }

//pact:pure
func (o taggedDecOutcome) IsUnknown() bool { return o.state != tagApplied && o.state != tagRejected }

//pact:pure
//pact:requires o.IsApplied()
func (o taggedDecOutcome) Applied() dep.DepDecision { return o.decision }

//pact:assume provides dep.DepValidDecision(o.Applied()) if err == nil && o.IsApplied()
func sendWriteLoopTarget() (o taggedDecOutcome, err error) {
	return taggedDecOutcome{}, nil
}

//pact:provides dep.DepValidDecision(o.Applied()) if err == nil && o.IsApplied()
func clientWriteLoop(flag bool) (o taggedDecOutcome, err error) {
	for {
		outcome, err := sendWriteLoopTarget()
		if err != nil {
			return outcome, err
		}
		if outcome.IsUnknown() {
			return outcome, nil
		}
		if outcome.IsApplied() {
			return outcome, nil
		}
		if flag {
			return outcome, nil
		}
	}
}

//pact:provides dep.DepValidDecision(o.Applied()) if err == nil && o.IsApplied()
func clientWriteLoopWithIfMerge(flag bool) (o taggedDecOutcome, err error) {
	for {
		outcome, err := sendWriteLoopTarget()
		if err != nil {
			return outcome, err
		}
		if flag {
			mayPanicHelper()
		}
		if outcome.IsApplied() {
			return outcome, nil
		}
	}
}

// ---- //pact:clears (iterator pattern) ----

//pact:token affine IterReady(it *iter)

type iter struct{}

//pact:clears IterReady(it)
//pact:assume provides IterReady(it) if ok
func (it *iter) Next() (ok bool) { return false }

//pact:borrows read IterReady(it)
func (it *iter) Key() string { return "" }

//pact:borrows read IterReady(it)
func (it *iter) Value() string { return "" }

func iterDrain(it *iter) {
	for it.Next() {
		_ = it.Key()
		_ = it.Value()
	}
}

func iterBreak(it *iter, stop bool) {
	for it.Next() {
		if stop {
			_ = it.Key()
			break
		}
		_ = it.Value()
	}
}

func iterManualLoop(it *iter) {
	for {
		if !it.Next() {
			break
		}
		_ = it.Key()
		_ = it.Value()
	}
}

func iterRepeatedIf(it *iter) {
	if it.Next() {
		_ = it.Key()
	}
	if it.Next() {
		_ = it.Value()
	}
}

//pact:token affine IfaceIterReady(it ifaceIter)

type ifaceIter interface {
	//pact:clears IfaceIterReady(recv)
	//pact:provides IfaceIterReady(recv) if ok
	Next() (ok bool)
	//pact:borrows read IfaceIterReady(recv)
	Key() string
}

type noopIter struct{}

//pact:provides IfaceIterReady(n) if ok
func (n *noopIter) Next() (ok bool) { return false }

//pact:borrows read IfaceIterReady(n)
func (n *noopIter) Key() string { return "" }

var _ ifaceIter = (*noopIter)(nil)

// ---- slice element invariants & bounded loop induction ----

//pact:invariant ValidRoot(v)
type validRoots []fakeRoot

//pact:invariant ValidRoot(v) if v.version > 0
type optRoots []fakeRoot

//pact:invariant v != nil
type nonNilPtrs []*int

//pact:invariant v >= 0
type nonNegInts []int

func sliceInvOps(r fakeRoot, n int) {
	//pact:assume ValidRoot(r)
	var s validRoots
	s = nil
	s = validRoots(nil)
	s = make(validRoots, 0)
	s = make(validRoots, 0, n)
	s = validRoots{r}
	s = append(s, r)
	var s2 validRoots
	s = append(s, s2...)
	s = append(s, nil...)
	copy(s, s2)
	if len(s) > 0 {
		s[0] = r
		x := s[0]
		//pact:assert ValidRoot(x)
		_ = x
		_ = s[:len(s)-1]
	}
	_ = s[:]
	_ = s[:0]
	if len(s) >= 2 {
		_ = s[:2]
		_ = s[1:]
	}
	var empty validRoots
	clear(empty)
	var plain []fakeRoot
	copy(plain, s) // copying values out to a plain slice is safe
	var opt optRoots = make(optRoots, n)
	clear(opt)
	if cap(opt) >= 5 {
		_ = opt[:5]
	}
	var nn nonNegInts = make(nonNegInts, n)
	clear(nn)
	if len(nn) > 0 {
		nn[0] = 5
	}
	_ = dep.DepValidInts(nil)
	ds := make(dep.DepValidInts, 0, n)
	dep.MarkDepValid(7)
	ds = append(ds, 7)
	if len(ds) > 0 {
		y := ds[0]
		//pact:assert dep.DepValid(y)
		_ = y
	}
	var do dep.DepOptInts = make(dep.DepOptInts, n)
	clear(do)
}

//pact:nopanic
func readNonNilPtrs(ps nonNilPtrs) int {
	total := 0
	for _, p := range ps {
		total += *p
	}
	if len(ps) > 0 {
		total += *ps[0]
	}
	return total
}

const leaderPriority = ^uint64(0)

//pact:requires majority > 0
//pact:provides dep.DepValidProposal(result0.Left()) if result0.IsLeft()
func leaderQuorum(replies dep.DepValidReplies, generation uint64, majority, remaining int) dep.Either[dep.DepProposal, bool] {
	var first dep.DepProposal
	votes := 0
	for _, reply := range replies {
		if reply.Step != 1 || reply.First.Priority != leaderPriority || reply.First.Generation() != generation {
			continue
		}
		if votes == 0 {
			first = reply.First
		} else if reply.First != first {
			return dep.Right[dep.DepProposal, bool](false)
		}
		votes++
	}
	if votes >= majority {
		return dep.Left[dep.DepProposal, bool](first)
	}
	return dep.Right[dep.DepProposal, bool](votes+remaining >= majority)
}

//pact:requires majority > 0
//pact:provides dep.DepValidProposal(result0.Left()) if result0.IsLeft()
func leaderQuorumIndexed(replies dep.DepValidReplies, generation uint64, majority int) dep.Either[dep.DepProposal, bool] {
	var first dep.DepProposal
	votes := 0
	for i := 0; i < len(replies); i++ {
		reply := replies[i]
		if reply.Step != 1 || reply.First.Priority != leaderPriority || reply.First.Generation() != generation {
			continue
		}
		if votes == 0 {
			first = reply.First
		} else if reply.First != first {
			return dep.Right[dep.DepProposal, bool](false)
		}
		votes++
	}
	if votes >= majority {
		return dep.Left[dep.DepProposal, bool](first)
	}
	return dep.Right[dep.DepProposal, bool](false)
}

//pact:requires len(replies) > 0
//pact:provides dep.DepValidProposal(result0)
func lastProposal(replies dep.DepValidReplies) dep.DepProposal {
	var last dep.DepProposal
	for _, reply := range replies {
		last = reply.First
	}
	return last
}

//pact:requires dep.DepValidReply(r1) && dep.DepValidReply(r2)
//pact:provides dep.DepValidProposal(result0)
func chooseProposal(cond bool, r1, r2 dep.DepReply) dep.DepProposal {
	var p dep.DepProposal
	if cond {
		p = r1.First
	} else {
		p = r2.First
	}
	return p
}

//pact:provides result0 >= 0 && result0 <= len(replies)
func countMatchingReplies(replies dep.DepValidReplies) int {
	n := 0
	for _, r := range replies {
		if r.Step == 1 {
			n++
		}
	}
	return n
}

//pact:provides result0 >= 0 && result0 <= len(replies)
func countMatchingRepliesIndexed(replies dep.DepValidReplies) int {
	n := 0
	for i := 0; i < len(replies); i++ {
		if replies[i].Step == 1 {
			n++
		}
	}
	return n
}

//pact:requires majority > 0
//pact:provides dep.DepValidProposal(result0.Left()) if result0.IsLeft()
func leaderQuorumNestedSettled(replies dep.DepValidReplies, majority int) dep.Either[dep.DepProposal, bool] {
	var first dep.DepProposal
	votes := 0
	for _, reply := range replies {
		for range replies {
			if votes == 0 {
				first = reply.First
			}
			votes++
		}
	}
	if votes >= majority {
		return dep.Left[dep.DepProposal, bool](first)
	}
	return dep.Right[dep.DepProposal, bool](false)
}

func accumulateBoundedInNestedRange(rows [][]int, target []int) int {
	total := 0
	for _, row := range rows {
		for _, want := range row {
			count := 0
			for _, v := range target {
				if v == want {
					count++
				}
			}
			if count <= 1 {
				total += count
			}
		}
	}
	return total
}

// ---- top-level struct invariants & integer math ----

//pact:invariant success > 0
//pact:invariant ValidRoot(seen.Get()) if seen.IsSome()
type topStructInv struct {
	success int //pact:const
	seen    dep.Maybe[fakeRoot]
}

//pact:invariant ValidRoot(fakeRoot)
type topEmbeddedInv struct {
	fakeRoot
}

//pact:provides result0 > 0
func majorityThreshold(replicas []int) int {
	return len(replicas)/2 + 1
}

//pact:requires len(replicas) > 0
//pact:provides result0 > 0 && result0 <= len(replicas)
func majorityBounded(replicas []int) int {
	return len(replicas)/2 + 1
}

func useTopStructInv(replicas []int, r fakeRoot) {
	//pact:assume ValidRoot(r)
	h := topStructInv{success: len(replicas)/2 + 1, seen: dep.Some(r)}
	//pact:assert h.success > 0
	if h.seen.IsSome() {
		x := h.seen.Get()
		//pact:assert ValidRoot(x)
		_ = x
	}
	e := topEmbeddedInv{fakeRoot: r}
	er := e.fakeRoot
	//pact:assert ValidRoot(er)
	_ = er
}

//pact:nopanic
//pact:requires len(shards) > 0
func modIndex(h uint64, shards []int) int {
	idx := h % uint64(len(shards))
	return shards[idx]
}

//pact:requires n > 0 && i >= 0 && i < n
//pact:provides result0 > 0 && result0 <= n
func remainingAfter(n, i int) int {
	return n - i
}

//pact:requires n >= 0
//pact:provides result0 > 0
func shiftPlusOne(n int) int {
	return (n >> 1) + 1
}

//pact:requires a >= 0 && b >= 2
//pact:provides result0 > 0
func divVarPlusOne(a, b int) int {
	return a/b + 1
}

// ---- local variable invariants ----

//pact:provides dep.DepValidProposal(result0.Get()) if result0.IsSome()
func localVarInvLoop(replies dep.DepValidReplies) dep.Maybe[dep.DepProposal] {
	//pact:invariant dep.DepValidProposal(best.Get()) if best.IsSome()
	var best dep.Maybe[dep.DepProposal]
	for _, r := range replies {
		if r.PrevMax.IsSome() {
			best = r.PrevMax
		}
	}
	return best
}

//pact:requires ValidRoot(init)
//pact:provides ValidRoot(result0)
func localVarInvShortDecl(init fakeRoot, cond bool) fakeRoot {
	//pact:invariant ValidRoot(cur)
	cur := init
	if cond {
		cur = init
	}
	return cur
}

func localVarInvGroupedAndTrailing(cond bool) int {
	var (
		//pact:invariant a > 0
		a = 1
		b = 2 //pact:invariant b > 0
	)
	c := 3 //pact:invariant c > 0
	if cond {
		a = b
		c = a
	}
	//pact:assert a > 0 && b > 0 && c > 0
	return 100 / c
}

//pact:nopanic
func localVarInvNoPanic(cond bool) int {
	//pact:invariant d > 0
	d := 1
	if cond {
		d = 2
	}
	return 10 / d
}

func localVarInvCaptured(cond bool) int {
	//pact:invariant x > 0
	x := 1
	fn := func() {
		if cond {
			x = 2
		}
	}
	fn()
	y := x
	//pact:assert y > 0
	return y
}

func localVarInvInSwitch(step int, replies dep.DepValidReplies, proposal dep.DepProposal) (dep.DepProposal, bool) {
	switch step % 4 {
	case 3:
		//pact:invariant dep.DepValidProposal(bestPrev.Get()) if bestPrev.IsSome()
		var bestPrev dep.Maybe[dep.DepProposal]
		for _, resp := range replies {
			if resp.PrevMax.IsSome() {
				bestPrev = resp.PrevMax
			}
		}
		if bestPrev.IsSome() && bestPrev.Get() == proposal {
			//pact:assert dep.DepValidProposal(proposal)
			return proposal, true
		}
	}
	return dep.DepProposal{}, false
}

// ---- local function literal contracts ----

//pact:requires dep.DepValidProposal(initial)
//pact:provides dep.DepValidProposal(result0)
func localClosureAdopt(initial dep.DepProposal, replies dep.DepValidReplies) dep.DepProposal {
	//pact:invariant dep.DepValidProposal(proposal)
	proposal := initial

	//pact:requires dep.DepValidProposal(next)
	adopt := func(next dep.DepProposal) {
		proposal = next
	}

	adopt(initial)
	for _, r := range replies {
		adopt(r.First)
	}
	return proposal
}

//pact:nopanic
func localClosureProvidesAndNoPanic(n int) int {
	//pact:requires x > 0
	//pact:provides result0 > 0
	//pact:nopanic
	inc := func(x int) int {
		if x < 100 {
			return x + 1
		}
		return x
	}
	var incBody = func(x int) int {
		//pact:requires x > 0
		//pact:provides result0 > 0
		//pact:nopanic
		return inc(x)
	}
	v := incBody(1)
	return 100 / v
}

//pact:fn cb requires x > 0
//pact:fn cb nopanic
//pact:nopanic
func callPositiveNoPanic(cb func(x int)) {
	cb(1)
}

//pact:nopanic
func localClosurePassToFnParam() {
	//pact:requires x > 0
	//pact:nopanic
	h := func(x int) {
		_ = 10 / x
	}
	callPositiveNoPanic(h)
}

func localClosureNestedContract() {
	outer := func() {
		//pact:requires x > 0
		inner := func(x int) {
			//pact:assert x > 0
			_ = x
		}
		inner(1)
	}
	outer()
}

func localClosureWithOuterVar(r fakeRoot) {
	//pact:assume ValidRoot(r)
	//pact:provides ValidRoot(result0)
	get := func() fakeRoot {
		return r
	}
	got := get()
	//pact:assert ValidRoot(got)
	_ = got
}

//pact:invariant dep.DepValidReply(DepReply)
type embeddedValidReply struct {
	dep.DepReply
}

//pact:requires len(resps) > 0
//pact:provides dep.DepValidProposal(result0)
func indexedStructEmbeddedInv(resps []embeddedValidReply) dep.DepProposal {
	best := resps[0].First
	for _, r := range resps[1:] {
		best = r.First
	}
	return best
}

type persistToken struct {
	gen uint64
}

//pact:pure
func (t persistToken) Gen() uint64 { return t.gen }

//pact:fact Persisted(tok persistToken)
//pact:rule (a, b persistToken) Persisted(b) && a.gen <= b.gen gives Persisted(a)

func usePersistTokenRule(a, b persistToken) {
	hi := persistToken{gen: 10}
	//pact:assume Persisted(hi)
	lo := persistToken{gen: 5}
	//pact:assert Persisted(lo)
	_, _ = hi, lo
	//pact:assume Persisted(b)
	if a.gen <= b.gen {
		//pact:assert Persisted(a)
	}
	if a.Gen() <= b.Gen() {
		//pact:assert Persisted(a)
	}
}

// ---- semantic refines ----

type refineSpec interface {
	//pact:requires x > 0
	//pact:provides result0 > 0
	Compute(x int) int
}

type refineImpl struct{}

//pact:requires x >= 0
//pact:provides result0 > 10
func (refineImpl) Compute(x int) int {
	if x < 1000 {
		return x + 11
	}
	return 11
}

var _ refineSpec = refineImpl{}

//pact:fn cb requires x > 0
//pact:fn cb provides result0 >= 0
func callRefineCb(cb func(x int) int) {
	v := cb(1)
	//pact:assert v >= 0
	_ = v
}

func useRefineCb() {
	//pact:requires x >= 0
	//pact:provides result0 > 0
	f := func(x int) int {
		if x < 1000 {
			return x + 1
		}
		return 1
	}
	callRefineCb(f)
}

// ---- multi-field const struct invariants ----

//pact:invariant lo <= hi
type intSpan struct {
	//pact:const
	lo int
	//pact:const
	hi int
}

func useMultiFieldStructInv(s intSpan, p *intSpan, rs []dep.DepRange) {
	//pact:assert s.lo <= s.hi
	if p != nil {
		//pact:assert p.lo <= p.hi
		v := *p
		//pact:assert v.lo <= v.hi
		_ = v
	}
	built := intSpan{lo: 1, hi: 5}
	//pact:assert built.lo <= built.hi
	_ = built
	var z intSpan
	//pact:assert z.lo <= z.hi
	_ = z
	for _, r := range rs {
		//pact:assert r.Lo <= r.Hi
		_ = r
	}
	if len(rs) > 0 {
		r0 := rs[0]
		//pact:assert r0.Lo <= r0.Hi
		_ = r0
	}
}

// ---- named map invariants ----

//pact:invariant len(k) > 0 && v > 0
type posMap map[string]int

func useMapInvariants(m posMap, dm dep.DepPosMap, k string) {
	m2 := posMap{"a": 1, "b": 2}
	if len(k) > 0 {
		m2[k] = 5
		if m2 != nil {
			m2[k] = 3
		}
	}
	if v, ok := m[k]; ok {
		//pact:assert v > 0 && len(k) > 0
		_ = v
	}
	for mk, mv := range m {
		//pact:assert len(mk) > 0 && mv > 0
		_, _ = mk, mv
	}
	for dk, dv := range dm {
		//pact:assert len(dk) > 0 && dv > 0
		_, _ = dk, dv
	}
	cloned := maps.Clone(m2)
	if cloned != nil {
		maps.Copy(cloned, m)
	}
}

// ---- stdlib slices and maps awareness ----

//pact:nopanic
//pact:requires len(s) > 0
func useStdlibSlicesMaps(s []int, m map[string]int) int {
	c := slices.Clone(s)
	//pact:assert len(c) == len(s)
	cl := slices.Clip(c)
	//pact:assert len(cl) == len(s)
	if m != nil {
		mc := maps.Clone(m)
		//pact:assert mc != nil
		maps.Copy(mc, m)
	}
	return cl[0]
}

//pact:requires n >= 0
func useStdlibRepeatConcatDelete(s []int, n int) {
	one := []int{1}
	rep := slices.Repeat(one, n)
	//pact:assert len(rep) == n
	_ = rep
	g := slices.Grow(s, 4)
	//pact:assert len(g) == len(s)
	_ = g
	d := slices.Delete(s, 0, 0)
	//pact:assert len(d) <= len(s)
	_ = d
	cat := slices.Concat(s, one)
	//pact:assert len(cat) >= len(s) && len(cat) >= len(one)
	_ = cat
}

// ---- typed rule cycle detection and chaining ----

//pact:fact CycleA(x int)
//pact:fact CycleB(x int)
//pact:rule (x int) CycleA(x) gives CycleB(x)
//pact:rule (x int) CycleB(x) gives CycleA(x)

//pact:fact Chain1(t persistToken)
//pact:fact Chain2(t persistToken)
//pact:fact Chain3(t persistToken)
//pact:rule (t persistToken) Chain1(t) gives Chain2(t)
//pact:rule (a, b persistToken) Chain2(b) && a.gen <= b.gen gives Chain3(a)

func useRuleCycleAndChain(x int, hi, lo persistToken) {
	//pact:assume CycleA(x)
	//pact:assert CycleB(x)
	//pact:assert CycleA(x)
	//pact:assume Chain1(hi)
	if lo.gen <= hi.gen {
		//pact:assert Chain3(lo)
	}
}

// ---- loop invariants ----

//pact:nopanic
//pact:requires len(s) > 0
func useLoopInvariantFor(s []int) int {
	sum := 0
	//pact:invariant i >= 0 && i <= len(s)
	//pact:invariant sum >= 0
	for i := 0; i < len(s); i++ {
		v := s[i]
		if v > 0 && sum < 1000 && v < 1000 {
			sum += v
		}
	}
	return sum
}

func useLoopInvariantRange(xs []int, r fakeRoot, ok bool) int {
	if ok {
		//pact:assume ValidRoot(r)
	}
	total := 0
	//pact:invariant total >= 0
	//pact:invariant ValidRoot(r) if ok == true
	for _, x := range xs {
		if x > 0 && total < 1000 && x < 1000 {
			total += x
		}
	}
	if ok {
		//pact:assert ValidRoot(r)
	}
	return total
}

func useLoopInvariantLabeled(n int) {
	i := 0
	//pact:invariant i >= 0
loop:
	for i < n {
		if i < 100 {
			i++
		} else {
			break loop
		}
	}
	//pact:assert i >= 0
}

// ---- expression fresh-id collision regressions ----

func maybeErr() error { return nil }

//pact:requires Locked(m)
//pact:provides Locked(m)
func useExprFreshNoCollision(m *Spin, s []int) {
	learned := maybeErr() == nil
	if learned {
		//pact:assert Locked(m)
	}
	if len(s) > 1 {
		sub := slices.Clone(s)[1:]
		//pact:assert len(sub) >= 1 && len(sub) < len(s)
		_ = sub
	}
}

// ---- soundness audit positive regressions ----

//pact:invariant v > 0
type auditPosSlice []int

func useAuditStdlibSafeOps(s auditPosSlice) {
	if len(s) >= 2 {
		_ = slices.Delete(s, 0, 0)
		_ = slices.Replace(s, 0, 1, 5)
	}
}

//pact:requires x >= 0
func useAuditLoopInvFirstStmt(x, n int) {
	//pact:invariant x >= 0
	for x < n {
		if x < 100 {
			x++
		} else {
			break
		}
	}
	//pact:assert x >= 0
}

//pact:nopanic
func useAuditTupleAssignIndexOrder(s []int) {
	if len(s) == 0 {
		return
	}
	i := 0
	i, s[i] = 100, 1
}

func useAuditAlwaysRecoversIfInit(n *Node) {
	n.mu.Acquire()
	func() {
		defer func() {
			if r := recover(); r != nil {
				_ = r
			}
		}()
		panic("caught")
	}()
	n.mu.Release()
}

// Multi-level promoted mutex wrappers (like syncutil.RWMutex embedding sync.RWMutex).
type wrapRWMutex struct {
	sync.RWMutex
}

type deepWrapMutex struct {
	wrapRWMutex
}

//pact:owned
type multiPromoData struct {
	n int
}

type multiPromoNamed struct {
	//pact:guards Own(d)
	mu wrapRWMutex
	//pact:const
	d *multiPromoData
}

type multiPromoEmb struct {
	//pact:guards Own(d)
	wrapRWMutex
	//pact:const
	d *multiPromoData
}

type multiPromoDeep struct {
	//pact:guards Own(d)
	mu deepWrapMutex
	//pact:const
	d *multiPromoData
}

func useMultiPromoLocks() int {
	a := &multiPromoNamed{d: &multiPromoData{}}
	a.mu.Lock()
	a.d.n++
	a.mu.Unlock()
	a.mu.RLock()
	v1 := a.d.n
	a.mu.RUnlock()

	b := &multiPromoEmb{d: &multiPromoData{}}
	b.Lock()
	b.d.n++
	b.Unlock()
	b.RLock()
	v2 := b.d.n
	b.RUnlock()

	c := &multiPromoDeep{d: &multiPromoData{}}
	c.mu.Lock()
	c.d.n++
	c.mu.Unlock()
	return v1 + v2
}

//pact:nopanic
//pact:noescape m1, m2, s1, s2
//pact:never write(m1), write(m2), write(s1), write(s2)
func usePreludeMapsAndSlices(m1, m2 map[string]int, s1, s2 []int) bool {
	eqM := maps.Equal(m1, m2)
	eqS := slices.Equal(s1, s2)
	cmpS := slices.Compare(s1, s2)
	has := slices.Contains(s1, 1)
	idx := slices.Index(s1, 1)
	sorted := slices.IsSorted(s1)
	_, found := slices.BinarySearch(s1, 1)
	return eqM && eqS && cmpS == 0 && has && idx >= 0 && sorted && found
}

//pact:nopanic
//pact:noescape s
func usePreludeSliceSort(s []int) {
	slices.Sort(s)
}

//pact:noescape dst
//pact:never return(src), go(src), write(src)
func usePreludeMapsCopy(dst, src map[string]int) {
	maps.Copy(dst, src)
}

//pact:nopanic
//pact:never store(m), go(m), write(m)
func usePreludeMapsClone(m map[string]int) map[string]int {
	return maps.Clone(m)
}

// //pact:guarded on named struct types and anonymous inline struct fields.

//pact:guarded
type guardedCounter struct {
	sync.RWMutex
	n int
}

//pact:writes c
func (c *guardedCounter) incLocked() { c.n++ }

//pact:reads c
func (c *guardedCounter) getLocked() int { return c.n }

func useGuardedNamed() int {
	c := &guardedCounter{}
	c.Lock()
	c.incLocked()
	c.Unlock()
	c.RLock()
	defer c.RUnlock()
	return c.getLocked()
}

//pact:guarded mu
type guardedExplicitLock struct {
	mu    sync.Mutex
	other sync.Mutex
	n     int
}

func useGuardedExplicit() {
	g := &guardedExplicitLock{}
	g.mu.Lock()
	g.n++
	g.mu.Unlock()
}

type guardedAnonStore struct {
	//pact:guarded
	mu struct {
		wrapRWMutex
		n int
		//pact:const
		id int
		//pact:invariant pos > 0
		pos int
	}
}

//pact:writes s.mu
func (s *guardedAnonStore) incLocked() { s.mu.n++ }

//pact:reads s.mu
func (s *guardedAnonStore) getLocked() int { return s.mu.n }

//pact:nopanic
func useGuardedAnonStore() int {
	s := &guardedAnonStore{
		mu: struct {
			wrapRWMutex
			n   int
			id  int
			pos int
		}{id: 7, pos: 3},
	}
	id := s.mu.id // const inside anonymous guarded struct needs no lock
	s.mu.Lock()
	s.incLocked()
	s.mu.pos = 5
	q := 10 / s.mu.pos
	s.mu.Unlock()

	s.mu.RLock()
	defer s.mu.RUnlock()
	return id + q + s.getLocked()
}

// Custom lock declared after the guarded struct using it.
type guardedWithCustomLock struct {
	//pact:guarded
	mu struct {
		lateSpin
		n int
	}
}

type lateSpin struct{}

//pact:assume nopanic
//pact:assume provides Locked(l) && Inside(l)
func (l *lateSpin) Acquire() {}

//pact:assume nopanic
//pact:requires Locked(l) && Inside(l)
func (l *lateSpin) Release() {
	//pact:use Locked(l) && Inside(l)
}

func useGuardedCustomLock() {
	g := &guardedWithCustomLock{}
	g.mu.Acquire()
	g.mu.n++
	g.mu.Release()
}

// //pact:confined on map, slice, and pointer fields and borrowed return views.

type confinedNode struct {
	v int
}

//pact:nopanic
//pact:noescape n
//pact:never write(n)
func (n *confinedNode) Get() int {
	if n == nil {
		return 0
	}
	return n.v
}

//pact:nopanic
//pact:noescape n
func (n *confinedNode) Set(v int) {
	if n != nil {
		n.v = v
	}
}

func (n confinedNode) CopyGet() int { return n.v }

type confinedStore struct {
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
		node *confinedNode
	}
}

//pact:noescape m
//pact:never write(m)
func readConfinedMapHelper(m map[string]int) int {
	return len(m) + m["a"]
}

//pact:noescape m
func writeConfinedMapHelper(m map[string]int) {
	m["a"] = 1
}

//pact:nopanic
//pact:requires s != nil
//pact:reads s.mu
//pact:confined read r to Own(s.mu)
func (s *confinedStore) mapView() (r map[string]int) {
	return s.mu.m
}

func useConfinedMap(ext map[string]int) map[string]int {
	initMap := make(map[string]int)
	initMap["a"] = 1
	s := &confinedStore{
		mu: struct {
			sync.RWMutex
			m     map[string]int
			items []int
			buf   []byte
			node  *confinedNode
		}{m: initMap},
	}

	s.mu.RLock()
	_ = initMap["a"] // initMap is tethered to Own(s.mu), which is held via RLock
	_ = s.mu.m["a"]
	_, _ = s.mu.m["b"]
	_ = len(s.mu.m)
	for k, v := range s.mu.m {
		_, _ = k, v
	}
	_ = maps.Equal(s.mu.m, ext)
	_ = readConfinedMapHelper(s.mu.m)
	view := s.mapView()
	_ = view["a"]
	snap := maps.Clone(s.mu.m)
	s.mu.RUnlock()

	func() {
		s.mu.Lock()
		defer s.mu.Unlock()
		if s.mu.m == nil {
			s.mu.m = make(map[string]int)
		}
		s.mu.m["c"] = 3
		s.mu.m["c"]++
		delete(s.mu.m, "b")
		clear(s.mu.m)
		maps.Copy(s.mu.m, ext)
		writeConfinedMapHelper(s.mu.m)
		s.mu.m = maps.Clone(ext)
		fresh := map[string]int{"x": 1}
		s.mu.m = fresh
		fresh["y"] = 2 // fresh is now tethered to Own(s.mu), still held
		s.mu.m = nil
	}()

	return snap
}

func useConfinedSliceAndPtr(n int, str string) ([]int, string) {
	s := &confinedStore{}

	var built []int
	for i := range n {
		built = append(built, i)
	}

	func() {
		s.mu.Lock()
		defer s.mu.Unlock()
		s.mu.items = built
		s.mu.items = append(s.mu.items, 99)
		items := s.mu.items
		items = append(items, 100)
		s.mu.items = items
		s.mu.items = s.mu.items[:1]
		s.mu.items = slices.Delete(s.mu.items, 0, 0)
		slices.Sort(s.mu.items)
		p := &s.mu.items[0]
		*p = 42
		s.mu.buf = []byte(str)
		s.mu.node = &confinedNode{v: 1}
		s.mu.node.v = 2
		s.mu.node.Set(3)
		fp := &s.mu.node.v
		*fp = 4
		s.mu.node = new(confinedNode)
	}()

	var copied []int
	var text string
	func() {
		s.mu.RLock()
		defer s.mu.RUnlock()
		sub := s.mu.items[0:1]
		_ = sub[0]
		for _, v := range sub {
			_ = v
		}
		copied = append([]int(nil), s.mu.items...)
		_ = slices.Clone(s.mu.items)
		text = string(s.mu.buf)
		_ = s.mu.node.v
		_ = s.mu.node.Get()
		_ = s.mu.node.CopyGet()
	}()

	return copied, text
}

// Borrowed iterator view using //pact:confined read r to IterValid(it).

//pact:token affine IterValid(it *confinedIter)
type confinedIter struct {
	key []byte
}

//pact:assume provides IterValid(it) if ok
func (it *confinedIter) First() (ok bool) { return true }

//pact:borrows IterValid(it)
//pact:confined read r to IterValid(it)
func (it *confinedIter) Key() (r []byte) { return it.key }

//pact:clears IterValid(it)
//pact:assume provides IterValid(it) if ok
func (it *confinedIter) Next() (ok bool) { return false }

//pact:requires IterValid(it)
func (it *confinedIter) Close() {
	//pact:use IterValid(it)
}

func useConfinedIter(it *confinedIter) []byte {
	var out []byte
	for ok := it.First(); ok; ok = it.Next() {
		k := it.Key()
		if len(k) > 0 {
			_ = k[0]
			out = bytes.Clone(k)
		}
	}
	return out
}

// Slice-bearing value structs returned from //pact:confined read methods
// (like MVCCKey, Span, and opaque RangeKeyStack).

type confinedTimestamp struct {
	WallTime int64
	Logical  int32
}

type confinedMVCCKey struct {
	Key       []byte
	Timestamp confinedTimestamp
}

//pact:noescape k
//pact:never write(k)
func (k confinedMVCCKey) Equal(other confinedMVCCKey) bool {
	return bytes.Equal(k.Key, other.Key) && k.Timestamp == other.Timestamp
}

//pact:noescape k
//pact:never write(k)
func (k confinedMVCCKey) Clone() confinedMVCCKey {
	return confinedMVCCKey{Key: bytes.Clone(k.Key), Timestamp: k.Timestamp}
}

type confinedSpan struct {
	Key, EndKey []byte
}

type confinedRangeStack struct {
	keys [][]byte
}

//pact:noescape s
//pact:never write(s)
func (s *confinedRangeStack) Count() int { return len(s.keys) }

//pact:borrows read IterValid(it)
//pact:confined read r to IterValid(it)
func (it *confinedIter) UnsafeKey() (r confinedMVCCKey) { return confinedMVCCKey{Key: it.key} }

//pact:borrows read IterValid(it)
//pact:confined read r to IterValid(it)
func (it *confinedIter) RangeBounds() (r confinedSpan) {
	return confinedSpan{Key: it.key, EndKey: it.key}
}

//pact:borrows read IterValid(it)
//pact:confined read r to IterValid(it)
func (it *confinedIter) RangeKeys() (r confinedRangeStack) { return confinedRangeStack{} }

func useConfinedStructViews(it *confinedIter, target confinedMVCCKey) (confinedMVCCKey, confinedTimestamp, confinedSpan) {
	var bestKey confinedMVCCKey
	var bestTS confinedTimestamp
	var bestSpan confinedSpan
	for ok := it.First(); ok; ok = it.Next() {
		k := it.UnsafeKey()
		if k.Equal(target) {
			bestKey = k.Clone()
		}
		bestTS = k.Timestamp // pure value struct: not tethered
		if len(k.Key) > 0 {
			_ = k.Key[0]
		}
		sp := it.RangeBounds()
		if len(sp.Key) > 0 && len(sp.EndKey) > 0 {
			_ = sp.Key[0] + sp.EndKey[0]
		}
		bestSpan = confinedSpan{Key: bytes.Clone(sp.Key), EndKey: bytes.Clone(sp.EndKey)}
		rk := it.RangeKeys()
		_ = rk.Count()
	}
	return bestKey, bestTS, bestSpan
}

//pact:owned
type confinedStaged struct {
	//pact:confined
	staged *int
}

//pact:writes s
func (s *confinedStaged) resolve() error {
	if s.staged != nil {
		_ = *s.staged
		return nil
	}
	return nil
}

//pact:reads s
func (s *confinedStaged) returnNilTethered() *int {
	p := s.staged
	if p == nil {
		return p
	}
	return nil
}

//pact:noescape p
//pact:never write(p)
func readMapPtr(p *map[string]int) int {
	return (*p)["a"]
}

//pact:noescape ts
//pact:never write(ts)
func readTSPtr(ts *confinedTimestamp) int64 {
	return ts.WallTime
}

func useConfinedAddrHelpers(s *confinedStore, it *confinedIter) int64 {
	s.mu.RLock()
	m := s.mu.m
	_ = readMapPtr(&m)
	s.mu.RUnlock()

	if it.First() {
		k := it.UnsafeKey()
		it.Next()
		return readTSPtr(&k.Timestamp) // Timestamp is plain value, not tethered
	}
	return 0
}

//pact:noescape p
//pact:never write(p)
//pact:nopanic
func readBufNoEsc(p []byte) int { return len(p) }

func useConfinedTypeSwitchAndDefer(s *confinedStore, it *confinedIter, cond bool) []byte {
	var out []byte
	if it.First() {
		var a any = it.Key()
		switch v := a.(type) {
		case []byte:
			out = bytes.Clone(v)
		case int:
			_ = v
		}
		it.Close()
	}
	if cond {
		s.mu.RLock()
		defer s.mu.RUnlock()
		defer readBufNoEsc(s.mu.buf) // runs before RUnlock (LIFO)
	}
	return out
}

// Preserving != nil across pointer <-> unsafe.Pointer casts (e.g. timeutil.Now).

type unsafeTimeLayout struct {
	wall uint64
	ext  int64
	loc  *int
}

func inferredNoPanicUnsafePtrCast() int64 {
	var t unsafeTimeLayout
	x := (*unsafeTimeLayout)(unsafe.Pointer(&t))
	x.loc = nil
	return x.ext
}

//pact:nopanic
func callInferredNoPanicUnsafePtrCast() int64 {
	return inferredNoPanicUnsafePtrCast()
}

// Statement- and block-level //pact:assume nopanic.

func unknownMayPanic() int { panic("boom") }

//pact:requires mu != nil
//pact:nopanic
func assumeNoPanicStmtAndBlock(mu *sync.Mutex, p *int, xs []int) int {
	mu.Lock()
	//pact:assume nopanic
	v := unknownMayPanic()
	v += unknownMayPanic() //pact:assume nopanic
	//pact:assume nopanic
	{
		v += *p
		v += xs[10]
	}
	//pact:assume nopanic
	if v > 0 {
		v += unknownMayPanic()
	}
	mu.Unlock()
	return v
}

func inferredNoPanicWithAssumeStmt() int {
	//pact:assume nopanic
	return unknownMayPanic()
}

//pact:nopanic
func callInferredNoPanicWithAssumeStmt() int {
	return inferredNoPanicWithAssumeStmt()
}

// Group 1 audit fixes — positive cases.

// 13_falsepositive: initializing a newly declared const-field struct whose address is later taken.
type initConstReplica struct {
	//pact:const
	log *int
}

func initConstStructAddr(l *int) *initConstReplica {
	r := initConstReplica{log: l}
	return &r
}

// 14_variadic: variadic slice length is known from the number of arguments.
//
//pact:requires len(xs) >= 2
//pact:nopanic
func goodVariadicSecond(xs ...string) string { return xs[1] }

//pact:nopanic
func goodCallVariadicSecond() string { return goodVariadicSecond("a", "b") }

func goodVariadicThird(xs ...[]int) []int { return xs[2] }

//pact:nopanic
func goodCallVariadicThird(a []int) []int { return goodVariadicThird(a, a, a) }

// 06_nopanic: slices/maps equality on comparable non-interface types and non-nil interface method value.
//
//pact:nopanic
func goodNoPanicComparableSlices(a, b []int, m1, m2 map[int]string, e error) (bool, func() string) {
	ok := slices.Equal(a, b) && slices.Contains(a, 1) && slices.Index(a, 1) >= -1 && maps.Equal(m1, m2)
	if e != nil {
		return ok, e.Error
	}
	return ok, nil
}

// 11_nilmust: closing a must token through a non-nil interface.
type goodCloser interface {
	//pact:requires Locked(l) && Inside(l)
	Close(l *Spin)
}

func goodNilMustCheck(c goodCloser, l *Spin) {
	l.Acquire()
	if c == nil {
		l.Release()
		return
	}
	c.Close(l)
}

// 15_methodexpr: promoted method expression binds receiver to embedded field.
type goodEmbInner struct{ l *int }

//pact:fact GoodEmbReady(l *int)
//pact:assume provides GoodEmbReady(l)
func goodEmbMark(l *int) {}

//pact:requires GoodEmbReady(i.l)
func (i goodEmbInner) Check() {}

type goodEmbWrap struct {
	goodEmbInner
	l *int
}

func goodPromotedMethodExpr(a, b *int) {
	w := goodEmbWrap{goodEmbInner: goodEmbInner{l: a}, l: b}
	goodEmbMark(a)
	goodEmbWrap.Check(w)
}

// 01_lockread: pointer-receiver method promising noescape + never write is allowed under RLock.
type goodReadOnlyBuf struct{ n int }

//pact:noescape b
//pact:never write(b)
func (b *goodReadOnlyBuf) Count() int { return b.n }

type goodLockReadStats struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		buf goodReadOnlyBuf
	}
}

func (s *goodLockReadStats) ReadCount() int {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return s.mu.buf.Count()
}

// Group 2 audit fixes — positive cases.

// 02_lockalias: pointer lock field may still be nil-checked and locked/unlocked via methods or method exprs.
type goodPtrLockNode struct {
	//pact:guards Own(st)
	mu *sync.Mutex
	//pact:const
	st *state
}

func (n *goodPtrLockNode) Read() int {
	if n.mu == nil || n.st == nil {
		return 0
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	return n.st.term
}

func (n *goodPtrLockNode) ReadViaMethodExpr() int {
	if n.mu == nil || n.st == nil {
		return 0
	}
	(*sync.Mutex).Lock(n.mu)
	defer (*sync.Mutex).Unlock(n.mu)
	return n.st.term
}

// 07_constfield: appending to nil or clipped slice of const-bearing structs is allowed.
func goodAppendConstSlice(rs []initConstReplica, l *int) []initConstReplica {
	out := append([]initConstReplica(nil), initConstReplica{log: l})
	out = append(slices.Clip(rs), initConstReplica{log: l})
	out = append(rs[:0:0], initConstReplica{log: l})
	return out
}

// 08_ownedbypass / 09_copyaddr: generic that only compares pointers does not access *T, copy T, or take &T.
func goodPtrEq[T any](a, b *T) bool { return a == b }

func goodUsePtrEq(a, b *state) bool { return goodPtrEq(a, b) }

// Learning != nil on non-panicking continuation of interface/function dispatch.
//pact:token linear GoodSyncNeeded(b goodSyncBatch)

type goodSyncBatch interface {
	Put()
	//pact:provides GoodSyncNeeded(recv)
	CommitNoSyncWait()
	//pact:requires GoodSyncNeeded(recv)
	SyncWait()
}

func goodIfaceCallLearnsNonNil(b goodSyncBatch) {
	b.Put()
	b.CommitNoSyncWait()
	b.SyncWait()
}

func goodFnCallLearnsNonNil(fn func(), c goodCloser, l *Spin) {
	fn()
	if fn == nil {
		// Unreachable: fn() would have panicked if fn == nil.
		l.Acquire()
	}
	_ = c
}

// ---- go variadic ----

//pact:requires len(s) >= 2
func goodGoVarNeed2(s ...string) {}

//pact:nopanic
func goodGoVarNoPanic(s ...int) int {
	if len(s) > 0 {
		return s[0]
	}
	return 0
}

func goodGoVariadicCalls(xs []string) {
	go goodGoVarNeed2("a", "b")
	go goodGoVarNeed2("a", "b", "c")
	if len(xs) >= 2 {
		go goodGoVarNeed2(xs...)
	}
	go goodGoVarNoPanic()
	go goodGoVarNoPanic(1, 2)
}

// ---- core type in generic body ----

//pact:nopanic
func goodCoreSliceIndex[S ~[]int](s S) int {
	if len(s) > 0 {
		return s[0]
	}
	return 0
}

// ---- safe local append & slices/maps stdlib helpers on const-bearing structs ----

func goodAppendLocalLoop(ls []*int) []initConstReplica {
	var rs []initConstReplica
	for _, l := range ls {
		rs = append(rs, initConstReplica{log: l})
	}
	return rs
}

func goodAppendLocalPrealloc(ls []*int) []initConstReplica {
	rs := make([]initConstReplica, 0, len(ls))
	for _, l := range ls {
		rs = append(rs, initConstReplica{log: l})
	}
	return rs
}

func goodMapAppend[T, U any](s []T, f func(T) U) []U {
	out := make([]U, 0, len(s))
	for _, v := range s {
		out = append(out, f(v))
	}
	return out
}

func goodFilter[T any](s []T, keep func(T) bool) []T {
	var out []T
	for _, v := range s {
		if keep(v) {
			out = append(out, v)
		}
	}
	return out
}

func goodMapValues[K comparable, V any](m map[K]V) []V {
	out := make([]V, 0, len(m))
	for _, v := range m {
		out = append(out, v)
	}
	return out
}

func goodGenericAndStdlibConstSlices(ls []*int, rs []initConstReplica, m map[string]initConstReplica, seq goiter.Seq[initConstReplica], seq2 goiter.Seq2[string, initConstReplica]) {
	_ = goodMapAppend(ls, func(l *int) initConstReplica { return initConstReplica{log: l} })
	_ = goodFilter(rs, func(r initConstReplica) bool { return r.log != nil })
	_ = goodMapValues(m)
	_ = slices.Clone(rs)
	_ = slices.Concat(rs, rs)
	_ = slices.Collect(slices.Values(rs))
	_ = slices.Repeat(rs, 2)
	_ = slices.Grow(rs, 4)
	_ = slices.AppendSeq(slices.Clip(rs), seq)
	_ = slices.AppendSeq([]initConstReplica(nil), seq)
	_ = maps.Clone(m)
	_ = maps.Collect(seq2)
}

// ---- pointer lock built from fresh local & inferred read-only lock method ----

func goodPtrLockBuiltFromFreshLocal() *goodPtrLockNode {
	m := new(sync.Mutex)
	return &goodPtrLockNode{mu: m, st: &state{}}
}

func goodPtrLockBuiltThenUsed() *goodPtrLockNode {
	n := &goodPtrLockNode{mu: new(sync.Mutex), st: &state{}}
	n.mu.Lock()
	n.st.term++
	n.mu.Unlock()

	m := &sync.Mutex{}
	n2 := &goodPtrLockNode{mu: m, st: &state{}}
	n2.mu.Lock()
	defer n2.mu.Unlock()
	n2.st.term = 1
	return n2
}

type goodCountedLock struct {
	mu sync.Mutex
	n  int
}

//pact:assume provides Locked(l) && Inside(l)
func (l *goodCountedLock) Lock() { l.mu.Lock() }

//pact:requires Locked(l) && Inside(l)
func (l *goodCountedLock) Unlock() {
	//pact:use Locked(l) && Inside(l)
	l.mu.Unlock()
}

func (l *goodCountedLock) ReadCount() int { return l.n }

type goodCountedNode struct {
	//pact:guards Own(st)
	mu goodCountedLock
	//pact:const
	st *state
}

func (n *goodCountedNode) CallReadOnlyLockMethod() int {
	return n.mu.ReadCount()
}

// ---- never-alias positive guards ----

//pact:never write(p)
func goodNeverShallowCloneSlotWrite(p []byte) {
	xs := make([][]byte, 1)
	ys := slices.Clone(xs)
	ys[0] = p
	if xs[0] != nil {
		xs[0][0] = 1
	}
}

//pact:never return(p)
func goodNeverShallowCloneReturn(p []byte) [][]byte {
	xs := make([][]byte, 1)
	ys := slices.Clone(xs)
	ys[0] = p
	return xs
}

//pact:never write(p)
func goodNeverLocalFuncLitRead(p []byte) int {
	f := func(b []byte) int { return len(b) }
	return f(p)
}

// ---- inferred never/noescape & stdlib read-only pointer methods ----

type goodReadOnlySub struct{ n int }

func (s *goodReadOnlySub) get() int { return s.n }

type goodReadOnlyStats struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		buf     bytes.Buffer
		builder strings.Builder
		lst     list.List
		count   atomic.Int64
		sub     goodReadOnlySub
		depBox  dep.DepReadOnlyBox
	}
}

func (s *goodReadOnlyStats) ReadUnderRLock() int {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return s.mu.buf.Len() + len(s.mu.buf.String()) +
		s.mu.builder.Len() + len(s.mu.builder.String()) +
		s.mu.lst.Len() + int(s.mu.count.Load()) +
		s.mu.sub.get() + s.mu.depBox.Len()
}

//pact:owned
type goodReadOnlyOwned struct {
	buf    bytes.Buffer
	sub    goodReadOnlySub
	depBox dep.DepReadOnlyBox
}

//pact:reads o
func goodReadOnlyUnderReads(o *goodReadOnlyOwned) int {
	return o.buf.Len() + o.sub.get() + o.depBox.Len()
}

//pact:never write(p)
func goodCrossPkgNeverSlice(p []byte) int {
	return dep.DepReadOnlySlice(p)
}

// ---- widening integer conversion in nopanic ----

//pact:nopanic
func goodWideningIndex(x int8, s []int) int {
	if x >= 0 && int(x) < len(s) {
		return s[int(x)]
	}
	return 0
}

// ---- guards Own(v) & assume const ----

//pact:owned
type goodManualGuarded struct {
	//pact:guards Own(v)
	mu    sync.RWMutex
	count int
}

func (g *goodManualGuarded) Inc() {
	g.mu.Lock()
	defer g.mu.Unlock()
	g.count++
}

func (g *goodManualGuarded) Get() int {
	g.mu.RLock()
	defer g.mu.RUnlock()
	return g.count
}

type goodManualGuardedAnon struct {
	//pact:owned
	mu struct {
		//pact:guards Own(v)
		sync.RWMutex
		count int
	}
}

func (g *goodManualGuardedAnon) Inc() {
	g.mu.Lock()
	defer g.mu.Unlock()
	g.mu.count++
}

type goodAssumeConstBox struct {
	//pact:assume const
	id int
}

//pact:fact GoodAssumeConstFact(n int)

//pact:assume provides GoodAssumeConstFact(n)
func goodAssumeConstMark(n int) {}

//pact:requires GoodAssumeConstFact(b.id)
func goodAssumeConstUse(b *goodAssumeConstBox) {}

func goodAssumeConstInitAndUse(b *goodAssumeConstBox) {
	b.id = 42
	goodAssumeConstMark(b.id)
	goodAssumeConstUse(b)
}

// ---- token `if` conditions and affine/linear `rule` premises ----

//pact:token linear tokIfReading(r *tokIfR) if r != nil
type tokIfR struct {
	buf []byte
	pos int
	err error
}

//pact:assume provides tokIfReading(r)
func (r *tokIfR) Init(buf []byte) {
	*r = tokIfR{buf: buf}
}

func (r *tokIfR) Remaining() int { return len(r.buf) - r.pos }

//pact:borrows tokIfReading(r)
func (r *tokIfR) Invalidate(err error) {
	if r.err == nil {
		*r = tokIfR{err: err}
	}
}

//pact:nopanic
//pact:requires tokIfReading(r)
func (r *tokIfR) Done() error {
	if r.Remaining() != 0 {
		r.Invalidate(nil)
	}
	//pact:use tokIfReading(r)
	return r.err
}

//pact:provides tokIfReading(r) if err == nil
func openTokIfR(ok bool) (r *tokIfR, err error) {
	if !ok {
		return nil, errors.New("fail")
	}
	r = &tokIfR{}
	r.Init(nil)
	return r, nil
}

func useCondTokIfR(ok bool) error {
	r, err := openTokIfR(ok)
	if err != nil {
		return err
	}
	// r != nil is known from conditional tokIfReading(r) once err == nil.
	_ = r.Remaining()
	return r.Done()
}

//pact:token affine tokIfWriting(w *tokIfW) if w != nil
//pact:on new provides tokIfWriting(v)
type tokIfW struct {
	buf []byte
}

func (w *tokIfW) Len() int { return len(w.buf) }

//pact:nopanic
//pact:borrows read tokIfWriting(w)
func useReadTokIfWriting(w *tokIfW) int {
	return w.Len()
}

type tokIfHeldKey struct {
	a *int
	b *int
}

//pact:token linear tokIfHeld(h tokIfHeldKey) if h.a != nil && h.b != nil

func makeTokIfHeld(a, b *int) (h tokIfHeldKey, ok bool) {
	if a == nil || b == nil {
		return h, false
	}
	h = tokIfHeldKey{a: a, b: b}
	//pact:assume tokIfHeld(h)
	//pact:use tokIfHeld(h)
	return h, true
}

//pact:nopanic
//pact:requires tokIfHeld(h)
func unlockTokIfHeld(h tokIfHeldKey) int {
	v := *h.a + *h.b
	//pact:use tokIfHeld(h)
	return v
}

//pact:fact tokIfPosFact(n int)
//pact:token affine tokIfWithFact(n int) if tokIfPosFact(n)

//pact:requires tokIfPosFact(n)
func needTokIfPosFact(n int) {}

//pact:requires tokIfWithFact(n)
func useTokIfWithFact(n int) {
	needTokIfPosFact(n)
	//pact:use tokIfWithFact(n)
}

//pact:token affine tokIfFrom(p *int)
//pact:token affine tokIfTo(p *int) if p != nil
//pact:rule tokIfFrom(p) becomes tokIfTo(p)

//pact:requires tokIfFrom(p)
func turnIntoTokIf(p *int) {
	if p == nil {
		return
	}
	//pact:turn tokIfFrom(p) into tokIfTo(p)
	//pact:assert p != nil
	//pact:use tokIfTo(p)
}

//pact:token linear tokRuleReading(r *tokRuleR)
//pact:rule (r *tokRuleR) tokRuleReading(r) gives r != nil
//pact:fact tokRuleValid(r *tokRuleR)
//pact:rule (r *tokRuleR) tokRuleReading(r) gives tokRuleValid(r)
type tokRuleR struct {
	n int
}

func (r *tokRuleR) Count() int { return r.n }

//pact:nopanic
//pact:requires tokRuleReading(r)
func (r *tokRuleR) Finish() int {
	n := r.Count()
	//pact:assert tokRuleValid(r)
	//pact:use tokRuleReading(r)
	return n + r.n
}

//pact:token affine tokRuleAffine(r *tokRuleR)
//pact:rule (r *tokRuleR) tokRuleAffine(r) gives r != nil
//pact:rule (r *tokRuleR) tokRuleAffine(r) gives tokRuleValid(r)

//pact:nopanic
//pact:borrows read tokRuleAffine(r)
func readShareTokRule(r *tokRuleR) int {
	//pact:assert tokRuleValid(r)
	return r.Count()
}

//pact:token affine tokRuleForeign(b *dep.DepMutBox)
//pact:rule (b *dep.DepMutBox) tokRuleForeign(b) gives b != nil

//pact:nopanic
//pact:requires tokRuleForeign(b)
func useTokRuleForeign(b *dep.DepMutBox) {
	b.Inc()
	//pact:use tokRuleForeign(b)
}

//pact:nopanic
//pact:requires dep.DepReading(r)
func useCrossPkgDepReading(r *dep.DepReader) error {
	_ = r.Remaining()
	return r.Done()
}

//pact:nopanic
//pact:borrows read dep.DepWriting(w)
func useCrossPkgDepWriting(w *dep.DepWriter) int {
	return w.Len()
}

//pact:nopanic
//pact:requires dep.DepHasVal(n)
func useCrossPkgDepHasVal(n int) int {
	return 100 / n
}

type tokIfReaderIface interface {
	//pact:borrows tokIfReading(r)
	ReadFrom(r *tokIfR) int
}

type tokIfReaderImpl struct{}

//pact:borrows tokIfReading(r)
//pact:requires r != nil
func (tokIfReaderImpl) ReadFrom(r *tokIfR) int { return r.Remaining() }

func checkTokIfRefines() tokIfReaderIface {
	return tokIfReaderImpl{}
}

// ---- stdlib receiver noescape & cross-block guarded/confined operations ----

type stdRecvGuarded struct {
	//pact:guarded
	mu struct {
		sync.Mutex
		wg    sync.WaitGroup
		once  sync.Once
		cnt   atomic.Int64
		flag  atomic.Bool
		ptr   atomic.Pointer[int]
		cond  sync.Cond
		m     sync.Map
		timer time.Timer
		dirty bool
		//pact:confined
		items []int
	}
}

func (s *stdRecvGuarded) useStdlibRecvUnderLock(f func(), p *int, k, v any) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.mu.wg.Add(1)
	s.mu.wg.Done()
	s.mu.once.Do(f)
	s.mu.cnt.Add(1)
	s.mu.flag.Store(true)
	s.mu.ptr.Store(p)
	s.mu.cond.Signal()
	s.mu.cond.Broadcast()
	s.mu.m.Store(k, v)
	s.mu.timer.Stop()
}

func (s *stdRecvGuarded) useCrossBlockLocked(a, b bool, v int, n int) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.mu.dirty = a || b
	s.mu.items, _ = append(s.mu.items, v), a && b
	for range n {
		s.mu.dirty = a && b
	}
}

// ---- Go evaluation order & zero-holder positive tests ----

//pact:owned
type evalState struct {
	term  int
	ready bool
}

type evalNode struct {
	//pact:guards Own(st)
	mu sync.Mutex
	//pact:const
	st *evalState
}

//pact:requires n != nil && Locked(n.mu) && Own(n.st)
func (n *evalNode) done() int {
	n.mu.Unlock()
	return 0
}

//pact:requires n != nil && Locked(n.mu) && Own(n.st)
func (n *evalNode) doneWith(v int) int {
	n.mu.Unlock()
	return v
}

func evalId(v int) int { return v }

func evalB2I(b bool) int {
	if b {
		return 1
	}
	return 0
}

//pact:requires d != 0
//pact:nopanic
func evalDiv(d int, _ bool) int { return 10 / d }

func evalZero(p *int) int {
	*p = 0
	return 0
}

type evalBox struct{ n int }

func (b *evalBox) peek() bool { return b.n > 0 }

func (n *evalNode) okEvalOrderSepStmt() int {
	if n.st == nil {
		return 0
	}
	n.mu.Lock()
	v := n.st.term
	return v + n.done()
}

func (n *evalNode) okEvalOrderArg() int {
	if n.st == nil {
		return 0
	}
	n.mu.Lock()
	return n.doneWith(n.st.term)
}

func (n *evalNode) okEvalOrderEarlierCall() int {
	if n.st == nil {
		return 0
	}
	n.mu.Lock()
	return evalId(n.st.term) + n.done()
}

func (n *evalNode) okEvalOrderShortCircuit() bool {
	if n.st == nil {
		return false
	}
	n.mu.Lock()
	if n.st.ready && n.done() == 0 {
		return true
	}
	n.mu.Unlock()
	return false
}

//pact:nopanic
func okEvalOrderSavedLocal() int {
	a := 1
	v := a
	evalZero(&a)
	return 10 / v
}

//pact:nopanic
func okEvalOrderNoMutCall(c bool) int {
	a := 1
	return evalDiv(a, c && evalB2I(c) > 0)
}

//pact:nopanic
func okEvalOrderReadOnlyMethod() int {
	b := evalBox{n: 1}
	return evalDiv(b.n, b.peek())
}

//pact:nopanic
func okEvalOrderSepIndex() int {
	s := []int{1}
	i := 0
	v := s[i]
	return v + evalZero(&i)
}

func okZeroGuardedSliceAndArray() {
	_ = make([]stdRecvGuarded, 2)
	var arr [2]stdRecvGuarded
	_ = &arr
	_ = make([]evalNode, 2)
}

type evalNestedInner struct{ y int }
type evalNestedSub struct {
	x  int
	in evalNestedInner
}
type evalNestedGuarded struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		sub evalNestedSub
	}
}

func (s *evalNestedGuarded) okNestedReadUnderRLock() int {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return s.mu.sub.x + s.mu.sub.in.y
}

type evalLitPair struct{ a, b int }

//pact:nopanic
func okEvalLitSepStmt() int {
	x := 1
	p := evalLitPair{a: x}
	_ = evalZero(&x)
	return 10 / p.a
}

//pact:nopanic
func okEvalLitOtherVar() int {
	x, y := 1, 1
	p := evalLitPair{a: x, b: evalZero(&y)}
	return 10 / p.a
}

// ---- Interface widening (BoxInterface) preserves term identity ----

type okWideBase interface {
	baseMethod()
}

type okWideSub interface {
	okWideBase
	subMethod()
}

//pact:fact okWideValid(x okWideBase)

//pact:requires okWideValid(x)
func okNeedWideBase(x okWideBase) {}

//pact:requires okWideValid(s)
func okWidenInterface(s okWideSub) {
	var b okWideBase = s
	okNeedWideBase(b)
}

// ---- Guarded clauses in //pact:fact / //pact:token ... if ----

//pact:fact okGInner(n int)
//pact:fact okGOuter(has bool, a int, b int) if a > 0 && (okGInner(b) if has) && (b > 0 if has)

//pact:provides okGOuter(has, a, b)
//pact:requires a > 0
//pact:requires okGInner(b) if has
//pact:requires b > 0 if has
func okMintGOuter(has bool, a, b int) {
	//pact:assume okGOuter(has, a, b)
}

//pact:requires okGInner(n) && n > 0
func okUseGInner(n int) {}

//pact:nopanic
//pact:requires okGOuter(has, a, b)
func okConsumeGOuter(has bool, a, b int) {
	if a <= 0 {
		panic("unreachable")
	}
	if has {
		okUseGInner(b)
	}
}

//pact:nopanic
//pact:requires dep.DepGuardedOpt(has, n)
func okCrossPkgGuardedOpt(has bool, n int) int {
	if has {
		return 10 / n
	}
	return 0
}

// ---- Multi-arg value-type //pact:pure functions and methods ----

//pact:invariant Start < End
type okKeyRange struct {
	//pact:const
	Start string
	//pact:const
	End string
}

//pact:pure
func (r okKeyRange) Contains(k string) bool {
	return r.Start <= k && k < r.End
}

//pact:pure
func okBetween(lo, mid, hi string) bool {
	return lo < mid && mid < hi
}

//pact:pure
func okCanSweep(floor, lastGive, gen uint64) bool {
	return gen < floor && gen > lastGive
}

//pact:nopanic
//pact:requires r.Contains(k)
func okUseRangeKey(r okKeyRange, k string) {
	if k < r.Start || k >= r.End {
		panic("unreachable")
	}
}

//pact:nopanic
//pact:requires okCanSweep(floor, lastGive, gen)
func okDoSweep(floor, lastGive, gen uint64) {
	if gen >= floor || gen <= lastGive {
		panic("unreachable")
	}
}

func okCallMultiArgPure(r okKeyRange, k string, floor, lastGive, gen uint64) {
	if r.Start <= k && k < r.End {
		okUseRangeKey(r, k)
	}
	if r.Contains(k) {
		okUseRangeKey(r, k)
	}
	if okCanSweep(floor, lastGive, gen) {
		okDoSweep(floor, lastGive, gen)
	}
	if okBetween(r.Start, k, r.End) {
		okUseRangeKey(r, k)
	}
}

//pact:requires r.Contains(k)
func okCrossPkgPureMethod(r dep.DepKeyRange, k string) {}

//pact:requires dep.DepBetween(lo, mid, hi)
func okCrossPkgPureFunc(lo, mid, hi string) {}

func okCallCrossPkgPure(r dep.DepKeyRange, k string) {
	if r.Contains(k) {
		okCrossPkgPureMethod(r, k)
	}
	if dep.DepBetween(r.Start, k, r.End) {
		okCrossPkgPureFunc(r.Start, k, r.End)
	}
}

// ---- Ordering comparisons (<, <=, >, >=) on string ----

//pact:nopanic
//pact:requires lo < mid && mid < hi
func okStrTransitive(lo, mid, hi string) {
	if lo >= hi {
		panic("unreachable")
	}
}

//pact:nopanic
//pact:requires a <= b && b <= a
func okStrAntisym(a, b string) {
	if a != b {
		panic("unreachable")
	}
}

//pact:nopanic
func okStrEmptyBottom(s string) {
	if s < "" {
		panic("unreachable")
	}
	if s != "" && s <= "" {
		panic("unreachable")
	}
}

//pact:nopanic
func okStrConstOrder(s string) {
	if "b" <= "a" {
		panic("unreachable")
	}
	if s >= "m" && s < "b" {
		panic("unreachable")
	}
	_ = okKeyRange{Start: "a", End: "z"}
}

// ---- Context-bound collection invariants on struct fields ----

//pact:fact okTxnLocked(txn int, slot int)

//pact:nopanic
//pact:requires okTxnLocked(txn, slot)
func okUseTxnLock(txn, slot int) {}

type okTxnLocks struct {
	//pact:const
	txn int
	//pact:invariant okTxnLocked(txn, v)
	shards []int
	//pact:invariant okTxnLocked(txn, v) && len(k) > 0
	byName map[string]int
}

//pact:requires okTxnLocked(txn, s1) && okTxnLocked(txn, s2)
func okBuildAndUseTxnLocks(txn, s1, s2 int) {
	m := make(map[string]int)
	m["a"] = s1
	tl := okTxnLocks{
		txn:    txn,
		shards: []int{s1, s2},
		byName: m,
	}
	for _, s := range tl.shards {
		okUseTxnLock(tl.txn, s)
	}
	if len(tl.shards) > 0 {
		okUseTxnLock(tl.txn, tl.shards[0])
		tl.shards[0] = s2
	}
	tl.shards = append(tl.shards, s1)
	tl.byName["b"] = s2
	if v, ok := tl.byName["a"]; ok {
		okUseTxnLock(tl.txn, v)
	}
	for k, v := range tl.byName {
		if len(k) == 0 {
			panic("unreachable")
		}
		okUseTxnLock(tl.txn, v)
	}
	// Clone into a second struct with the same const txn.
	tl2 := okTxnLocks{
		txn:    txn,
		shards: slices.Clone(tl.shards),
		byName: maps.Clone(tl.byName),
	}
	if len(tl2.shards) > 0 {
		okUseTxnLock(tl2.txn, tl2.shards[0])
	}
	// Empty make slice + clear map.
	tl.shards = make([]int, 0, 4)
	clear(tl.byName)
}

func okReadCrossPkgTxnLocks(tl dep.DepTxnLocks) {
	for _, s := range tl.Shards {
		if len(tl.ByName) < 0 {
			panic("unreachable")
		}
		_ = s
	}
	// Verify DepLocked(tl.Txn, v) is established from cross-package struct field invariant.
	okCheckDepLocks(tl)
}

//pact:requires dep.DepLocked(txn, slot)
func okNeedDepLock(txn, slot int) {}

func okCheckDepLocks(tl dep.DepTxnLocks) {
	for _, s := range tl.Shards {
		okNeedDepLock(tl.Txn, s)
	}
	if v, ok := tl.ByName["x"]; ok {
		okNeedDepLock(tl.Txn, v)
	}
}

// ---- >4 atoms in hold.and (6-condition provides & 6-condition pure) ----

//pact:fact okSixCheck(a, b, c, d, e, f int)

//pact:provides okSixCheck(a, b, c, d, e, f) if a > 0 && b > 0 && c > 0 && d > 0 && e > 0 && f > 0
func okMintSix(a, b, c, d, e, f int) {
	if a <= 0 {
		return
	}
	if b <= 0 {
		return
	}
	if c <= 0 {
		return
	}
	if d <= 0 {
		return
	}
	if e <= 0 {
		return
	}
	if f <= 0 {
		return
	}
	//pact:assume okSixCheck(a, b, c, d, e, f)
}

//pact:requires okSixCheck(a, b, c, d, e, f)
func okUseSix(a, b, c, d, e, f int) {}

func okCallSix(a, b, c, d, e, f int) {
	okMintSix(a, b, c, d, e, f)
	if a > 0 && b > 0 && c > 0 && d > 0 && e > 0 && f > 0 {
		okUseSix(a, b, c, d, e, f)
	}
}

//pact:pure
func okPureSix(a, b, c, d, e, f int) bool {
	return a > 0 && b > 0 && c > 0 && d > 0 && e > 0 && f > 0
}

//pact:nopanic
func okCallPureSix(a, b, c, d, e, f int) int {
	if okPureSix(a, b, c, d, e, f) {
		return 100 / a / b / c / d / e / f
	}
	return 0
}

// ---- //pact:const leaf read inside unconst struct without lock, and read-only pointer method on const struct ----

type okConstCfg struct {
	//pact:const
	name  string
	limit int
}

func (c *okConstCfg) peekLimit() int { return c.limit }

type okConstServer struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		cfg okConstCfg
		//pact:const
		ccfg okConstCfg
	}
}

func (s *okConstServer) okReadConstLeaf() string { return s.mu.cfg.name }
func (s *okConstServer) okPeekConstStruct() int  { return s.mu.ccfg.peekLimit() }

// ---- Multiline //pact:cont directives ----

//pact:fact okMultiFact(has bool, a int, b int) if
//pact:cont   a > 0 && // positive a
//pact:cont   (b > 0 if has)

//pact:assume
//pact:cont provides okMultiFact(has, a, b)
func okMintMultiFact(has bool, a, b int) {
	if a <= 0 {
		panic("bad a")
	}
	if has {
		if b <= 0 {
			panic("bad b")
		}
		return
	}
}

//pact:nopanic
//pact:requires okMultiFact(has, a, b) &&
//pact:cont     a > 0
func okUseMultiFact(has bool, a, b int) int {
	if has {
		//pact:assert a > 0 &&
		//pact:cont   b > 0
		return 10 / a / b
	}
	return 10 / a
}

// ---- Nested named //pact:guarded / //pact:owned / invariant by-value struct fields in composite literals ----

//pact:guarded
type okNestedGuardedInner struct {
	sync.Mutex
	//pact:confined
	m map[string]int
}

type okNestedGuardedOuter struct {
	mu okNestedGuardedInner
}

func okNewNestedGuardedPtr() *okNestedGuardedOuter {
	return &okNestedGuardedOuter{mu: okNestedGuardedInner{m: make(map[string]int)}}
}

func okNewNestedGuardedVal() okNestedGuardedOuter {
	return okNestedGuardedOuter{mu: okNestedGuardedInner{m: make(map[string]int)}}
}

func okNewNestedGuardedEmpty() *okNestedGuardedOuter {
	return &okNestedGuardedOuter{mu: okNestedGuardedInner{}}
}

func okUseNestedGuarded() {
	o := okNewNestedGuardedPtr()
	o.mu.Lock()
	defer o.mu.Unlock()
	o.mu.m["k"] = 1
}

//pact:owned
type okNestedOwnedInner struct {
	x int
}

type okNestedOwnedOuter struct {
	//pact:guards Own(in)
	mu sync.Mutex
	in okNestedOwnedInner
}

func okNewNestedOwned() *okNestedOwnedOuter {
	return &okNestedOwnedOuter{in: okNestedOwnedInner{x: 1}}
}

//pact:invariant Lo <= Hi
type okNestedRange struct {
	//pact:const
	Lo int
	//pact:const
	Hi int
}

type okNestedInvOuter struct {
	r  okNestedRange
	tl okTxnLocks
}

//pact:requires okTxnLocked(txn, s1)
func okNewNestedInvOuter(txn, s1 int) *okNestedInvOuter {
	return &okNestedInvOuter{
		r:  okNestedRange{Lo: 1, Hi: 2},
		tl: okTxnLocks{txn: txn, shards: []int{s1}},
	}
}

//pact:requires okTxnLocked(txn, s1) && okTxnLocked(txn, s2)
func okFreshSliceResliceAndRewrite(txn, s1, s2 int) {
	fresh := make([]int, 0, 4)
	fresh = append(fresh, s1, s2)
	tl := okTxnLocks{txn: txn, shards: fresh[:2]}
	okUseTxnLock(tl.txn, tl.shards[1])

	fresh2 := []int{s1, s2}
	fresh2[1] = s1
	tl2 := okTxnLocks{txn: txn, shards: fresh2}
	okUseTxnLock(tl2.txn, tl2.shards[1])

	fresh3 := []int{s1}
	tl3 := okTxnLocks{txn: txn, shards: slices.Grow(fresh3, 4)[:1]}
	okUseTxnLock(tl3.txn, tl3.shards[0])
}
