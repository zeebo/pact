// Package general uses only the general features, with nothing built in. It
// must produce no diagnostics.
package general

import (
	"bytes"
	"context"
	"encoding/binary"
	"fmt"
	"io"
	"math/bits"
	"os"
	"slices"
	"sync"
	"unsafe"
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

//pact:abstract Slot(s any)
//pact:permit Disk(p *Pool)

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

//pact:permit Slots(p *Pool)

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

//pact:permit Writer(j *journal)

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

//pact:permit Turn(n int)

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

//pact:permit Draft(n int)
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

func freeze() int {
	s := &state{}
	s.term = 1
	//pact:freeze s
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

//pact:permit Counted(mu sync.Mutex)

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

//pact:must Ready(n int)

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

//pact:permit BuildOnce()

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
