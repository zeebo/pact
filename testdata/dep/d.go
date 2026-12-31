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

type Maybe[T any] struct {
	t  T
	ok bool
}

//pact:provides m.IsSome()
//pact:provides m.Get() == t
func Some[T any](t T) (m Maybe[T]) { return Maybe[T]{t, true} }

//pact:provides !result0.IsSome()
func None[T any]() Maybe[T] { return Maybe[T]{} }

//pact:pure
func (m Maybe[T]) IsSome() bool { return m.ok }

//pact:pure
//pact:provides !m.IsSome() if ok
//pact:provides m.IsSome() if !ok
func (m Maybe[T]) IsNone() bool { return !m.ok }

//pact:pure
//pact:requires m.IsSome()
func (m Maybe[T]) Get() T { return m.t }

func (m *Maybe[T]) Clear() {
	var zero T
	m.t = zero
	m.ok = false
}

type Either[L, R any] struct {
	l     L
	r     R
	right bool
}

//pact:provides e.IsLeft()
//pact:provides !e.IsRight()
//pact:provides e.Left() == l
func Left[L, R any](l L) (e Either[L, R]) { return Either[L, R]{l: l, right: false} }

//pact:provides e.IsRight()
//pact:provides !e.IsLeft()
//pact:provides e.Right() == r
func Right[L, R any](r R) (e Either[L, R]) { return Either[L, R]{r: r, right: true} }

//pact:pure
//pact:provides !e.IsRight() if ok
//pact:provides e.IsRight() if !ok
func (e Either[L, R]) IsLeft() bool { return !e.right }

//pact:pure
//pact:provides !e.IsLeft() if ok
//pact:provides e.IsLeft() if !ok
func (e Either[L, R]) IsRight() bool { return e.right }

//pact:pure
//pact:requires e.IsLeft()
func (e Either[L, R]) Left() L { return e.l }

//pact:pure
//pact:requires e.IsRight()
func (e Either[L, R]) Right() R { return e.r }

type Response struct {
	resp Either[int, string]
}

//pact:provides result0.IsReply()
//pact:provides result0.Reply() == n
func NewReply(n int) Response { return Response{resp: Left[int, string](n)} }

//pact:pure
func (r Response) IsReply() bool { return r.resp.IsLeft() }

//pact:pure
//pact:requires r.IsReply()
func (r Response) Reply() int { return r.resp.l }

//pact:fact DepValid(n int)

//pact:assume provides DepValid(n)
func MarkDepValid(n int) {}

type DepHolder struct {
	//pact:invariant DepValid(Val)
	Val int
	//pact:invariant DepValid(Opt.Get()) if Opt.IsSome()
	Opt Maybe[int]
}

type DepZeroSafeHolder struct {
	//pact:invariant DepValid(Opt.Get()) if Opt.IsSome()
	Opt Maybe[int]
}

// ---- Outcome: struct-literal field projection, && pure defs, typed rules ----

type unappliedOutcome struct {
	observed Maybe[int]
	definite bool
}

type Outcome struct {
	result Either[unappliedOutcome, int]
}

//pact:rule (o Outcome) !o.IsApplied() && !o.IsRejected() gives o.IsUnknown()
//pact:rule (o Outcome) !o.IsApplied() && !o.IsUnknown() gives o.IsRejected()
//pact:rule (o Outcome) !o.IsRejected() && !o.IsUnknown() gives o.IsApplied()

//pact:provides o.IsApplied()
//pact:provides o.Applied() == d
func AppliedOutcome(d int) (o Outcome) {
	return Outcome{Right[unappliedOutcome, int](d)}
}

//pact:provides o.IsRejected()
//pact:provides o.Rejected() == observed
func RejectedOutcome(observed Maybe[int]) (o Outcome) {
	return Outcome{Left[unappliedOutcome, int](unappliedOutcome{observed: observed, definite: true})}
}

//pact:provides o.IsUnknown()
//pact:provides o.Unknown() == observed
func UnknownOutcome(observed Maybe[int]) (o Outcome) {
	return Outcome{Left[unappliedOutcome, int](unappliedOutcome{observed: observed})}
}

//pact:pure
func (o Outcome) IsApplied() bool { return o.result.IsRight() }

//pact:pure
func (o Outcome) IsRejected() bool { return o.result.IsLeft() && o.result.Left().definite }

//pact:pure
func (o Outcome) IsUnknown() bool { return o.result.IsLeft() && !o.result.Left().definite }

//pact:pure
//pact:requires o.IsApplied()
func (o Outcome) Applied() int { return o.result.r }

//pact:pure
//pact:requires o.IsRejected()
func (o Outcome) Rejected() Maybe[int] { return o.result.l.observed }

//pact:pure
//pact:requires o.IsUnknown()
func (o Outcome) Unknown() Maybe[int] { return o.result.l.observed }

func (o Outcome) Describe() int {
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

// ---- Response / ValidDecision rule tested via Some(response.Decision()) ----

type DepDecision struct {
	Key string
	Gen uint64
}

type DepResponse struct {
	resp Either[int, DepDecision]
}

//pact:pure
func (r DepResponse) IsDecision() bool { return r.resp.IsRight() }

//pact:pure
//pact:requires r.IsDecision()
func (r DepResponse) Decision() DepDecision { return r.resp.r }

//pact:fact DepValidDecision(d DepDecision)
//pact:fact DepValidResponse(r DepResponse, key string)

//pact:rule (r DepResponse) DepValidResponse(r, key) && r.IsDecision() gives DepValidDecision(r.Decision())

//pact:assume provides DepValidResponse(r, key) if ok
func (r DepResponse) ValidFor(key string) bool { return true }

// ---- Exported slice element invariants and Reply/Proposal rules ----

//pact:invariant DepValid(v)
type DepValidInts []int

//pact:invariant DepValid(v) if v > 0
type DepOptInts []int

type DepProposal struct {
	Priority uint64
	Gen      uint64
}

//pact:pure
func (p DepProposal) Generation() uint64 { return p.Gen }

type DepReply struct {
	Step    uint64
	First   DepProposal
	PrevMax Maybe[DepProposal]
}

//pact:fact DepValidProposal(p DepProposal)
//pact:fact DepValidReply(r DepReply)

//pact:rule (r DepReply) DepValidReply(r) gives DepValidProposal(r.First)
//pact:rule (r DepReply) DepValidReply(r) && r.PrevMax.IsSome() gives DepValidProposal(r.PrevMax.Get())

//pact:invariant DepValidReply(v)
type DepValidReplies []DepReply

//pact:invariant Lo <= Hi
type DepRange struct {
	//pact:const
	Lo int
	//pact:const
	Hi int
}

//pact:invariant len(k) > 0 && v > 0
type DepPosMap map[string]int

// ---- Cross-package strict types (exported and unexported) for interface assertions ----

type DepStrictExported struct{}

//pact:requires Good(n)
func (*DepStrictExported) DepAck(n int) {}

func GetDepStrictExported() any { return &DepStrictExported{} }

type depStrictHidden struct{}

//pact:requires Good(n)
func (*depStrictHidden) DepHiddenAck(n int) {}

func GetDepStrictHidden() any { return &depStrictHidden{} }

type depHiddenBox[T any] struct{ v T }

//pact:requires Good(n)
func (*depHiddenBox[T]) DepBoxStore(n int) {}

func GetDepHiddenBox() any { return &depHiddenBox[int]{} }

// ---- Cross-package inferred never/noescape helpers ----

type DepReadOnlyBox struct{ n int }

func (b *DepReadOnlyBox) Len() int { return b.n }

func DepReadOnlySlice(p []byte) int { return len(p) }

type DepMutBox struct{ n int }

func (b *DepMutBox) Inc() { b.n++ }

// ---- Cross-package token `if` and affine/linear rules ----

//pact:token linear DepReading(r *DepReader) if r != nil
type DepReader struct {
	buf []byte
	pos int
	err error
}

//pact:assume provides DepReading(r)
func (r *DepReader) Init(buf []byte) {
	*r = DepReader{buf: buf}
}

func (r *DepReader) Remaining() int { return len(r.buf) - r.pos }

//pact:borrows DepReading(r)
func (r *DepReader) Fail(err error) {
	if r.err == nil {
		r.err = err
	}
}

//pact:nopanic
//pact:requires DepReading(r)
func (r *DepReader) Done() error {
	if r.Remaining() != 0 {
		r.Fail(nil)
	}
	//pact:use DepReading(r)
	return r.err
}

//pact:token affine DepWriting(w *DepWriter)
//pact:rule (w *DepWriter) DepWriting(w) gives w != nil
//pact:on new provides DepWriting(v)
type DepWriter struct {
	buf []byte
}

func (w *DepWriter) Len() int { return len(w.buf) }

//pact:fact DepHasVal(n int) if n > 0

//pact:assume provides DepHasVal(n)
func DepMarkPos(n int) {
	if n <= 0 {
		panic("non-positive")
	}
}

// ---- Cross-package multi-arg pure, guarded fact, string ordering, context-bound collection invariants ----

//pact:invariant Start < End
type DepKeyRange struct {
	//pact:const
	Start string
	//pact:const
	End string
}

//pact:pure
func (r DepKeyRange) Contains(k string) bool {
	return r.Start <= k && k < r.End
}

//pact:pure
func DepBetween(lo, mid, hi string) bool {
	return lo < mid && mid < hi
}

//pact:fact DepGuardedOpt(has bool, n int) if (n > 0 if has)

//pact:assume provides DepGuardedOpt(has, n)
func DepMarkOpt(has bool, n int) {
	if !has {
		return
	}
	if n <= 0 {
		panic("bad")
	}
}

//pact:fact DepLocked(txn int, slot int)

type DepTxnLocks struct {
	//pact:const
	Txn int
	//pact:invariant DepLocked(Txn, v)
	Shards []int
	//pact:invariant DepLocked(Txn, v) && len(k) > 0
	ByName map[string]int
}
