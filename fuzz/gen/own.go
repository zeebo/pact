package gen

import (
	"sync"
	"unsafe"
)

//pact:owned
type S struct{ n int }

//pact:requires s != nil
//pact:borrows read Own(s)
//pact:nopanic
func (s *S) readVal() int { return s.n }

//pact:token affine GuardTok(k int)

type UnguardedBank struct {
	//pact:guards GuardTok(k)
	mu sync.RWMutex
	//pact:const
	k int
}

var tokLive = map[int]bool{}

//pact:assume provides GuardTok(k)
//pact:assume nopanic
func mkTok() (k int) { next++; tokLive[next] = true; return next }

//pact:borrows GuardTok(k)
//pact:assume nopanic
func useTok(k int) {
	if !tokLive[k] && Err == "" && !hung {
		Err = "forged GuardTok"
	}
}

type Inner struct{ v int }

var embObjs = map[unsafe.Pointer]int{}

//pact:assume nopanic
func (in *Inner) Mutate() {
	if embObjs[unsafe.Pointer(in)] != held && Err == "" && !hung {
		Err = "mutate without ownership"
	}
	in.v++
}

//pact:owned
type EmbS struct{ Inner }

//pact:assume nopanic
func madeEmb(o *EmbS) { embObjs[unsafe.Pointer(o)] = held }

//pact:assume nopanic
func frzEmb(o *EmbS) {
	if embObjs[unsafe.Pointer(o)] != held && Err == "" && !hung {
		Err = "freeze without ownership"
	}
	embObjs[unsafe.Pointer(o)] = frozen
}

//pact:requires Own(o)
//pact:assume nopanic
func dropEmb(o *EmbS) {
	if embObjs[unsafe.Pointer(o)] != held && Err == "" && !hung {
		Err = "drop without ownership"
	}
	embObjs[unsafe.Pointer(o)] = away
	//pact:use Own(o)
}

var (
	sneakWait int
	sneakGo   = make(chan struct{})
	sneakAck  = make(chan struct{})
)

//pact:assume nopanic
func sneakSpawn() { sneakWait++ }

func flushSneak() {
	for sneakWait > 0 {
		sneakWait--
		sneakGo <- struct{}{}
		<-sneakAck
	}
}

type Bank struct {
	//pact:guards Own(s)
	mu sync.RWMutex
	//pact:const
	s *S
}

//pact:fact Frozen(s *S)
//pact:rule (s *S) Frozen(s) gives read Own(s)
//pact:rule Own(s) becomes Frozen(s)

//pact:fact FrozenEmb(s *EmbS)
//pact:rule (s *EmbS) FrozenEmb(s) gives read Own(s)
//pact:rule Own(s) becomes FrozenEmb(s)

//pact:on send requires Own(v)
//pact:on recv provides Own(v) if ok
type Ch chan *S

// The oracle: who holds each object right now.
const (
	held = iota + 1
	away // in a channel, or behind a lock
	frozen
	shared
)

var objs = map[*S]int{}
var locks = map[*Bank]int{} // 1 write, 2 read

func set0(s *S, from, to int, what string) {
	if objs[s] != from && Err == "" && !hung {
		Err = what
	}
	objs[s] = to
}

//pact:assume nopanic
func made(s *S) { objs[s] = held }

//pact:assume nopanic
func w(s *S) { set0(s, held, held, "write without ownership") }

//pact:assume nopanic
func r(s *S) {
	if objs[s] == away || objs[s] == 0 {
		Err = "read without permission"
	}
}

//pact:assume nopanic
func snd(s *S) { set0(s, held, away, "send without ownership") }

//pact:assume nopanic
func rcv(s *S) { set0(s, away, held, "received something still held") }

//pact:assume nopanic
func frz(s *S) { set0(s, held, frozen, "freeze without ownership") }

//pact:assume nopanic
func bld(b *Bank) { set0(b.peek(), held, away, "guard without ownership") }

//pact:assume nopanic
func lk(b *Bank) { hang(b); locks[b] = 1; set0(b.peek(), away, held, "locked, but already held") }

//pact:assume nopanic
func rlk(b *Bank) {
	hang(b)
	locks[b] = 2
	set0(b.peek(), away, shared, "read locked, but already held")
}

//pact:assume nopanic
func ulk(b *Bank) { delete(locks, b); set0(b.peek(), held, away, "unlock without ownership") }

//pact:assume nopanic
func rulk(b *Bank) { delete(locks, b); set0(b.peek(), shared, away, "read unlock without a read lock") }

func (b *Bank) peek() *S { return b.s }

func CheckOwn() string {
	flushSneak()
	if hung {
		return ""
	}
	if Err != "" {
		return Err
	}
	if len(locks) > 0 {
		return "still locked"
	}
	return ""
}

const (
	CheckWrite = 1 << iota
	CheckReturn
	CheckStore
)

type holder struct{ b []byte }

type bufWrap struct{ b []byte }

//pact:assume nopanic
func (w *bufWrap) Mutate() {
	if len(w.b) > 0 {
		w.b[0] = 1
	}
}

//pact:assume nopanic
func (w *bufWrap) Get() []byte { return w.b }

//pact:assume nopanic
//pact:never write(w), store(w), return(w), go(w), addr(w)
func (w *bufWrap) Peek() int { return len(w.b) }

var (
	gb    []byte
	gh    = &holder{}
	gs    [][]byte
	gsCap = make([][]byte, 0, 4)
	gf    func() []byte
	gm    = map[string][]byte{}
	gp    *[]byte
	ga    any
	pCh   = make(chan []byte, 4)
)

//pact:never store(p), go(p), write(p), addr(p)
func same(p []byte) []byte { return p }

//pact:never store(p), go(p), write(p), addr(p)
func two(p []byte) ([]byte, int) { return p, len(p) }

//pact:noescape p
//pact:never write(p), addr(p)
func look(p []byte) int { return len(p) }

func keepit(p []byte) { gb = p }

func takePair(p []byte, n int) {
	gb = p
	_ = n
}

//pact:assume nopanic
func writePair(p []byte, n int) {
	if len(p) > 0 {
		p[0] = 1
	}
	_ = n
}

//pact:noescape p
//pact:never write(p), addr(p)
func peekPair(p []byte, n int) int { return len(p) + n }

func CheckNever(p, r []byte, flags int) string {
	if flags&CheckWrite != 0 && string(p) != "hello wide world" {
		return "wrote to p"
	}
	lo := uintptr(unsafe.Pointer(&p[0]))
	in := func(b []byte) bool {
		if cap(b) == 0 {
			return false
		}
		a := uintptr(unsafe.Pointer(unsafe.SliceData(b)))
		return a >= lo && a < lo+uintptr(len(p))
	}
	if flags&CheckReturn != 0 && in(r) {
		return "p returned"
	}
	if flags&CheckStore != 0 {
		bad := in(gb) || in(gh.b) || in(gm["k"]) || gf != nil && in(gf()) || gp != nil && in(*gp)
		for _, b := range gs {
			bad = bad || in(b)
		}
		for _, b := range gsCap[:cap(gsCap)] {
			bad = bad || in(b)
		}
		for len(pCh) > 0 {
			if in(<-pCh) {
				bad = true
			}
		}
		if b, ok := ga.([]byte); ok {
			bad = bad || in(b)
		}
		if bad {
			return "p escaped"
		}
	}
	return ""
}

func nop() {}

// hung is set when a real program would have deadlocked on its own lock. The
// stub locks don't stop it, so nothing that happens afterwards counts.
var hung bool

func hang(b *Bank) { hung = hung || locks[b] != 0 }
