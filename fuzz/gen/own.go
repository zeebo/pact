package gen

import (
	"sync"
	"unsafe"
)

//pact:owned
type S struct{ n int }

type Bank struct {
	//pact:guards Own(s)
	mu sync.RWMutex
	//pact:const
	s *S
}

//pact:carries Own(v)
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

type holder struct{ b []byte }

var (
	gb []byte
	gh = &holder{}
	gs [][]byte
	gf func() []byte
	gm = map[string][]byte{}
	gp *[]byte
	ga any
)

//pact:never store(p), go(p), write(p), addr(p)
func same(p []byte) []byte { return p }

//pact:never store(p), go(p), write(p), addr(p)
func two(p []byte) ([]byte, int) { return p, len(p) }

//pact:noescape p
//pact:never write(p), addr(p)
func look(p []byte) int { return len(p) }

func keepit(p []byte) { gb = p }

func CheckNever(p, r []byte) string {
	if string(p) != "hello wide world" {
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
	bad := in(r) || in(gb) || in(gh.b) || in(gm["k"]) || gf != nil && in(gf()) || gp != nil && in(*gp)
	for _, b := range gs {
		bad = bad || in(b)
	}
	if b, ok := ga.([]byte); ok {
		bad = bad || in(b)
	}
	if bad {
		return "p escaped"
	}
	return ""
}

func nop() {}

// hung is set when a real program would have deadlocked on its own lock. The
// stub locks don't stop it, so nothing that happens afterwards counts.
var hung bool

func hang(b *Bank) { hung = hung || locks[b] != 0 }
