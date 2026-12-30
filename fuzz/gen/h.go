package gen

import (
	"errors"
	"math/rand/v2"
)

//pact:token linear Open(v int)
//pact:fact Closed(v int)
//pact:fact Synced(v int)

var next, ticks int
var st = map[int]int{} // 1 open, 2 closed
var synced = map[int]bool{}
var Err string

func Reset() {
	flushSneak()
	clear(st)
	clear(synced)
	Err = ""
	ticks = 0
	clear(objs)
	clear(locks)
	clear(embObjs)
	clear(tokLive)
	clear(gm)
	hung = false
	gb, gs, gf, gp, ga, gh.b = nil, nil, nil, nil, nil, nil
	clear(gsCap[:cap(gsCap)])
	gsCap = gsCap[:0]
	for len(pCh) > 0 {
		<-pCh
	}
	ResetConfined()
}
func Check() string {
	if Err != "" {
		return Err
	}
	for _, s := range st {
		if s == 1 {
			return "leak"
		}
	}
	return ""
}

//pact:assume nopanic
func b() bool { return rand.IntN(2) == 0 }

//pact:assume nopanic
func n() int { return rand.IntN(3) }

//pact:assume nopanic
func stop() bool { ticks++; return ticks > 60 }

func risky() {
	if rand.IntN(3) == 0 {
		panic("risky")
	}
}

//pact:assume provides Open(v)
//pact:assume nopanic
func mk() (v int) { next++; st[next+1000] = 1; return next + 1000 }

//pact:assume provides Open(v) if err == nil
//pact:assume nopanic
func mke() (v int, err error) {
	if b() {
		return 0, errors.New("x")
	}
	return mk1(), nil
}
func mk1() int { next++; st[next+1000] = 1; return next + 1000 }

//pact:requires Open(v)
//pact:assume provides Closed(v)
//pact:assume nopanic
func eat(v int) {
	if st[v] != 1 {
		Err = "eat of a value that isn't open"
	}
	//pact:use Open(v)
	set(v)
}

//pact:requires Open(v) or Closed(v)
//pact:assume provides Closed(v)
//pact:assume nopanic
func rel(v int) {
	if st[v] == 0 {
		Err = "release of a plain value"
	}
	//pact:use Open(v) or Closed(v)
	set(v)
}

//pact:assume borrows Open(v)
//pact:assume nopanic
func use(v int) {
	if st[v] != 1 {
		Err = "use of a value that isn't open"
	}
}

//pact:assume provides Synced(v) if ok
//pact:assume nopanic
func syn(v int) (ok bool) {
	if b() {
		synced[v] = true
		return true
	}
	return false
}

//pact:requires Synced(v)
//pact:assume nopanic
func ack(v int) {
	if !synced[v] {
		Err = "ack before sync"
	}
}

//pact:assume nopanic
func set(v int) { st[v] = 2 }

var sinkCh = make(chan int)
var anyMap = map[any]int{}

type myErr struct{}

func (*myErr) Error() string { return "e" }

//pact:assume provides Open(v) if err == nil
//pact:assume nopanic
func mkeTyped() (v int, err *myErr) {
	if b() {
		return 0, &myErr{}
	}
	return mk1(), nil
}

//pact:requires Open(v)
//pact:assume provides Closed(v)
//pact:assume nopanic
func eatInt(v int) int {
	if st[v] != 1 {
		Err = "eat of a value that isn't open"
	}
	//pact:use Open(v)
	set(v)
	return v
}

type embInner struct{ x int }

//pact:nopanic
func (e embInner) M() int { return e.x }

//pact:requires e != nil
//pact:nopanic
func (e *embInner) readVal() int { return e.x }

type embOuter struct{ *embInner }

type safeIface interface {
	//pact:nopanic
	Do()
}

type goodImpl struct{}

//pact:nopanic
func (goodImpl) Do() {}

type badImpl struct{}

func (badImpl) Do() { panic("boom") }

func infAdd(a, b int) int { return a + b }

func infDeref(p *int) int { return *p }

func infCall(f func()) { f() }

func infThird(s []int) int { return s[2] }

func infBounded(n int) int {
	if n < 0 {
		return 0
	}
	if n > 3 {
		return 3
	}
	return n
}

func infSignedBounded(n int) int {
	if n < -2 {
		return -2
	}
	if n > 2 {
		return 2
	}
	return n
}

func infNewInt() *int {
	v := 42
	return &v
}

func infMaybeNil(cond bool) *int {
	if cond {
		v := 7
		return &v
	}
	return nil
}

//pact:on close never
type safeCh chan int

type unclosedFieldStruct struct {
	ch chan int
}

type closedFieldStruct struct {
	ch chan int
}

func closeFieldStruct(c *closedFieldStruct) {
	if c != nil && c.ch != nil {
		close(c.ch)
	}
}

//pact:invariant v > 0
type invSlice []int

//pact:invariant len(k) > 0 && v > 0
type invMap map[string]int

//pact:invariant lo <= hi
type invSpan struct {
	//pact:const
	lo int
	//pact:const
	hi int
}

//pact:invariant x > 0
type invBox struct {
	x int
}

//pact:pure
//pact:nopanic
func (b invBox) Get() int { return b.x }

//pact:fact RGen(b invBox)
//pact:rule (a, b invBox) RGen(b) && a.x <= b.x gives RGen(a)

//pact:assume nopanic
func maybeFail() error {
	if b() {
		return errors.New("fail")
	}
	return nil
}

//pact:requires RGen(b)
//pact:assume nopanic
func checkRGen(b invBox) {
	if b.x <= 0 {
		panic("bad invBox")
	}
}

type rawBox struct {
	x int
}

//pact:nopanic
func fuzzTwoInts() (int, int) { return 1, 2 }

//pact:noescape p
//pact:nopanic
func fuzzSet100(p *int) int {
	if p == nil {
		return 1
	}
	*p = 100
	return 1
}
