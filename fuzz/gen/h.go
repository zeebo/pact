package gen

import (
	"errors"
	"math/rand/v2"
)

//pact:must Open(v int)
//pact:fact Closed(v int)
//pact:fact Synced(v int)

var next, ticks int
var st = map[int]int{} // 1 open, 2 closed
var synced = map[int]bool{}
var Err string

func Reset() {
	clear(st)
	clear(synced)
	Err = ""
	ticks = 0
	clear(objs)
	clear(locks)
	clear(gm)
	hung = false
	gb, gs, gf, gp, ga, gh.b = nil, nil, nil, nil, nil, nil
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
//pact:assume always Closed(v)
//pact:assume nopanic
func eat(v int) {
	if st[v] != 1 {
		Err = "eat of a value that isn't open"
	}
	//pact:use Open(v)
	set(v)
}

//pact:requires Open(v) or Closed(v)
//pact:assume always Closed(v)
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
