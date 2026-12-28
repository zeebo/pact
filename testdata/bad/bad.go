// Package bad holds mistakes. Each want comment is an expected report.
package bad

import (
	"fmt"
	"sync"

	"github.com/zeebo/pact/testdata/db"
)

func leak() {
	tx, err := db.Begin()
	if err != nil {
		return
	}
	_ = tx
} // want "db.Open.tx. is still held at this return"

func leakOnePath(ok bool) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	if ok {
		return nil // want "db.Open.tx. is still held at this return"
	}
	return tx.Commit()
}

func double() {
	tx, err := db.Begin()
	if err != nil {
		return
	}
	tx.Commit()
	tx.Commit() // want "requires db.Open.tx., which isn't established"
}

func throughAlias() {
	tx, err := db.Begin()
	if err != nil {
		return
	}
	u := tx
	u.Commit()
	tx.Commit() // want "requires db.Open.tx., which isn't established"
}

func beforeErr() {
	tx, err := db.Begin()
	tx.Commit() // want "holds only if err == nil"
	_ = err
}

func maybe(ok bool) {
	tx, err := db.Begin()
	if err != nil {
		return
	}
	if ok {
		tx.Commit()
	}
	tx.Commit() // want "holds only if ok == false"
}

func panicky() {
	tx, err := db.Begin()
	if err != nil {
		return
	}
	tx.Exec("x") // want "still held if tx.Exec panics"
	tx.Commit()
}

func inLoop(n int) {
	for range n { // want "goes out of reach"
		tx, err := db.Begin()
		if err != nil {
			return
		}
		_ = tx
	}
}

func param(tx *db.Tx) {
	tx.Commit() // want "requires db.Open.tx., which isn't established"
}

//pact:borrows db.Open(tx)
func borrowUses(tx *db.Tx) {
	tx.Commit() // want "isn't held any more if tx.Commit panics"
} // want "was only borrowed and isn't held any more"

//pact:requires db.Open(tx)
func liar(tx *db.Tx) {
} // want "still held at this return"

//pact:provides db.Open(tx)
func liar2() (tx *db.Tx) {
	return nil // want "provides db.Open.*isn't established"
}

//pact:fact Synced(n int)

//pact:assume provides Synced(n) if err == nil
func sync1(n int) (err error) { return nil }

//pact:requires Synced(n)
func ack(n int) {}

func ackFirst(n int) {
	ack(n) // want "requires Synced.n., which isn't established"
	sync1(n)
}

func ackIgnoringErr(n int) {
	sync1(n)
	ack(n) // want "holds only if"
}

func ackWrong(n, m int) {
	if err := sync1(n); err == nil {
		ack(m) // want "requires Synced.m., which isn't established"
	}
}

func ackChanged(n int) {
	if err := sync1(n); err == nil {
		n++
		ack(n) // want "requires Synced.n., which isn't established"
	}
}

func ackLoop(ns []int) {
	last := 0
	for _, n := range ns {
		if last > 0 {
			ack(last) // want "requires Synced.last., which isn't established"
		}
		if sync1(n) == nil {
			ack(n)
		}
		last = n + 1
	}
}

//pact:permit Ticket(n int)

//pact:requires Ticket(n)
func spend(n int) {}

func spendTwice(n int) {
	//pact:assume Ticket(n)
	spend(n)
	spend(n) // want "requires Ticket.n., which isn't established"
}

func spendInLoop(n int) {
	//pact:assume Ticket(n)
	for range 3 {
		spend(n) // want "requires Ticket.n."
	}
}

func mint(n int) {
	//pact:assume Ticket(n)
	//pact:assume Ticket(n) // want "already held"
}

func spendInClosure(n int) {
	//pact:assume Ticket(n)
	f := func() {
		spend(n) // want "requires Ticket.n."
	}
	f()
	f()
}

//pact:owned
type acct struct {
	//pact:const
	id  int
	bal int
}

func unowned(a *acct) int {
	a.bal = 1    // want "writing a.bal needs Own.a."
	return a.bal // reported once
}

//pact:reads a
func readOnly(a *acct) int {
	a.bal = 1 // want "writing a.bal needs Own.a."
	return a.bal
}

func setConst(a *acct) {
	a.id = 3 // want "a.id is const"
}

func overwriteWhole(as []acct) {
	as[0] = acct{} // want "would change its const fields"
}

func pointerInto() *int {
	a := &acct{}
	return &a.bal // want "a pointer into the owned acct"
}

func useAfterFreeze() {
	a := &acct{}
	//pact:freeze a
	a.bal = 1 // want "writing a.bal needs Own.a."
}

func useAfterGive() {
	a := &acct{}
	go func() {
		//pact:requires Own(a)
		a.bal = 1
	}()
	a.bal = 2 // want "writing a.bal needs Own.a."
}

func racy() {
	a := &acct{}
	go func() {
		a.bal = 1 // want "writing a.bal needs Own.a."
	}()
	a.bal = 2
}

//pact:carries Own(v)
type accts chan *acct

func sendAndUse(ch accts) {
	a := &acct{}
	ch <- a
	a.bal = 1 // want "writing a.bal needs Own.a."
}

func sendTwice(ch accts) {
	a := &acct{}
	ch <- a
	ch <- a // want "sending on ch requires Own.a."
}

func loseCarry(ch accts) chan *acct {
	return ch // want "would lose track of what the channel carries"
}

func unsafeRecv(ch accts) {
	a := <-ch
	a.bal = 1
	b, _ := <-ch
	b.bal = 1 // want "writing b.bal needs Own.b."
}

type bank struct {
	//pact:guards Own(a)
	mu sync.RWMutex
	//pact:const
	a *acct
}

func (b *bank) noLock() int {
	return b.a.bal // want "needs read Own.b.a."
}

func (b *bank) noUnlock() {
	b.mu.Lock()
	b.a.bal++ // want "Locked.b.mu. is still held if b.a being nil panics"
} // want "Locked.b.mu. is still held at this return"

func (b *bank) writeUnderRead() {
	b.mu.RLock()
	defer b.mu.RUnlock()
	b.a.bal++ // want "writing b.a.bal needs Own.b.a."
}

func (b *bank) doubleLock() {
	b.mu.Lock()
	defer b.mu.Unlock()
	b.mu.Lock() // want "Locked.b.mu. is already held" "Own.b.a. is already held"
}

func (b *bank) afterUnlock() {
	b.mu.Lock()
	b.mu.Unlock()
	_ = b.a.bal // want "needs read Own.b.a."
}

func build() (*bank, *acct) {
	a := &acct{}
	b := &bank{a: a}
	a.bal = 1 // want "writing a.bal needs Own.a."
	return b, a
}

func twoLocks() (*bank, *bank) {
	a := &acct{}
	b := &bank{a: a}
	c := &bank{a: a} // want "puts something inside mu, which needs Own.*, which isn't established"
	return b, c
}

func (b *bank) leakMutex() *sync.RWMutex {
	return &b.mu // want "would hide who uses"
}

//pact:fn f nopanic
func quiet(f func()) {}

func risky() { panic("boom") }

type hs struct{ cb func() }

func callers(h hs, f func(), a []int, i int) {
	quiet(risky)               // want "isn't known to be nopanic"
	quiet(h.cb)                // want "unknown function"
	quiet(f)                   // want "say so with //pact:fn f"
	quiet(nil)                 // want "unknown function"
	quiet(func() { a[i] = 0 }) // want "nopanic, but indexing"
	g := ack                   // want "can't be used as a plain function value"
	g(1)
}

type syncer interface {
	//pact:requires Synced(n)
	Ack(n int)
	Free(n int)
}
type impl struct{}

func (impl) Ack(n int) {}

//pact:requires Synced(n)
func (impl) Free(n int) {}

var _ syncer = impl{} // want "method Free requires Synced.arg0., which isn't promised"

//pact:strict
type careful struct{}

func (careful) Forgot() {} // want "Forgot has no contract"

//pact:requires Nope(n) // want "unknown token Nope"
func typo(n int) {}

//pact:requires Synced(s) // want "has type string"
func wrongType(s string) {}

//pact:requires Synced(m.n) // want "field n can change"
func mutable(m *struct{ n int }) {}

func stray() {
	fmt.Println()
	//pact:frobnicate x // want "unknown directive"
}

//pact:wat // want "misplaced"
var wat = 1

func recovered() (tx *db.Tx) {
	defer func() { recover() }()
	tx, err := db.Begin()
	if err != nil {
		return nil
	}
	fmt.Println() // want "still held"
	tx.Commit()
	return nil
}

func condDefer(ok bool) {
	tx, err := db.Begin()
	if err != nil {
		return
	}
	if ok {
		defer tx.Rollback()
	}
} // want "still held"

func copyBank(b *bank) {
	if b == nil {
		return
	}
	c := *b // want "would copy its field mu"
	_ = c.a
}

// Found by fuzzing: after the merge, z may or may not still be x.
func maybeAliased(ok bool) {
	x, err := db.Begin()
	if err != nil {
		return
	}
	defer x.Rollback() // want "x.Rollback requires" "still held when ok == true if x.Rollback panics"
	z := x
	if ok {
		z, err = db.Begin()
		if err != nil {
			return
		}
	}
	z.Commit() // want "still held when ok == true"
	x.Commit() // want "x.Commit requires db.Open.x."
}

//pact:assume nopanic
func flip() bool { return true }

// Found by fuzzing: the two defers cover both inner branches, but not a.
func defersMissOnePath(a bool) {
	tx, err := db.Begin()
	if err != nil {
		return
	}
	if a {
		if flip() {
			defer tx.Rollback()
		} else {
			defer tx.Rollback()
		}
	}
} // want "db.Open.tx. is still held on some paths"
