// Package good must produce no diagnostics.
package good

import (
	"fmt"
	"log"
	"sync"

	"github.com/zeebo/pact"
	"github.com/zeebo/pact/testdata/db"
)

func idiom() error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	defer tx.Rollback()
	for i := range 3 {
		if err := tx.Exec(fmt.Sprint(i)); err != nil {
			return err
		}
	}
	fmt.Println(tx) // aliases are fine
	return tx.Commit()
}

func deferredClosure() (err error) {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	defer func() {
		if rerr := tx.Rollback(); err == nil {
			err = rerr
		}
	}()
	return tx.Exec("x")
}

func branches(ok bool) error {
	tx, err := db.Begin()
	if err != nil {
		log.Fatal(err)
	}
	if ok {
		return tx.Commit()
	}
	return tx.Rollback()
}

// The same condition twice.
func correlated(ok bool) {
	var tx *db.Tx
	var err error
	if ok {
		tx, err = db.Begin()
		if err != nil {
			return
		}
	}
	if ok {
		tx.Commit()
	}
}

func loop() error {
	for range 3 {
		tx, err := db.Begin()
		if err != nil {
			return err
		}
		if err := tx.Commit(); err != nil {
			return err
		}
	}
	return nil
}

//pact:provides db.Open(tx) if err == nil
func wrap() (tx *db.Tx, err error) { return db.Begin() }

//pact:requires db.Open(tx)
func finish(tx *db.Tx) error { return tx.Commit() }

func alias() {
	tx, err := wrap()
	if err == nil {
		u := tx
		finish(u)
	}
}

//pact:token linear Region()

//pact:nopanic
func swap(a, b *int, s []int) int {
	if a == nil || b == nil {
		return 0
	}
	//pact:assume Region()
	*a, *b = *b, *a
	sum := 0
	for i := range s {
		sum += s[i]
	}
	//pact:use Region()
	return sum
}

//pact:nopanic
//pact:fn f nopanic
func PanicFree(f func()) {
	//pact:assume Region()
	f()
	//pact:use Region()
}

//pact:fn f nopanic
func twice(f func()) {
	PanicFree(f)
	PanicFree(f)
}

//pact:nopanic
func nothing() {}

func callers(s []int) {
	PanicFree(nothing)
	twice(func() {
		if len(s) > 3 {
			s[3] = 1
		}
	})
	PanicFree(func() {
		pact.AbortOnPanic(func() { s[7]++ })
	})
}

//pact:fn f borrows db.Open(tx)
func WithTx(f func(tx *db.Tx) error) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	defer tx.Rollback()
	if err := f(tx); err != nil {
		return err
	}
	return tx.Commit()
}

func useWithTx() error {
	return WithTx(func(tx *db.Tx) error { return tx.Exec("b") })
}

//pact:requires i >= 0 && i < len(s)
//pact:nopanic
func at(s []int, i int) int { return s[i] }

func bounds(s []int, n int) {
	for i := 0; i < len(s); i++ {
		at(s, i)
	}
	for i := range s {
		at(s, i)
	}
	if n >= 0 && n < len(s) {
		at(s, n)
	}
}

// A struct that owns a transaction.
type session struct {
	//pact:const
	tx *db.Tx
}

//pact:token linear Live(s *session) = db.Open(s.tx)

//pact:provides Live(s) && s != nil if err == nil
func newSession() (s *session, err error) {
	tx, err := db.Begin()
	if err != nil {
		return nil, err
	}
	s = &session{tx: tx}
	//pact:fold Live(s)
	return s, nil
}

//pact:requires Live(s) && s != nil
func (s *session) Close() error {
	//pact:unfold Live(s)
	return s.tx.Commit()
}

func sessions() error {
	s, err := newSession()
	if err != nil {
		return err
	}
	return s.Close()
}

//pact:owned
type msg struct {
	//pact:const
	id   int
	body string
}

//pact:on send requires Own(v)
//pact:on recv provides Own(v) if ok
type msgs chan *msg

func produce(ch msgs) {
	m := &msg{id: 1}
	m.body = "hi"
	ch <- m
}

func consume(ch msgs) {
	for m := range ch {
		m.body += "!"
	}
	if m, ok := <-ch; ok {
		m.body = ""
	}
	select {
	case m, ok := <-ch:
		if ok {
			m.body = ""
		}
	default:
	}
}

//pact:fact Frozen(x *msg)
//pact:rule (x *msg) Frozen(x) gives read Own(x)
//pact:rule Own(x) becomes Frozen(x)

func share() {
	m := &msg{id: 2}
	m.body = "x"
	//pact:turn Own(m) into Frozen(m)
	go func() { fmt.Println(m.body) }()
	fmt.Println(m.body, m.id)
}

func hand() {
	m := &msg{}
	go func() {
		//pact:requires Own(m)
		m.body = "mine"
	}()
}

type table struct {
	//pact:guards Own(m)
	mu sync.RWMutex
	//pact:const
	m *msg
}

func (t *table) get() string {
	t.mu.RLock()
	defer t.mu.RUnlock()
	return t.m.body
}

func (t *table) set(s string) {
	t.mu.Lock()
	defer t.mu.Unlock()
	t.m.body = s
}

type store interface {
	//pact:provides db.Open(tx) if err == nil
	Begin() (tx *db.Tx, err error)
}

type impl struct{}

//pact:provides db.Open(tx) if err == nil
func (impl) Begin() (tx *db.Tx, err error) { return db.Begin() }

func viaInterface(s store) error {
	tx, err := s.Begin()
	if err != nil {
		return err
	}
	return tx.Commit()
}

var _ = viaInterface(impl{})

//pact:assume nopanic
func flip() bool { return true }

func eitherWay() {
	tx, err := db.Begin()
	if err != nil {
		return
	}
	if flip() {
		tx.Commit()
	}
	tx.Rollback()
}

func deferOnOnePath() {
	if flip() {
		tx, err := db.Begin()
		if err != nil {
			return
		}
		defer tx.Rollback()
	}
	fmt.Println("work that may panic")
}
