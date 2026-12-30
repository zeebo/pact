// Package db is a transaction API that must be used correctly.
package db

import "errors"

//pact:token linear Open(tx *Tx)
//pact:fact Closed(tx *Tx)

type conn struct{ open bool }

func (c *conn) commit() error {
	_ = c.open
	return nil
}

type Tx struct {
	c    *conn
	rows int
}

func dial() (*conn, error) { return &conn{open: true}, nil }

//pact:provides Open(tx) if err == nil
//pact:provides tx != nil if err == nil
func Begin() (tx *Tx, err error) {
	c, err := dial()
	if err != nil {
		return nil, err
	}
	if !c.open {
		return nil, errors.New("closed")
	}
	tx = &Tx{c: c}
	//pact:assume Open(tx)
	return tx, nil
}

//pact:borrows Open(tx)
func (tx *Tx) Exec(q string) error {
	if tx.c.open {
		tx.rows++
	}
	return nil
}

//pact:requires Open(tx)
//pact:provides Closed(tx)
//pact:assume nopanic
func (tx *Tx) Commit() error {
	//pact:use Open(tx)
	//pact:assume Closed(tx)
	return tx.c.commit()
}

//pact:requires Open(tx) or Closed(tx)
//pact:provides Closed(tx)
//pact:assume nopanic
func (tx *Tx) Rollback() error {
	//pact:use Open(tx) or Closed(tx)
	//pact:assume Closed(tx)
	if tx.c.open {
		tx.rows = 0
	}
	return nil
}

func (tx *Tx) String() string { return "tx" }
