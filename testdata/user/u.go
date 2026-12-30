// Package user adds contracts to somebody else's functions.
package user

import (
	"os"
	"strings"

	"github.com/zeebo/pact/testdata/dep"
)

//pact:fact Mine(f *os.File)

//pact:assume provides Mine(f) if result0 == nil
var _ = (*os.File).Sync

//pact:assume nopanic
var _ = strings.ToUpper

//pact:assume provides dep.Good(count) // want "can only use tokens declared here"
var _ = strings.Repeat

//pact:assume nopanic // want "already promises this"
var _ = dep.Quiet

//pact:assume nopanic // want "has a contract of its own"
var _ = dep.Use

//pact:provides Mine(f) // want "use //pact:assume"
var _ = (*os.File).Chmod

//pact:distrust // want "only the workspace"
var _ = dep.Loud

// Need is satisfied by Sync.
//
//pact:requires Mine(f)
func Need(f *os.File) {}

func both(n int) {
	dep.Lies(n)
	dep.Use(n)
}

//pact:nopanic
func callDepPure(a, b int) int {
	c := dep.NewCounter()
	return dep.PureAdd(a, b) + c.Value()
}

//pact:nopanic
func callDepCounterChecked(c *dep.Counter) int {
	if c == nil {
		return 0
	}
	return c.Value()
}

//pact:nopanic
func badCallDepCounterNil(c *dep.Counter) int {
	return c.Value() // want "nopanic, but c.Value may panic"
}

//pact:nopanic
func callDepWriter(s string, val uint64) []byte {
	var w dep.Writer
	w.WriteDelim(s)
	var buf [9]byte
	_ = buf[:dep.UncondBounded(val)]
	_ = buf[:dep.ExplicitBounded(val)]
	return w.Buf
}

//pact:nopanic
func badCallDepWriterNil(w *dep.Writer, s string) {
	w.WriteDelim(s) // want "nopanic, but w.WriteDelim may panic"
}

func useDepSecret() dep.DepSecret {
	var p *dep.DepSecret
	_ = p
	return dep.NewDepSecret(1)
}

func badDepSecretLit() dep.DepSecret {
	return dep.DepSecret{} // want "making a dep.DepSecret requires"
}

func badDepGenericZero() dep.DepSecret {
	return dep.GenericZero[dep.DepSecret]() // want "making a dep.DepSecret requires"
}

func badDepGenericBoxZero() dep.DepSecret {
	var b dep.GenericBox[dep.DepSecret]
	return b.Zero() // want "making a dep.DepSecret requires"
}

func GetDepStrictTransitive() any { return &dep.DepStrictExported{} }
