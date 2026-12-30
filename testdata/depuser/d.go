// Package depuser combines two packages that both describe os.File.Sync.
package depuser

import (
	"os"

	"github.com/zeebo/pact/testdata/user"
)

//pact:fact Theirs(f *os.File)

// This adds to what package user says. It doesn't clash with it.
//
//pact:assume provides Theirs(f) if result0 == nil
var _ = (*os.File).Sync

//pact:requires Theirs(f)
func need(f *os.File) {}

func F(f *os.File) {
	if f.Sync() == nil {
		need(f)
		user.Need(f)
	}
	user.Need(nil) // want "requires user.Mine"
}

type transitiveAcker interface{ DepAck(n int) }

func badTransitiveAssert() {
	if a, ok := user.GetDepStrictTransitive().(transitiveAcker); ok { // want "asserting any to transitiveAcker could reach"
		a.DepAck(1)
	}
}
