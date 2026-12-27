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
