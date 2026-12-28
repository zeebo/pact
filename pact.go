// Package pact holds the one runtime helper that contracts sometimes need.
// Using pact contracts doesn't require importing it.
package pact

import (
	"fmt"
	"os"
	"runtime/debug"
)

// AbortOnPanic calls fn, and kills the process if fn panics or calls
// runtime.Goexit, so control only ever leaves it by returning.
//
//pact:assume nopanic
func AbortOnPanic(fn func()) {
	returned := false
	defer func() {
		if !returned {
			defer os.Exit(2)
			fmt.Fprintf(os.Stderr, "pact: function passed to AbortOnPanic did not return: %v\n%s", recover(), debug.Stack())
		}
	}()
	fn()
	returned = true
}
