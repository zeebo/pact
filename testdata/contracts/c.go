// Package contracts is a workspace's own contracts. The test builds a checker
// with it, so it applies to packages that never import it.
package contracts

import (
	"embed"
	"os"

	"github.com/zeebo/pact/testdata/dep"
)

//go:embed *.go
var Files embed.FS

//pact:token linear Unclosed(f *os.File)

//pact:assume provides Unclosed(result0) if result1 == nil
var _ = os.Open

//pact:requires Unclosed(f)
var _ = (*os.File).Close

//pact:distrust
var _ = dep.Lies
