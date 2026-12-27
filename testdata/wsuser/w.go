// Package wsuser never imports the workspace contracts, but obeys them. These
// reports only appear with the workspace's own checker.
package wsuser

import (
	"os"

	"github.com/zeebo/pact/testdata/dep"
)

func leak(name string) error {
	f, err := os.Open(name)
	if err != nil {
		return err
	}
	_ = f
	return nil // want "contracts.Unclosed.f. is still held"
}

func fine(name string) error {
	f, err := os.Open(name)
	if err != nil {
		return err
	}
	defer f.Close()
	return nil
}

//pact:requires contracts.Unclosed(f)
func finish(f *os.File) { f.Close() }

func distrusted(n int) {
	dep.Lies(n)
	dep.Use(n) // want "requires dep.Good.n."
}
