// Wscheck is a workspace's own checker, with its contracts built in.
package main

import (
	"github.com/zeebo/pact/check"
	"github.com/zeebo/pact/testdata/contracts"

	"golang.org/x/tools/go/analysis/unitchecker"
)

func main() {
	unitchecker.Main(check.New("github.com/zeebo/pact/testdata/contracts", contracts.Files))
}
