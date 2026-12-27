// Pactvet checks pact contracts under go vet:
//
//	go vet -vettool=$(which pactvet) ./...
package main

import (
	"github.com/zeebo/pact/check"

	"golang.org/x/tools/go/analysis/unitchecker"
)

func main() { unitchecker.Main(check.Analyzer) }
