# Other people's code

You can write contracts for functions you don't own: the standard library, a
dependency, or another team's package.

## One package

Name the function in a `var _` declaration, and put the contract above it. The
compiler checks that the function exists.

```go
//pact:fact Synced(f *os.File)

//pact:assume provides Synced(f) if result0 == nil
var _ = (*os.File).Sync

//pact:requires Synced(f)
func announce(f *os.File) {}

func example(f *os.File) {
	announce(f) // error: requires Synced(f)
	if f.Sync() == nil {
		announce(f)
	}
}
```

- Use the parameter, receiver and result names from the function's declaration.
  Unnamed slots (including `_`) use `arg0`, `result0` and `recv`, plus `err`
  for a unique last `error` result, `ok` for a unique last `bool` result, and
  `ctx` for a unique first `context.Context` parameter.
- Pact can't check a body in another package, so everything except `requires` and
  `fn` needs `assume`.
- For an interface method, write `var _ = io.Writer.Write`. Here `assume` is a
  choice. With it, pact believes every implementation. Without it, pact checks
  each type that your code converts to the interface.

```go
//pact:noescape p
var _ = io.Writer.Write

type recorder struct{ last []byte }

func (r *recorder) Write(p []byte) (int, error) {
	r.last = p
	return len(p), nil
}

func use(r *recorder) io.Writer { // error: *recorder can't be used as io.Writer
	return r
}
```

## Who sees what

A package sees the contracts of the packages it imports, and of the packages those
import, and so on. A package that imports none of them isn't checked against
them. If that's a problem, use [workspace
contracts](#contracts-for-a-whole-workspace).

When several packages describe the same function, these rules keep them from
contradicting each other:

1. **Contracts add up.** The function has all the lines that anyone wrote.
2. **You can only use your own tokens** on a function from another package, plus
   general claims such as `nopanic`. `Own` is allowed for your own types. So only
   one package can decide how a permit is spent.
3. **The function's own package comes first.** If it wrote a contract, others
   can't add general claims. They can still add their own tokens.

## Contracts for a whole workspace

Workspace contracts apply to every package you check, whether or not it imports
them. They have the last word, so the rules above don't limit them.

Put them in a package of their own:

<!-- not checked -->
```go
// contracts/contracts.go
package contracts

import (
	"embed"
	"os"
)

//go:embed *.go
var Files embed.FS

//pact:must Unclosed(f *os.File)

//pact:assume provides Unclosed(result0) if result1 == nil
var _ = os.Open

//pact:requires Unclosed(f)
var _ = (*os.File).Close
```

Pass the directory directly to `pactvet` with `-pact.contracts`:

    go vet -vettool=$(which pactvet) -pact.contracts=contracts ./...

If the directory isn't inside the current module (or you want an explicit import
path), write `-pact.contracts=your.org/mod/contracts=./contracts`.

You can also embed them in a dedicated checker binary (or for `go.vet` below):

<!-- not checked -->
```go
// cmd/vet/main.go
package main

import (
	"github.com/zeebo/pact/check"
	"golang.org/x/tools/go/analysis/unitchecker"

	"your.org/mod/contracts"
)

func main() {
	unitchecker.Main(check.New("your.org/mod/contracts", contracts.Files))
}
```

The first argument is the import path of the contracts package. Run your checker
in place of `pactvet`:

    go build -o /tmp/vet ./cmd/vet
    go vet -vettool=/tmp/vet ./...

Any package can name these tokens as `contracts.Unclosed(f)`, without importing
the package. [`testdata/contracts`](../testdata/contracts/c.go) and
[`testdata/wscheck`](../testdata/wscheck/main.go) are a working example.

**Rejecting a dependency's assumptions.** An `assume` in a dependency is trusted
in your code too. If you don't believe one, reject it in the workspace contracts:

<!-- not checked -->
```go
//pact:distrust
var _ = dep.Func
```

That drops every `assume` other packages wrote on the function. You can then
write your own.

## With `go test`

Go 1.28 has an experiment, `GOEXPERIMENT=vetfiles`, in which `go test` runs
analyzers listed in a `go.vet` file. Put this in a `go.vet` file at the root of
your module:

    enable ./... github.com/zeebo/pact/check.Analyzer

Then record the dependency and run tests with the experiment enabled:

    GOEXPERIMENT=vetfiles go mod tidy
    GOEXPERIMENT=vetfiles go test ./...

`go.vet` doesn't pass flags like `-pact.contracts` and caches analysis results
hermetically. To use workspace contracts with `go.vet`, export an analyzer using
`//go:embed` in your contracts package:

<!-- not checked -->
```go
var Analyzer = check.New("your.org/mod/contracts", Files)
```

and enable `your.org/mod/contracts.Analyzer` in `go.vet` instead.
