# pact

Contracts for Go, written as comments and checked by an analyzer.

```go
type Log struct{}

//pact:fact Durable(l *Log, n int)

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

//pact:requires Durable(l, n)
func ack(l *Log, n int) {}

func handle(l *Log, n int) error {
	ack(l, n) // error: ack requires Durable(l, n), which isn't established here
	if err := l.Sync(n); err != nil {
		return err
	}
	ack(l, n) // fine
	return nil
}
```

Pact follows every path through each function, including the ones where
something panics. If it can't prove a requirement, it says so.

Use it for rules like these:

- **X must happen before Y.** Sync before you acknowledge.
- **X may happen only once.** One vote per term.
- **X must be cleaned up.** Every transaction is committed or rolled back.
- **Only one goroutine may touch X.** State belongs to whoever holds the lock.

Your code needs no import, and contracts cost nothing at run time.

## Install

    go install github.com/zeebo/pact/cmd/pactvet@latest

Then, in your own module:

    go vet -vettool=$(which pactvet) ./...

Pass `-pact.audit` to list every trusted directive. On Go 1.28 with
`GOEXPERIMENT=vetfiles`, you can also enable
`github.com/zeebo/pact/check.Analyzer` in a `go.vet` file so `go test` runs pact
automatically.

Code without contracts gets no reports, so you can start with one rule and one
package. Keep running the standard `go vet` too.

## Learn

1. [**Guide**](docs/guide.md): start here. It builds up from one rule, with
   examples and what pact says about each.
2. [**Reference**](docs/reference.md): every directive, what it means, and where
   it goes.
3. [**Other people's code**](docs/other-code.md): contracts for the standard
   library and dependencies, and for a whole workspace.
4. [**What pact promises**](docs/promises.md): what is proven, what is trusted,
   and what it can't see.

Complete examples, all checked by the tests:

| File | Shows |
|---|---|
| [`testdata/raft`](testdata/raft/raft.go) | a replicated-log follower: sync before ack, one vote per term, locked state |
| [`testdata/db`](testdata/db/db.go) | a transaction API |
| [`testdata/good`](testdata/good/good.go) | ordinary Go that passes |
| [`testdata/general`](testdata/general/g.go) | custom locks, rules, operations on types |
| [`testdata/bad`](testdata/bad/bad.go), [`testdata/generalbad`](testdata/generalbad/b.go) | mistakes, each with the report it gets |

## Working on pact

`go test ./...` runs everything, including the code in the documentation.

`fuzz/fuzz.sh SEED COUNT` generates functions, runs the ones pact accepts under
random branches and panics, and prints `UNSOUND` if one breaks its contract.

| Where | What |
|---|---|
| `internal/events`, `internal/lower` | lowering `go/ssa` into pact's event IR |
| `check/contract.go`, `check/check.go` | parsing directives, declarations, and what packages export |
| `check/flow.go`, `check/evflow.go`, `check/evops.go`, `check/evcall.go` | following a function's paths on events |
| `check/summaries.go`, `check/shallow.go`, `check/slice.go` | package-level `never`, escape, and slice summaries |
| `check/state.go` | what is known at a point, and how branches merge |
| `check/logic.go` | the solver for comparisons |
| `check/prelude` | ownership, locks and the standard library, written in pact |
