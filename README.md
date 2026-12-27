# pact

Contracts for Go, written as comments and checked by an analyzer. Your code
needs no import and gets no run-time cost.

    //pact:fact Durable(l *Log, n LSN)

    //pact:provides Durable(l, n) if err == nil
    func (l *Log) Sync(n LSN) (err error)

    //pact:requires Durable(l, n)
    func (r *Replica) ack(to NodeID, l *Log, n LSN)

Calling `ack` before `Sync` has succeeded, for that same log and LSN, is an error.

    go install github.com/zeebo/pact/cmd/pactvet@latest
    go vet -vettool=$(which pactvet) ./...
    go vet -vettool=$(which pactvet) -pact.audit ./...   # list what is trusted

Worked examples: `testdata/raft`, `testdata/good`, and `testdata/general`.

## Tokens

Declare a token anywhere at package level. Other packages write `pkg.Name(...)`.

| Declaration | Meaning |
|---|---|
| `//pact:fact Name(x T, ...)` | once true, always true. Copy it freely |
| `//pact:permit Name(x T, ...)` | unique, and used up when required |
| `//pact:must Name(x T, ...)` | a permit that can't be forgotten |
| `//pact:abstract Name(x T, ...)` | stands for something else in each field. See `where` |
| `... = A && B` after a fact, permit or must | stands for A and B. See `fold` |

`read P(x)` is the read-only version of a permit. Whoever holds `P(x)` can lend
it out. A fact must never become false: "I am the leader" is not a fact.

## Contracts

On a function, an interface method, or `var _ = pkg.Func` for code you don't own.

| Line | Caller | Body |
|---|---|---|
| `requires A` | must have A, and gives it up if it is a permit | starts with A |
| `provides A [if cond]` | gets A | must have A when it returns |
| `always A` | gets A even if the call panics | must have A on every exit |
| `borrows A` | must have A, and keeps it | must still have A on every exit |
| `nopanic` | the call never panics | must be proven |
| `never op(p), ...` | `p` is safe from op | op is store, return, go, addr, copy or write |
| `fn f <line>` | the function passed as f must satisfy the line | f may be used this way |
| `free` | nothing | for methods of `strict` types with nothing to say |

`A` is a token, a comparison (`x != nil`, `i < len(s)`), several joined by `&&`,
or, in `requires`, two choices joined by `or`. Unnamed parameters are `arg0`,
..., results `result0`, ..., and an unnamed receiver is `recv`.

`assume` before `provides`, `always`, `borrows`, `nopanic`, `never` or `noreturn`
means believe it, don't prove it. On an interface method, a plain contract is
checked against every implementation, and `assume` believes them all.

## Inside a body

These name any local variable in scope.

| Line | Effect |
|---|---|
| `//pact:assume A` | A holds from here. Trusted |
| `//pact:assert A` | check that A holds. Uses nothing up |
| `//pact:use A` | use up a permit |
| `//pact:turn A into B` | if a rule says A becomes B |
| `//pact:fold N(x)`, `unfold N(x)` | swap N(x) with what it stands for |

A `go func() { ... }()` may start with `//pact:requires A` lines, which move
those permits into the goroutine.

## Types, fields and rules

| Line | On | Meaning |
|---|---|---|
| `const` | a field | only set when the struct is built, so contracts can name it |
| `where T(f) = A` | field f | what the abstract token T means for this field |
| `on new provides A` | a struct type | what `&T{}` and `new(T)` give. The value is `v` |
| `on read borrows A`, `on write borrows A` | a struct type | needed to touch fields through a pointer |
| `on send requires A`, `on recv provides A if ok` | a channel type | the channel is `c`, the value `v` |
| `on copy never`, `on addr never` | a type | no copies, or no `&x` |
| `strict` | a type | every method in its package needs a contract |
| `rule A && B gives C` | package level | C follows from facts A and B |
| `rule A becomes B` | package level | allows `turn A into B` |

Rules are trusted. A rule can make order useful:

    //pact:rule Durable(l, n) && m <= n gives Durable(l, m)

## The prelude

Nothing about ownership or the standard library is built in. It is written in
pact, in `check/prelude/prelude.go.txt`: `Own`, `Frozen`, `Inside`, `Locked`, the
contracts of `sync.Mutex`, and so on. Some shorthands use it:

| Shorthand | For |
|---|---|
| `owned` | `on new provides Own(v)`, `on read borrows read Own(v)`, `on write borrows Own(v)` |
| `guards A` on field mu | `where Inside(mu) = A` |
| `carries A` | `on send requires A`, `on recv provides A if ok` |
| `reads x`, `writes x` | `borrows read Own(x)`, `borrows Own(x)` |
| `freeze x` | `turn Own(x) into Frozen(x)` |
| `noescape p` | `never store(p), return(p), go(p)` |
| `Shared(x)` | `read Own(x)` |

To teach pact about your own lock type, give its methods the contracts that
`sync.Mutex` has in the prelude. Then `guards` works with it.

`Own` covers a struct's fields, **not** what a map, slice or pointer in them
refers to.

## Contracts for code you don't own

    //pact:assume provides Mine(f) if result0 == nil
    var _ = (*os.File).Sync

- What different packages say about a function adds up.
- You may only use tokens your package declares, or general ones like `nopanic`.
  So two packages can't disagree about how a permit is spent.
- If the function's own package gave it a contract, you can't add general claims.
- You see the contracts of the packages you import, and of those they import.

To apply contracts to every package, imported or not, build a checker with them:

    // contracts/contracts.go
    package contracts

    //go:embed *.go
    var Files embed.FS

    // cmd/vet/main.go
    func main() {
        unitchecker.Main(check.New("your.org/mod/contracts", contracts.Files))
    }

These have the last word. They may use any token on any function, and
`//pact:distrust` there rejects what a dependency assumes. See
`testdata/contracts` and `testdata/wscheck`. Any package can name their tokens
as `contracts.Name` without importing them.

## What it doesn't cover

- Whether your facts and protocol are the right ones. Only that code follows them.
- Wrong `assume` lines and rules, `unsafe`, reflection, infinite loops,
  deadlocks, process exit.
- The contents of maps, slices and pointers held in owned structs.
- Values that change behind its back: a variable whose address is taken, or that
  a closure captures and something reassigns, can't be named.
- Interface conversions in packages that can't see the interface's contract.
- Deferred functions that call `recover` in packages that weren't analyzed.

Not supported: `range` over a function while permits are held, and method values
as arguments that must satisfy an `fn` line. Pass a function literal.

`never` doesn't follow order: a variable that ever holds `p` counts as `p`.

Run the standard `go vet` as well.

## Fuzzing

`fuzz/fuzz.sh SEED COUNT` generates functions, runs the ones pact accepts under
random branches and panics, and prints `UNSOUND` if one breaks its contract.
