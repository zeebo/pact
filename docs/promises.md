# What pact promises

If pact reports nothing, and everything it was told to assume is true, then on
every path through the functions it checked:

- every `requires` was met when the call was made
- no permit was used twice
- no `must` was forgotten, even if something panicked
- every `provides`, `always`, `borrows`, `nopanic` and `never` was kept

Pact never guesses. If it can't prove something, it reports it, even if the code
is right.

## What it trusts

- Every `assume`, `use`, `rule`, `distrust`, and `on new provides`. List them
  with `go vet -vettool=$(which pactvet) -pact.audit ./...`.
- The [prelude](../check/prelude/prelude.go.txt).

Pact also can't tell whether your tokens describe the right thing. It checks that
the code follows your protocol, not that the protocol is correct.

## What it can't see

- **Memory behind owned structs.** `Own(x)` covers the fields of `x`, but not the
  contents of maps, slices and pointers in them.
- **`unsafe`, reflection and assembly.**
- **Infinite loops and deadlocks.** Code after them never runs, so nothing is
  promised about it.
- **The process ending.** `os.Exit` skips everything, including deferred calls.
- **Packages it doesn't check.** That includes conversions to an interface in a
  package that can't see the interface's contract, and calls into unchecked
  packages that invoke contracted methods indirectly (for example `fmt.Sprint(x)`
  calling a `String` method that requires `reads x`, even though calling
  `x.String()` directly is reported).
- **`recover` in unchecked code.** If a deferred function from a package that
  wasn't analyzed recovers from a panic, pact doesn't know.
- **Messages.** Data that arrives from the network proves nothing. Put an `assume`
  where you decode it.
- **Crashes.** Permits don't survive a restart. Code that recovers from disk has
  to `assume` them again, and get it right.

## What it rejects needlessly

- `range` over a function, while permits are held.
- Method values, as arguments that must satisfy an `fn` line. Use a function
  literal.
- Arithmetic beyond adding a constant. Pact knows that `i < len(s)`, but not much
  about `i*2`.
- Two branches that differ for a reason pact can't express. It does understand
  repeating the same `if ok`.
- Very complicated functions. Pact says so and gives up on them.
- `append` to a struct field or parameter slice whose element type has a `const`
  field (because another slice may share its backing array), and whole-struct
  element writes into a freshly allocated slice. Use a local slice built in
  place, `slices.Clip`, or a full slice expression `s[:len(s):len(s)]`.
- Passing a pointer lock field to a helper function, calling an interface method
  expression on it, or calling a helper method on a lock field that neither names
  its abstract tokens nor is read-only and non-escaping.
- Calling a pointer-receiver method on a by-value field under read-only access
  (`RLock`, `reads`, `Frozen`) when `noescape` and `never write` can't be
  inferred from Go source (such as interface or bodyless methods) and aren't
  promised explicitly.

## How it has been tested

- Hand-written examples, right and wrong, each with the reports it should get.
- The code in this documentation.
- Fuzzing. Random functions are generated and checked, and the accepted ones are
  run with random branches and panics. This covers permits, facts, loop and
  conditional `defer`, `recover`, `select`, closures and local closure contracts,
  narrow-integer and slice bounds, ownership, promoted methods, method
  expressions, locks, channels, `never`, `pure`, `invariant` (structs, slices,
  maps, local variables, and loops), `rule`, and stdlib `slices`/`maps` calls.
  It doesn't cover abstract tokens other than locks, or contracts across
  packages.
