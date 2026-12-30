# Response: Pact Cleanup as Go Events and Token Rules

Date: 2026-12-30  
In response to: `2026-12-30-pact-cleanup.md`  
Repo state: `~/src/pact` (`main` at `a7d7642`), `~/src/qp` (`73fd2b9`)  
Scratch: `/tmp/opencode/pact-audit.5ZbGfP` (`S` below). It is under `/tmp`; copy what should be kept.

The directive cleanup (38 → 30) is fine to do with the corrections in section 8, but the directive list is not where the checker has been wrong. This proposes a different cleanup: split the checker so that one part turns Go into a sequence of events and knows nothing about tokens, and the other part checks tokens over events and never sees Go syntax. Each rule is then written once, against an event, and each part can be tested without the other.

Nothing here is implemented. Claims marked **observed** were run at `a7d7642`, most of them with a 900-line spike in `S/events` (`README.md` there has the commands). Everything else is source reading or an estimate, and says so.

---

## 1. What the case studies say

**Where the code is (source reading).** `check/` has 23,572 non-test lines. `state.go` and `logic.go` (1,982 lines: tokens, comparisons, joins) have no `case *ast.X`. `contract.go` (2,131 lines) parses directive text. The other 19,459 lines hold 348 `case *ast.X` branches and 36 `ast.Inspect` walks. `*ast.SelectorExpr` is matched in 33 places, `*ast.CallExpr` in 26, `*ast.AssignStmt` in 21.

**Where the rules are applied (source reading).** A rule runs wherever someone remembered that a syntactic form needs it. `checkTetherEscape` has 21 call sites, `checkTetherAccess` 30, `refines` 14, `mayPanic` 41. `docs/reference.md:921` lists eleven ways a zero value of `T` can appear, because `on new requires` has to be hooked into each. The never-inference note (`2026-12-29-pact-never-inference-and-directives.md`, "Call-site wiring") lists six groups of sites for one property.

**Where the holes were (observed, four audits).** About 30 items. One was at the edge of token bookkeeping (a `must` handed to a call that never starts). Each of the others was one Go operation that can be written several ways, with the rule attached to some of the ways. Section 5 lists them.

**What users write (observed, qp).** 382 directive lines. 294 of them are `requires`, `provides`, `borrows`, `pure`, `const`, `invariant`, `rule` or `fact`. 143 of 245 contract lines mention no token. There is no `turn`, `where`, `guards`, `owned`, `abstract` or `assert`.

The token logic is small and has held. The Go modelling is large, is mixed in with the rules, and is where the audits found both the holes and the false positives. A smaller directive list changes neither.

## 2. What pact proves

Three things, by three mechanisms. (A fourth, linear arithmetic, serves `nopanic` and invariants.)

1. **You hold what you use.** Facts and tokens, taken and given along each path. This is `state.go`, `logic.go` and the `take`/`give` half of `flow.go`.
2. **The name you use is the only name.** `Own(n.st)` means nothing if other code reaches that memory. This is `const`, `confined`, `never`, the lock rules, the append and overwrite rules.
3. **The function that runs has the contract you read.** Interfaces, function values, method values, generics, assertions.

Most directives are about 1. Guarantees 2 and 3 are properties of what the Go code does, and that is the part to pull out.

## 3. Design

### 3.1 Three parts

```
directives      ─►  rules    predicates, contracts, type rules, covered memory (tables)
Go package      ─►  events   what each function does, in order
events × rules  ─►  diagnostics, and summaries exported as facts
```

| Part | Today | May use | Must not know |
|---|---|---|---|
| `rules` | `contract.go`, `collect`, `readSide`, the prelude | `go/ast` for declarations and comments, `go/types` | function bodies |
| `lower` | new | `go/ssa`, positions | tokens, contracts. It knows where a body directive sits and which variables are in scope there, not what it means |
| `check` | `state.go`, `logic.go`, and the rule half of everything else | events, `rules`, `go/types` | `go/ast`, `go/ssa` |

A test on import lists enforces the last column. The renames in the cleanup doc live entirely in `rules`.

What each side owes the other:

- **`lower` is faithful.** Every operation that allocates, makes a pointer, reads or writes memory, changes a static type, calls, or leaves the function is an event. Events are in Go's evaluation order. Each value is assigned once and has a `go/types` type. An instruction `lower` doesn't know is an error, not a skip. Nothing in this statement mentions pact, so it can be tested against Go alone.
- **`check` is sound over events.** If it reports nothing, then on every path through the events the promises in `docs/promises.md` hold. Nothing in this statement mentions Go syntax, so it can be tested with event sequences written by hand or generated.

### 3.2 Events

An event has a kind, a result value, operands, a position and the source text it came from (text only, for messages). Every operand has a **role**: address, base, index, key, value, callee, receiver, argument *i*, binding *i*, channel, result *i*. Rules are keyed by event and role. An event does not record how the operation was spelled.

| Event | From go/ssa | Notes |
|---|---|---|
| `alloc` | `Alloc`, `MakeSlice`, `MakeMap`, `MakeChan` | variables, results, `new`, literals, varargs. Zero-filled |
| `addr` | `FieldAddr`, `IndexAddr`, `Slice`, `SliceToArrayPointer`; a variable's `Alloc` used as a value | a pointer into existing memory |
| `load` | `UnOp *`, `Lookup` | flag: whole struct or array |
| `store` | `Store`, `MapUpdate` | flags: whole value, map (with key) |
| `box` | `MakeInterface`, `ChangeInterface`, `ChangeType` from a type parameter | a value gets an interface type |
| `assert` | `TypeAssert` | |
| `convert` | `ChangeType`, `Convert`, `MultiConvert` | name change, representation, `unsafe` |
| `closure` | `MakeClosure`; a function used as a value | literal, method value, method expression, generic instance, plain function |
| `call` | `Call`, `Go`, `Defer` | callee is static, a function value, an interface method or a builtin. The receiver is argument 0. Variadic arguments are already a slice |
| `rundefers` | `RunDefers` | deferred calls run here, last first |
| `send`, `recv`, `select` | `Send`, `UnOp <-`, `Select` | |
| `range`, `next` | `Range`, `Next` | maps and strings. A slice `range` is an index loop |
| values | `BinOp`, `UnOp`, `Phi`, `Extract`, `Field`, `Index` | comparisons and terms |
| block ends | `If`, `Jump`, `Return`, `Panic` | |
| `ghost` | body directives | `assert`, `assume`, `use`, `turn`, `fold`, `unfold`, loop `invariant`, `assume nopanic` spans; placed by position |

**Observed.** go/ssa v0.54.0 has 37 instruction kinds. The spike maps every one. Over `std` (478 packages, 31,429 functions) it classifies all 3,768,367 instructions; 1,326,955 are source anchors and 85,846 are the builder's own bookkeeping. qp, pact itself, pact's `testdata` and the 141 probe packages also leave nothing unclassified.

### 3.3 Rules over events

**Take and give.** A contract is three slots: before the call, after return, after panic. `requires`, `provides`, `borrows`, `always`, `clears`, `nopanic`, `noreturn` and `goexit` fill them. They apply at `call`, and at `return`/`panic` for the function being checked. `assert`, `turn`, `fold`, `unfold` are checked take-and-give at a `ghost` event; `assume` and `use` are the unchecked ones. Type rules apply at these events:

| Rule | Event |
|---|---|
| `on new` | an `alloc` of a `T`, at its first use as a whole (after its literal's stores); and each event that can yield a zero `T`, such as a `load` of a missing map key, a `recv` on a closed channel, a failed comma-ok `assert`, a `call clear` |
| `on read`, `on write` | `load`, `store` whose address is inside a `T` |
| `on copy` | `load` of a whole `T` from memory that isn't a literal's temporary; `assert` to `T` |
| `on addr` | `addr` of or into a `T` |
| `on send`, `recv`, `close` | `send`, `recv`, `call close` |
| `invariant` | given at `load`; checked at `store`, at `alloc` (the zero value) and at `convert` |
| `const` | a `store` into the field is allowed only as part of its literal |

**Tether (one rule; today only `confined` has it).** Memory with `on read`/`on write` rules is covered by their token. That includes fields and array elements held by value, and what a `confined` field points to. A pointer made by `addr` into covered memory, or loaded from a `confined` field, is tethered to the token.

| Where a tethered value appears | Rule |
|---|---|
| address of a `load` or `store` | needs the token, read or write |
| value or key of a `store`, value of a `send` or `panic` | rejected, unless the target is the same covered memory or an object allocated here that stays here |
| result of a `return` | rejected, unless the contract says `confined r to T` |
| argument or receiver of a `call` | the callee's summary for that parameter must say it isn't kept (and isn't written, under read access) |
| any operand of `call go` | rejected |
| any operand of `call defer` | checked when `rundefers` reaches it |
| binding of a `closure`; operand of `box`, `convert`, `addr`, `phi`, `extract` | the result is tethered too |
| the token is given up (`requires`, `clears`, `Unlock`) | the tether ends, and a later use is an error |

Today this table exists for confined pointers and is applied at 51 call sites. Fields held by value get a blanket ban on `&x.f`, nothing for the address a method call takes, and a separate read-only special case.

**Refinement (one rule; today five entry points).** When a value's static type changes, nothing that was promised about it may be lost.

| Event | Must hold |
|---|---|
| `box` of `T` as `I` | the contracts of `T`'s methods are implied by `I`'s. `T` is recorded as having reached an interface |
| `assert` to `I` | no recorded or visible type has a method with that name and signature whose contract `I`'s doesn't imply |
| `closure` of a method value, method expression or named function | its contract is empty, or the place it goes carries it (`fn`). For a method value or method expression, the contract is the method's plus whatever the path to the receiver needs |
| `call` of a generic instance | replay the generic body's summarized events with the type arguments |
| `convert` between named types | the target type has every rule the source type has |

**Kinds (static, on the tables).** A holder can't be easier to drop than what it holds. Today this is stated separately for `=` definitions, `where` and `carries`, and misses a direction: a `must` defined only by permits is discharged by `unfold` with no audit entry (**observed**, `S/m/v90` `u08`, `u10`).

**Panics.** Each event kind has a fixed list of ways to panic. `nopanic` asks the comparison logic about each. Today this is the 41 `mayPanic` sites.

**Coverage (source reading).** `check/` has 205 distinct message formats (`S/events/messages.txt`). I read them all. Each belongs to take and give, to one of the tables above, to the panic list, or to directive validation in `rules`.

### 3.4 Summaries

A summary is a fold over a function's events with no path state. It is exported as a fact, as today.

- per parameter: kept (stored, sent, captured by something kept), returned, given to a goroutine, written through, copied
- per type parameter: which events touch a `T` (zero value, whole store, copy, `addr`, `box`, `assert`)
- per function: may panic, exits, recovers, result is fresh
- per package: types that reach an interface

The cleanup doc's three rules for these stay: infer when checkable, annotate to pin, `assume` to opt out.

One summary has to change. Today's `never store` is deep: `x.b = append(x.b, p...)` counts as storing `x` (**observed**, `S/m/v88`), so `noescape` is inferred for 3,688 of 10,096 std pointer-receiver methods and not for `(*bytes.Buffer).Write`. The tether rule needs the shallow question: does the pointer itself, or a pointer into the same memory, leave?

### 3.5 Example

`return s.mu.hits.Inc` under the lock (`S/repro4/02_recv_pointer_escapes`, accepted today, races when run). Its events, abridged from `events dump`:

```
t12 = load s
t13 = addr t12 .mu
t14 = addr t13 .hits                        pointer into memory covered by Own(s.mu)
t15 = closure (*counter).Inc$bound [t14]    tethered, because its binding is
      store result, t15
      rundefers                             Unlock runs; Own(s.mu) is given up; the tether ends
t16 = load result
      return t16                            tethered value in the result role: reported
```

`defer s.mu.hits.Inc()` registered before `defer s.mu.Unlock()` (`06` there) is the same `addr`, as the receiver of a `call defer`. At `rundefers` the `Unlock` runs first, so the receiver's tether has ended when `Inc` runs.

## 4. Why go/ssa, and what it leaves to do

Use `golang.org/x/tools/go/ssa` in naive form with debug refs, behind `lower`. It is in the module pact already requires.

- **The instruction set is closed.** Go's implicit operations are instructions: the address a pointer-receiver call takes, conversions to interfaces in every assignment form, the variadic slice, evaluation order. Method values and method expressions are functions with bodies, and a call of a promoted method spells out the path through the embedded field.
- **Naive form keeps variables as memory.** A copy between locals is a `load` and a `store`; the address of a local is a value; a body directive can name a local.
- **Debug refs tie each source expression to its value**, so messages can still quote source. Directive placement would use them too (section 9).
- **It follows the language.** A new Go construct arrives as existing instructions or as a new one that `lower` rejects until it is handled.

**Observed.**

- Different spellings give the same events: `s.cur.leak()` and `(*s.cur).leak()`; a conversion to `any` by assignment, two-value assignment and `range`; six ways to store a map key (`=`, `(*p)[k]`, `ms[0][k]`, `op=`, `range`, `select` receive).
- Cost: building naive-form SSA with debug refs for all of `std` takes about 2 CPU-seconds. `go vet -vettool=pactvet std` uses 117 today (measured with a build that differs by one line, so that vet's cache missed).
- Slice `range` becomes an index loop starting at −1. The existing join proves that shape in bounds (`S/m/ev2`, written out by hand, accepted as `nopanic`).

**What it leaves to do.**

- **Literals** arrive as an `alloc` and field stores. `lower` has to mark those stores as construction, by the literal's extent, so that `const` and `on new` keep today's meaning.
- **Panics** are not edges. The per-event list is ours to write.
- **`buildssa`** has a fixed mode (0), so pact needs its own 30 lines of setup.
- **Builder conventions.** Method values and method expressions are recognized by `$bound`/`$thunk` names and the `Synthetic` string, and the builder's own bookkeeping (the defer stack, the jump state of range-over-func loops) has to be dropped. None of that is API. Keep it in `lower` and test it on every x/tools upgrade.
- **Range over a function** becomes a synthesized literal passed to the iterator. That fits "a literal passed to a call"; today's rejection can stay.

**Alternatives.** Lowering from the AST ourselves keeps statements and positions, but it re-implements Go's implicit operations, which is the part that failed in the audits. Using go/ssa only as a test oracle for that would mean maintaining two lowerings. Lifted SSA has fewer instructions, but locals stop being memory. Giving `check` go/ssa instructions directly saves a layer, but then the checker can't be tested without Go source and every builder convention leaks into the rules.

## 5. The case studies again

Rounds are the four audits (`0fffd6d`, `6d67920`, `0ce8742`, `a7d7642`).

| Finding | Spellings that each needed their own code | Event |
|---|---|---|
| Pointer to a field held by value: written under `RLock` (1), kept past the lock (4) | call, method value, `go`, `defer`, array element, element of a confined slice, `(*p).M()`, promoted method | `addr`, then the tether table |
| A described lock used through another name (1–4) | `RLocker`, copy of the pointer, helper, method that returns it, interface method expression, method value, method expression kept as a value | flow of an `addr` of the lock field; `closure` |
| Types that reach an interface (1–4) | `x = v`; two-value return, assignment, call argument and `var`; `range`; comma-ok; through a type parameter; unnamed struct | `box` |
| Map key not seen as a store (3) | `m[k] = v`, `m[k]++`, `m[k] op= v`, `for m[k] = range`, `case m[k] = <-ch` | `store` (map) |
| Whole value overwritten behind `const` fields (1–3) | through a pointer, `append`, `slices.AppendSeq`, a `T` in a generic field or array, a core type, a result that shares its array | `store` (whole), builtin `call`, generic replay |
| Zero value past an invariant (1, 2) | result after `recover`, named result of a literal, `append` capacity, `make` through a type parameter | `alloc`; `addr` (slice) past the length |
| Contract term bound to the wrong argument (1, 2) | variadic call, variadic `go` | `call` |
| `never` through an alias (1, 2) | anything but a plain assignment | roles in one fold |
| Contract lost through a function value (1, 4) | `fn` argument, method expression | `closure` |
| Panics not modelled (1) | method value on a nil interface, `==` on interfaces | the per-event panic list |

**Observed with the spike**, for the items still open at `a7d7642` (`S/want-a7d7642.txt`, 73 lines):

- A 90-line fold over `box` finds every type behind the 14 `conv-list` lines and the 2 cross-package `assert-types` lines, including the generic and unnamed-struct ones.
- A 420-line fold (the shallow escape question of 3.4, with per-function summaries to a fixed point) flags 37 of the 42 `recv-addr` lines and none of the 18 `ok` functions in those packages. `run(s.mu.sub.bump)` stays quiet because `run` only calls its argument. Of the other five, four are `defer` ordering, which needs the token state at `rundefers`, and one is `(*s.mu.cur).leak()`, which lowers to the same events as the form `a7d7642` already reports. Of the other 53 functions accepted today it flags two, both helper methods that return a pointer into their own receiver. That is their summary; it is a report only where the receiver is covered memory. The fold assumes that calls into `sync` keep nothing, where a real one reads the callee's summary.
- Each of the 8 `methodexpr` lines shows a method-expression function used as a value in `events dump`; the direct call form shows a static call. The spike has no rule for them.

Events don't fix any of these. They give each rule one place to be.

## 6. Testing each part

**`lower`, against Go only.**

- Golden output for each row of the event table.
- Same-event tests taken from the audits: each group of spellings in section 5 must lower to the same event with the same operand types. These are a few lines each and need no contracts.
- Corpus: lowering `std`, qp and `testdata` reports nothing unknown, and the stream is well formed (values defined before use, every operand typed, every event inside its function's extent).

**`check`, against events only.**

- A text form for events, so tests are event sequences plus rule tables, with no Go source.
- A reference interpreter that runs an event program with real token counts and real memory. Generate random programs; whatever `check` accepts must not violate a promise on any path explored. This is `TestTheorySound` and `fuzz/run`, one level up.
- The rule tables of 3.3 are data. For each row, one test that fails when the row is deleted. I did this by hand in the last audit: 14 seeded bugs, 13 caught by `go test`.

**End to end**, as now: `TestVet` (709 expected diagnostics), `TestDocs`, `fuzz/`, `go vet std`, and the probe verdicts (`S/baseline-a7d7642.txt`, 2,577 functions).

## 7. Migration

Every phase ends with: `go test ./...`; fuzz with 0 violating accepted; `go vet -vettool=pactvet std` clean; probe verdicts equal to the baseline except lines named in `S/want-a7d7642.txt`.

**Phase 0. Pin behavior.** Move the probe corpus and its verdict file into the repo, so that the gate above runs in `go test`.

**Phase 1. `events` and `lower`.** The event types and text form, the lowering, the import-list test, a `-pact.events` flag that prints a function's events, and the `lower` tests of section 6. No verdict changes. The flag is also a way for a user to see what pact thinks a line does.

**Phase 2. Summaries from events.** `never`, the type-parameter operations, types that reach an interface, fresh results, never-closed channels, and the package-level conversion pass (`conversions`), which has no path state either. Compute both versions for every function in `std`, `testdata` and the probes, and diff. Where the new one promises less, it should be a known hole; where it promises more, justify it. Then switch. This removes `never.go` (1,461 lines), `localHiddenStrict`, `inferZeroTypeParams` and both uses of `satisfy`. `slice.go`'s per-call results are keyed by AST node, so that file moves in phase 3. Expected verdict changes: `conv-list` (14) and `assert-types` (9).

**Phase 3. The path engine on events.** `flow.go`'s driver already walks a block graph (`go/cfg`) to a fixed point with joins; the port replaces what a block contains. `stmt`, `expr.go`, `call.go`, `confined.go` and the body half of `pure.go` become one handler per event kind. Run both engines and compare verdicts per function until they agree, then delete the old one. After that the three tables of 3.3 replace their call sites. Expected verdict changes: `recv-addr` (42) and `methodexpr` (8).

**Phase 4. Directive surface.** The cleanup doc's renames and removals. It touches only `rules`, so it can happen at any point.

Parity comes first. Unifying a rule will change verdicts in both directions (for instance `&x.f` passed to a callee that doesn't keep it becomes acceptable). Each such change gets listed and decided, not folded into the port.

Phase 3 is most of the work: about 12,000 lines touch Go syntax there. That number is a count of today's files, not an estimate of the port.

## 8. On the directive proposal

Keep: `fact` plus `token <kind>`, the removals, `exits`, and the three rules for inferred properties. Checked against `a7d7642` and qp:

- `clears` is documented in the contracts table (`reference.md:292`). Only the summary table lacks it.
- Trust is five things, not two. `-pact.audit` lists `rule`, `assume`, `use`, `distrust` and `on new provides` (`check.go:4514`).
- `owned` isn't mechanical either. It sets a flag that six sites read, and `Own` only type-checks on flagged types (`contract.go:1434`). Define every shorthand in the prelude text, so that "expands mechanically" is true by construction.
- "Unused in qp" also covers `turn`, `where`, `guards`, `owned`, `abstract`, `assert` and `distrust`. All 12 qp rules are `gives`.
- A taxonomy by guarantee (section 2) puts `nopanic` and `exits` with the contract slots, `const`, `confined` and `never` with naming, and `use` and `rule` with trust.

Its open questions:

1. `abstract` is not a kind. It is an affine token whose definition is written per field and folded automatically. Explain the lock as a box: `guards A` says what is in it; `Lock` takes it out and leaves the duty to put it back.
2. `confined` is one concept in both places; the field form leaves out the token. Keep the word. The change that matters is applying the tether rule to all covered memory (3.3).
3. Audit by meaning: giving `Own` for fresh memory is not an assumption, however it is spelled.
4. `const` is also enforced wherever any package overwrites the whole struct. Inferring it for every unassigned field would turn those reports on for every such struct. Infer it only for fields a contract names.
5. `fold` and `unfold` are `turn` along a definition and could go. `clears` is `requires` for a caller that may not hold the token; keep it and document it with `confined`.

## 9. Not known yet

Each of these should be tried before phase 3 is committed to.

- **Placing body directives.** By position, between the events of the statements around them. Loop invariants have to find the loop's head block. I have not tried either.
- **Literals called in place.** Today `inline` decides by syntax. With events it is a `call` whose callee is a `closure` made in the same function. Deferred literals and literals stored in a variable with a contract need the same answer as today.
- **Messages.** Debug refs give the source expression for a value, but some reports will move to another line of a multi-line expression, and `TestVet` matches by line.
- **Generic bodies.** Operations on values of type-parameter type show up with type-parameter operand types. Core types still have to be resolved by `check`.
- **The engine's cost** on naive-form events. Building them is cheap. Walking more and smaller steps than today may not be.
- **x/tools versions.** The spike used v0.54.0. I did not check the API against the v0.48.0 that CockroachDB pins.
- **Sizes.** `lower` is perhaps 1,000 to 1,500 lines and the event package a few hundred. Both are guesses.

## Decisions wanted

1. go/ssa as the model of Go, or a lowering of our own.
2. Pact-owned event types behind `lower`, or go/ssa instructions used directly by `check`.
3. Summaries first (phase 2), which closes two of the four open families without touching the engine.
4. Strict parity through phase 3, with rule changes listed separately.
