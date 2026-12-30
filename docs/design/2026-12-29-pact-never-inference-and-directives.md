# Pact findings from `qp` migration (`6d67920`)

## 1. Inferring `never` / `noescape` from Go bodies

### Trigger
In `qp/replica/key_state.go:90-95`:

```go
//pact:reads ks
//pact:requires Loaded(ks)
//pact:provides qp.ValidDecision(obs.Decided.Get()) if obs.Decided.IsSome()
func (ks *keyState) observation() (obs qp.Observation) {
	return ks.state.observation() // error: writing ks.state needs Own(ks)
}
```

`ks.state` is a value field of type `protocolState`, and `(*protocolState).observation()` (`replica/key_state.go:269`) has a pointer receiver that only reads `ps` and does not let `ps` escape.

Under pact `6d67920` (following `eaf0064`), `check/call.go:87` and `check/expr.go:2443` treat an implicit-address pointer-receiver method call on a value field as a write unless the method's contract explicitly has both `noescape` and `never write` on the receiver (`param -1`). The same manual-annotation requirement shows up on `confined` field helpers (`check/confined.go:395,413`) and non-escaping local `&x` calls (`check/flow.go:320-321`).

### Requested behavior
Infer pure-Go `never` properties (`store`, `return`, `go`, `write`, `addr`, `copy`, and therefore `noescape` = `store && go && return`) automatically from Go function/method bodies, including across package boundaries via an exported `analysis.Fact` (matching `noPanicFact`).

- Do **not** infer `requires` / `provides` (state/contract predicates stay explicit).
- Explicit `//pact:never` / `//pact:noescape` annotations remain checked promises (and remain required on interface methods, `//pact:fn` parameters, and bodyless functions).
- Implicit cross-package API contracts for inferred `never` / `noescape` are accepted.

### Design notes from prototyping against `6d67920`

1. **Object fact & representation (`check/check.go`)**:
   - Add `neverFact` to `FactTypes` in `New`: `type neverFact struct { Ops []uint8 }` indexed by `slot = param + 1` (`0` = receiver, `1+i` = param `i`), with 6 bit flags (`store`, `return`, `go`, `write`, `addr`, `copy`).
   - Mirror `inferredNoPanicInfo` with `inferredNeverInfo(fn *types.Func) (neverFact, bool)` and helpers `funcNever(fn, ct, param, op)` and `funcNoEscape(fn, ct, param)`.
   - Merge inferred `never` clauses into `effectiveContract(fn)` so `refines` (interface satisfaction and `//pact:fn` argument checks) sees inferred properties automatically.

2. **Fixed-point inference (`check/never.go`)**:
   - Run `c.inferNever(decls, needLocalBodies)` before `c.inferNoPanic` / `c.conversions` / body checking.
   - Scope matches `inferNoPanic`: all body-bearing functions when `needLocalBodies`, otherwise exported functions + all methods + transitive intra-package callees. Build call edges from both `*ast.CallExpr` and `*ast.SelectorExpr` (`MethodVal` / `MethodExpr`).
   - Initialize each active parameter/receiver slot to all 6 bits, then iterate a worklist to a fixed point using `neverCheck` in a silent `probe` mode that records violated bits instead of reporting diagnostics.
   - In `neverCheck`:
     - Pass `(i, a, fn, ct)` from `n.args` and query `n.funcNever(fn, ct, ...)` everywhere `ct.never(...)` is checked (in `valDepth`, `enforce` method-value handling, and `passed`).
     - In `probe` mode, do **not** short-circuit `mark` on `n.deny["store"]` for `*ast.SelectorExpr` / `*ast.StarExpr` (`never.go` lines ~520-540): otherwise `*q = p; return x` (where `q := &x`) would fail to taint `x` and falsely infer `never return`.
     - In `probe` mode, do **not** `break`/`return` after the first violated `op` in the `store/go/write/addr` loop for calls and method values — record all violated ops.
     - After `enforce`, if `violated & (neverStore|neverGo) != 0`, also set `neverWrite` (a stored or goroutine-captured reference can be mutated after the call returns).
   - Export `neverFact` for exported functions and methods (`fn.Exported() || fn.Signature().Recv() != nil`) when any slot is non-zero.

3. **Call-site wiring**:
   - `check/call.go:87` (`readOnlyPtr`)
   - `check/expr.go:2443` (`writeRecv`)
   - `check/confined.go:395,413` (`checkConfinedCall`)
   - `check/flow.go:320-321` (`analyze` non-escaping local address)
   - `check/never.go` (`valDepth`, method values, `passed`)
   - `check/check.go` (`effectiveContract`, feeding all `refines` call sites)

4. **Existing tests & docs affected by inference**:
   - `testdata/generalbad/b.go:229,246`: `func keep(f func() byte) {}` and `func unknown(p []byte) {}` have empty bodies, so inference proves `noescape` on them and breaks the negative tests at lines 225, 243, 253. Giving them storing bodies (`kept = f`, `global = p`) keeps those tests testing the intended errors.
   - `docs/reference.md:511`: `func scramble(b []byte) {}` has an empty body, causing `TestDocs` to fail because `scramble` is now inferred `never write(b)`. Changing it to `func scramble(b []byte) { b[0] ^= 0xff }` and noting inference fixes `TestDocs`.
   - Test both intra-package and cross-package (`testdata/dep` -> `testdata/general` / `testdata/generalbad`) inference, including transitive writes, mutual recursion, and store-invalidating-write.

---

## 2. Directive taxonomy & naming review (design pass requested)

Separately from `inferNever`, there is a request to step back and regularize the `//pact:` directive surface (`docs/reference.md`) so categories and names are consistent:

1. **Clear separation of categories**:
   - **Declarations** (introducing vocabulary): `fact`, `permit`, `must`, `abstract`, `rule`
   - **Contracts** (checked function/method properties): `requires`, `provides`, `always`, `borrows`, `clears`, `reads`, `writes`, `nopanic`, `noreturn`, `goexit`, `never`, `noescape`, `fn`, `free`, `pure`
   - **Type/field rules**: `const`, `where`, `guards`, `confined`, `invariant`, `on`, `strict`, `owned`, `guarded`, `carries`
   - **Body steps / escape hatches**: `assume`, `assert`, `use`, `turn`, `freeze`, `fold`, `unfold`
   - **Trust / workspace**: `assume` (clause modifier vs body directive), `distrust`

2. **Specific naming friction flagged**:
   - `must`, `guarded`, and `permit` feel off relative to what they actually mean:
     - `fact` / `permit` / `must` all declare predicates with different linearity/obligation rules (persistent fact vs linear/copyable resource vs must-discharge obligation), but the names don't form an obvious parallel family (and `must` reads like an assertion rather than a predicate declaration).
     - `guarded` vs `guards` vs `owned` vs `confined`: `//pact:guarded` on a struct field with an embedded mutex desugars to both `guards Own(field)` and `owned` (`on new provides Own(v)`), which is convenient in practice (used across `qp`) but overlaps conceptually with `guards` and `owned`.

3. **Audit gap spotted while inspecting `//pact:guarded`**:
   - In `check/check.go:2638-2674`, `applyGuarded` calls `c.installOwnedOps(stKey)` (which installs `on new provides Own(v)` for the guarded anonymous struct) without calling `c.audit(...)`, so `//pact:guarded` currently does not appear in `-pact.audit`. Worth checking whether `//pact:owned` / `//pact:guarded` trust assumptions should be uniformly surfaced or explicitly excluded in `-pact.audit`.
