# Response: `pact` Changes Implemented for CockroachDB Adoption

Date: 2026-12-29  
In response to: `2026-12-29-pact-crdb.md`  
Repo state: `~/src/pact` (`main` at `faf39ab`)

Priorities 1–3 from Section 3 are implemented, tested, and committed on `main` (`0c98aef`, `028792c`, `2a26dcc`, `faf39ab`). Priority 1.4 (prelude AST caching) and Priority 4 (`//pact:order`) were skipped for now.

---

## 1. What Was Implemented (and Where the Design Diverged)

### Priority 1: `nogo` Scaling (`0c98aef`, plus generic fix in `2a26dcc`)

1. **Export pruning instead of `pass.AllPackageFacts()` (`check/check.go`)**
   - The proposal to switch to `pass.AllPackageFacts()` and export only local declarations does not work under `go/analysis` / `nogo`: `golang.org/x/tools/internal/facts/facts.go:290-292` drops indirect `PackageFact`s on `Encode()` unless their package is referenced in `go/types` export data. Contracts, rules, ops, or tokens from non-directly-imported packages would silently vanish across package boundaries.
   - Instead, `export()` still re-exports transitive facts, but prunes them via `reachableExportPkgs()` to only packages reachable from `pass.Pkg`'s exported API and local contracts/defs/ops/invariants/rules. Unannotated packages with no reachable annotated dependencies emit no `exports` fact.
   - In `2a26dcc`, `reachableExportPkgs()` was updated to walk `u.Origin()` on instantiated generic `*types.Named` and `*types.Alias` types after testing on a real Go 1.27 codebase hit unbounded recursion on generic methods taking/returning instantiated self types.

2. **Per-sub-pass gating of `conversions()` (`check/check.go`)**
   - `conversions()` now checks independently whether `satisfy.Finder` (non-assumed interface contracts or concrete methods with caller demands), generic `Instances` checks, or `assertInterface` checks have work to do. Packages with only prelude contracts skip `satisfy.Finder` completely.

3. **Trimming `inferNoPanic` (`check/check.go`)**
   - Packages with no local directives/contracts restrict `inferNoPanic` candidates to exported functions/methods (and methods on exported types) plus their intra-package callees.
   - Added a straight-line defer-aware AST pre-filter before CFG `probeNoPanic` to discard functions with unrecovered explicit `panic(...)` or calls to functions known not to be `nopanic`.
   - `noPanicFact` is only exported for exported functions/methods (and methods on exported types).
   - Note: `Bounds` are still exported on `noPanicFact`. If Bazel profiling shows unnecessary action cache invalidation when internal helper implementations change inferred bounds, we can gate or coarsen `Bounds` export behind a flag.

4. **Prelude AST caching (Priority 1.4): skipped.**
   - Minor impact under Bazel `nogo` (one package per process).

### Priority 2: CockroachDB Locking Ergonomics (`0c98aef`, `028792c`)

1. **Multi-level promoted `places()` lookup (`0c98aef`, `check/call.go`)**
   - `places()` now emits `placeCand{key, tail}` candidates walking outward from the leaf embedded field up to `sel.X`, and `line()` matches the first candidate with a `defs` entry and strips `tail` from the receiver term.
   - This makes 2-level promotion (`r.mu.Lock()` -> `syncutil.RWMutex` -> `sync.RWMutex`) work under `!race`.
   - Your complementary CRDB recommendation still holds: adding 1-line forwarding `Lock`/`Unlock`/`RLock`/`RUnlock` methods on `syncutil.Mutex`/`RWMutex` under `!race` is still required if callers mix `r.mu.TracedLock(ctx)` with `r.mu.Unlock()` so both calls resolve to the same receiver term.

2. **Anonymous inline struct fields (`028792c`, `check/check.go`, `check/contract.go`, `check/pure.go`, `check/expr.go`, `check/call.go`, `check/flow.go`)**
   - Supported `guarded`, `owned`, `const`, `invariant`, `guards`, and `where` on anonymous inline struct fields (nested arbitrarily).
   - Used `$` rather than `#` for synthetic keys (`pkg.Store$mu`, `pkg.Store$mu$inner`) because `#` is already the separator for `c.ops` (`type#op`) and `@` is used for `c.defs`.
   - Promoted pointer-receiver method bases (e.g. `s.mu.Lock()`) are evaluated with `addrOnly=true` so locking an inline guarded struct does not require read access first.
   - To keep the synthetic key sound, `pact` rejects taking `&s.mu` (outside method calls), copying `s.mu` by value, initializing an annotated anonymous struct field from a non-literal value, and pointer conversions that strip annotated fields.

3. **`//pact:guarded` shorthand + `reads`/`writes` on inline fields (`028792c`)**
   - `//pact:guarded` (or `//pact:guarded field` when a struct has multiple lock fields) works on both named struct types and anonymous inline struct fields.
   - Rather than synthesizing a separate per-struct permit, `//pact:guarded` desugars to `Own(v)` (`on new provides Own(v)`, `on read borrows read Own(v)`, `on write borrows Own(v)`) plus `Inside(lock) = Own(v)` on the lock field (any field whose type has a method mentioning `Inside`).
   - Because it uses `Own`, helpers work directly with `//pact:reads s.mu` and `//pact:writes s.mu` on inline `owned`/`guarded` fields behind a pointer:
     ```go
     type Store struct {
         //pact:guarded
         mu struct {
             syncutil.RWMutex
             count int
         }
     }

     //pact:writes s.mu
     func (s *Store) incLocked() { s.mu.count++ }
     ```

### Priority 3: `//pact:confined` (`2a26dcc`, `check/confined.go`, `check/state.go`, etc.)

Implemented shallow, flow-sensitive, token-tethered confinement in two forms:

1. **Field form: `//pact:confined`** on a map, slice, or pointer field inside any struct with access rules (`//pact:guarded`, `//pact:owned`, or `//pact:on read/write`).
   - Kept opt-in per field (not automatic on all map/slice fields of `//pact:guarded` structs) so structs that intentionally hold shared pointers/slices can adopt `//pact:guarded` without false positives.
   - Reading the field tethers the resulting value (plus sub-slices `s[a:b]`, `append` results, `slices.Clip`/`Grow`/`Delete` results, element/field pointers `&s[i]`/`&p.f`, type conversions, interface boxes/assertions) to the struct's guard token (`Own(s.mu)`).
   - Reads through a tethered value (`m[k]`, `len(m)`, `for range m`, `s[i]`, `for _, v := range s`, `*p`, `p.f`, `string(b)`, value-receiver methods, `copy` src) require read access to the guard token. Writes (`m[k] = v`, `delete`, `clear`, `s[i] = v`, `append(s, ...)`, `copy` dst, `*p = v`, `p.f = v`) require write access.
   - Tethered values cannot escape into globals, other fields, composite literals, channels, goroutines, returns (unless declared with `//pact:confined`), `unsafe.String`, `panic`, method values `p.M`, or calls whose parameter/receiver does not promise `noescape` (and `never write` when only read access is held).
   - Writes into a confined field enforce unaliased ingress: only `nil`, a fresh local allocation (`make`, `new`, `&T{}`, slice/map literal, `[]byte(str)`, `append(nil, ...)`, `maps.Clone`, `slices.Clone`, `slices.Concat`, `slices.Repeat`, `bytes.Clone`, `strings.Split*`/`Fields`, including fresh slices built in a loop), or a value already tethered exclusively to the same field and owner (`s.mu.items = append(s.mu.items, x)`, `s.mu.items = s.mu.items[:0]`) is accepted. Storing a fresh local consumes its freshness and tethers all local aliases of that allocation to the field's guard.
   - Copying a struct containing a confined field by value or converting its pointer to another struct pointer type is rejected.

2. **Return-view form: `//pact:confined [read] result to Token(args)`** on functions and methods (`2a26dcc`, extended to value structs/arrays in `faf39ab`).
   - Accepts any result type that is or contains a map, slice, pointer, interface, or type parameter, directly covering `UnsafeValue()`, `UnsafeRawKey()`, `UnsafeRawMVCCKey()`, `Batch.Repr()`, and value-struct returns (`UnsafeKey() MVCCKey`, `RangeBounds() roachpb.Span`, `RangeKeys() MVCCRangeKeyStack`):
     ```go
     //pact:borrows read IterValid(it)
     //pact:confined read r to IterValid(it)
     func (it *SimpleMVCCIterator) UnsafeKey() (r MVCCKey)
     ```
   - Reading a slice/map/pointer or nested slice-bearing field out of a tethered value struct (e.g. `k.Key`, `sp.Key`, `sp.EndKey`) propagates the tether; reading pure value fields (e.g. `k.Timestamp`) does not, so timestamps can be retained past `it.Next()`.
   - Tethers stay attached across partial field updates (`k.Timestamp = ...`) and addressable pointer-receiver method calls (`rk.Count()`/`rk.Clear()`).
   - `read` views forbid writes even if the caller holds the full token, cannot be upgraded to writable `confined` returns, and lose access as soon as `Next()`/`SeekGE()`/`Close()` clears or consumes `IterValid(it)`. Cloning with `bytes.Clone`/`slices.Clone`/`maps.Clone` (or a `noescape` + `never write` `Clone()` method) produces an untethered copy.
   - Enforced in interface refinement (`refines()`): an implementation cannot return a `confined` result unless the interface method declares a matching (or stricter `read`) `confined` clause.

3. **Stdlib prelude additions (`0c98aef`, `2a26dcc`)**
   - `check/prelude/prelude.go.txt` now covers `maps.Clone`, `maps.Equal`, `maps.Copy`, and `slices` helpers (`Reverse`, `Equal`, `Compare`, `Contains`, `Index`, `IsSorted`, `Sort`, `BinarySearch`).
   - `maps.Clone`, `slices.Clone`, `slices.Concat`, `slices.Repeat`, and `bytes.Clone` are handled as shallow-noescape read-only clones returning fresh values, so `return maps.Clone(r.mu.replicas)` works out of the box under `RLock()`.

### Priority 4: `//pact:order`

Deferred. Not implemented yet; revisit after wiring `pact` into `crdb_nogo` and evaluating Priorities 1–3 on real CockroachDB packages.

---

## 2. Notes for Wiring into `crdb_nogo`

- **`go.mod` / dependencies:** `pact` stays at `go 1.27.5` with `golang.org/x/tools v0.54.0` and no additional external dependencies. Check compatibility against CockroachDB's `golang.org/x/tools v0.48.0` when adding it to Bazel (`satisfy`, `cfg`, `typeutil`, `analysis`).
- **Workspace contracts (`check.New`):** `syncutil.Mutex`/`syncutil.RWMutex` contracts can be declared directly in `pkg/util/syncutil` (once forwarding methods exist under `!race`), and Pebble / gRPC / `os.File` contracts can live in a workspace contracts package passed to `check.New`.
- **Verification on `pact`:** `go test ./...` (including `TestDocs`, `TestVet` at 566 diagnostics, `TestWorkspace`, `TestContractsFlag`, `TestEverythingDocumented`, and cross-package tests for export pruning, anonymous guarded structs, confined fields/views, and instantiated generic methods), `go vet ./...`, `./fuzz/fuzz.sh` (seeds 1 and 42, 200 cases each, 0 violations), and a smoke test on `~/src/qp` all pass.
