# Pact Directive Surface Cleanup (Design Proposal)

Pact currently has 38 `//pact:` directives: 37 in `docs/reference.md`, plus `clears` (implemented, undocumented). Primitives, shorthands, and rarely used features sit in one flat namespace, and related concepts use unrelated names.

This proposal restructures pact into a smaller, orthogonal core (24 directives) with an explicit shorthand layer (6 macros), reducing the total from 38 to 30. The goal is a mental model small enough to hold in your head; extra verbosity is acceptable where it removes a primitive. Nothing here is implemented yet.

## Core model and taxonomy

Pact tracks a bag of predicates and linear comparisons along every control-flow path (including panics and defers). The directive surface splits into four categories plus a trust boundary:

1. **Predicates**: permanent truths (`fact`) vs. unique resources (`token` with an explicit kind: `affine`, `linear`, or `abstract`).
2. **Rules and proof steps**: logical relations (`rule`, `where`) and explicit in-body steps (`assert`, `use`, `turn`, `fold`, `unfold`).
3. **Effects / transitions**: how calls and Go operations consume, produce, borrow, or invalidate predicates (`requires`, `provides`, `borrows`, `clears`, `on`, `fn`).
4. **Go-semantics annotations**: checkable properties of Go code and memory (`const`, `pure`, `invariant`, `confined`, `nopanic`, `never`, `exits`).
5. **Trust boundary**: `assume` (disable checking for a property or inject an assertion, recorded by `-pact.audit`) and `distrust` (reject a dependency's assumptions).

### Rules for Go-semantics annotations

Category 4 follows three uniform rules:

1. **Infer when checkable.** If pact can prove a Go-semantics property from source, infer it automatically so callers do not need boilerplate annotations. Pact already infers `nopanic`, `never` / `noescape`, and unexported never-closed channels; unexported `const` fields (and potentially `pure` getters) are the next candidates. Policy annotations (`requires`/`provides`/`borrows`, `invariant`, `owned`/`guarded`, `confined`) remain explicit.
2. **Annotate to pin a contract.** Writing a checkable annotation explicitly turns it into a checked contract, preventing silent far-reaching breakage when an implementation changes.
3. **Uniform `assume` to opt out of checking.** `//pact:assume <prop>` should work uniformly on any checkable annotation (e.g. `//pact:assume const`, `//pact:assume nopanic`, `//pact:assume pure`, `//pact:assume never`), turning off checking while still letting callers rely on the property and surfacing it in `-pact.audit`. In this sense `assume` is the universal dual of checking (matching `assume A` vs. `assert A` in bodies).

## Decisions and rationale

- **Keep English directives rather than moving to a symbolic DSL or Prolog/Datalog engine.** Collapsing transitions into arrow notation (`A -> B`, `=>`, `&A`) does not provide the expressivity of a full programming language, so it does not actually reduce the underlying constructs—it only makes infrequent Go comments harder to read. Similarly, a Datalog/Prolog engine would not remove the Go memory/aliasing bridge (where most complexity lives) and fits poorly with linear consumption across `if`/`for`/`defer`/`panic`.
- **Unify predicate declarations as `fact` + `token <kind>`.** Replace `permit` / `must` / `abstract` with `token affine` / `token linear` / `token abstract`. All three resource kinds now read as one family rather than unrelated verbs/adjectives (`must` in particular read like an assertion rather than a declaration).
- **Drop `strict` and `free`.** Unused in practice; `free` exists solely to exempt methods from `strict`.
- **Drop `carries`.** Unused 2-line shorthand for `on send requires A` + `on recv provides A if ok`.
- **Drop `always`.** Unused panic-surviving `provides`. If ever needed later, `provides always A` avoids a top-level directive.
- **Drop `freeze` and prelude `Frozen`; keep `turn` + `becomes`.** Freezing `Own` into `Frozen` is unused and does not need a dedicated directive or prelude token. `turn` remains useful as a checked `use` + `assume` for controlled state transitions declared by `rule A becomes B`.
- **Merge `noreturn` and `goexit` into `exits process` / `exits goroutine`.** One concept (never returns normally), parameterized by whether defers run.
- **Make `guarded` pure sugar.** Fix `guards` so `guards Own(v)` can name the enclosing struct; today `guarded` does something you cannot write manually with `owned` + `guards`.
- **Document `clears`.** Already implemented for invalidating an affine token (and values tethered to it) without requiring it first; missing from `docs/reference.md`.

## Proposed surface (38 → 30 directives)

### Core (24)

| Category | Directives | Notes |
|---|---|---|
| **1. Predicates (2)** | `fact`, `token` (`affine` / `linear` / `abstract`) | Replaces `permit`, `must`, `abstract`. |
| **2. Rules & proof steps (7)** | `rule` (`gives`, `becomes`), `where`, `assert`, `use`, `turn`, `fold`, `unfold` | `where` binds an `abstract` token on a struct field. |
| **3. Effects / transitions (6)** | `requires`, `provides`, `borrows`, `clears`, `on`, `fn` | State transitions on functions, callbacks, and Go operations. |
| **4. Go-semantics (7)** | `const`, `pure`, `invariant`, `confined`, `nopanic`, `never`, `exits` (`process` / `goroutine`) | Replaces `noreturn` and `goexit`. Infer where checkable; allow `assume <prop>` uniformly. |
| **5. Trust (2)** | `assume`, `distrust` | Single trust mechanism, audited via `-pact.audit`. |

### Shorthands / macros (6)

Five form the `Own`/locking vocabulary; the sixth is `noescape`. Each expands mechanically to core directives:

| Shorthand | Expands to |
|---|---|
| `owned` | `on new provides Own(v)`, `on read borrows read Own(v)`, `on write borrows Own(v)` |
| `guards A` | `where Inside(mu) = A` *(fixed to allow naming the enclosing struct)* |
| `guarded [field]` | `owned` + `guards Own(v)` on the lock field |
| `reads x, ...` | `borrows read Own(x), ...` |
| `writes x, ...` | `borrows Own(x), ...` |
| `noescape p, ...` | `never store(p), return(p), go(p), ...` |

### Summary of changes

- **Removed (5):** `strict`, `free`, `carries`, `always`, `freeze` (plus prelude `Frozen`).
- **Merged (5 → 2):** `permit` / `must` / `abstract` → `token`; `noreturn` / `goexit` → `exits`.
- **Fixed / regularized:** `guards` can name the enclosing struct; `clears` documented; `assume` extended uniformly to Go-semantics annotations (e.g. `assume const`); infer additional checkable Go-semantics properties (e.g. unexported `const`).

## Open questions for feedback

1. **`token abstract` (`Inside`) + `where`.** This is the hardest part of the model to intuit. Unlike `affine` and `linear`, `abstract` is not a third runtime lifecycle—it is field-level parameterization so one `sync.Mutex` contract can stand for different tokens per struct. Is there a clearer concept or syntax for this, or a way to avoid a third `token` kind?
2. **`confined` overloading.** `confined` currently serves two distinct roles: on a struct field (tether map/slice/pointer backing storage to the struct's guard) and on a function (`confined [read] r to Tok(...)` to tether a returned view to a caller-held token). The function form is non-obvious under the same name—should it be split out (e.g. `tether`)?
3. **`-pact.audit` on `owned` / `guarded`.** Explicit `on new provides` appears in `-pact.audit`, whereas `owned` and `guarded` (which expand to `on new provides Own(v)`) currently do not, on the grounds that `&T{}` always allocates fresh memory. Should they stay excluded or be audited uniformly?
4. **Scope of Go-semantics inference and `assume`.** Should unexported `const` (and `pure`) be inferred automatically, or does implicit `const` hurt readability when fields appear in contracts? Any downsides to allowing `//pact:assume <prop>` on every Go-semantics annotation (`const`, `pure`, `invariant`, `confined`)?
5. **Can the core shrink further?** In particular: are all five body proof verbs (`assert`, `use`, `turn`, `fold`, `unfold`) pulling their weight, and does `clears` need to be a top-level contract verb?
