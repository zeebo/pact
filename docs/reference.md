# Reference

Every directive is a comment that starts with `//pact:`, with no space after the
slashes. A long directive can be split across adjacent lines in the same comment
group with `//pact:cont ...`, which appends its text to the preceding directive
(and stays hidden from `go doc`). New to pact? Read the [guide](guide.md) first.

- [Summary](#summary)
- [How to write things](#how-to-write-things): tokens, comparisons, names, `read`, `if`, `or`
- [Declarations](#declarations), at package level
- [Contracts](#contracts), on functions and methods
- [Fields](#fields)
- [Types](#types)
- [Inside a body](#inside-a-body)
- [Workspace contracts](#workspace-contracts)
- [Prelude](#prelude)

## Summary

**Built in** means pact itself knows it. **Shorthand** means it stands for other
directives, which you could write yourself. **Prelude** tokens aren't directives.
They are declared in pact, in [`check/prelude`](../check/prelude/prelude.go.txt).

| Directive | Goes on | Kind | In short |
|---|---|---|---|
| [`fact`](#fact) | package | built in | declares something that never becomes false |
| [`token`](#token) | package | built in | declares a unique resource (`affine`, `linear`, or `abstract`) |
| [`rule`](#rule) | package | built in | how tokens follow from each other |
| [`requires`](#requires) | function | built in | the caller needs this |
| [`provides`](#provides) | function | built in | the caller gets this |
| [`borrows`](#borrows) | function | built in | the caller needs this, and keeps it |
| [`clears`](#clears) | function | built in | clears an affine token if held |
| [`nopanic`](#nopanic) | function | built in | can't panic |
| [`exits`](#exits) | function | built in | ends the process or goroutine |
| [`never`](#never) | function | built in | what won't be done to a parameter |
| [`fn`](#fn) | function | built in | a contract for a function parameter |
| [`pure`](#pure) | method | built in | deterministic value getter usable in contracts |
| [`reads`](#reads-writes), [`writes`](#reads-writes) | function | shorthand | needs access to owned data |
| [`noescape`](#noescape) | function | shorthand | doesn't keep a parameter |
| [`const`](#const) | field | built in | never changes |
| [`confined`](#confined) | field, function | built in | ties map/slice/pointer backing storage to a guard token |
| [`where`](#where) | field | built in | what an abstract token means here |
| [`guards`](#guards) | field | shorthand | what a lock protects |
| [`invariant`](#invariant) | field, struct, slice/map type, local var, loop | built in | facts or comparisons that always hold for a field, struct, slice/map elements, local variable, or loop |
| [`on`](#on) | type | built in | what an operation needs or gives |
| [`owned`](#owned) | struct type or anonymous struct field | shorthand | fields need `Own` |
| [`guarded`](#guarded) | struct type or anonymous struct field | shorthand | lock inside struct guards its fields |
| [`assume`](#assume) | body, field, or before a contract | built in | believe this |
| [`assert`](#assert) | body | built in | check this |
| [`use`](#use) | body | built in | use up a token |
| [`turn`](#turn) | body | built in | apply a `becomes` rule |
| [`fold`](#fold-unfold), [`unfold`](#fold-unfold) | body | built in | swap a token with its definition |
| [`distrust`](#distrust) | workspace contract | built in | reject a dependency's assumptions |

## How to write things

**A token** is written like a call: `Durable(l, n)`. From another package it is
`wal.Durable(l, n)`. That package must be imported there, and `import _` is
enough.

**A comparison** uses `==`, `!=`, `<`, `<=`, `>` or `>=`. Ordered comparisons
(`<`, `<=`, `>`, `>=`) work on integers and `string` values; integers may have a
constant added: `m <= n+1`. A boolean can stand alone: `ok`, `!ok`.

**Values** in tokens and comparisons must be things that can't change:

| You can write | Notes |
|---|---|
| a parameter, result or receiver | by its declared name (required if it has one) |
| `arg0`, `arg1`, ..., `result0`, ..., `recv` | if it has no name (or is `_`) |
| `err`, `ok` | an unnamed `error` or `bool` result, if it is the only one of that type and in the last position |
| `ctx` | an unnamed `context.Context` parameter, if it is the only one of that type and in the first position |
| a local variable | only inside a body |
| `x.f` | if `x` is a pointer, `f` must be marked [`const`](#const) |
| `&x` | the address of a variable, only inside a body |
| `len(x)` | for slices, strings and arrays |
| `x.M()` | a zero-argument [`pure`](#pure) method on a non-pointer value `x` |
| constants, `nil`, `true`, `false` | including signed numeric literals such as `-1` |

If a name matches more than one slot in a signature (for example, a parameter
named `err` alongside an unnamed `error` result), pact reports it as ambiguous.

A parameter means its value when the function was called, even if the body
reassigns it.

A variable has one address for as long as it lives. With `var w Writer`, the
calls `w.Close()` and `(&w).Close()` are both on `&w`, and so is `p.Close()`
after `p := &w`. A field held by value has an address too: `&h.w` and
`h.w.Close()` name the same writer. The variables of a `for` or `range` clause
and the parameters of a function literal are new each time around, so their
addresses have no name.

**`&&`** joins several. **`or`** offers two choices, only in `requires` and `use`.

**`if`** adds a condition, only in `provides`. The condition is a comparison, or
several joined by `&&`. What it provides can be a comparison too, as in
`provides x != nil if err == nil`.

**`read P(x)`** is the read-only version of an affine token. Whoever holds `P(x)`, or
only `read P(x)`, can lend out `read P(x)`. Nobody can hold both `P(x)` and
`read P(x)`.

**Comments** can follow after `//`:

```go
//pact:token affine Ticket(n int) // one per seat
```

**Placement.** Contracts belong in the comment directly above the function. Put
a blank line between a declaration and a function that follows it, so it doesn't
look like part of the function's documentation.

## Declarations

These stand on their own, anywhere at package level. Parameters are written like
Go parameters. A parameter of interface type, such as `x any`, accepts anything.

### `fact`

`//pact:fact Name(x T, ...)`

Once true, always true. Requiring it doesn't use it up. Goroutines and closures
created after it became true know it too.

```go
//pact:fact Seen(id int)

//pact:assume provides Seen(id)
func record(id int) {}

//pact:requires Seen(id)
func reply(id int) {}

func handle(id int) {
	record(id)
	reply(id)
	go func() { reply(id) }()
}
```

### `token`

`//pact:token affine Name(x T, ...)`

`//pact:token linear Name(x T, ...)`

`//pact:token abstract Name(x T, ...)`

Declares a unique resource token.

**`affine`** — there is only one, and requiring it uses it up. It can also go
unused.

```go
//pact:token affine Turn(player int)

//pact:requires Turn(player)
func move(player int) {}

//pact:requires Turn(player)
func cheat(player int) {
	move(player)
	move(player) // error: requires Turn(player)
}

//pact:requires Turn(player)
func pass(player int) {}
```

**`linear`** — a unique token that has to be used up on every path out of a
function, including panics, or handed to the caller with `provides`.

```go
//pact:token linear Rented(car string)

//pact:assume provides Rented(car)
func rent(car string) {}

//pact:requires Rented(car)
func giveBack(car string) {
	//pact:use Rented(car)
}

func joyride(car string) {
	rent(car)
} // error: Rented(car) is still held at this return
```

**A definition** can follow a `fact`, `token affine`, or `token linear`, after
`=`. See [`fold`](#fold-unfold). A fact can only stand for facts and
comparisons, and an affine token can't stand for a linear token.

**An `if` condition** can follow a `fact`, `token affine`, or `token linear`
(instead of `=`):

```go
//pact:token linear Reading(r *Reader) if r != nil

type Reader struct {
	buf []byte
	pos int
}

//pact:assume provides Reading(r)
func (r *Reader) Init(buf []byte) {
	*r = Reader{buf: buf}
}

func (r *Reader) Remaining() int { return len(r.buf) - r.pos }

//pact:requires Reading(r)
func (r *Reader) Done() int {
	n := r.Remaining()
	//pact:use Reading(r)
	return n
}
```

The condition may mention facts and comparisons over the parameters, including
guarded clauses `(A if C)` joined by `&&`. Pact checks each clause whenever the
token is minted in Go code (`assume`, `assume provides` on a function with a
body, `on new`, or `turn`), checking `A` under `C` for guarded clauses, and
automatically learns them whenever the token (or a `read` share of it) is held.
Because comparisons are
learned into the path state, they also feed into nil-deref checks and `nopanic`
inference.

**`abstract`** — has no meaning until a field gives it one with
[`where`](#where). It lets one contract, such as that of `Lock`, mean something
different for every lock.

A contract line that mentions an abstract token is skipped for fields that don't
define it. So pact ignores locks that nobody described.

```go
//pact:token abstract Slot(s any)

type Sem struct{}

//pact:assume provides Slot(s)
func (s *Sem) Take() {}

//pact:requires Slot(s)
func (s *Sem) Put() {}

//pact:token affine Tape(d *Drive)

type Drive struct{}

//pact:borrows Tape(d)
func (d *Drive) Rewind() {}

type Library struct {
	//pact:where Slot(sem) = Tape(drive)
	sem Sem
	//pact:const
	drive *Drive
}

func (l *Library) Use() {
	l.drive.Rewind() // error: borrows Tape(l.drive)
	l.sem.Take()
	l.drive.Rewind()
	l.sem.Put()
}
```

### `rule`

`//pact:rule A && B gives C`

`//pact:rule (x T, ...) A && B gives C`

C follows from A and B. A and B are tokens (facts, `affine`, `linear`, or `read`
shares, but not `abstract` tokens) or comparisons. C is a fact, a `read` token,
or a comparison (either over a typed binder whose type is declared in this
package, or starting from a token declared in this package). A `read` share of
an `affine` token also satisfies a premise for the full token. Pact uses the
rule whenever it needs C, and eagerly learns single-token comparison conclusions
whenever the token is held.

```go
//pact:fact Applied(n int)
//pact:rule Applied(n) && m <= n gives Applied(m)

//pact:assume provides Applied(n)
func apply(n int) {}

//pact:requires Applied(n)
func read(n int) {}

func example(n int) {
	apply(n)
	if 5 <= n {
		read(5)
	}
	read(6) // error: requires Applied(6)
}
```

`//pact:rule A becomes B`

One token can be exchanged for another, with [`turn`](#turn). A `fact` can't
become an `affine` or `linear` token, because a fact can be reused.

Without a typed binder list `(x T, ...)`, names in a rule stand for any value.
With one, bound names carry their Go type, allowing pure method calls and field
selections. Rules are trusted, and appear in the audit.

## Contracts

These go above a function, a method, a method in an interface, or `var _ = f`
for [code you don't own](other-code.md).

Pact checks both sides. Callers must meet the contract, and the body must keep
it. With [`assume`](#assume) in front, the body's part is believed.

On an **interface method**, every type converted to the interface must have a
method with a matching contract. With `assume`, pact believes that they all do.

| Directive | The caller | The body |
|---|---|---|
| `requires A` | must have A, and gives up unique tokens | has A at the start |
| `provides A` | gets A | must have A when it returns |
| `borrows A` | must have A, and keeps it | has A at the start, and must still have it on every way out |
| `clears A` | loses affine token A (and `read A`) if held, before `provides` and on panic | nothing required |

### `requires`

`//pact:requires A`, `//pact:requires A or B`, `//pact:requires A if C`

See the table above, and the examples under [Declarations](#declarations).

With `if`, `A` must be facts or comparisons, and `C` is comparisons joined by
`&&`. The caller must establish `A` when `C` can hold, and the body gets `A`
guarded by `C`.

With `or`, either one will do. The body starts with one of them, without knowing
which:

```go
//pact:token linear Raised(flag int)
//pact:fact Lowered(flag int)

//pact:requires Raised(flag) or Lowered(flag)
//pact:provides Lowered(flag)
func lower(flag int) {
	//pact:use Raised(flag) or Lowered(flag)
	//pact:assume Lowered(flag)
}

//pact:requires Raised(flag)
func twice(flag int) {
	lower(flag)
	lower(flag)
}
```

### `provides`

`//pact:provides A`, `//pact:provides A if err == nil`,
`//pact:provides A if ok && err == nil`

If the call panics, it provides nothing.

With a condition (one comparison or several joined by `&&`), the caller must
establish every part of the condition before using A, via `if` or tagged
`switch`:

```go
//pact:fact Valid(s string)

//pact:assume provides Valid(s) if ok && err == nil
func check(s string) (ok bool, err error) { return s != "", nil }

//pact:requires Valid(s)
func store(s string) {}

func example(s string) {
	ok, err := check(s)
	store(s) // error: which holds only if
	switch err {
	case nil:
		if ok {
			store(s)
		}
	}
}
```

### `borrows`

`//pact:borrows A`

The caller has A again afterwards, even if the call panics. The body may lend A
on, but not use it up.

Two borrowed unique tokens in one call must be different ones:

```go
//pact:token affine Account(id int)

//pact:borrows Account(from)
//pact:borrows Account(to)
func transfer(from, to int) {}

//pact:borrows Account(a)
func toSelf(a int) {
	transfer(a, a) // error: borrows Account(a)
}
```

### `clears`

`//pact:clears A`

`A` must be an `affine` token (not a `linear` token, `fact`, `read` token, or
comparison), without `if`, `or`, or result references. Calling the function
removes `A` (and `read A`) from the caller's state if held—both on panic and
before any `provides` clauses take effect—without failing if `A` isn't held.
This models Go's iterator pattern:

```go
//pact:token affine IterReady(it *Iter)

type Iter struct{}

//pact:clears IterReady(it)
//pact:assume provides IterReady(it) if ok
func (it *Iter) Next() (ok bool) { return false }

//pact:borrows read IterReady(it)
func (it *Iter) Key() string { return "" }

func drain(it *Iter) {
	for it.Next() {
		_ = it.Key()
	}
}
```

### `nopanic`

`//pact:nopanic`

The function doesn't panic or call `runtime.Goexit`. Pact proves it, using nil
checks, bounds checks and the function's own `requires` lines. Pact also infers
`nopanic` automatically (including across package boundaries) for any function
with a Go body it can prove won't panic—either unconditionally or whenever
specific pointer/map/interface/function slots are proven non-nil, specific
function-typed slots are passed non-nil `nopanic` functions or literals, and
specific slice/string slots are proven to meet a constant minimum length at the
call site—along with constant integer return bounds and non-nil results when
proven. Writing `//pact:nopanic` turns that into an explicit checked promise
(and is needed on interface methods or `fn` parameters).

```go
//pact:requires p != nil
//pact:nopanic
func bump(p *int) { *p++ }

//pact:nopanic
func bad(p *int) {
	*p++ // error: bad is nopanic, but p being nil may panic
}
```

These count as possible panics unless pact can rule them out: nil pointers and
maps, slice and array bounds, division, negative shifts, type assertions,
comparing interfaces or using unhashable map keys, sending on channels (unless
marked `//pact:on close never` or inferred never-closed as an unexported
channel field/variable) or closing channels, `make` with a variable size not
bounded in `[0, 1<<20]` (or with `len > cap`), `unsafe.String`/`unsafe.Slice`
(unless `len == 0` or backed by `unsafe.SliceData`/`unsafe.StringData` with
`0 <= n <= len`), `go f()` on a nilable function or interface, calling prelude
pointer methods such as `(*sync.Mutex).Lock` on a possibly-nil pointer, and
calls to anything that isn't `nopanic`.

`pact.AbortOnPanic(f)` calls `f` and is always `nopanic`, because it ends the
process if `f` panics.

Inside a function body, `//pact:assume nopanic` can be placed directly above
(or on the same line as) any statement or block (`{ ... }`, `if`, `for`,
`switch`, `select`, assignment, call, `defer`, etc.) to assume that operations
within that statement or block do not panic. Other checks (locks, `linear`
tokens, `confined`, invariants, `requires`) still apply inside the span, and
the assumption is reported by `pact.Audit` (`-audit`).

### `exits`

`//pact:assume exits process`

`//pact:exits goroutine`

`//pact:assume exits goroutine`

Marks a function that never returns normally:

- **`exits process`** ends the process, like `os.Exit`. Nothing after a call to
  it has to be checked. It can't be proven, so it needs `assume`.
- **`exits goroutine`** terminates the current goroutine, like `runtime.Goexit`
  or `testing.TB.Fatal`. Code after a call to it is unreachable on the normal
  path, while defers run (unrecoverably) and held `linear` tokens or borrows are
  still checked for leaks. Without `assume`, pact verifies that the body has no
  reachable normal return.

### `never`

`//pact:never op(p), op(q), ...`

The body won't do these things to a parameter, or to anything that may share
memory with it.

| Operation | Means |
|---|---|
| `store` | put it anywhere that outlives the call: a field, a global, a slice element, a map, a channel |
| `return` | return it |
| `go` | use it in a goroutine |
| `write` | change the memory it refers to |
| `addr` | take an address in it |
| `copy` | copy the parameter itself to another variable or argument |

Passing it to a function needs the same promise from that function.

```go
//pact:never write(b)
func first(b []byte) byte { return b[0] }

//pact:never write(b)
func clearFirst(b []byte) {
	first(b)
	scramble(b) // error: passes it to scramble, which doesn't promise the same
	b[0] = 0    // error: b is never to be written to
}

func scramble(b []byte) { b[0] ^= 0xff }
```

Pact infers `never` properties (and `noescape`) automatically from Go function
bodies, including across packages, so you usually only need to write them on
interface methods, `fn` parameters, or as explicit promises.

`never` doesn't follow the order of statements. A variable that ever holds the
parameter counts as the parameter throughout.

### `noescape`

`//pact:noescape p, q`

Shorthand for `never store(p), return(p), go(p)`. The function doesn't keep `p`
after it returns.

### `reads`, `writes`

`//pact:reads x, y` is shorthand for `borrows read Own(x)`, and so on.

`//pact:writes x` is shorthand for `borrows Own(x)`.

For parameters whose type is [`owned`](#owned). Calling a pointer-receiver method
on a by-value field while holding only read access (`reads` or `RLock`)
requires the method to have [`noescape`](#noescape) and `never write`
on its receiver; pact infers both from Go bodies and checks explicit promises on
interfaces and bodyless methods.

### `fn`

`//pact:fn f <contract line>`

Whatever is passed as the parameter `f` must satisfy the line. In return, the
body may rely on it when it calls `f`.

The line can be `requires`, `provides`, `borrows`, `nopanic`, `reads`, `writes`,
`never` or `noescape`. It can use the names of `f`'s own parameters, and those of
the outer function. Write several `fn` lines for several requirements.

```go
//pact:fn each requires i >= 0 && i < n
//pact:fn each nopanic
func repeat(n int, each func(i int)) {
	for i := range n {
		each(i)
	}
}

func example(s []int) {
	total := 0
	repeat(3, func(i int) { total += i })
	repeat(3, func(i int) { total += s[i] }) // error: indexing s[i] may panic
}
```

The argument can be a function literal, a plain function, or a parameter that has
the same `fn` lines. Method values aren't supported. Wrap them in a literal.

### `pure`

`//pact:pure`

Marks a single-result value-receiver method or package-level function whose
parameters are all value types (no pointers, slices, maps, channels, functions,
interfaces, `unsafe.Pointer`, variadic parameters, or function type parameters)
as a deterministic function of its inputs. Calls to `pure` methods and functions
can appear as values in contracts (`m.Get()`, `r.Contains(k)`, `Between(a, b, c)`)
and as boolean conditions (`m.IsSome()`, `!r.Contains(k)`).

Pact checks that a `pure` body does not dereference pointers, read package
variables, index or slice mutable memory (slices or maps), allocate reference
types, perform channel/concurrency/defer operations, or call non-pure functions.
Calling a `pure` method through a pointer in a contract is rejected; copy the
value first.

Zero-argument `pure` methods are automatically evaluated on zero values so
importers know facts such as `Maybe[T]{}.IsSome() == false`.

```go
type Maybe[T any] struct {
	t  T
	ok bool
}

//pact:pure
func (m Maybe[T]) IsSome() bool { return m.ok }

//pact:pure
//pact:requires m.IsSome()
func (m Maybe[T]) Get() T { return m.t }

//pact:provides m.IsSome()
//pact:provides m.Get() == t
func Some[T any](t T) (m Maybe[T]) { return Maybe[T]{t, true} }

//pact:provides !result0.IsSome()
func None[T any]() Maybe[T] { return Maybe[T]{} }

func example(x int) int {
	m := Some(x)
	_ = None[int]().Get() // error: None[int].IsSome() == true
	return m.Get()
}
```

## Fields

These go above a struct field, or after it on the same line.

### `const`

`//pact:const`

The field is set when the struct is built, and never changes. This lets contracts
mention it, as in `Durable(r.log, n)`. It can be read without `Own`.

```go
type Log struct{}

type Replica struct {
	//pact:const
	log  *Log
	name string
}

//pact:fact Ready(l *Log)

//pact:requires Ready(r.log)
func (r *Replica) Start() {}

func example(r *Replica, l *Log) {
	r.log = l        // error: r.log is const
	*r = Replica{}   // error: would change its const fields
	r.name = "node1"
}
```

Set it in the literal: `&Replica{log: l}`.

Overwriting a whole struct that has a `const` field—via `*r = ...`, `s[i] = ...`,
`copy`, `clear`, or an `append` that may write into spare capacity observed by
another slice—is reported. `append` is accepted when the base is `nil`, a
composite literal, `s[:k:k]`, `s[:cap(s)]`, `slices.Clip(s)`, or an unaliased
fresh local or named-result slice built in place with `x = append(x, ...)`.

Writing `//pact:assume const` lets contracts rely on the field being constant
while skipping write checks in the declaring package (and appears in `-pact.audit`).

### `where`

`//pact:where Token(field) = A`

Says what an [`abstract`](#token) token means for this field. `A` can mention
`v` (a pointer to the enclosing struct), the field, and the struct's other
`const` fields. It can only be `affine` tokens.

Whatever A stands for starts out inside the field, so building the struct uses it
up. It can be something that [`on new`](#on) provides for the struct itself, which
is how a lock guards the other fields of its own struct. The field also counts as
`const`.

To prevent aliasing the lock through another name, pact restricts how a `where`
field can be used:

- Reading or taking the address of a `where` field is only allowed to compare a
  pointer/interface field against `nil` or to call a concrete method directly on
  it (not through an interface method expression).
- A method called on a `where` field must either name one of its abstract tokens
  in its contract, or be non-escaping and read-only (`noescape` and
  `never write` on the receiver).
- A pointer or interface `where` field must be initialized with `nil` or a fresh,
  unshared allocation (such as `new(T)` or `&T{...}`, directly or through an
  unshared local variable).

It works on embedded fields too. Use the type's name: `where Inside(Mutex) = ...`.

### `guards`

`//pact:guards A`

Shorthand, on a field `mu`, for `where Inside(mu) = A`. See
[Locks](guide.md#locks).

### `confined`

On a **struct field**: `//pact:confined`

Marks a map, slice, or pointer field inside a struct with access rules
([`guarded`](#guarded), [`owned`](#owned), or [`on`](#on) `read`/`write`) as
shallowly confined to the struct's guard token:

- Reading the field tethers the returned value (and sub-slices or derived
  pointers) to the struct's guard token.
- Reading through a tethered value requires read access to the guard token;
  writing through it requires write access.
- Releasing or clearing a non-`fact` guard token (for example `Unlock` or
  iterator `Next`) expires existing tethers tied to it, so re-acquiring the
  token later does not revive stale aliases or views.
- A tethered value cannot escape into globals, other fields, channels,
  goroutines, non-inline closures (when the guard is not a `fact`), returns
  (unless declared with `confined` on the function), or calls whose parameter
  does not promise [`noescape`](#noescape) (and `never write` when only read
  access is held). Cloning with `maps.Clone`, `slices.Clone`, or `bytes.Clone`
  produces an untethered copy.
- Writing into a confined field requires `nil`, a fresh local allocation
  (which then becomes tethered to the field's guard), or a value already
  tethered to the same field (such as `s.mu.items = append(s.mu.items, x)`).

On a **function or method**: `//pact:confined [read] result to Token(args)`

Declares that a returned map, slice, pointer, interface, or struct/array
containing one is tethered to `Token(args)` (and read-only if `read` is
present), allowing a function to return a borrowed view without copying.
Reading a map, slice, pointer, or nested slice-bearing field out of a tethered
struct propagates the tether; reading plain scalar/value fields (such as a
timestamp or integer) does not.

```go
type Cache struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		//pact:confined
		items map[string]int
	}
}

func (c *Cache) Put(k string, v int) {
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.mu.items == nil {
		c.mu.items = make(map[string]int)
	}
	c.mu.items[k] = v
}

func (c *Cache) Snapshot() map[string]int {
	c.mu.RLock()
	defer c.mu.RUnlock()
	return maps.Clone(c.mu.items)
}

func (c *Cache) badLeak() map[string]int {
	c.mu.RLock()
	m := c.mu.items
	c.mu.RUnlock()
	_ = m["k"] // error: reading through m needs read Own(c.mu)
	return m   // error: returning m would escape its guard Own(c.mu)
}
```

### `invariant`

`//pact:invariant A`
`//pact:invariant A if C`

States that `A` holds for the field's value whenever it is read, and checks `A`
whenever the field is initialized or assigned. `A` and `C` may mention only the
field's own name (plus constants, fields, `len`, and [`pure`](#pure) methods).
`A` may contain only [`fact`](#fact) tokens and comparisons (never permits or
musts). An invariant may also be placed on the enclosing **struct declaration**
(`//pact:invariant success > 0` above `type S struct { ... }`). If it names one
field, it behaves like an invariant on that field; if it names multiple fields,
every referenced field must be marked [`const`](#const), and the relation is
checked on construction and established whenever the struct is read.

Taking the address of a field with an invariant, mutating a subfield or array
element of it directly, or calling a pointer-receiver method on it is rejected.
If the field's zero value does not satisfy the invariant, zero-constructing the
enclosing struct (such as `var s S`, `new(S)`, `make([]S, n)`, or omitting the
field in a literal) is also rejected.

```go
//pact:fact Valid(n int)

type Box struct {
	//pact:invariant Valid(v) if v > 0
	v int
}

//pact:requires Valid(n)
func setGood(b *Box, n int) {
	b.v = n
}

func setBad(b *Box) {
	b.v = 5 // error: invariant on b.v requires Valid(5)
}

//pact:provides Valid(n) if ok
func get(b *Box) (n int, ok bool) {
	n = b.v
	return n, n > 0
}
```

On a **named slice type** (`type S []T`), `//pact:invariant` states that `A`
holds for every element `v` of the slice. Reading an element (`s[i]` or
`for _, x := range s`) establishes `A`; constructing, appending, assigning, or
copying elements checks `A`. Conversions between `S` and `[]T` (or other slice
types), `&s[i]`, mutating subfields of `s[i]`, pointer-receiver calls on
`s[i]`, and `unsafe.SliceData(s)` are rejected. If the element's zero value
doesn't satisfy the invariant, `make(S, n)` with `n != 0`, `clear(s)`, keyed
literals with omitted elements, and slicing `s[lo:hi]` without proving
`hi <= len(s)` are also rejected (`make(S, 0, cap)` is allowed).

```go
//pact:fact Checked(n int)

//pact:invariant Checked(v)
type CheckedInts []int

//pact:requires Checked(n)
func addChecked(s CheckedInts, n int) CheckedInts {
	return append(s, n)
}

func badSlice(n int) CheckedInts {
	return CheckedInts{n} // error: element invariant on CheckedInts requires Checked(n)
}

//pact:requires len(s) > 0
//pact:provides Checked(result0)
func firstChecked(s CheckedInts) int {
	return s[0]
}
```

On a **named map type** (`type M map[K]V`), `//pact:invariant` states that `A`
holds for every entry's key `k` and value `v`. Two-value lookups (`v, ok := m[k]`
when `ok` is true) and `for k, v := range m` establish `A`; map literals,
`m[k] = v`, `m[k] += v`, and `maps.Copy` check `A`. Conversions between `M` and
`map[K]V` (or other map types) are rejected.

```go
//pact:invariant len(k) > 0 && v > 0
type PosMap map[string]int

func putPos(m PosMap, k string) {
	if len(k) > 0 {
		m[k] = 1
	}
	m[""] = 1 // error: map invariant on m[""] requires 0 < len("")
}

func getPos(m PosMap, k string) int {
	if v, ok := m[k]; ok {
		return 100 / v
	}
	return 0
}
```

On a **struct field** whose type is a slice or map, `//pact:invariant` may also
name `v` (for slice elements) or `k` and `v` (for map entries) together with any
`//pact:const` sibling fields of the enclosing struct (for example,
`//pact:invariant Locked(txn, v)` on `shards []SlotRef`). Element reads and
`range` loops establish the invariant with the enclosing struct's const fields;
initialization, element writes, `append`, and `copy` check it; and aliasing the
collection out to an unguarded slice or map is rejected.

On a **local variable** (`var x T`, `var x = e`, a single-name spec in `var (...)`,
or a single-variable short declaration `x := e`), `//pact:invariant` states that
`A` holds whenever `x` is read and checks `A` on initialization and every
assignment to `x` (including from closures). Taking `&x`, modifying a subfield or
array element of `x` directly, slicing an array in `x`, or calling a
pointer-receiver method on `x` is rejected.

```go
//pact:fact Good(n int)

//pact:requires Good(init)
//pact:provides Good(result0)
func keepGood(init int, xs []int) int {
	//pact:invariant Good(best)
	best := init
	for _, x := range xs {
		if x > best {
			best = init // checked against the invariant
		}
	}
	return best
}
```

On a **`for` or `range` loop**, `//pact:invariant` states a loop invariant
checked on loop entry and after every iteration (including `continue`), and
assumed at the loop header for the body and loop exit.

```go
//pact:nopanic
func sumPos(s []int) int {
	sum := 0
	//pact:invariant i >= 0 && i <= len(s)
	//pact:invariant sum >= 0
	for i := 0; i < len(s); i++ {
		if v := s[i]; v > 0 && sum < 1000 && v < 1000 {
			sum += v
		}
	}
	return sum
}
```

## Types

These go above a type declaration.

### `on`

`//pact:on op <line>`

What an operation on the type needs or gives.

| Operation | Happens at | Line |
|---|---|---|
| `new` | `provides`: `&T{...}`, `new(T)`, and `var x T` whose address is taken. `requires`: any construction or zero value of `T` (including `T{}`, `var x T`, named results, enclosing structs/arrays, `make([]T, ...)` with non-zero cap, `clear`, map lookup `m[k]`, closeable `<-ch`, comma-ok `a.(T)`, conversions from other struct types, and generic functions that zero-construct a type parameter; `nil` `*T` is allowed) | `provides A` or `requires A` |
| `read` | reading a field through a pointer | `borrows A` |
| `write` | writing a field through a pointer | `borrows A` |
| `send` | `c <- v` | `requires A` |
| `recv` | `<-c`, and `range c` | `provides A`, usually `if ok` |
| `close` | `close(c)` | `never` (also proves `c <- v` cannot panic) |
| `copy` | copying an existing value (assignments, returns, sends, `append`, `copy`, `new(x)`, value-receiver methods, type assertions) | `never` |
| `addr` | taking an address (`&x`, pointer-receiver methods on a value, slicing an array) | `never` |

The value is called `v`. For `new`, `read` and `write`, it is a pointer to the
struct. For channels, `c` is the channel and `ok` says whether a value arrived.
Fields marked `const` don't count for `read`. `on new provides ...` is trusted
and appears in the audit.

```go
//pact:token affine Writer(j *Journal)

// Journal can be read by anyone, but has one writer.
//
//pact:on new provides Writer(v)
//pact:on write borrows Writer(v)
type Journal struct{ n int }

func example(other *Journal) int {
	j := &Journal{}
	j.n = 1
	other.n = 1 // error: writing other.n needs Writer(other)
	return other.n
}

//pact:on copy never
type Once struct{ done bool }

func copies(o *Once) bool {
	p := *o // error: a Once must never be copied
	return p.done
}

//pact:fact CanBuildToken()

//pact:on new requires CanBuildToken()
type Token struct{ id int }

func NewToken(id int) Token {
	//pact:assume CanBuildToken()
	return Token{id: id}
}

func badToken() Token {
	var t Token // error: making a Token requires CanBuildToken(), which isn't established here
	return t
}
```

A channel type with rules must be used by name. Converting it to a plain
`chan T` is reported, because the rules would be lost.

### `owned`

`//pact:owned`

Shorthand for:

<!-- not checked -->
```go
//pact:on new provides Own(v)
//pact:on read borrows read Own(v)
//pact:on write borrows Own(v)
```

Only whoever holds `Own(x)` may touch the fields of `x`. See
[Data with an owner](guide.md#data-with-an-owner).

### `guarded`

`//pact:guarded` or `//pact:guarded field`

Shorthand, on a struct type or an anonymous inline struct field, for marking
the struct `owned` and having its lock field guard `Own(v)`. If the struct has
one lock field (any field whose type has a method mentioning `Inside`), the
field name can be omitted. Helpers that run with the lock held can borrow the
guard with `//pact:writes s.mu` or `//pact:reads s.mu`.

```go
type Store struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		count int
	}
}

//pact:writes s.mu
func (s *Store) addLocked() { s.mu.count++ }

func (s *Store) Inc() {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.addLocked()
}

func (s *Store) Count() int {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return s.mu.count
}
```

## Inside a body

These are statements. They take effect where they stand, and can name any local
variable in scope. A variable can't be named if its address is taken, or if a
closure captures it and something reassigns it.

### `assume`

`//pact:assume A`

A holds from here on. Pact believes it. This is where tokens come from.

In front of `provides`, `borrows`, `nopanic`, `exits`, `never`, `noescape`,
`pure`, `confined`, or a field `const`, it means that the implementation isn't
checked against that line. Everything else still is.

Every `assume` appears in the audit:
`go vet -vettool=$(which pactvet) -pact.audit ./...`

### `assert`

`//pact:assert A`

Check that A holds here. It uses nothing up. Good for finding out what pact knows
at some point.

```go
//pact:fact Checked(n int)

//pact:assume provides Checked(n) if ok
func check(n int) (ok bool) { return n > 0 }

func example(n int) {
	if check(n) {
		//pact:assert Checked(n)
		n++
		//pact:assert Checked(n) // error: assert Checked(n), which isn't established here
	}
}
```

### `use`

`//pact:use A`

Use up a token. For the function that really does the work, such as the body of
`Close`. It appears in the audit too, because it is a claim that the work is done.

### `turn`

`//pact:turn A into B`

Give up A for B, if a [`rule`](#rule) says that A becomes B.

```go
//pact:token affine Draft(id int)
//pact:fact Published(id int)
//pact:rule Draft(id) becomes Published(id)

//pact:requires Draft(id)
//pact:provides Published(id)
func publish(id int) {
	//pact:turn Draft(id) into Published(id)
}
```

### `fold`, `unfold`

`//pact:fold Name(x)` gives up what `Name(x)` stands for, and gives you `Name(x)`.
`//pact:unfold Name(x)` does the reverse. `Name` must have been declared with a
definition after `=`. See [Structs that hold
something](guide.md#structs-that-hold-something).

### On function literals

Contract directives (`requires`, `provides`, `borrows`, `clears`,
`reads`, `writes`, `nopanic`, `exits`, `noescape`, `fn`) can be
placed directly above a single-variable function literal declaration
(`f := func(...) { ... }` or `var f = func(...) { ... }`) or at the top of its
body. The variable must not be reassigned or have its address taken, and using
it as a plain function value rejects contracts that would be lost (just like a
named function).

`requires` and `nopanic` can also stand at the top of a function literal in a
`go` statement, naming either outer variables or the literal's own parameters.
`requires` moves those tokens into the goroutine. See [Handing data to another
goroutine](guide.md#handing-data-to-another-goroutine).

## Workspace contracts

### `distrust`

`//pact:distrust`

Above `var _ = pkg.Func`, in [workspace
contracts](other-code.md#contracts-for-a-whole-workspace) only. Ignores every
`assume` that other packages wrote on that function. Appears in the audit.

## Prelude

These tokens can be used without declaring or importing anything.

| Token | Kind | Means |
|---|---|---|
| `Own(x)` | affine | the right to read and write what `x` points to |
| `Inside(m)` | abstract | what the lock `m` protects |
| `Locked(m)` | linear | `m` has to be unlocked |
| `RLocked(m)` | linear | `m` has to be read-unlocked |

`Shared(x)` is another way to write `read Own(x)`.

The prelude has contracts for:

- `sync.Mutex` and `sync.RWMutex`, including `TryLock`
- `sync/atomic` typed pointer methods (`Bool`, `Int32`, `Int64`, `Uint32`,
  `Uint64`, `Uintptr`, `Pointer`), which don't panic on non-nil receivers
- `context.Background`, `context.TODO` (`nopanic`, non-nil),
  `context.Context.Err` / `context.Context.Done` (`nopanic` on non-nil contexts),
  and `context.WithCancel` / `WithCancelCause` / `WithTimeout` /
  `WithTimeoutCause` / `WithDeadline` / `WithDeadlineCause` (non-nil results,
  and the returned cancel function is known not to call `recover()`)
- `bytes.Compare`, `bytes.Equal`, `bytes.Clone`, `strings.Compare`,
  `strings.Clone`, `slices.Clone`, `slices.Clip`, `slices.Reverse`,
  `slices.Grow`, `slices.Delete`, `slices.Concat`, `slices.Repeat`,
  `slices.Insert`, `slices.Replace`, `maps.Clone`, `maps.Copy`, `time.Now`,
  `time.Since`, `time.Until`, and `encoding/binary` `AppendUint16`/`32`/`64`
- `errors.New`, `errors.Join`, and `fmt.Errorf`
- `os.Exit`, `log.Fatal`, `log.Fatalf` and `log.Fatalln` (`exits process`)
- `runtime.Goexit` and `testing.TB` / `*testing.T` / `*testing.B` / `*testing.F`
  `Fatal`, `Fatalf`, `FailNow`, `Skip`, `Skipf`, and `SkipNow` (`exits goroutine`)
- `io.Reader`, `io.Writer`, and the `Read` and `Write` methods of a few common
  types, which don't keep the buffer

Everything there is written with the directives on this page. The only names pact
itself knows are the ones the shorthands expand to: `Own` and `Inside`.
