# Guide

This guide builds up from one rule. Every example is run through pact by the
tests. A comment like `// error: ...` shows what pact reports on that line.

- [Your first rule](#your-first-rule)
- [Facts, permits and musts](#facts-permits-and-musts)
- [Where tokens come from](#where-tokens-come-from)
- [Comparisons](#comparisons)
- [Panics](#panics)
- [Functions as arguments](#functions-as-arguments)
- [Data with an owner](#data-with-an-owner)
- [Locks](#locks)
- [Handing data to another goroutine](#handing-data-to-another-goroutine)
- [Structs that hold something](#structs-that-hold-something)
- [Keeping buffers private](#keeping-buffers-private)
- [Reading the reports](#reading-the-reports)

## Your first rule

Say a server must not acknowledge an entry until it is on disk. That takes
three lines:

```go
type Log struct{}

//pact:fact Durable(l *Log, n int)

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

//pact:requires Durable(l, n)
func ack(l *Log, n int) {}
```

1. `fact` declares a statement you can talk about. It has no meaning to pact
   beyond its name and arguments.
2. `provides` says when it becomes true. Pact can't know that `fsync` makes data
   durable, so `assume` tells it to believe this.
3. `requires` says who needs it.

Now pact checks every call to `ack`:

```go
func right(l *Log, n int) error {
	if err := l.Sync(n); err != nil {
		return err
	}
	ack(l, n)
	return nil
}

func ignoresError(l *Log, n int) {
	l.Sync(n)
	ack(l, n) // error: which holds only if err == nil
}

func wrongEntry(l *Log, n, m int) {
	if l.Sync(n) == nil {
		ack(l, m) // error: requires Durable(l, m)
	}
}
```

The last one shows that a token is about particular values. `Durable(l, n)` says
nothing about `m`.

If your log syncs everything up to `n`, say so with a rule:

```go
//pact:rule Durable(l, n) && m <= n gives Durable(l, m)

func batch(l *Log, first, last int) {
	if first <= last && l.Sync(last) == nil {
		ack(l, first)
		ack(l, last)
	}
}
```

## Facts and tokens

There are three kinds of predicates:

| Kind | Copy it | After use | Use it for |
|---|---|---|---|
| `fact` | freely | still true | X must happen before Y |
| `token affine` | never | gone | X may happen only once |
| `token linear` | never | gone, and you can't forget it | X must be cleaned up |

An **`affine` token** is used up by whoever requires it:

```go
//pact:token affine CanVote(term int)

//pact:requires CanVote(term)
func vote(term int) {}

//pact:requires CanVote(term)
func twice(term int) {
	vote(term)
	vote(term) // error: requires CanVote(term)
}
```

A **`linear` token** has to be used up, on every path:

```go
//pact:token linear Open(f *File)

type File struct{}

//pact:assume provides Open(f)
func open() (f *File) { return &File{} }

//pact:borrows Open(f)
func (f *File) Read() {}

//pact:requires Open(f)
func (f *File) Close() {
	//pact:use Open(f)
}

func forgets(quick bool) {
	f := open()
	if quick {
		return // error: Open(f) is still held at this return
	}
	f.Close()
}

func remembers() {
	f := open()
	defer f.Close()
	f.Read()
}
```

`Read` uses `borrows` because the caller still has the file open afterwards.

**Choosing between a fact and a permit.** A fact must never become false. "Entry
42 is on disk" is a fact. "I am the leader" is not, because leaders change. Make
it a permit, or give it an argument that settles it, such as "node 3 won term 7".

## Where tokens come from

Every token starts with an `assume`. There are two places to put it.

On the signature, when the whole function is trusted:

```go
type Disk struct{}

//pact:fact Written(d *Disk, block int)

//pact:assume provides Written(d, block) if err == nil
func (d *Disk) write(block int) (err error) { return nil }
```

Or in the body, at the moment it becomes true. The rest of the function is then
still checked:

```go
//pact:provides Written(d, block) if err == nil
func (d *Disk) writeTwice(block int, n int) (err error) {
	if n < 0 {
		return nil // error: when err == nil, writeTwice provides Written(d, block)
	}
	// ... both copies are flushed ...

	//pact:assume Written(d, block)
	return nil
}
```

`use` is the opposite. It uses up a permit, in the function that really does the
work. `Close` in the last section is an example.

Keep these few and close to the operation they describe. `go vet
-vettool=$(which pactvet) -pact.audit ./...` lists them all.

## Comparisons

Contracts can also use ordinary comparisons, which pact learns from your `if`s
and loops:

```go
//pact:requires i >= 0 && i < len(s)
//pact:nopanic
func at(s []int, i int) int { return s[i] }

func sum(s []int, i int) (t int) {
	for j := range s {
		t += at(s, j)
	}
	if i >= 0 && i < len(s) {
		t += at(s, i)
	}
	return t + at(s, i) // error: which isn't proven here
}
```

`//pact:nopanic` is a promise too, and pact proves it. The index is in range
because of the `requires` line.

Both sides must be things that can't change: variables, constants, `len` of a
slice or string, and fields marked `const` (see below).

## Panics

A panic is a way out of a function, so pact checks it like a `return`:

```go
//pact:token linear Held(name string)

//pact:assume provides Held(name)
//pact:assume nopanic
func acquire(name string) {}

//pact:requires Held(name)
//pact:assume nopanic
func release(name string) {
	//pact:use Held(name)
}

func work() { fmt.Println("working") }

func risky(name string) {
	acquire(name)
	work() // error: Held(name) is still held if work panics
	release(name)
}

func safe(name string) {
	acquire(name)
	defer release(name)
	work()
}
```

The usual fix is `defer`. Pact also infers `nopanic` automatically for any
function whose Go body it can prove won't panic, across packages; write
`//pact:nopanic` to make that an explicit, checked requirement on the function.

When a call panics, its `provides` lines don't happen. Here, `Commit` is
inferred `nopanic` and provides `Closed(tx)`, so the deferred rollback is fine:

```go
type Tx struct{}

//pact:token linear Live(tx *Tx)
//pact:fact Closed(tx *Tx)

//pact:assume provides Live(tx)
func begin() (tx *Tx) { return &Tx{} }

//pact:requires Live(tx)
//pact:provides Closed(tx)
func (tx *Tx) Commit() {
	//pact:use Live(tx)
	//pact:assume Closed(tx)
}

//pact:requires Live(tx) or Closed(tx)
//pact:provides Closed(tx)
func (tx *Tx) Rollback() {
	//pact:use Live(tx) or Closed(tx)
	//pact:assume Closed(tx)
}

func transact() {
	tx := begin()
	defer tx.Rollback()
	work()
	tx.Commit()
}
```

## Functions as arguments

`fn` puts a contract on a function parameter. Callers must prove it:

```go
//pact:fn f nopanic
func quietly(f func()) { f() }

func callers(s []int) {
	n := 0
	quietly(func() { n++ })
	quietly(func() { s[0] = 1 }) // error: indexing s[0] may panic
}
```

It can lend something out for the length of a call. The function gets the file,
but can't close it or lose it:

```go
type File struct{}

//pact:token linear Open(f *File)

//pact:requires Open(f)
//pact:assume nopanic
func (f *File) Close() {
	//pact:use Open(f)
}

//pact:borrows Open(f)
func (f *File) Read() {}

//pact:borrows Open(f)
//pact:fn use borrows Open(g)
func with(f *File, use func(g *File)) {
	use(f)
}

//pact:borrows Open(f)
func users(f *File) {
	with(f, func(g *File) { g.Read() })
	with(f, func(g *File) {
		g.Close()
	}) // error: was only borrowed and isn't held any more
}
```

## Data with an owner

Mark a struct `owned`, and its fields can only be touched by whoever holds
`Own(x)`. Creating the struct gives you that permit.

```go
//pact:owned
type msg struct {
	//pact:const
	id   int
	body string
}

func edit() {
	m := &msg{id: 1}
	m.body = "hello"
}

func stranger(m *msg) int {
	m.body = "hello" // error: writing m.body needs Own(m)
	return m.id
}
```

`const` means the field is set when the struct is built and never changes. So
anyone may read it, and contracts may mention it.

A function that needs access says so with `reads` or `writes`:

```go
//pact:reads m
func size(m *msg) int { return len(m.body) }

//pact:writes m
func shout(m *msg) {
	m.body += "!"
	if size(m) > 100 {
		m.body = ""
	}
}
```

Once nobody will change it again, a `becomes` rule lets everyone read it:

```go
//pact:fact Frozen(m *msg)
//pact:rule (m *msg) Frozen(m) gives read Own(m)
//pact:rule Own(m) becomes Frozen(m)

func share() {
	m := &msg{id: 2}
	m.body = "final"
	//pact:turn Own(m) into Frozen(m)
	go func() { fmt.Println(m.body) }()
	fmt.Println(size(m))
	m.body = "oops" // error: writing m.body needs Own(m)
}
```

`Own` covers the fields themselves. It does **not** cover what a map, slice or
pointer in them refers to.

## Locks

`guards` says what a lock protects. Locking gives you the permit, and unlocking
takes it back.

```go
//pact:owned
type state struct{ term int }

type Node struct {
	//pact:guards Own(st)
	mu sync.RWMutex
	//pact:const
	st *state
}

func NewNode() *Node { return &Node{st: &state{}} }

func (n *Node) Bump() {
	n.mu.Lock()
	defer n.mu.Unlock()
	n.st.term++
}

func (n *Node) Term() int {
	n.mu.RLock()
	defer n.mu.RUnlock()
	return n.st.term
}

func (n *Node) forgotLock() int {
	return n.st.term // error: reading n.st.term needs read Own(n.st)
}

func (n *Node) wrongLock() {
	n.mu.RLock()
	defer n.mu.RUnlock()
	n.st.term++ // error: writing n.st.term needs Own(n.st)
}
```

The data goes in its own struct, `state`, so there is something to own. Building
the `Node` puts `Own(st)` inside the lock.

You also have to unlock on every path:

```go
func (n *Node) forgotUnlock() {
	n.mu.Lock()
} // error: Locked(n.mu) is still held at this return
```

**A helper that runs with the lock held** borrows the data and doesn't need to
know about the lock:

```go
//pact:writes st
func reset(st *state) { st.term = 0 }

func (n *Node) Reset() {
	n.mu.Lock()
	defer n.mu.Unlock()
	reset(n.st)
}
```

**Your own lock type** works the same way once its methods say what
`sync.Mutex` says in the [prelude](../check/prelude/prelude.go.txt):

```go
type Spin struct{}

//pact:assume nopanic
//pact:assume provides Locked(l) && Inside(l)
func (l *Spin) Acquire() {}

//pact:assume nopanic
//pact:requires Locked(l) && Inside(l)
func (l *Spin) Release() {
	//pact:use Locked(l) && Inside(l)
}

type Counter struct {
	//pact:guards Own(st)
	mu Spin
	//pact:const
	st *state
}

func (c *Counter) Inc() {
	c.mu.Acquire()
	defer c.mu.Release()
	c.st.term++
}
```

## Handing data to another goroutine

A goroutine gets nothing by default. `requires` at the top of its body moves a
permit into it:

```go
//pact:owned
type job struct{ n int }

func start() {
	j := &job{}
	go func() {
		//pact:requires Own(j)
		j.n = 1
	}()
	j.n = 2 // error: writing j.n needs Own(j)
}
```

A channel can carry tokens too. It needs a named type:

```go
//pact:on send requires Own(v)
//pact:on recv provides Own(v) if ok
type jobs chan *job

func produce(ch jobs) {
	j := &job{n: 1}
	ch <- j
	j.n = 2 // error: writing j.n needs Own(j)
}

func consume(ch jobs) {
	for j := range ch {
		j.n++
	}
	if j, ok := <-ch; ok {
		j.n++
	}
}
```

## Structs that hold something

A struct can hold a permit for longer than one function. Give the whole thing a
name with `=`, and swap between the two with `fold` and `unfold`:

```go
type Conn struct{}

//pact:token linear Up(c *Conn)

//pact:assume provides Up(c)
func dial() (c *Conn) { return &Conn{} }

//pact:requires Up(c)
func (c *Conn) hangup() {
	//pact:use Up(c)
}

type Session struct {
	//pact:const
	conn *Conn
}

//pact:token linear Active(s *Session) = Up(s.conn)

//pact:provides Active(s) && s != nil
func NewSession() (s *Session) {
	s = &Session{conn: dial()}
	//pact:fold Active(s)
	return s
}

//pact:requires Active(s) && s != nil
func (s *Session) Close() {
	//pact:unfold Active(s)
	s.conn.hangup()
}
```

Callers only see `Active(s)`, and can't forget to close the session. The field is
`const`, so `s.conn` is sure to be the same connection in both places.

## Keeping buffers private

`noescape` says a function doesn't keep a parameter after it returns:

```go
type sink struct {
	sum  byte
	last []byte
}

//pact:noescape p
//pact:never write(p)
func (s *sink) Write(p []byte) (int, error) {
	for _, b := range p {
		s.sum ^= b
	}
	s.last = p[1:] // error: p is never to be stored
	p[0] = 0       // error: p is never to be written to
	return len(p), nil
}
```

Passing the buffer on is fine if the next function makes the same promise.

## Reading the reports

| Report | What it means | What to do |
|---|---|---|
| `... which isn't established here` | nothing on this path provides it, or it was used up | call what provides it, or add `requires` to your own function |
| `... which holds only if err == nil` | you haven't checked the error yet | check it first |
| `... is held on only some of the paths here` | one branch used it up and another didn't | treat both branches the same way |
| `... is still held at this return` | a `linear` token was forgotten | use it up, `defer` its cleanup, or `provides` it to your caller |
| `... is still held if f panics` | cleanup would be skipped | `defer` it, or mark `f` as `nopanic` |
| `... needs Own(x)` | you touched owned data | take the lock, or add `reads x` or `writes x` |
| `... was only borrowed and isn't held any more` | the function used up something it was lent | say `requires` if that is intended |
| `field f can change; mark it //pact:const to mention it` | a contract named a field that could be reassigned | mark the field `const` |
| `can't be named here` | the variable's address is taken, or a closure reassigns it | copy it into a new variable |
| `can't be used as a plain function value` | a function's contract would be lost | call it inside a function literal |
| `is too complicated for the analysis to settle` | pact gave up on this function | split it |

If a report is wrong and you know why, write the reason next to a
`//pact:assume`. It then shows up in the audit.
