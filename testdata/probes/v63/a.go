// Callers that mention a generic type but no value of its type argument.
// The checks on the type argument run from the caller's body.
package v63

type Log struct{}

//pact:fact Durable(l *Log, n int)

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

type Replica struct {
	//pact:const
	log *Log
}

//pact:requires Durable(r.log, n)
func (r *Replica) ack(n int) {}

//pact:on copy never
type Once struct{ done bool }

//pact:owned
type msg struct{ body string }

type Pos struct {
	//pact:invariant v > 0
	v int
}

type Cell[T any] struct {
	v  T
	vs []T
}

func (c *Cell[T]) Reset() {
	var z T
	c.v = z
}

func (c *Cell[T]) Dup() { c.vs = append(c.vs[:0], c.v) }

func (c *Cell[T]) Swap(o *Cell[T]) { c.v, o.v = o.v, c.v }

func (c *Cell[T]) Shift() {
	if len(c.vs) > 1 {
		c.vs[0] = c.vs[1]
	}
}

func (c *Cell[T]) Clear() { clear(c.vs) }

func reset[T any](c *Cell[T]) { c.Reset() }

// no expression in these bodies has the type of the type argument

func r01(c *Cell[Replica])    { c.Reset() }
func r02(c *Cell[Replica])    { c.Dup() }
func r03(a, b *Cell[Replica]) { a.Swap(b) }
func r04(c *Cell[Replica])    { c.Shift() }
func r05(c *Cell[Replica])    { c.Clear() }
func r06(c *Cell[Replica])    { reset(c) }
func r07(c *Cell[Once])       { c.Dup() }
func r08(c *Cell[msg])        { c.Shift() }
func r09(c *Cell[Pos])        { c.Reset() }
func r10(c *Cell[Pos])        { c.Clear() }

type holder struct{ c *Cell[Replica] }

func r11(h *holder) { h.c.Reset() }

func r12(cs []*Cell[Replica]) {
	for _, c := range cs {
		c.Reset()
	}
}

// the consequence for r01: a const field changes behind a fact
func use(c *Cell[Replica], n int) {
	r := &c.v
	if r.log.Sync(n) != nil {
		return
	}
	r01(c)
	r.ack(n)
}
