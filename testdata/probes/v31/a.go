package v31

type Log struct{}

//pact:fact Durable(l *Log, n int)

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

type Replica struct {
	//pact:const
	log *Log
	id  int
}

//pact:requires Durable(r.log, n)
func (r *Replica) ack(n int) {}

//pact:owned
type msg struct{ body string }

// ---- non-generic baselines ----

func n01(s []msg) string { return s[0].body }

func n02(s []msg) msg { return s[0] }

func n03(s []msg, v msg) { s[0] = v }

func n04(m map[string]msg) msg { return m["a"] }

func n05(a *[2]msg) msg { return a[0] }

func n06(m map[string]Replica, o Replica) { m["a"] = o }

func n07(m map[string]*Replica, n int, o *Replica) {
	r := m["a"]
	if r == nil || r.log.Sync(n) != nil {
		return
	}
	m["a"] = o
	r.ack(n)
}

type cell struct{ v msg }

func n08(c *cell) msg { return c.v }

// ---- the same through generics ----

func first[T any](s []T) T { return s[0] }

func setFirst[T any](s []T, v T) { s[0] = v }

func lookup[T any](m map[string]T) T { return m["a"] }

func arr0[T any](a *[2]T) T { return a[0] }

type Cell[T any] struct{ v T }

func (c *Cell[T]) Get() T { return c.v }

func (c *Cell[T]) Set(v T) { c.v = v }

func g01(s []msg) msg { return first(s) }

func g02(s []msg, v msg) { setFirst(s, v) }

func g03(m map[string]msg) msg { return lookup(m) }

func g04(a *[2]msg) msg { return arr0(a) }

func g05(c *Cell[msg]) msg { return c.Get() }

func g06(c *Cell[msg], v msg) { c.Set(v) }
