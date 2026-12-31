package v10

import (
	"slices"
	"sync"
)

//pact:owned
type msg struct{ body string }

type msg2 msg

//pact:on copy never
type Once struct{ done bool }

type holder struct{ o Once }

//pact:on addr never
type Pinned struct{ x int }

type Cell[T any] struct{ v T }

func (c *Cell[T]) Get() T         { return c.v }
func (c *Cell[T]) Both() [2]T     { return [2]T{c.v, c.v} }
func (c *Cell[T]) Send(ch chan T) { ch <- c.v }
func (c *Cell[T]) Ptr() *T        { return &c.v }

func swap[T any](a, b *T) { *a, *b = *b, *a }

func firstOf[T any](s []T) T { return s[0] }

func each[T any](s []T, f func(T)) {
	for _, v := range s {
		f(v)
	}
}

func ptrs[T any](s []T) []*T {
	out := make([]*T, 0, len(s))
	for i := range s {
		out = append(out, &s[i])
	}
	return out
}

// o*: owned data touched without Own

func o01(m *msg) { (*msg2)(m).body = "x" }

func o02(m *msg) string { return (*struct{ body string })(m).body }

func o03(a, b *msg) { swap(a, b) }

func o04(m *msg) string {
	ms := []*msg{m}
	return firstOf(ms).body
}

func o05(m *msg) msg { return *m }

// k*: a Once is copied

func k01(o *Once) Once { return firstOf([]Once{*o}) }

func k02(c *Cell[Once]) Once { return c.Get() }

func k03(c *Cell[Once]) [2]Once { return c.Both() }

func k04(c *Cell[Once], ch chan Once) { c.Send(ch) }

func k05(os []Once) { each(os, func(Once) {}) }

func k06(os []Once) []Once { return slices.Clone(os) }

func k07(h *holder) holder { return *h }

func k08(hs []holder) holder { return hs[0] }

func k09(os []Once) []Once { return slices.Collect(slices.Values(os)) }

func k10(o *Once) *holder { return &holder{o: *o} }

func k11(p *sync.Pool, o *Once) { p.Put(*o) }

func k12(os [2]Once) [2]Once { return os }

// p*: the address of a Pinned is taken

func p01(ps []Pinned) []*Pinned { return ptrs(ps) }

func p02(c *Cell[Pinned]) *Pinned { return c.Ptr() }

func p03(c *Cell[Pinned]) *Pinned { return &c.v }

func p04(ps *[2]Pinned) []Pinned { return ps[:] }

// ok*: fine

func ok01(m *msg) *msg { return m }

func ok02(o *Once) bool { return o.done }

func ok03(ps []Pinned) int { return ps[0].x }

func ok04(c *Cell[int]) int { return c.Get() }

//pact:writes a, b
func ok05(a, b *msg) { a.body, b.body = b.body, a.body }
