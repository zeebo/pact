package cn2

import (
	"iter"
	"maps"
	"slices"
	"sync"
)

type Cache struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		//pact:confined
		items map[string]int
		//pact:confined
		list []int
		//pact:confined
		ptr *int
		//pact:confined
		rows [][]int
	}
}

func id(l []int) []int { return l }

// ---- every function leaks a view of confined storage past the unlock ----

func (c *Cache) e02() []int { c.mu.Lock(); defer c.mu.Unlock(); x := c.mu.list; y := x; return y }
func (c *Cache) e04() []int { c.mu.Lock(); defer c.mu.Unlock(); return append(c.mu.list, 1) }
func (c *Cache) e05() *int  { c.mu.Lock(); defer c.mu.Unlock(); return &c.mu.list[0] }
func (c *Cache) e06() []int { c.mu.Lock(); defer c.mu.Unlock(); return c.mu.list[1:2] }
func (c *Cache) e07() int   { c.mu.Lock(); p := c.mu.ptr; c.mu.Unlock(); return *p }
func (c *Cache) e08() [1][]int {
	c.mu.Lock()
	defer c.mu.Unlock()
	return [1][]int{c.mu.list}
}
func (c *Cache) e09() any { c.mu.Lock(); defer c.mu.Unlock(); return c.mu.items }
func (c *Cache) e10() struct{ l []int } {
	c.mu.Lock()
	defer c.mu.Unlock()
	return struct{ l []int }{c.mu.list}
}
func (c *Cache) e11() (r []int) { c.mu.Lock(); defer c.mu.Unlock(); r = c.mu.list; return }
func (c *Cache) e12() (r []int) {
	c.mu.Lock()
	defer c.mu.Unlock()
	defer func() { r = c.mu.list }()
	return nil
}
func (c *Cache) e13() []int { c.mu.Lock(); defer c.mu.Unlock(); return slices.Clip(c.mu.list) }
func (c *Cache) e14() []int { c.mu.Lock(); defer c.mu.Unlock(); return slices.Grow(c.mu.list, 0) }
func (c *Cache) e15() []int { c.mu.Lock(); defer c.mu.Unlock(); return slices.Insert(c.mu.list, 0) }
func (c *Cache) e16() iter.Seq[int] {
	c.mu.Lock()
	defer c.mu.Unlock()
	return slices.Values(c.mu.list)
}
func (c *Cache) e16b() iter.Seq2[string, int] {
	c.mu.Lock()
	defer c.mu.Unlock()
	return maps.All(c.mu.items)
}
func (c *Cache) e17() map[string]int {
	c.mu.Lock()
	defer c.mu.Unlock()
	m := c.mu.items
	if m == nil {
		m = map[string]int{}
	}
	return m
}
func (c *Cache) e18() []int      { c.mu.Lock(); defer c.mu.Unlock(); return id(c.mu.list) }
func (c *Cache) e19(dst *[]int)  { c.mu.Lock(); defer c.mu.Unlock(); *dst = c.mu.list }
func (c *Cache) e20(dst [][]int) { c.mu.Lock(); defer c.mu.Unlock(); dst[0] = c.mu.list }
func (c *Cache) e23() []int {
	c.mu.Lock()
	defer c.mu.Unlock()
	var out []int
	out = c.mu.list
	return out
}
func (c *Cache) e24() []int {
	c.mu.Lock()
	defer c.mu.Unlock()
	for _, l := range [][]int{c.mu.list} {
		return l
	}
	return nil
}
func (c *Cache) e25() []int {
	c.mu.Lock()
	defer c.mu.Unlock()
	switch l := any(c.mu.list).(type) {
	case []int:
		return l
	}
	return nil
}
func (c *Cache) e26() []int {
	c.mu.Lock()
	defer c.mu.Unlock()
	ch := make(chan []int, 1)
	ch <- c.mu.list
	return <-ch
}
func (c *Cache) e27() []int {
	c.mu.Lock()
	defer c.mu.Unlock()
	l := c.mu.list
	p := &l
	return *p
}
func (c *Cache) e28() []int {
	c.mu.Lock()
	defer c.mu.Unlock()
	s := [][]int{nil}
	s[0] = c.mu.list
	return s[0]
}
func (c *Cache) e29() []int {
	c.mu.Lock()
	defer c.mu.Unlock()
	m := map[int][]int{}
	m[0] = c.mu.list
	return m[0]
}
func (c *Cache) e30() []int {
	c.mu.Lock()
	defer c.mu.Unlock()
	type h struct{ l []int }
	x := &h{}
	x.l = c.mu.list
	return x.l
}

// nested contents: a row of a confined slice of slices
func (c *Cache) e31() []int { c.mu.Lock(); defer c.mu.Unlock(); return c.mu.rows[0] }
func (c *Cache) e32() []int {
	c.mu.Lock()
	defer c.mu.Unlock()
	for _, r := range c.mu.rows {
		return r
	}
	return nil
}
func (c *Cache) e33() int {
	c.mu.Lock()
	r := c.mu.rows[0]
	c.mu.Unlock()
	return r[0]
}
func (c *Cache) e34() [][]int { c.mu.Lock(); defer c.mu.Unlock(); return slices.Clone(c.mu.rows) }
func (c *Cache) e35() []int {
	c.mu.Lock()
	defer c.mu.Unlock()
	cp := slices.Clone(c.mu.rows)
	return cp[0]
}
func (c *Cache) e36() []int {
	c.mu.Lock()
	defer c.mu.Unlock()
	cp := make([][]int, len(c.mu.rows))
	copy(cp, c.mu.rows)
	if len(cp) > 0 {
		return cp[0]
	}
	return nil
}
func (c *Cache) e37() []int {
	c.mu.Lock()
	defer c.mu.Unlock()
	cp := append([][]int(nil), c.mu.rows...)
	if len(cp) > 0 {
		return cp[0]
	}
	return nil
}

// goroutine and closure captures
func (c *Cache) e40() {
	c.mu.Lock()
	defer c.mu.Unlock()
	l := c.mu.list
	go func() { _ = l[0] }()
}
func (c *Cache) e41() func() int {
	c.mu.Lock()
	defer c.mu.Unlock()
	l := c.mu.list
	return func() int { return l[0] }
}
func (c *Cache) e42() func() int {
	c.mu.Lock()
	defer c.mu.Unlock()
	return func() int { return c.mu.list[0] }
}
