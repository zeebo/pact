package cn1

import (
	"slices"
	"sort"
	"sync"
)

var global []int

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
	}
}

// ---- writes while only the read lock is held: every one must be reported ----

func (c *Cache) w01() { c.mu.RLock(); defer c.mu.RUnlock(); c.mu.items["k"] = 1 }
func (c *Cache) w02() { c.mu.RLock(); defer c.mu.RUnlock(); delete(c.mu.items, "k") }
func (c *Cache) w03() { c.mu.RLock(); defer c.mu.RUnlock(); c.mu.list[0] = 1 }
func (c *Cache) w04() { c.mu.RLock(); defer c.mu.RUnlock(); *c.mu.ptr = 1 }
func (c *Cache) w05() { c.mu.RLock(); defer c.mu.RUnlock(); c.mu.list[0]++ }
func (c *Cache) w06() { c.mu.RLock(); defer c.mu.RUnlock(); clear(c.mu.items) }
func (c *Cache) w07() {
	c.mu.RLock()
	defer c.mu.RUnlock()
	for i := range c.mu.list {
		c.mu.list[i] = 0
	}
}
func (c *Cache) w10() { c.mu.RLock(); defer c.mu.RUnlock(); copy(c.mu.list, []int{1}) }
func (c *Cache) w11() { c.mu.RLock(); defer c.mu.RUnlock(); sort.Ints(c.mu.list) }
func (c *Cache) w12() { c.mu.RLock(); defer c.mu.RUnlock(); c.mu.items["k"]++ }
func (c *Cache) w13() { c.mu.RLock(); defer c.mu.RUnlock(); m := c.mu.items; m["k"] = 2 }
func (c *Cache) w14() { c.mu.RLock(); defer c.mu.RUnlock(); p := &c.mu.list[0]; *p = 3 }
func (c *Cache) w16() {
	c.mu.RLock()
	defer c.mu.RUnlock()
	var a any = c.mu.items
	a.(map[string]int)["x"] = 1
}
func (c *Cache) w17() {
	c.mu.RLock()
	defer c.mu.RUnlock()
	s := struct{ m map[string]int }{c.mu.items}
	s.m["x"] = 1
}
func (c *Cache) w18() {
	c.mu.RLock()
	defer c.mu.RUnlock()
	arr := [1]map[string]int{c.mu.items}
	arr[0]["x"] = 1
}
func (c *Cache) w21() { c.mu.RLock(); defer c.mu.RUnlock(); l := append(c.mu.list[:0], 1); _ = l }
func (c *Cache) w22() {
	c.mu.RLock()
	defer c.mu.RUnlock()
	for _, p := range []*int{c.mu.ptr} {
		*p = 1
	}
}
func (c *Cache) w23() {
	c.mu.RLock()
	defer c.mu.RUnlock()
	l := c.mu.list
	l2 := l
	l3 := l2[1:]
	l3[0] = 1
}
func (c *Cache) w24() { c.mu.RLock(); defer c.mu.RUnlock(); xs := [][]int{c.mu.list}; xs[0][0] = 1 }
func (c *Cache) w25() {
	c.mu.RLock()
	defer c.mu.RUnlock()
	m := map[int][]int{0: c.mu.list}
	m[0][0] = 1
}
func (c *Cache) w26() {
	c.mu.RLock()
	defer c.mu.RUnlock()
	f := func(l []int) { l[0] = 1 }
	f(c.mu.list)
}
func (c *Cache) w27() { c.mu.RLock(); defer c.mu.RUnlock(); func(l []int) { l[0] = 1 }(c.mu.list) }
func (c *Cache) w28() {
	c.mu.RLock()
	defer c.mu.RUnlock()
	l := c.mu.list
	var q *[]int = &l
	(*q)[0] = 1
}
func (c *Cache) w29() { c.mu.RLock(); defer c.mu.RUnlock(); x, y := c.mu.list, 1; x[0] = y }
func (c *Cache) w30() { c.mu.RLock(); defer c.mu.RUnlock(); slices.Reverse(c.mu.list) }
func (c *Cache) w31() {
	c.mu.RLock()
	defer c.mu.RUnlock()
	l := c.mu.list
	if len(l) > 2 {
		l = l[1:]
	}
	l[0] = 1
}
func (c *Cache) w32() {
	c.mu.RLock()
	defer c.mu.RUnlock()
	l := c.mu.list
	for i := 0; i < 2; i++ {
		l = l[1:]
	}
	l[0] = 1
}
func (c *Cache) w33() {
	c.mu.RLock()
	defer c.mu.RUnlock()
	var l []int
	func() { l = c.mu.list }()
	l[0] = 1
}
func (c *Cache) w34() {
	c.mu.RLock()
	defer c.mu.RUnlock()
	l := c.mu.list
	defer func() { l[0] = 1 }()
}
func (c *Cache) w35() {
	c.mu.RLock()
	defer c.mu.RUnlock()
	type h struct{ l []int }
	x := h{c.mu.list}
	y := x
	y.l[0] = 1
}
func (c *Cache) w36() {
	c.mu.RLock()
	defer c.mu.RUnlock()
	xs := make([][]int, 1)
	xs[0] = c.mu.list
	xs[0][0] = 1
}
func (c *Cache) w37() {
	c.mu.RLock()
	defer c.mu.RUnlock()
	pp := &c.mu.ptr
	**pp = 1
}
func (c *Cache) w38() {
	c.mu.RLock()
	defer c.mu.RUnlock()
	p := c.mu.ptr
	*p++
}
func (c *Cache) w39() {
	c.mu.RLock()
	defer c.mu.RUnlock()
	c.mu.list = append(c.mu.list, 1)
}
func (c *Cache) w40() {
	c.mu.RLock()
	defer c.mu.RUnlock()
	c.mu.items = nil
}
