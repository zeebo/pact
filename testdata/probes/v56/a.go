// The inference follows the receiver's name. A method that changes the
// receiver's memory through another argument that points back into it is
// inferred read-only.
package v56

import (
	"container/list"
	"sync"
)

type LRU struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		l list.List
	}
}

// MoveAfter relinks elements, and the list's own root when e or mark is next to it.
func (c *LRU) t01(e, mark *list.Element) {
	c.mu.RLock()
	defer c.mu.RUnlock()
	c.mu.l.MoveAfter(e, mark)
}

func (c *LRU) t02(e, mark *list.Element) {
	c.mu.RLock()
	defer c.mu.RUnlock()
	c.mu.l.MoveBefore(e, mark)
}

// for comparison: these change l through l
func (c *LRU) t03(e *list.Element) {
	c.mu.RLock()
	defer c.mu.RUnlock()
	c.mu.l.MoveToFront(e)
}

func (c *LRU) t04(e *list.Element) {
	c.mu.RLock()
	defer c.mu.RUnlock()
	c.mu.l.Remove(e)
}

func (c *LRU) t05() {
	c.mu.RLock()
	defer c.mu.RUnlock()
	c.mu.l.PushBack(1)
}

// the same shape in user code
type node struct {
	next *node
	v    int
}

type ring struct{ head node }

func (r *ring) link(n *node) { n.next = &r.head } // keeps a pointer into r

func (r *ring) poke(n *node) { n.next.v++ } // may write r.head.v

type Holder struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		r ring
	}
}

func (h *Holder) t06(n *node) {
	h.mu.RLock()
	defer h.mu.RUnlock()
	h.mu.r.link(n)
}

func (h *Holder) t07(n *node) {
	h.mu.RLock()
	defer h.mu.RUnlock()
	if n.next != nil {
		h.mu.r.poke(n)
	}
}

func (h *Holder) ok1() int {
	h.mu.RLock()
	defer h.mu.RUnlock()
	return h.mu.r.head.v
}
