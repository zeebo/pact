package ow2

import (
	"bytes"
	"sync"
)

//pact:owned
type msg struct {
	body  string
	arr   [4]int
	buf   bytes.Buffer
	inner struct{ x int }
	sub   sub
	m     map[int]int
	s     []int
	p     *int
}

type sub struct{ y int }

func (s *sub) bump() { s.y++ }

// each function holds only read access

//pact:reads m
func fieldWrite(m *msg) { m.body = "x" }

//pact:reads m
func elemWrite(m *msg) { m.arr[0] = 1 }

//pact:reads m
func elemIncr(m *msg) { m.arr[1]++ }

//pact:reads m
func elemCompound(m *msg) { m.arr[1] += 2 }

//pact:reads m
func innerWrite(m *msg) { m.inner.x = 1 }

//pact:reads m
func innerIncr(m *msg) { m.inner.x++ }

//pact:reads m
func methodOnField(m *msg) { m.buf.Reset() }

//pact:reads m
func methodOnSub(m *msg) { m.sub.bump() }

//pact:reads m
func subWrite(m *msg) { m.sub.y = 3 }

//pact:reads m
func whole(m *msg) { *m = msg{} }

//pact:reads m
func multi(m *msg) { m.body, m.arr[2] = "a", 5 }

//pact:reads m
func rangeAssign(m *msg, xs []int) {
	for _, m.arr[3] = range xs {
	}
}

//pact:reads m
func rangeAssignField(m *msg, xs []string) {
	for _, m.body = range xs {
	}
}

//pact:reads m
func recvAssign(m *msg, ch chan string) { m.body = <-ch }

//pact:reads m
func selectAssign(m *msg, ch chan string) {
	select {
	case m.body = <-ch:
	default:
	}
}

//pact:reads m
func tupleAssign(m *msg, mm map[int]string) {
	var ok bool
	m.body, ok = mm[1]
	_ = ok
}

//pact:reads m
func arrWhole(m *msg) { m.arr = [4]int{} }

//pact:reads m
func clearArr(m *msg) { clear(m.arr[:]) }

//pact:reads m
func copyInto(m *msg, xs []int) { copy(m.arr[:], xs) }

//pact:reads m
func addrMethod(m *msg) { (&m.sub).bump() }

// ---- with a lock held for reading ----

type Node struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		count int
		hist  [4]int
		buf   bytes.Buffer
	}
}

func (n *Node) rlockWrite() {
	n.mu.RLock()
	defer n.mu.RUnlock()
	n.mu.hist[0] = 1
}

func (n *Node) rlockIncr() {
	n.mu.RLock()
	defer n.mu.RUnlock()
	n.mu.hist[1]++
}

func (n *Node) rlockMethod() {
	n.mu.RLock()
	defer n.mu.RUnlock()
	n.mu.buf.Reset()
}

func (n *Node) rlockField() {
	n.mu.RLock()
	defer n.mu.RUnlock()
	n.mu.count++
}
