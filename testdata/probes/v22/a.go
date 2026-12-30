package v22

import (
	"bytes"
	"container/list"
	"strings"
	"sync"
	"time"
)

type ident struct{ s string }

func (i *ident) String() string { return i.s }
func (i *ident) Set(s string)   { i.s = s }
func (i ident) Val() string     { return i.s }

type Node struct {
	//pact:const
	id ident
	n  int
}

// const by-value field, pointer-receiver methods
func (n *Node) c01() string { return n.id.String() }
func (n *Node) c02()        { n.id.Set("x") }
func (n *Node) c03() string { return n.id.Val() }

//pact:owned
type msg struct {
	buf  bytes.Buffer
	sb   strings.Builder
	l    list.List
	id   ident
	t    time.Time
	wg   sync.WaitGroup
	body string
}

// read borrow
//
//pact:reads m
func r01(m *msg) int { return m.buf.Len() }

//pact:reads m
func r02(m *msg) string { return m.sb.String() }

//pact:reads m
func r03(m *msg) int { return m.l.Len() }

//pact:reads m
func r04(m *msg) string { return m.id.String() }

//pact:reads m
func r05(m *msg) bool { return m.t.IsZero() }

//pact:reads m
func r06(m *msg) string { return m.id.Val() }

//pact:reads m
func r07(m *msg) { m.id.Set("x") }

//pact:reads m
func r08(m *msg) []byte { return m.buf.Bytes() }

//pact:fact Frozen(x *msg)
//pact:rule (x *msg) Frozen(x) gives read Own(x)
//pact:rule Own(x) becomes Frozen(x)

var sink int

// frozen
func z01() int {
	m := &msg{body: "final"}
	//pact:turn Own(m) into Frozen(m)
	go func() { sink = len(m.body) }()
	return m.buf.Len()
}

func z02() string {
	m := &msg{body: "final"}
	//pact:turn Own(m) into Frozen(m)
	go func() { sink = len(m.body) }()
	return m.id.String()
}

func z03() {
	m := &msg{body: "final"}
	//pact:turn Own(m) into Frozen(m)
	go func() { sink = len(m.body) }()
	m.id.Set("x")
}

// local values and plain structs: no rules, so nothing to report
type plain struct {
	buf bytes.Buffer
	id  ident
}

func p01(p *plain) int { return p.buf.Len() + len(p.id.String()) }

func p02() int {
	var b bytes.Buffer
	b.WriteString("x")
	return b.Len()
}
