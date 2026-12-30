package fz1

import "bytes"

//pact:owned
type msg struct {
	body  string
	arr   [4]int
	buf   bytes.Buffer
	items [2]struct{ x int }
}

var sink int

func share() {
	m := &msg{body: "final"}
	//pact:freeze m
	go func() { sink = m.arr[0] + len(m.body) + m.items[1].x + m.buf.Len() }()
	m.arr[0] = 5      // write after freeze
	m.items[1].x = 7  // write after freeze
	m.buf.WriteByte(1) // write after freeze
}

func shareControl() {
	m := &msg{body: "final"}
	//pact:freeze m
	go func() { sink = len(m.body) }()
	m.body = "oops" // reported
}
