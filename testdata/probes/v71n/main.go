// Accepted at every commit so far (0fffd6d .. a7d7642): an assertion to an
// interface that only an unnamed struct implements. The checks on assertions
// go through named types. struct{ writer; tag } has writer's Bump, which needs
// Own(w.st), and no list has it. With a named struct type the assertion in
// bump is reported. go run -race reports a race.
package main

import (
	"fmt"
	"sync"
)

//pact:owned
type state struct{ n int }

type Node struct {
	//pact:guards Own(st)
	mu sync.Mutex
	//pact:const
	st *state
}

func (n *Node) Get() int {
	if n.st == nil {
		return 0
	}
	n.mu.Lock()
	defer n.mu.Unlock()
	return n.st.n
}

type writer struct {
	//pact:const
	st *state
}

//pact:writes w.st
func (w writer) Bump() {
	if w.st != nil {
		w.st.n++
	}
}

type tag struct{}

func (tag) Tag() string { return "t" }

type named struct {
	writer
	tag
}

type BumpTagger interface {
	Bump()
	Tag() string
}

func (n *Node) Handle() any {
	return named{writer{n.st}, tag{}}
}

func bump(x any) {
	if b, ok := x.(BumpTagger); ok {
		b.Bump() // writer.Bump, with no lock and no Own
	}
}

func main() {
	n := &Node{st: &state{}}
	h := n.Handle()
	var wg sync.WaitGroup
	for range 4 {
		wg.Go(func() {
			for range 20000 {
				bump(h)
			}
		})
	}
	wg.Wait()
	fmt.Println("n", n.Get(), "want", 80000)
}
