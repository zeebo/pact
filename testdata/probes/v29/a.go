package v29

import (
	"encoding/json"
	"fmt"
	"strconv"
	"sync"
)

//pact:owned
type state struct{ term int }

//pact:reads s
func (s *state) String() string { return strconv.Itoa(s.term) }

//pact:reads s
func (s *state) MarshalJSON() ([]byte, error) { return []byte(strconv.Itoa(s.term)), nil }

type Node struct {
	//pact:guards Own(st)
	mu sync.Mutex
	//pact:const
	st *state
}

// fmt finds String by asserting its argument to fmt.Stringer
func (n *Node) f01() string {
	return fmt.Sprint(n.st) // no lock held
}

func (n *Node) f02() string {
	return fmt.Sprintf("%v", n.st)
}

func (n *Node) f03() ([]byte, error) {
	return json.Marshal(n.st)
}

func (n *Node) f04() string {
	var x any = n.st
	return fmt.Sprint(x)
}

func (n *Node) f05() string {
	var s fmt.Stringer = n.st
	return s.String()
}

func (n *Node) f06() string {
	return n.st.String()
}

func show(x any) string { return fmt.Sprint(x) }

func (n *Node) f07() string { return show(n.st) }

// correct
func (n *Node) ok01() string {
	n.mu.Lock()
	defer n.mu.Unlock()
	if n.st == nil {
		return ""
	}
	return n.st.String()
}

func (n *Node) Bump() {
	n.mu.Lock()
	defer n.mu.Unlock()
	if n.st != nil {
		n.st.term++
	}
}
