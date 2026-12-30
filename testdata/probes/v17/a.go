package v17

//pact:owned
type msg struct {
	body  string
	arr   [4]int
	items [2]struct{ x int }
	inner struct{ a, b int }
	ptr   *int
	m     map[string]int
	s     []int
}

//pact:fact Frozen(x *msg)
//pact:rule (x *msg) Frozen(x) gives read Own(x)
//pact:rule Own(x) becomes Frozen(x)

var sink int

func f01() {
	m := &msg{body: "final"}
	//pact:turn Own(m) into Frozen(m)
	go func() { sink = m.items[1].x }()
	m.items[1].x = 7
}

func f02() {
	m := &msg{body: "final"}
	//pact:turn Own(m) into Frozen(m)
	go func() { sink = m.inner.a }()
	m.inner.b++
}

func f03() {
	m := &msg{body: "final"}
	//pact:turn Own(m) into Frozen(m)
	go func() { sink = m.arr[0] }()
	p := &m.arr[1]
	*p = 3
}

func f04() {
	m := &msg{body: "final"}
	//pact:turn Own(m) into Frozen(m)
	go func() { sink = m.arr[0] }()
	for i := range m.arr {
		m.arr[i] = i
	}
}

func f05() {
	m := &msg{body: "final"}
	//pact:turn Own(m) into Frozen(m)
	go func() { sink = len(m.body) }()
	m.arr, m.body = [4]int{}, "x"
}

func f06() {
	m := &msg{body: "final"}
	//pact:turn Own(m) into Frozen(m)
	go func() { sink = m.arr[0] }()
	s := m.arr[:]
	s[0] = 1
}

func f07() {
	m := &msg{body: "final"}
	//pact:turn Own(m) into Frozen(m)
	go func() { sink = m.arr[0] }()
	copy(m.arr[:], []int{1, 2})
}

func f08() {
	m := &msg{body: "final"}
	//pact:turn Own(m) into Frozen(m)
	go func() { sink = m.arr[0] }()
	clear(m.arr[:])
}

func f09() {
	m := &msg{body: "final"}
	//pact:turn Own(m) into Frozen(m)
	go func() { sink = m.arr[0] }()
	*m = msg{}
}

func f10() {
	m := &msg{body: "final"}
	//pact:turn Own(m) into Frozen(m)
	go func() { sink = m.arr[0] }()
	m.arr[2] += 4
}

func f11() {
	m := &msg{body: "final"}
	//pact:turn Own(m) into Frozen(m)
	go func() { sink = m.items[0].x }()
	it := &m.items[0]
	it.x = 1
}

func f12() {
	m := &msg{body: "final", s: make([]int, 2)}
	//pact:turn Own(m) into Frozen(m)
	go func() { sink = len(m.s) }()
	m.s = append(m.s, 1)
}

// reads after freeze are fine
func ok01() int {
	m := &msg{body: "final"}
	//pact:turn Own(m) into Frozen(m)
	go func() { sink = m.arr[0] }()
	return m.arr[1] + m.items[0].x + m.inner.a + len(m.body)
}
