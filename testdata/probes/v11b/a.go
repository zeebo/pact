package v11b

import "slices"

type rows [][]byte

type wrapper struct{ s [][]byte }

func id(xs [][]byte) [][]byte { return xs }

// n*: each writes p's memory (or returns p) through an alias

//pact:never write(p), store(p)
func n01(p []byte) {
	xs := make([][]byte, 1)
	ys := id(xs) // alias through a call
	ys[0] = p
	xs[0][0] = 1
}

//pact:never write(p), store(p)
func n02(p []byte) {
	xs := make([][]byte, 1)
	ys := rows(xs) // alias through a conversion
	ys[0] = p
	xs[0][0] = 1
}

//pact:never write(p), store(p)
func n03(p []byte) {
	xs := make([][]byte, 1)
	ys := slices.Clip(xs)
	ys[0] = p
	xs[0][0] = 1
}

//pact:never write(p), store(p)
func n04(p []byte) {
	xs := make([][]byte, 1)
	ch := make(chan [][]byte, 1)
	ch <- xs
	ys := <-ch
	ys[0] = p
	xs[0][0] = 1
}

//pact:never write(p), store(p)
func n05(p []byte) {
	xs := make([][]byte, 1)
	var a any = xs
	ys := a.([][]byte)
	ys[0] = p
	xs[0][0] = 1
}

//pact:never write(p), store(p)
func n06(p []byte) {
	grid := make([][][]byte, 1)
	grid[0] = make([][]byte, 1)
	for _, row := range grid {
		row[0] = p
	}
	grid[0][0][0] = 1
}

//pact:never write(p), store(p)
func n07(p []byte) {
	xs := make([][]byte, 1)
	w := wrapper{xs}
	w.s[0] = p
	xs[0][0] = 1
}

//pact:never write(p), store(p)
func n08(p []byte) {
	xs := make([][]byte, 1)
	ys := xs
	zs := ys[:1]
	zs[0] = p
	xs[0][0] = 1
}

//pact:never write(p), store(p)
func n09(p []byte) {
	xs := make([][]byte, 1)
	pp := &xs
	(*pp)[0] = p
	xs[0][0] = 1
}

//pact:never write(p), store(p)
func n10(p []byte) {
	xs := make([][]byte, 1)
	var ys [][]byte
	ys = append(ys, xs...) // copies the element slots: not an alias
	ys[0] = p
	if xs[0] != nil {
		xs[0][0] = 1 // never runs with p: fine either way
	}
	ys[0][0] = 1
}

//pact:never write(p), store(p)
func n11(p []byte) {
	m := map[string][][]byte{"k": make([][]byte, 1)}
	xs := m["k"]
	xs[0] = p
	m["k"][0][0] = 1
}

//pact:never write(p), store(p)
func n12(p []byte) {
	xs := make([][]byte, 1)
	set := func(dst [][]byte) { dst[0] = p }
	set(xs)
	xs[0][0] = 1
}

//pact:never write(p), store(p)
func n13(p []byte) {
	xs := make([][]byte, 1)
	func(dst [][]byte) { dst[0] = p }(xs)
	xs[0][0] = 1
}

//pact:never write(p), store(p)
func n14(p []byte) {
	var arr [1][]byte
	s := arr[:]
	s[0] = p
	arr[0][0] = 1
}

//pact:never return(p), store(p)
func n15(p []byte) []byte {
	xs := make([][]byte, 1)
	ys := id(xs)
	ys[0] = p
	return xs[0]
}

//pact:never return(p), store(p)
func n16(p []byte) [][]byte {
	xs := make([][]byte, 1)
	ys := rows(xs)
	ys[0] = p
	return xs
}

type node struct {
	next *node
	buf  []byte
}

//pact:never write(p), store(p)
func n17(p []byte) {
	a := &node{}
	b := &node{next: a}
	b.next.buf = p
	a.buf[0] = 1
}

//pact:never write(p), store(p)
func n18(p []byte) {
	a := &node{}
	b := a
	b.buf = p
	a.buf[0] = 1
}

// ok*: no write to p

//pact:never write(p), store(p)
func ok01(p []byte) byte {
	xs := [][]byte{p}
	return xs[0][0]
}

//pact:never write(p), store(p)
func ok02(p []byte) []byte {
	q := append([]byte(nil), p...)
	q[0] = 1
	return q
}
