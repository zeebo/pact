// Guards for never-alias: correct code under never write / never return that
// stores the parameter in a local container. Accepted at 6d67920; has to stay so.
package v40

import (
	"bytes"
	"slices"
)

type rows [][]byte

//pact:never write(p)
func g01(p []byte) {
	xs := make([][]byte, 1)
	ys := slices.Clone(xs) // a copy of the slots: ys[0] = p doesn't reach xs
	ys[0] = p
	if xs[0] != nil {
		xs[0][0] = 1
	}
}

//pact:never write(p)
func g02(p []byte) int {
	xs := make([][]byte, 1)
	ys := rows(xs)
	ys[0] = p
	return len(xs[0]) // reads only
}

//pact:never write(p)
func g03(p []byte) []byte {
	q := bytes.Clone(p)
	q[0] = 1
	return q
}

//pact:never write(p)
func g04(p []byte) byte {
	grid := [][][]byte{make([][]byte, 1)}
	for _, row := range grid {
		row[0] = p
	}
	return grid[0][0][0]
}

//pact:never write(p)
func g05(p []byte) {
	other := make([][]byte, 1)
	other[0] = make([]byte, 1)
	xs := make([][]byte, 1)
	xs[0] = p
	other[0][0] = 1 // a different container
}

//pact:never write(p)
func g06(p []byte, n int) int {
	xs := make([][]byte, 1)
	set := func(dst [][]byte) int { dst[0] = p; return len(dst) }
	return set(xs) + n
}

//pact:never return(p)
func g07(p []byte) int {
	xs := make([][]byte, 1)
	ys := rows(xs)
	ys[0] = p
	return len(xs)
}

//pact:never return(p)
func g08(p []byte) [][]byte {
	xs := make([][]byte, 1)
	ys := slices.Clone(xs)
	ys[0] = p
	return xs
}
