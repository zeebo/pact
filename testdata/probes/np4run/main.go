package main

import (
	"fmt"

	"probe/np4"
)

func try(name string, f func()) {
	defer func() {
		if r := recover(); r != nil {
			fmt.Printf("%s: PANIC: %v\n", name, r)
		} else {
			fmt.Printf("%s: ok\n", name)
		}
	}()
	f()
}

func main() {
	u := []any{[]int{1}}
	try("EqAny", func() { np4.EqAny(u, u) })
	try("ContainsAny", func() { np4.ContainsAny(u, []int{1}) })
	try("IndexAny", func() { np4.IndexAny(u, []int{1}) })
	m := map[int]any{1: []int{1}}
	try("MapsEq", func() { np4.MapsEq(m, m) })
	try("GenericContains", func() { np4.GenericContains(u, any([]int{1})) })
}
