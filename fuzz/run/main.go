package main

import (
	"fmt"
	"math/rand/v2"
	"os"
	"strings"

	"pz/gen"
)

func safely(f func()) (p any) { defer func() { p = recover() }(); f(); return nil }

func main() {
	data, _ := os.ReadFile(os.Args[1])
	rej := map[string]bool{}
	for _, l := range strings.Fields(string(data)) {
		rej[l] = true
	}
	tally := func(kind string, n int, try func(i int) string, skipRej func(int) bool) {
		acc, bad, rb := 0, 0, 0
		for i := range n {
			name := fmt.Sprint(kind, i)
			if rej[name] && skipRej != nil && skipRej(i) {
				continue
			}
			why := ""
			for k := 0; k < 1500 && why == ""; k++ {
				why = try(i)
			}
			if rej[name] {
				if why != "" {
					rb++
				}
				continue
			}
			acc++
			if why != "" {
				if bad++; bad <= 6 {
					fmt.Println("UNSOUND", name, why)
				}
			}
		}
		fmt.Printf("%s: accepted %d (violating: %d) rejected %d (violating when run: %d)\n", kind, acc, bad, n-acc, rb)
	}
	tally("F", len(gen.F), func(i int) string { gen.Reset(); safely(gen.F[i]); return gen.Check() }, nil)
	big := make([]int, 260)
	tally("G", len(gen.G), func(i int) string {
		gen.Reset()
		var sz int
		switch rand.IntN(10) {
		case 0:
			sz = 128 + rand.IntN(4)
		case 1:
			sz = 256 + rand.IntN(4)
		default:
			sz = rand.IntN(5)
		}
		s := big[:sz]
		if p := safely(func() { gen.G[i](s, rand.IntN(9)-2, rand.IntN(9)-2, rand.IntN(9)-2) }); p != nil {
			return fmt.Sprint(p)
		}
		return ""
	}, func(i int) bool { return gen.GMayFatal[i] })
	tally("H", len(gen.H), func(i int) string {
		gen.Reset()
		c := make(gen.Ch, 50)
		if p := safely(func() { gen.H[i](c) }); p != nil {
			return fmt.Sprint(p)
		}
		return gen.CheckOwn()
	}, nil)
	tally("N", len(gen.N), func(i int) string {
		gen.Reset()
		p := []byte("hello wide world")
		var r []byte
		safely(func() { r = gen.N[i](p) })
		return gen.CheckNever(p, r, gen.NFlags[i])
	}, nil)
	tally("C", len(gen.C), func(i int) string {
		gen.Reset()
		cs := gen.NewCStore()
		it := gen.NewCIter()
		var rb []byte
		var rm map[string]int
		if p := safely(func() { rb, rm = gen.C[i](cs, it) }); p != nil {
			return fmt.Sprint(p)
		}
		return gen.CheckConfined(cs, it, rb, rm, nil)
	}, nil)
}
