package main

import (
	"fmt"
	"os"
)

func run(n int, f func()) { f() }

func mk() (int, func()) { return 0, func() { panic("boom") } }

func tupleFn() { run(mk()) }

type F func()

func (f F) Run(g func()) { g() }

func safe() {}

func methodExprFn() { F.Run(safe, func() { panic("x") }) }

func nilIfaceMethodValue(e error) func() string { return e.Error }

type big [1 << 28]int64

func makeBig(n int) int { return len(make([]big, n)) }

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
	try("tupleFn", tupleFn)
	try("methodExprFn", methodExprFn)
	try("nilIfaceMethodValue", func() { nilIfaceMethodValue(nil) })
	n := 1 << 20
	if len(os.Args) > 5 {
		n = 3
	}
	try("makeBig", func() { makeBig(n) })
}
