package mu1

import "runtime"

//pact:token linear Open(v int)

var next int

//pact:assume provides Open(v)
//pact:assume nopanic
func mk() (v int) { next++; return next }

//pact:requires Open(v)
//pact:assume nopanic
func rel(v int) {
	//pact:use Open(v)
}

//pact:assume borrows Open(v)
//pact:assume nopanic
func use(v int) {}

//pact:assume nopanic
func b() bool { return next%2 == 0 }

//pact:assume nopanic
func pick() int { return next }

var hook func()

func risky() { hook() }

// Every function below double-releases, leaks, or uses after release on some path.

func m01() {
	v := mk()
	i := 0
loop:
	rel(v)
	i++
	if i < 2 {
		goto loop
	}
}

func m02(n int) {
	v := mk()
	switch n {
	case 0:
		rel(v)
		fallthrough
	case 1:
		rel(v)
	default:
		rel(v)
	}
}

func m05() {
	v := mk()
	w := v
	rel(v)
	rel(w)
}

func m06() {
	v := mk()
	f := func() { rel(v) }
	f()
	f()
}

func m08() {
	s := struct{ v int }{mk()}
	rel(s.v)
	rel(s.v)
}

func m10() {
	v := mk()
	v = mk()
	rel(v)
}

func m18a() {
	var v int
	c1 := b()
	if c1 {
		v = mk()
	}
	c1 = b()
	if c1 {
		rel(v)
	}
}

func m18b() {
	var v int
	c := b()
	p := &c
	if c {
		v = mk()
	}
	*p = !c
	if c {
		rel(v)
	}
}

func m18c() {
	var v int
	var s struct{ c bool }
	s.c = b()
	if s.c {
		v = mk()
	}
	s.c = !s.c
	if s.c {
		rel(v)
	}
}

func m18d() {
	var v int
	n := pick()
	if n > 0 {
		v = mk()
	}
	n--
	if n > 0 {
		rel(v)
	}
}

func m18e() {
	var v int
	c := b()
	flip := func() { c = !c }
	if c {
		v = mk()
	}
	flip()
	if c {
		rel(v)
	}
}

func m18f(c bool) {
	var v int
	if c {
		v = mk()
	}
	func() { c = !c }()
	if c {
		rel(v)
	}
}

func m19() {
	v := mk()
	defer rel(v)
	v = mk()
}

func m20() {
	v := mk()
	defer func() { rel(v) }()
	v = mk()
}

func m26(n int) {
	switch v := mk(); n {
	case 0:
		rel(v)
	}
}

func m33() {
	v := mk()
	for i := 0; i < 3; i++ {
		rel(v)
	}
}

func m35(c bool) {
	v := mk()
	if c {
		goto end
	}
	rel(v)
end:
}

func m38() {
	v := mk()
	func() { defer rel(v) }()
	rel(v)
}

func m39() {
	v := mk()
	runtime.Goexit()
	rel(v)
}

func m40() {
	for {
		v := mk()
		if b() {
			break
		}
		rel(v)
	}
}

func m51() {
	v := mk()
	rel(v)
	use(v)
}

func m52() {
	v := mk()
outer:
	for i := 0; i < 2; i++ {
		for j := 0; j < 2; j++ {
			if b() {
				continue outer
			}
			rel(v)
			return
		}
	}
}

func m53(ch chan int) {
	v := mk()
	select {
	case <-ch:
		rel(v)
	case ch <- 1:
	}
}

func m54() {
	v := mk()
	defer func() {
		if r := recover(); r != nil {
			return
		}
		rel(v)
	}()
	risky()
}

func m55() (err error) {
	v := mk()
	defer func() {
		if err == nil {
			rel(v)
		}
	}()
	if b() {
		return nil
	}
	rel(v)
	return nil
}

func m56() {
	v := mk()
	for i := range 3 {
		if i == 1 {
			rel(v)
		}
	}
	rel(v)
}

func m57(xs []int) {
	v := mk()
	for range xs {
		rel(v)
		v = mk()
	}
}

func m58() {
	a, c := mk(), mk()
	a, c = c, a
	rel(a)
	rel(a)
	_ = c
}

func m59() {
	v := mk()
	var p *int = &v
	rel(*p)
	rel(v)
}

func m60() {
	v := mk()
	g := func(x int) { rel(x) }
	g(v)
	g(v)
}

type holder struct{ v int }

func (h holder) close() { rel(h.v) }

func m61() {
	h := holder{mk()}
	h.close()
	h.close()
}

func m62() {
	v := mk()
	defer rel(v)
	func() {
		defer func() { recover() }()
		rel(v)
		risky()
	}()
}
