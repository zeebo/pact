package torture

import (
	"errors"
	"fmt"
	"iter"
	"sync"
	"unsafe"
)

//pact:token linear Open(v int)
//pact:fact Seen(v int)
//pact:token affine Tick(v int)

var next int

//pact:assume provides Open(v)
func mk() (v int) { next++; return next }

//pact:requires Open(v)
func rel(v int) {
	//pact:use Open(v)
}

//pact:owned
type box struct {
	n    int
	arr  [3]int
	m    map[string]int
	next *box
	f    func(int) int
	c    complex128
	any  interface{ String() string }
}

type gen[T any, K comparable] struct {
	items map[K]T
	list  []T
}

func (g *gen[T, K]) put(k K, v T) {
	if g.items == nil {
		g.items = map[K]T{}
	}
	g.items[k] = v
	g.list = append(g.list, v)
}

func (g gen[T, K]) all() iter.Seq2[K, T] {
	return func(yield func(K, T) bool) {
		for k, v := range g.items {
			if !yield(k, v) {
				return
			}
		}
	}
}

type color int

const (
	red color = iota
	green
	blue
	_
	last = iota << 2
)

func (c color) String() string {
	switch c {
	case red:
		return "red"
	case green, blue:
		return "gb"
	default:
		return fmt.Sprint(int(c))
	}
}

type tree struct {
	left, right *tree
	val         int
}

func (t *tree) walk(f func(int) bool) bool {
	if t == nil {
		return true
	}
	return t.left.walk(f) && f(t.val) && t.right.walk(f)
}

func weird(b *box, xs []int, ch chan int, done <-chan struct{}) (res int, err error) {
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("recovered: %v", r)
		}
	}()
	v := mk()
	defer rel(v)
	var wg sync.WaitGroup
	var mu sync.Mutex
	g := &gen[int, string]{}
	g.put("a", 1)
	for k, x := range g.all() {
		_ = k
		res += x
	}
	for i := range 3 {
		res += i
	}
outer:
	for i, x := range xs {
		switch {
		case x < 0:
			continue outer
		case x == 0:
			break outer
		case i > 10:
			goto done
		}
		select {
		case ch <- x:
		case y, ok := <-ch:
			if !ok {
				break outer
			}
			res += y
		case <-done:
			return res, errors.New("done")
		default:
		}
		wg.Add(1)
		go func(x int) {
			defer wg.Done()
			mu.Lock()
			defer mu.Unlock()
			res += x
		}(x)
	}
done:
	wg.Wait()
	var a any = b
	switch t := a.(type) {
	case nil:
	case *box:
		_ = t
	case fmt.Stringer, error:
		_ = t
	case func() int:
		res += t()
	}
	arr := [...]int{1, 2, 3, 5: 6}
	sl := arr[1:4:5]
	res += len(sl) + cap(sl) + min(1, 2, res) + max(3, res)
	clear(sl)
	p := unsafe.Pointer(&arr[0])
	_ = (*int)(unsafe.Add(p, 8))
	c := complex(1, 2)
	res += int(real(c)) + int(imag(c))
	var fn func(n int) int
	fn = func(n int) int {
		if n <= 1 {
			return 1
		}
		return n * fn(n-1)
	}
	res += fn(3)
	x, y := 1, 2
	x, y = y, x
	x <<= 1
	x |= y
	x &^= 1
	x ^= y
	res += x %
		3
	type local struct {
		a, b int
		_    [0]func()
	}
	l := local{a: 1}
	l.b++
	lp := &l
	lp.a--
	res += l.a + lp.b
	str := "héllo"
	for i, r := range str {
		res += i + int(r)
	}
	bs := []byte(str)
	res += copy(bs, "x")
	ptr := new(int)
	*ptr++
	res += *ptr
	var iface fmt.Stringer = red
	res += len(iface.String())
	t := &tree{val: 1, left: &tree{val: 0}}
	t.walk(func(n int) bool { res += n; return true })
	if _, ok := a.(*box); ok && b != nil {
		res++
	}
	func() {
		defer func() { _ = recover() }()
		var m map[string]int
		m["x"] = 1
	}()
	return res, nil
}

func variadic(prefix string, xs ...int) (n int) {
	for _, x := range xs {
		n += x
	}
	return n + len(prefix)
}

func callVariadic() int {
	return variadic("a") + variadic("b", 1, 2) + variadic("c", []int{1, 2}...)
}

type embedded struct {
	sync.Mutex
	*tree
	fmt.Stringer
	box
}

func (e *embedded) use() int {
	e.Lock()
	defer e.Unlock()
	if e.tree != nil {
		return e.val
	}
	return 0
}

func labels(n int) int {
	i := 0
loop:
	if i < n {
		i++
		goto loop
	}
	{
		goto end
	}
end:
	return i
}

func init() {
	next = labels(3)
}

var _ = func() int { return callVariadic() }()

func generic[S ~[]E, E interface{ ~int | ~string }](s S) (out E) {
	for _, e := range s {
		out += e
	}
	return out
}

func useGeneric() (int, string) {
	return generic([]int{1, 2}), generic[[]string]([]string{"a"})
}

func shadow(err error) (n int, _ error) {
	if n, err := 1, error(nil); err == nil {
		_ = n
	}
	for n := 0; n < 2; n++ {
	}
	return n, err
}
