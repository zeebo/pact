package inv2

import "strconv"

type Pos struct {
	//pact:invariant v > 0
	v int
}

type twin struct{ v int }

type Outer struct {
	Pos
	arr [2]Pos
	ps  []Pos
	m   map[string]Pos
	pp  *Pos
}

// every function below can leave a Pos with v <= 0

func b01(p *Pos)    { *p = Pos{} }
func b02() Pos      { return Pos(twin{}) }
func b06(o *Outer)  { o.v = 0 }
func b07(o *Outer)  { o.arr[0].v = 0 }
func b07b(o *Outer) { o.ps[0].v = 0 }
func b07c(o *Outer) { o.pp.v = 0 }
func b08(p *Pos) {
	for _, p.v = range []int{0} {
	}
}
func b09(p *Pos)  { p.v-- }
func b09b(p *Pos) { p.v -= 5 }
func b09c(p *Pos) { p.v *= -1 }
func b12(p *Pos, s string) (err error) {
	p.v, err = strconv.Atoi(s)
	return err
}
func b13(p *Pos, m map[string]int) {
	var ok bool
	p.v, ok = m["k"]
	_ = ok
}
func b13b(p *Pos, ch chan int) { p.v = <-ch }
func b14(p *Pos, ch chan int) {
	select {
	case p.v = <-ch:
	default:
	}
}
func b20(p *Pos, n int)  { p.v = n }
func b21(p *Pos, q *int) { p.v = *q }
func b22(p *Pos) {
	func() { p.v = -1 }()
}
func b23(p *Pos) {
	f := func() { p.v = -1 }
	f()
}
func b24(p *Pos) {
	go func() { p.v = -1 }()
}
func b25(p *Pos) {
	defer func() { p.v = -1 }()
}
func b26(o *Outer)        { o.Pos = Pos{} }
func b27(o *Outer)        { o.arr = [2]Pos{} }
func b28(o *Outer)        { o.ps = make([]Pos, 3) }
func b29(o *Outer)        { o.m["x"] = Pos{} }
func b30(o *Outer)        { o.pp = new(Pos) }
func b31(o *Outer)        { o.pp = &Pos{} }
func b32(o *Outer)        { *o = Outer{} }
func b33(p *Pos)          { p.v = 1; p.v = p.v - 1 }
func b34(p *Pos, u uint8) { p.v = int(u) }
func b35(p *Pos, n int) {
	if n >= 0 {
		p.v = n
	}
}
func b36(p *Pos, s []int) { p.v = len(s) }
func b37(ps []Pos)        { ps = append(ps, Pos{}) }
func b38(ps []Pos, n int) { ps[0] = Pos{v: n} }
func b39(x any) Pos       { return x.(Pos) }
func b40(p *Pos)          { (*twin)(p).v = 0 }
func b41(p *Pos) *int     { return &p.v }
func b42(p *Pos)          { q := &p.v; *q = 0 }
func setInt(q *int)       { *q = 0 }
func b43(p *Pos)          { setInt(&p.v) }
