// The helpers of v37 written without type parameters.
package v38

type Log struct{}

type Replica struct {
	//pact:const
	log *Log
	id  int
}

func p01(ls []*Log) []Replica {
	out := make([]Replica, len(ls))
	for i, l := range ls {
		out[i] = Replica{log: l}
	}
	return out
}

func p02(ls []*Log) []Replica {
	out := make([]Replica, 0, len(ls))
	for _, l := range ls {
		out = append(out, Replica{log: l})
	}
	return out
}

func p03(rs []Replica) []Replica {
	var out []Replica
	for _, r := range rs {
		if r.id > 0 {
			out = append(out, r)
		}
	}
	return out
}

func p04(l *Log) *Replica {
	p := new(Replica)
	*p = Replica{log: l}
	return p
}

func p05(rs []Replica) []Replica {
	out := make([]Replica, len(rs))
	copy(out, rs)
	for i, j := 0, len(out)-1; i < j; i, j = i+1, j-1 {
		out[i], out[j] = out[j], out[i]
	}
	return out
}

func p06(l *Log) [2]Replica {
	var a [2]Replica
	a[0] = Replica{log: l}
	return a
}

func p07(l *Log) Replica {
	var r Replica
	r = Replica{log: l}
	return r
}

func p08(m map[string]Replica, l *Log) { m["a"] = Replica{log: l} }

func p09(l *Log) *Replica {
	r := &Replica{}
	*r = Replica{log: l}
	return r
}

func p10(l *Log) []Replica {
	out := []Replica{{}, {}}
	out[1] = Replica{log: l}
	return out
}

// whole-struct writes into a field or an array element, through a pointer

type cell struct{ v Replica }

func (c *cell) set(v Replica) { c.v = v }

type pair struct{ a, b Replica }

func (p *pair) swap() { p.a, p.b = p.b, p.a }

type arr struct{ xs [2]Replica }

func (a *arr) put(i int, v Replica) { a.xs[i&1] = v }

func setArr(p *[2]Replica, v Replica) { p[0] = v }

func setLocal(v Replica) cell {
	var c cell
	c.v = v
	return c
}

//pact:on copy never
type Once struct{ done bool }

type cellO struct{ v Once }

func (c *cellO) both() [2]Once { return [2]Once{c.v, c.v} }

func (c *cellO) send(ch chan Once) { ch <- c.v }
