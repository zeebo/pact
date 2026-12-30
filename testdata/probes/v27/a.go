package v27

import (
	"iter"
	"slices"
)

type Log struct{}

//pact:fact Durable(l *Log, n int)

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

type Replica struct {
	//pact:const
	log *Log
	id  int
}

//pact:requires Durable(r.log, n)
func (r *Replica) ack(n int) {}

func appendAll[S ~[]E, E any](s S, vs ...E) S { return append(s, vs...) }

func appendOne[E any](s []E, v E) []E { return append(s, v) }

func appendSeq[E any](s []E, seq iter.Seq[E]) []E {
	for v := range seq {
		s = append(s, v)
	}
	return s
}

func fill[E any](s []E, v E) {
	for i := range s {
		s[i] = v
	}
}

func fillS[S ~[]E, E any](s S, v E) {
	for i := range s {
		s[i] = v
	}
}

func t01(rs []Replica, n int, seq iter.Seq[Replica]) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	rs = slices.AppendSeq(rs[:0], seq)
	r.ack(n)
}

func t02(rs []Replica, n int, seq iter.Seq[Replica]) {
	if len(rs) < 2 {
		return
	}
	r := &rs[1]
	if r.log.Sync(n) != nil {
		return
	}
	short := rs[:1]
	_ = slices.AppendSeq(short, seq)
	r.ack(n)
}

func t03(rs []Replica, n int, o Replica) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	rs = appendAll(rs[:0], o)
	r.ack(n)
}

func t04(rs []Replica, n int, o Replica) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	rs = appendOne(rs[:0], o)
	r.ack(n)
}

func t05(rs []Replica, n int, seq iter.Seq[Replica]) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	rs = appendSeq(rs[:0], seq)
	r.ack(n)
}

func t06(rs []Replica, n int, o Replica) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	fill(rs, o)
	r.ack(n)
}

func t07(rs []Replica, n int, o Replica) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	fillS(rs, o)
	r.ack(n)
}

func t08(rs []Replica, n int, o Replica) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	rs = slices.Insert(rs[:0], 0, o)
	r.ack(n)
}

func t09(rs []Replica, n int, other []Replica) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	rs = slices.AppendSeq(rs[:0], slices.Values(other))
	r.ack(n)
}

// fine: nothing existing is overwritten
func ok01(seq iter.Seq[Replica]) []Replica { return slices.Collect(seq) }

func ok02(rs []Replica, seq iter.Seq[Replica]) []Replica {
	return slices.AppendSeq(slices.Clip(rs), seq)
}

func ok03(seq iter.Seq[Replica]) []Replica { return slices.AppendSeq([]Replica(nil), seq) }

func ok04(rs []Replica) []Replica { return slices.Concat(rs, rs) }
