package v26

import (
	"math/rand/v2"
	"reflect"
	"slices"
	"sort"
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

type byID []Replica

func (b byID) Len() int           { return len(b) }
func (b byID) Less(i, j int) bool { return b[i].id < b[j].id }
func (b byID) Swap(i, j int)      { b[i], b[j] = b[j], b[i] }

func cmpID(a, b Replica) int { return a.id - b.id }

// each takes r := &rs[0], syncs r.log, moves another Replica into rs[0], then acks

func s01(rs []Replica, n int) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	sort.Slice(rs, func(i, j int) bool { return rs[i].id < rs[j].id })
	r.ack(n)
}

func s02(rs []Replica, n int) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	sort.SliceStable(rs, func(i, j int) bool { return rs[i].id < rs[j].id })
	r.ack(n)
}

func s03(rs []Replica, n int) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	sort.Sort(byID(rs))
	r.ack(n)
}

func s04(rs []Replica, n int) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	slices.SortFunc(rs, cmpID)
	r.ack(n)
}

func s05(rs []Replica, n int) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	slices.SortStableFunc(rs, cmpID)
	r.ack(n)
}

func s06(rs []Replica, n int) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	rand.Shuffle(len(rs), reflect.Swapper(rs))
	r.ack(n)
}

func s07(rs []Replica, n int) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	rs = slices.Delete(rs, 0, 1)
	r.ack(n)
}

func s08(rs []Replica, n int) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	rs = slices.DeleteFunc(rs, func(x Replica) bool { return x.id == 0 })
	r.ack(n)
}

func s09(rs []Replica, n int) {
	if len(rs) < 2 {
		return
	}
	r := &rs[1]
	if r.log.Sync(n) != nil {
		return
	}
	rs = slices.CompactFunc(rs, func(a, b Replica) bool { return a.id == b.id })
	r.ack(n)
}

func s10(rs []Replica, n int, o Replica) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	rs = slices.Replace(rs, 0, 1, o)
	r.ack(n)
}

func s11(rs []Replica, n int) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	reflect.ValueOf(rs).Index(0).Set(reflect.ValueOf(rs).Index(1))
	r.ack(n)
}

func s12(rs []Replica, n int) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	reflect.Copy(reflect.ValueOf(rs), reflect.ValueOf(rs[1:]))
	r.ack(n)
}

func s13(rs []Replica, n int, seq func(yield func(Replica) bool)) {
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

func s14(rs []Replica, n int) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	rand.Shuffle(len(rs), func(i, j int) { rs[i], rs[j] = rs[j], rs[i] })
	r.ack(n)
}

func s15(rs []Replica, n int) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	slices.Reverse(rs)
	r.ack(n)
}

func s16(rs []Replica, n int) {
	if len(rs) < 2 {
		return
	}
	r := &rs[0]
	if r.log.Sync(n) != nil {
		return
	}
	sort.Stable(sort.Reverse(byID(rs)))
	r.ack(n)
}
