// Generic helpers that build new values, instantiated with a type that has a
// const field. None of them overwrites an existing Replica.
package v37

import (
	"maps"
	"slices"
)

type Log struct{}

type Replica struct {
	//pact:const
	log *Log
	id  int
}

func Map[T, U any](s []T, f func(T) U) []U {
	out := make([]U, len(s))
	for i, v := range s {
		out[i] = f(v)
	}
	return out
}

func MapAppend[T, U any](s []T, f func(T) U) []U {
	out := make([]U, 0, len(s))
	for _, v := range s {
		out = append(out, f(v))
	}
	return out
}

func Filter[T any](s []T, keep func(T) bool) []T {
	var out []T
	for _, v := range s {
		if keep(v) {
			out = append(out, v)
		}
	}
	return out
}

func Fill[T any](n int, v T) []T {
	out := make([]T, n)
	for i := range out {
		out[i] = v
	}
	return out
}

func Values[K comparable, V any](m map[K]V) []V {
	out := make([]V, 0, len(m))
	for _, v := range m {
		out = append(out, v)
	}
	return out
}

func Ptr[T any](v T) *T {
	p := new(T)
	*p = v
	return p
}

func Reversed[T any](s []T) []T {
	out := make([]T, len(s))
	copy(out, s)
	for i, j := 0, len(out)-1; i < j; i, j = i+1, j-1 {
		out[i], out[j] = out[j], out[i]
	}
	return out
}

type Stack[T any] struct{ items []T }

func (s *Stack[T]) Push(v T) { s.items = append(s.items, v) }

func (s *Stack[T]) Len() int { return len(s.items) }

// user helpers

func u01(ls []*Log) []Replica { return Map(ls, func(l *Log) Replica { return Replica{log: l} }) }

func u02(ls []*Log) []Replica {
	return MapAppend(ls, func(l *Log) Replica { return Replica{log: l} })
}

func u03(rs []Replica) []Replica { return Filter(rs, func(r Replica) bool { return r.id > 0 }) }

func u04(l *Log) []Replica { return Fill(3, Replica{log: l}) }

func u05(m map[string]Replica) []Replica { return Values(m) }

func u06(l *Log) *Replica { return Ptr(Replica{log: l}) }

func u07(rs []Replica) []Replica { return Reversed(rs) }

func u08(s *Stack[Replica], l *Log) { s.Push(Replica{log: l}) }

func u09(s *Stack[Replica]) int { return s.Len() }

// standard library

func s01(rs []Replica) []Replica { return slices.Clone(rs) }

func s02(rs []Replica) []Replica { return slices.Concat(rs, rs) }

func s03(rs []Replica) []Replica { return slices.Collect(slices.Values(rs)) }

func s04(rs []Replica) []Replica { return slices.Repeat(rs, 2) }

func s05(rs []Replica) []Replica { return slices.Grow(rs, 4) }

func s06(rs []Replica) int {
	return slices.IndexFunc(rs, func(r Replica) bool { return r.id == 1 })
}

func s07(rs []Replica) bool {
	return slices.ContainsFunc(rs, func(r Replica) bool { return r.id == 1 })
}

func s08(m map[string]Replica) []Replica { return slices.Collect(maps.Values(m)) }

func s09(rs []Replica) []Replica {
	return slices.SortedFunc(slices.Values(rs), func(a, b Replica) int { return a.id - b.id })
}

func s10(m map[string]Replica) map[string]Replica { return maps.Clone(m) }

func s11(rs []Replica) (n int) {
	for range slices.Chunk(rs, 2) {
		n++
	}
	return
}

func s12(rs []Replica) []Replica { return slices.Clip(rs) }

func s13(rs []Replica) []Replica { return slices.AppendSeq([]Replica(nil), slices.Values(rs)) }

func s14(rs []Replica) []Replica { return append([]Replica(nil), rs...) }

func s15(rs []Replica) []Replica { return slices.Insert(slices.Clone(rs), 0, Replica{}) }
