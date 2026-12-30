package v76q

type Reg[T any] struct{ Items []any }

func (r *Reg[T]) Get(i int) T { return r.Items[i].(T) }

func (r *Reg[T]) First() T { return r.Get(0) }

func (r *Reg[T]) Try(i int) (t T, ok bool) {
	t, ok = r.Items[i].(T)
	return
}

func Via[T any](r *Reg[T]) T { return r.Get(0) }

type Two[A, B any] struct{ X any }

func (p Two[A, B]) Second() B { return p.X.(B) }

type Wrap[U any] struct{ Reg[U] }

type Maybe[T any] struct{ v any }

func Some[T any](v any) Maybe[T] { return Maybe[T]{v} }

func (m Maybe[T]) Or(d T) T {
	if t, ok := m.v.(T); ok {
		return t
	}
	return d
}

func Cast[T any](x any) T { return x.(T) }

func CastVia[T any](x any) T { return Cast[T](x) }
