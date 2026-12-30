// Two spellings of one call, and three of one conversion.
package ev3

type sub struct{ n int }

func (x *sub) leak() {}

type S struct{ cur *sub }

func dot(s *S)  { s.cur.leak() }
func star(s *S) { (*s.cur).leak() }

type T struct{ v int }

func (T) M() {}

func get() (T, error) { return T{}, nil }

func one() any {
	var x any = T{}
	return x
}

func two() any {
	x, _ := any(nil), 0
	var err error
	x, err = get()
	_ = err
	return x
}

func ranged(ts []T) (x any) {
	for _, x = range ts {
	}
	return
}
