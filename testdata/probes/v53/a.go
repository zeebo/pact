package v53

import "probe/v53q"

type Committer interface{ Commit(n int) }
type Sealer interface{ Seal(n int) }
type Acker interface{ Ack(n int) }
type Storer interface{ Store(n int) }
type Termer interface{ Term() int }

func t01(l *v53q.Log, n int) {
	if c, ok := v53q.NewCfg(l).(Committer); ok {
		c.Commit(n)
	}
}

func t02(l *v53q.Log, n int) {
	if s, ok := v53q.NewVal(l).(Sealer); ok {
		s.Seal(n)
	}
}

func t03(l *v53q.Log, n int) {
	if a, ok := v53q.Get(l).(Acker); ok {
		a.Ack(n)
	}
}

func t04(l *v53q.Log, n int) {
	if c, ok := v53q.NewOuter(l).(Committer); ok {
		c.Commit(n)
	}
}

func t05(l *v53q.Log, n int) {
	if s, ok := v53q.NewBox(l).(Storer); ok {
		s.Store(n)
	}
}

func t06() int {
	if t, ok := v53q.NewState().(Termer); ok {
		return t.Term() // reads an owned state with no permit
	}
	return 0
}
