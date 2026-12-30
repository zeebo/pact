// p imports q only; the strict types live in r.
package v52

import "probe/v52q"

type Acker interface{ Ack(n int) }
type Flusher interface{ Flush(n int) }
type Committer interface{ Commit(n int) }

func t01(l *v52q.Log, n int) {
	if a, ok := v52q.Get(l).(Acker); ok {
		a.Ack(n)
	}
}

func t02(l *v52q.Log, n int) {
	if f, ok := v52q.GetHidden(l).(Flusher); ok {
		f.Flush(n)
	}
}

func t03(l *v52q.Log, n int) {
	if c, ok := v52q.GetCfg(l).(Committer); ok {
		c.Commit(n)
	}
}

// unrelated assertions must stay accepted
type Namer interface{ Name() string }

func ok1(x any) string {
	if n, ok := x.(Namer); ok {
		return n.Name()
	}
	return ""
}
