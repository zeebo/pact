package v25

type Log struct{}

//pact:fact Durable(l *Log, n int)

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

type T struct{}

//pact:requires n > 0
func (T) Need(n int) {}

//pact:requires n > 0
func (*T) PNeed(pad, n int) {}

//pact:requires b > 0
func need2(a, b int) {}

func two() (int, int)   { return 1, 0 }
func twoOK() (int, int) { return 0, 1 }
func tAnd() (T, int)    { return T{}, 0 }

//pact:requires len(xs) >= 2
//pact:nopanic
func second(xs ...string) string { return xs[1] }

//pact:requires len(xs) >= 1
//pact:nopanic
func (T) First(pad int, xs ...int) int { return xs[0] }

type impl struct {
	//pact:const
	l *Log
}

//pact:requires Durable(i.l, n)
func (i impl) Ack(n int) {}

type wrap struct {
	impl
	l *Log
}

// g*: must be reported

func g01() { go T.Need(T{}, 0) }
func g02(t *T) {
	if t != nil {
		go (*T).PNeed(t, 1, 0)
	}
}
func g03()    { go need2(two()) }
func g04()    { go T.Need(tAnd()) }
func g05()    { go second("ab") }
func g06()    { go second() }
func g07(t T) { go t.First(1) }
func g08(t T) { go T.First(t, 1) }
func g09(a, b *Log, n int) {
	w := wrap{impl: impl{a}, l: b}
	if b.Sync(n) == nil {
		go wrap.Ack(w, n)
	}
}
func g10(a, b *Log, n int) {
	w := wrap{impl: impl{a}, l: b}
	if b.Sync(n) == nil {
		go w.Ack(n)
	}
}
func g11(s []string) { go second(s...) }
func g12()           { defer second("ab") }
func g13(t T)        { defer t.First(1) }

// ok*: fine

func ok01() { go T.Need(T{}, 1) }
func ok02(t *T) {
	if t != nil {
		go (*T).PNeed(t, 0, 1)
	}
}
func ok03()    { go need2(twoOK()) }
func ok04()    { go second("a", "b") }
func ok05(t T) { go t.First(1, 2) }
func ok06(a, b *Log, n int) {
	w := wrap{impl: impl{a}, l: b}
	if a.Sync(n) == nil {
		go wrap.Ack(w, n)
	}
}
func ok07(s []string) {
	if len(s) >= 2 {
		go second(s...)
	}
}
func ok08(t T) { go T.First(t, 1, 2) }
