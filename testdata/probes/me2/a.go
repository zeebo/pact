package me2

type Log struct{}

//pact:fact Durable(l *Log, n int)

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

type impl struct{ l *Log }

//pact:requires Durable(i.l, n)
func (i impl) Ack(n int) {}

// wrap2 has its own field l, which hides impl.l for selection but not for Ack.
type wrap2 struct {
	impl
	l *Log
}

// b is synced; Ack runs on a.
func confuse(a, b *Log, n int) {
	w := wrap2{impl: impl{a}, l: b}
	if b.Sync(n) == nil {
		wrap2.Ack(w, n)
	}
}

// the same call written as a method value call, for comparison
func direct(a, b *Log, n int) {
	w := wrap2{impl: impl{a}, l: b}
	if b.Sync(n) == nil {
		w.Ack(n)
	}
}
