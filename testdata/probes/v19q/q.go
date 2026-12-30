package v19q

type Log struct{}

//pact:fact Durable(l *Log, n int)

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

type Impl struct{ L *Log }

//pact:requires Durable(i.L, n)
func (i Impl) Ack(n int) {}
