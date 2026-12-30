package v03q

type Log struct{}

//pact:fact Durable(l *Log, n int)

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

type Impl struct{ L *Log }

//pact:requires Durable(i.L, n)
func (i Impl) Ack(n int) {}

// Get hides the concrete type from importers.
func Get(l *Log) any { return Impl{l} }

type hidden struct{ L *Log }

//pact:requires Durable(h.L, n)
func (h hidden) Ack(n int) {}

func GetHidden(l *Log) any { return hidden{l} }
