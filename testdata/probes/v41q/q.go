// Only an unexported type has the strict method, and nothing exported mentions it.
package v41q

type Log struct{}

//pact:fact Durable(l *Log, n int)

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

type hidden struct{ l *Log }

//pact:requires Durable(h.l, n)
func (h hidden) Ack(n int) {}

func Get(l *Log) any { return hidden{l} }
