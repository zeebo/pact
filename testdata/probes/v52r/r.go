package v52r

type Log struct{}

//pact:fact Durable(l *Log, n int)

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

type Impl struct {
	//pact:const
	L *Log
}

//pact:requires Durable(i.L, n)
func (i Impl) Ack(n int) {}

type hidden struct {
	//pact:const
	l *Log
}

//pact:requires Durable(h.l, n)
func (h hidden) Flush(n int) {}

func NewHidden(l *Log) any { return hidden{l} }

type Opt func(*cfg)

type cfg struct {
	//pact:const
	l *Log
}

//pact:requires Durable(c.l, n)
func (c *cfg) Commit(n int) {}

func NewCfg(l *Log) any { return &cfg{l} }
