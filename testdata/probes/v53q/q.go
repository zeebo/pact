package v53q

type Log struct{}

//pact:fact Durable(l *Log, n int)

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

// unexported, pointer receiver
type cfg struct {
	//pact:const
	l *Log
}

//pact:requires Durable(c.l, n)
func (c *cfg) Commit(n int) {}

func NewCfg(l *Log) any { return &cfg{l} }

// unexported, value receiver, returned by pointer
type val struct {
	//pact:const
	l *Log
}

//pact:requires Durable(v.l, n)
func (v val) Seal(n int) {}

func NewVal(l *Log) any { return &val{l} }

// exported, pointer receiver
type Impl struct {
	//pact:const
	L *Log
}

//pact:requires Durable(i.L, n)
func (i *Impl) Ack(n int) {}

func Get(l *Log) any { return &Impl{L: l} }

// unexported type embedded in an unexported type
type outer struct{ cfg }

func NewOuter(l *Log) any { return &outer{cfg{l}} }

// a generic unexported type
type box[T any] struct {
	//pact:const
	l *Log
	v T
}

//pact:requires Durable(b.l, n)
func (b *box[T]) Store(n int) {}

func NewBox(l *Log) any { return &box[int]{l: l} }

// a method that borrows instead of requiring
//
//pact:owned
type state struct{ term int }

//pact:reads s
func (s *state) Term() int { return s.term }

func NewState() any { return &state{} }
