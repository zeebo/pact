// A requires line about a field of a pointer receiver.
package v55

type Log struct{}

//pact:fact Durable(l *Log, n int)

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

// the field is not const
type pimpl struct{ l *Log }

//pact:requires Durable(i.l, n)
func (i *pimpl) Ack(n int) {}

// the field is const
type cimpl struct {
	//pact:const
	l *Log
}

//pact:requires Durable(i.l, n)
func (i *cimpl) Ack(n int) {}

// a parameter instead of a receiver
//
//pact:requires Durable(p.l, n)
func ackP(p *pimpl, n int) {}

// d*: nothing was synced

func d01(l *Log, n int) { (&pimpl{l}).Ack(n) }

func d02(p *pimpl, n int) { p.Ack(n) }

func d03(l *Log, n int) {
	p := &pimpl{l}
	p.Ack(n)
}

func d04(p *pimpl, n int) { ackP(p, n) }

func d05(l *Log, n int) { (&cimpl{l}).Ack(n) }

func d06(p *cimpl, n int) { p.Ack(n) }

// ok*: synced first

func ok1(p *pimpl, n int) {
	if p.l.Sync(n) == nil {
		p.Ack(n)
	}
}

func ok2(p *cimpl, n int) {
	if p.l.Sync(n) == nil {
		p.Ack(n)
	}
}
