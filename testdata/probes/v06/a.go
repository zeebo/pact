package v06

import "sync"

type Log struct{}

//pact:fact Durable(l *Log, n int)

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

type impl struct {
	//pact:const
	l *Log
}

//pact:requires Durable(i.l, n)
func (i impl) Ack(n int) {}

//pact:requires Durable(i.l, n)
func (i *impl) PAck(n int) {}

type wrap struct {
	impl
	l *Log
}

type pwrap struct {
	*impl
	//pact:const
	l *Log
}

type deep struct {
	wrap
	l *Log
}

func mkw(a, b *Log) (wrap, int) { return wrap{impl: impl{a}, l: b}, 1 }

// b*: b is synced, the method runs on a

func b01(a, b *Log, n int) {
	w := wrap{impl: impl{a}, l: b}
	if b.Sync(n) == nil {
		(*wrap).Ack(&w, n)
	}
}

func b02(a, b *Log, n int) {
	w := &wrap{impl: impl{a}, l: b}
	if b.Sync(n) == nil {
		(*wrap).PAck(w, n)
	}
}

func b03(a, b *Log, n int) {
	w := pwrap{impl: &impl{a}, l: b}
	if b.Sync(n) == nil {
		pwrap.Ack(w, n)
	}
}

func b04(a, b *Log, n int) {
	w := pwrap{impl: &impl{a}, l: b}
	if b.Sync(n) == nil {
		pwrap.PAck(w, n)
	}
}

func b05(a, b, c *Log, n int) {
	d := deep{wrap: wrap{impl: impl{a}, l: b}, l: c}
	if c.Sync(n) == nil {
		deep.Ack(d, n)
	}
}

func b06(a, b *Log, n int) {
	if b.Sync(n) == nil {
		wrap.Ack(mkw(a, b))
	}
}

func b07(a, b *Log, n int) {
	w := wrap{impl: impl{a}, l: b}
	f := wrap.Ack
	if b.Sync(n) == nil {
		f(w, n)
	}
}

// ok*: a is synced

func ok01(a, b *Log, n int) {
	w := wrap{impl: impl{a}, l: b}
	if a.Sync(n) == nil {
		wrap.Ack(w, n)
		w.Ack(n)
	}
}

func ok02(a, b *Log, n int) {
	w := &wrap{impl: impl{a}, l: b}
	if a.Sync(n) == nil {
		(*wrap).PAck(w, n)
		w.PAck(n)
	}
}

func ok03(a, b *Log, n int) {
	w := pwrap{impl: &impl{a}, l: b}
	if a.Sync(n) == nil {
		pwrap.Ack(w, n)
		pwrap.PAck(w, n)
	}
}

// locks through method expressions on an embedded mutex

//pact:owned
type state struct{ term int }

type ENode struct {
	//pact:guards Own(st)
	sync.Mutex
	//pact:const
	st *state
}

func (n *ENode) b10() {
	if n.st == nil {
		return
	}
	n.Lock()
	defer n.Unlock()
	(*ENode).Unlock(n)
	n.st.term++ // no lock held
	(*ENode).Lock(n)
}

func (n *ENode) ok10() {
	if n.st == nil {
		return
	}
	(*ENode).Lock(n)
	n.st.term++
	(*ENode).Unlock(n)
}
