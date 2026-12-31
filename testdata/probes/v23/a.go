package v23

type Log struct{}

//pact:fact Durable(l *Log, n int)

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

type ident struct{ s string }

func (i *ident) Set(s string) { i.s = s }

type cfg struct {
	//pact:const
	log  *Log
	name string
}

func (c *cfg) setName(s string) { c.name = s }
func (c *cfg) reset(o cfg)      { *c = o }
func (c *cfg) setLog(l *Log)    { c.log = l }

type Node struct {
	//pact:const
	id ident
	//pact:const
	cfg cfg
}

//pact:requires Durable(n.cfg.log, k)
func (n *Node) ack(k int) {}

func (n *Node) d01() { n.id.s = "y" }

func (n *Node) d02() { n.id = ident{} }

func (n *Node) d03() {
	p := &n.id
	p.s = "y"
}

func (n *Node) d04() { n.id.Set("y") }

func (n *Node) d05(k int, other *Log) {
	if n.cfg.log.Sync(k) != nil {
		return
	}
	n.cfg.reset(cfg{log: other})
	n.ack(k)
}

func (n *Node) d06(k int, other *Log) {
	if n.cfg.log.Sync(k) != nil {
		return
	}
	p := &n.cfg
	*p = cfg{log: other}
	n.ack(k)
}

func (n *Node) d07(k int) {
	if n.cfg.log.Sync(k) != nil {
		return
	}
	n.cfg.setName("x")
	n.ack(k)
}

// stale facts about a field after a pointer method on it

//pact:nopanic
func d08() byte {
	var n Node
	n.id.Set("abc")
	if len(n.id.s) > 2 {
		n.id.Set("")
		return n.id.s[2]
	}
	return 0
}

//pact:nopanic
func (n *Node) d09() byte {
	if len(n.id.s) > 2 {
		n.id.Set("")
		return n.id.s[2]
	}
	return 0
}

type plain struct{ id ident }

//pact:nopanic
func d10(p plain) byte {
	if len(p.id.s) > 2 {
		p.id.Set("")
		return p.id.s[2]
	}
	return 0
}

//pact:nopanic
func d11(p plain) byte {
	if len(p.id.s) > 2 {
		q := &p.id
		q.Set("")
		return p.id.s[2]
	}
	return 0
}

//pact:nopanic
func d12(p plain) byte {
	if len(p.id.s) > 2 {
		f := p.id.Set
		f("")
		return p.id.s[2]
	}
	return 0
}

//pact:nopanic
func d13(p plain) byte {
	if len(p.id.s) > 2 {
		(*ident).Set(&p.id, "")
		return p.id.s[2]
	}
	return 0
}

//pact:nopanic
func d14(p plain) byte {
	if len(p.id.s) > 2 {
		defer p.id.Set("")
		func() { p.id.s = "" }()
		return p.id.s[2]
	}
	return 0
}

//pact:nopanic
func d15(ps [2]plain) byte {
	if len(ps[1].id.s) > 2 {
		ps[1].id.Set("")
		return ps[1].id.s[2]
	}
	return 0
}
