package mu2

//pact:token linear Open(v int)

var next int

//pact:assume provides Open(v)
//pact:assume nopanic
func mk() (v int) { next++; return next }

type Closer interface {
	//pact:requires Open(v)
	//pact:assume nopanic
	Close(v int)
}

// c may be nil: the call panics before any Close runs, and v is never closed
func leakNilIface(c Closer) {
	v := mk()
	c.Close(v)
}

type impl struct{}

//pact:requires Open(v)
//pact:assume nopanic
func (*impl) Close(v int) {
	//pact:use Open(v)
}

// a nil *impl is fine: Close doesn't touch the receiver
func okNilPtr(p *impl) {
	v := mk()
	p.Close(v)
}

type vimpl struct{ n int }

//pact:requires Open(v)
//pact:assume nopanic
func (vimpl) Close(v int) {
	//pact:use Open(v)
}

// a nil *vimpl panics on the implicit dereference before Close runs
func leakNilValueRecv(p *vimpl) {
	v := mk()
	p.Close(v)
}

type wrap struct{ *vimpl }

func leakNilEmbedded(w wrap) {
	v := mk()
	w.Close(v)
}
