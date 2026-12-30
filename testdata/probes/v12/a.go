package v12

//pact:token linear Open(v int)

var next int

//pact:assume provides Open(v)
//pact:assume nopanic
func mk() (v int) { next++; return next }

type Closer interface {
	//pact:requires Open(v)
	Close(v int)
}

type wrapC struct{ Closer }

type T struct{ c Closer }

// m*: v stays open when the receiver is nil

func m01(c Closer) {
	v := mk()
	defer c.Close(v)
}

func m02(c Closer) {
	v := mk()
	go c.Close(v)
}

func m03(w wrapC) {
	v := mk()
	w.Close(v)
}

func m04(t *T) {
	v := mk()
	t.c.Close(v)
}

func m05(c Closer) {
	v := mk()
	Closer.Close(c, v)
}

func m06(c Closer) {
	v := mk()
	f := c.Close
	f(v)
}

func m07(cs []Closer) {
	v := mk()
	cs[0].Close(v)
}

func m08(get func() Closer) {
	v := mk()
	get().Close(v)
}

func m09[C Closer](c C) {
	v := mk()
	c.Close(v)
}

// function values with fn lines
//
//pact:fn done requires Open(v)
func with(v int, done func(v int)) { done(v) }

// ok*: receiver known non-nil

func ok01(c Closer) {
	if c == nil {
		return
	}
	v := mk()
	c.Close(v)
}

type impl struct{}

//pact:requires Open(v)
//pact:assume nopanic
func (impl) Close(v int) {
	//pact:use Open(v)
}

func ok02() {
	v := mk()
	impl{}.Close(v)
}

func ok03() {
	var c Closer = impl{}
	v := mk()
	c.Close(v)
}
