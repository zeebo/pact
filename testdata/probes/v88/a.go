// Why "never store" is not inferred for receivers like bytes.Buffer's.
package v88

type buf struct {
	b   []byte
	off int
	arr [8]byte
	nxt *buf
}

//pact:noescape x
func (x *buf) Write(p []byte) { x.b = append(x.b, p...) }

//pact:noescape x
func (x *buf) Trim() { x.b = x.b[x.off:] }

//pact:noescape x
func (x *buf) Small() { x.b = x.arr[:0] }

//pact:noescape x
func (x *buf) Loop() { x.nxt = x }

//pact:noescape x
func (x *buf) Grow(n int) {
	nb := make([]byte, len(x.b), len(x.b)+n)
	copy(nb, x.b)
	x.b = nb
}
