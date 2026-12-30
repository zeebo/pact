package nv1

var global []byte
var sink [][]byte

// ---- alias through a pointer to a local ----

//pact:never return(p)
func retViaPtr(p []byte) []byte {
	var x []byte
	q := &x
	*q = p
	return x
}

//pact:never write(p)
func writeViaPtr(p []byte) {
	var x []byte
	q := &x
	*q = p
	x[0] = 1
}

//pact:never store(p)
func storeViaPtr(p []byte) {
	var x []byte
	q := &x
	*q = p
	global = x
}

//pact:noescape p
func escViaPtr(p []byte) {
	var x []byte
	q := &x
	*q = p
	go func() { _ = x }()
}

// ---- alias through a helper that writes through a pointer ----

func setp(dst *[]byte, v []byte) { *dst = v }

//pact:never write(p)
func writeViaHelper(p []byte) {
	var x []byte
	setp(&x, p)
	x[0] = 1
}

// ---- struct field through pointer to local struct ----

type box struct{ b []byte }

//pact:never write(p)
func writeViaBoxPtr(p []byte) {
	var bx box
	q := &bx
	q.b = p
	bx.b[0] = 1
}

//pact:never return(p)
func retViaBoxPtr(p []byte) []byte {
	var bx box
	q := &bx
	q.b = p
	return bx.b
}

// ---- array element alias ----

//pact:never write(p)
func writeViaArrPtr(p []byte) {
	var arr [2][]byte
	q := &arr[0]
	*q = p
	arr[0][0] = 1
}

// ---- slice of slices alias ----

//pact:never write(p)
func writeViaSliceAlias(p []byte) {
	xs := make([][]byte, 1)
	ys := xs
	ys[0] = p
	xs[0][0] = 1
}

//pact:never return(p)
func retViaSliceAlias(p []byte) []byte {
	xs := make([][]byte, 1)
	ys := xs
	ys[0] = p
	return xs[0]
}

// ---- map alias ----

//pact:never write(p)
func writeViaMapAlias(p []byte) {
	m := map[int][]byte{}
	m2 := m
	m2[0] = p
	m[0][0] = 1
}

// ---- closure-captured variable ----

//pact:never write(p)
func writeViaClosure(p []byte) {
	var x []byte
	set := func(v []byte) { x = v }
	set(p)
	x[0] = 1
}

//pact:never return(p)
func retViaClosureParam(p []byte) []byte {
	var x []byte
	func(v []byte) { x = v }(p)
	return x
}

// ---- channel ----

//pact:never write(p)
func writeViaChan(p []byte) {
	ch := make(chan []byte, 1)
	ch <- p
	x := <-ch
	x[0] = 1
}

// ---- interface ----

//pact:never write(p)
func writeViaAny(p []byte) {
	var a any = p
	a.([]byte)[0] = 1
}

// ---- range over the param's alias, key var reuse ----

//pact:never write(p)
func writeViaRange(p [][]byte) {
	for _, row := range p {
		row[0] = 1
	}
}

// ---- min/max/clear/copy builtins ----

//pact:never write(p)
func writeViaCopyDst(p []byte, src []byte) {
	q := p[1:]
	copy(q, src)
}

//pact:never write(p)
func writeViaAppend(p []byte) []byte {
	q := p[:0]
	return append(q, 1)
}

// ---- multiple assignment ----

//pact:never write(p)
func writeViaMulti(p, o []byte) {
	a, b := o, p
	_ = a
	b[0] = 1
}

// ---- struct method with pointer receiver stores ----

type keeper struct{ kept []byte }

func (k *keeper) keep(b []byte) { k.kept = b }

//pact:noescape p
func escViaMethod(k *keeper, p []byte) { k.keep(p) }

// ---- store via append to param slice ----

//pact:noescape p
func escViaAppend(dst *[][]byte, p []byte) { *dst = append(*dst, p) }

//pact:noescape p
func escViaGlobalAppend(p []byte) { sink = append(sink, p) }

// ---- return via named result in defer ----

//pact:never return(p)
func retViaDefer(p []byte) (r []byte) {
	defer func() { r = p }()
	return nil
}

// ---- return through pointer result holder ----

//pact:never return(p)
func retViaStructPtr(p []byte) *box {
	b := &box{}
	b.b = p
	return b
}

//pact:never return(p)
func retViaNew(p []byte) *[]byte {
	q := new([]byte)
	*q = p
	return q
}
