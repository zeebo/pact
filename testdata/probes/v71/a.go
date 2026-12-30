// Strict methods reached through types that have no name, in one package.
package v71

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

type other struct{}

func (other) Name() string { return "x" }

type Acker interface{ Ack(n int) }

type AckNamer interface {
	Ack(n int)
	Name() string
}

// the assertion target is implemented by the unnamed struct only
func u01(l *Log, n int) {
	var x any = struct {
		impl
		other
	}{impl{l}, other{}}
	x.(AckNamer).Ack(n)
}

func u02(l *Log, n int) {
	var x any = &struct {
		impl
		other
	}{impl{l}, other{}}
	if a, ok := x.(AckNamer); ok {
		a.Ack(n)
	}
}

func u03(l *Log, n int) {
	var x any = struct {
		impl
		other
	}{impl{l}, other{}}
	switch a := x.(type) {
	case AckNamer:
		a.Ack(n)
	}
}

// through an interface that already has Name
func u04(l *Log, n int) {
	var x interface{ Name() string } = struct {
		impl
		other
	}{impl{l}, other{}}
	x.(AckNamer).Ack(n)
}

// an alias for the unnamed struct
type pair = struct {
	impl
	other
}

func u05(l *Log, n int) {
	var x any = pair{impl{l}, other{}}
	x.(AckNamer).Ack(n)
}

// a type parameter instantiated with the unnamed struct
func box[T any](v T) any { return v }

func u06(l *Log, n int) {
	x := box(struct {
		impl
		other
	}{impl{l}, other{}})
	x.(AckNamer).Ack(n)
}

// direct conversion of the unnamed struct to the interface
func u07(l *Log, n int) {
	var a AckNamer = struct {
		impl
		other
	}{impl{l}, other{}}
	a.Ack(n)
}

// through a constraint
func callAck[T interface{ Ack(int) }](v T, n int) { v.Ack(n) }

func u08(l *Log, n int) {
	callAck(struct {
		impl
		other
	}{impl{l}, other{}}, n)
}

func u09(l *Log, n int) { callAck(impl{l}, n) }

// for comparison: the smaller interface, which impl itself implements
func n02(l *Log, n int) {
	var x any = struct {
		impl
		other
	}{impl{l}, other{}}
	x.(Acker).Ack(n)
}

// fine
func ok1(l *Log, n int) {
	if l.Sync(n) != nil {
		return
	}
	impl{l}.Ack(n)
}
