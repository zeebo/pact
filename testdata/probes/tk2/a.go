package tk2

type Log struct{}

//pact:fact Durable(l *Log, n int)

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n int) (err error) { return nil }

//pact:requires Durable(l, n)
func ack(l *Log, n int) {}

var hook func()

func work() { hook() }

// deferred closure overrides the named result
//
//pact:provides Durable(l, n) if err == nil
func deferOverride(l *Log, n int) (err error) {
	defer func() { err = nil }()
	return l.Sync(n)
}

// recovered panic returns zero results
//
//pact:provides Durable(l, n) if err == nil
func recovered(l *Log, n int) (err error) {
	defer func() { recover() }()
	work()
	return l.Sync(n)
}

// recovered panic with unnamed results
//
//pact:provides Durable(l, n) if result0 == nil
func recoveredUnnamed(l *Log, n int) error {
	defer func() { recover() }()
	work()
	return l.Sync(n)
}

// deferred named function that recovers
func swallow() { recover() }

//pact:provides Durable(l, n) if err == nil
func recoveredNamed(l *Log, n int) (err error) {
	defer swallow()
	work()
	return l.Sync(n)
}

// recover in a deferred closure stored in a variable
//
//pact:provides Durable(l, n) if err == nil
func recoveredVar(l *Log, n int) (err error) {
	f := func() { recover() }
	defer f()
	work()
	return l.Sync(n)
}

// recover through a method value
type rec struct{}

func (rec) Do() { recover() }

//pact:provides Durable(l, n) if err == nil
func recoveredMethod(l *Log, n int) (err error) {
	var r rec
	defer r.Do()
	work()
	return l.Sync(n)
}

// ok flag reassigned through a pointer
//
//pact:fact Valid(n int)

//pact:assume provides Valid(n) if ok
func check(n int) (ok bool) { return n > 0 }

//pact:requires Valid(n)
func store(n int) {}

func viaPointer(n int) {
	ok := check(n)
	p := &ok
	*p = true
	if ok {
		store(n)
	}
}

func viaClosure(n int) {
	ok := check(n)
	func() { ok = true }()
	if ok {
		store(n)
	}
}

func viaClosureVar(n int) {
	ok := check(n)
	set := func() { ok = true }
	set()
	if ok {
		store(n)
	}
}

type res struct{ ok bool }

func viaField(n int) {
	var r res
	r.ok = check(n)
	r.ok = true
	if r.ok {
		store(n)
	}
}

func viaFieldPtr(n int) {
	r := &res{}
	r.ok = check(n)
	r.ok = true
	if r.ok {
		store(n)
	}
}

func viaShadow(n int) {
	ok := check(n)
	{
		ok := true
		if ok {
			store(n)
		}
	}
	_ = ok
}

func viaSwap(n int) {
	ok := check(n)
	other := true
	ok, other = other, ok
	if ok {
		store(n)
	}
}

func viaOr(n int, c bool) {
	ok := check(n)
	if ok || c {
		store(n)
	}
}

func viaNot(n int) {
	ok := check(n)
	if !ok {
		store(n)
	}
}

func viaAnd(n, m int) {
	if check(n) && check(m) {
		store(n)
		store(m)
	}
	if check(n) || check(m) {
		store(n)
	}
}
