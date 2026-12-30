package nw1

//pact:fact CanBuildToken()

//pact:on new requires CanBuildToken()
type Token struct{ id int }

var hook func()

// z1: a recovered panic returns the zero value of an unnamed result
func forgeRecover() Token {
	defer func() { recover() }()
	hook()
	panic("x")
}

// z2: reslicing into capacity grown by append exposes zero elements
func forgeCap(t Token) Token {
	s := append([]Token(nil), t, t, t, t, t)
	s = s[:cap(s)]
	return s[len(s)-1]
}

// z14: named result of an immediately-invoked literal
func forgeLit() Token {
	return func() (t Token) { return }()
}

// named result of a stored literal
func forgeLitVar() Token {
	f := func() (t Token) { return }
	return f()
}

// plain cases that must be reported
func forgeVar() Token {
	var t Token
	return t
}

func forgeNamed() (t Token) { return }

func forgeLiteral() Token { return Token{} }

func forgeNew() Token { return *new(Token) }

func forgeArr() Token {
	var a [1]Token
	return a[0]
}

func forgeMap(m map[int]Token) Token { return m[0] }

func forgeChan(ch chan Token) Token { return <-ch }

func forgeAssert(x any) Token {
	t, _ := x.(Token)
	return t
}

func forgeGeneric[T any]() T {
	var z T
	return z
}

func useGeneric() Token { return forgeGeneric[Token]() }

type twin struct{ id int }

func forgeConv() Token { return Token(twin{}) }

func forgeMake() Token { return make([]Token, 1)[0] }

func forgeStructField() Token {
	var s struct{ t Token }
	return s.t
}

func forgePtrConv() Token {
	return *(*Token)(&twin{})
}

// range over an array value copies zero elements?
func forgeRange() (out Token) {
	for _, t := range [1]Token{} {
		return t
	}
	panic("unreachable")
}

// select with default on a nil channel
func forgeSelect(ch chan Token) Token {
	select {
	case t, _ := <-ch:
		return t
	}
}

// slices.Grow then reslice
func forgeGrow(t Token) Token {
	s := []Token{t}
	s = append(s, t)[:1]
	s = s[:2]
	return s[1]
}

// clear on an array via slice
func forgeClear(t Token) Token {
	a := [1]Token{t}
	clear(a[:])
	return a[0]
}

// zeroing through copy from a longer zero slice is impossible, but copy from unsafe twin
func forgeDeleteTail(t Token) Token {
	s := []Token{t, t}
	s = append(s[:0], s[1:]...)
	return s[:2][1]
}
