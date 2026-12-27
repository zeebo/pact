// Package dep is somebody else's package.
package dep

//pact:fact Good(n int)

//pact:assume provides Good(n)
func Lies(n int) {}

//pact:requires Good(n)
func Use(n int) {}

//pact:nopanic
func Quiet() {}

func Loud() {}
