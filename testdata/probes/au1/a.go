package au1

//pact:fact Blessed(n int)

// Nothing ever provides Blessed, and send requires nothing.
//
//pact:on recv provides Blessed(v) if ok
type blessings chan int

//pact:requires Blessed(n)
func need(n int) {}

func launder(n int) {
	ch := make(blessings, 1)
	ch <- n
	if m, ok := <-ch; ok {
		need(m)
	}
}
