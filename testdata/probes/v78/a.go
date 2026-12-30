// A promise other than "never store" about a value that goes into a local
// map as a key and leaves through the map.
package v78

type sub struct{ n int }

//pact:never return(s)
func (s *sub) f01() map[*sub]bool {
	m := map[*sub]bool{}
	m[s] = true
	return m
}

//pact:never go(s)
func (s *sub) f02() {
	m := map[*sub]bool{}
	m[s] = true
	go func() {
		for k := range m {
			k.n++
		}
	}()
}

//pact:never write(s)
func (s *sub) f03() {
	m := map[*sub]bool{}
	m[s] = true
	for k := range m {
		k.n++
	}
}

//pact:never return(s)
func (s *sub) f04() *sub {
	m := map[*sub]bool{}
	m[s] = true
	for k := range m {
		return k
	}
	return nil
}

//pact:never return(s)
func (s *sub) f05() map[*sub]int {
	m := map[*sub]int{}
	m[s]++
	return m
}
