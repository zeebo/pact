// What the inferred promises say about a receiver used as a key in a map
// that stays local.
package v73

type sub struct{ n int }

//pact:noescape s
func (s *sub) g01() int {
	m := map[*sub]bool{}
	m[s] = true
	return len(m)
}

//pact:noescape s
func (s *sub) g02(all []*sub) int {
	seen := map[*sub]bool{s: true}
	c := 0
	for _, x := range all {
		if !seen[x] {
			c++
		}
	}
	return c
}

//pact:noescape s
func (s *sub) g03() bool {
	seen := map[*sub]bool{}
	if seen[s] {
		return true
	}
	seen[s] = true
	return false
}

//pact:noescape s
func (s *sub) g04() int {
	m := map[int]*sub{}
	m[0] = s
	return len(m)
}

//pact:noescape s
func (s *sub) g05() int {
	l := []*sub{}
	l = append(l, s)
	return len(l)
}
