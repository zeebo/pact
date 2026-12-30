// Loops written the way go/ssa lowers range: does the existing join prove the
// index is in bounds?
package ev2

//pact:nopanic
func rangeLike(s []int) int {
	t := 0
	i := -1
	for {
		i++
		if !(i < len(s)) {
			break
		}
		t += s[i]
	}
	return t
}

//pact:nopanic
func rangeLike2(s []int) int {
	t := 0
	n := len(s)
	i := -1
	for {
		j := i + 1
		if j >= n {
			break
		}
		t += s[j]
		i = j
	}
	return t
}

//pact:nopanic
func plain(s []int) int {
	t := 0
	for i := 0; i < len(s); i++ {
		t += s[i]
	}
	return t
}

//pact:nopanic
func ranged(s []int) int {
	t := 0
	for i := range s {
		t += s[i]
	}
	return t
}
