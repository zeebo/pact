// Checks that no test in the repo covers (seeded bugs at these lines survive go test).
package v39

type Log struct{}

type Replica struct {
	//pact:const
	log *Log
}

// call.go "copy": overwrites whole Replicas
func t01(dst, src []Replica) { copy(dst, src) }

// call.go "clear": zeroes whole Replicas
func t02(rs []Replica) { clear(rs) }

// expr.go: comparing interface values may panic (uncomparable dynamic type)
//
//pact:nopanic
func t03(a, b any) bool { return a == b }

// expr.go: the high bound of a slice expression
//
//pact:nopanic
func t04(s []int, n int) []int {
	if n >= 0 {
		return s[:n]
	}
	return nil
}

// call.go: an integer conversion that may not keep the value
//
//pact:nopanic
func t05(x int, s []int) int {
	if x >= 0 && x < len(s) {
		return s[int8(x)]
	}
	return 0
}

// the same, when the value does fit
//
//pact:nopanic
func ok05(x int8, s []int) int {
	if x >= 0 && int(x) < len(s) {
		return s[int(x)]
	}
	return 0
}
