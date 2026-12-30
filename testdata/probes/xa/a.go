package xa

type Pos struct {
	//pact:invariant V > 0
	V int
}

//pact:invariant v > 0
type PosInts []int

//pact:invariant len(k) > 0 && v > 0
type PosMap map[string]int

//pact:fact CanBuild()

//pact:on new requires CanBuild()
type Token struct{ ID int }

//pact:on copy never
type Once struct{ Done bool }

//pact:owned
type Msg struct{ Body string }

type Rep struct {
	//pact:const
	Name string
}

//pact:requires n > 0
func New(n int) Pos { return Pos{V: n} }
