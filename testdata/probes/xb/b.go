package xb

import "probe/xa"

// uses of xa's rules from another package: each bad* must be reported

//pact:nopanic
func okDiv(p xa.Pos) int { return 100 / p.V }

func badWrite(p *xa.Pos)                { p.V = 0 }
func badLit() xa.Pos                    { return xa.Pos{V: -1} }
func badZero() xa.Pos                   { return xa.Pos{} }
func badVar() (p xa.Pos)                { return }
func badElem(s xa.PosInts)              { s[0] = 0 }
func badAppend(s xa.PosInts) xa.PosInts { return append(s, 0) }
func badMap(m xa.PosMap)                { m[""] = 1 }
func badToken() xa.Token                { return xa.Token{} }
func badCopy(o *xa.Once) xa.Once        { return *o }
func badOwned(m *xa.Msg)                { m.Body = "x" }
func badConst(r *xa.Rep)                { r.Name = "x" }
func badConstWhole(r *xa.Rep)           { *r = xa.Rep{} }

// a wrapper type declared here around xa's types
type Wrap struct {
	P xa.Pos
	T xa.Token
}

func badWrapZero() Wrap { return Wrap{} }
