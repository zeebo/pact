package gn1

//pact:on addr never
type Pinned struct{ x int }

func direct(ps []Pinned) *Pinned { return &ps[0] } // reported

func first[T any](s []T) *T { return &s[0] }

func viaGeneric(ps []Pinned) *Pinned { return first(ps) } // same thing, not reported?

//pact:on copy never
type Once struct{ done bool }

func directCopy(o *Once) Once { return *o } // reported

func load[T any](p *T) T { return *p }

func viaGenericCopy(o *Once) Once { return load(o) }

// stdlib generics
func viaClone(os []Once) []Once { return append([]Once(nil), os...) } // reported

func viaAtomic(os []Once) Once {
	for _, o := range os { // reported
		return o
	}
	return Once{}
}
