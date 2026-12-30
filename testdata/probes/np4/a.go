package np4

import (
	"maps"
	"slices"
)

//pact:nopanic
func EqAny(a, b []any) bool { return slices.Equal(a, b) }

//pact:nopanic
func ContainsAny(a []any, v any) bool { return slices.Contains(a, v) }

//pact:nopanic
func IndexAny(a []any, v any) int { return slices.Index(a, v) }

//pact:nopanic
func MapsEq(a, b map[int]any) bool { return maps.Equal(a, b) }

type pair struct{ k, v any }

//pact:nopanic
func ContainsStruct(a []pair, v pair) bool { return slices.Contains(a, v) }

// generic wrappers that the caller instantiates with an interface type
//
//pact:nopanic
func GenericContains[T comparable](a []T, v T) bool { return slices.Contains(a, v) }
