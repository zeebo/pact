package xc

import "probe/xb"

// xc doesn't import xa, but reaches its types through xb.Wrap.

func badThroughWrap(w *xb.Wrap) { w.P.V = 0 }

func badWrapZero() xb.Wrap { return xb.Wrap{} }

//pact:nopanic
func okDiv(w xb.Wrap) int { return 100 / w.P.V }
