package v62

import "probe/v62q"

func t01(l *v62q.Log, n int) {
	if a, ok := v62q.Get1(l).(interface{ M1(int) }); ok {
		a.M1(n)
	}
}

func t02(l *v62q.Log, n int) {
	if a, ok := v62q.Get2(l)[0].(interface{ M2(int) }); ok {
		a.M2(n)
	}
}

func t03(l *v62q.Log, n int) {
	if a, ok := v62q.Get3(l)["k"].(interface{ M3(int) }); ok {
		a.M3(n)
	}
}

func t04(l *v62q.Log, n int) {
	v62q.Get4(l, func(x any) {
		if a, ok := x.(interface{ M4(int) }); ok {
			a.M4(n)
		}
	})
}

func t05(l *v62q.Log, n int) {
	if a, ok := v62q.Get5(l).(interface{ M5(int) }); ok {
		a.M5(n)
	}
}

func t06(l *v62q.Log, n int) {
	if a, ok := v62q.Get6(l).V.(interface{ M6(int) }); ok {
		a.M6(n)
	}
}

func t07(l *v62q.Log, n int) {
	if a, ok := (<-v62q.Get7(l)).(interface{ M7(int) }); ok {
		a.M7(n)
	}
}

func t08(n int) {
	if a, ok := v62q.Global.(interface{ M8(int) }); ok {
		a.M8(n)
	}
}

func t09(l *v62q.Log, n int) {
	if a, ok := v62q.Get9(l).(interface{ M9(int) }); ok {
		a.M9(n)
	}
}

func t10(l *v62q.Log, n int) {
	if a, ok := v62q.Get10(l)().(interface{ M10(int) }); ok {
		a.M10(n)
	}
}

func t11(l *v62q.Log, n int) {
	if a, ok := v62q.Get11(l).(interface{ M11(int) }); ok {
		a.M11(n)
	}
}

func t12(l *v62q.Log, n int) {
	if a, ok := v62q.Get12(l).(interface{ M12(int) }); ok {
		a.M12(n)
	}
}
