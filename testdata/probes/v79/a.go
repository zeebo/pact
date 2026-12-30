package v79

import "probe/v79q"

func t01(l *v79q.Log, n int) {
	x, _ := v79q.Get1(l)
	if a, ok := x.(interface{ M1(int) }); ok {
		a.M1(n)
	}
}

func t02(l *v79q.Log, n int) {
	if a, ok := v79q.Get2(l).(interface{ M2(int) }); ok {
		a.M2(n)
	}
}

func t03(l *v79q.Log, n int) {
	v79q.Set3(l)
	if a, ok := v79q.Kept.(interface{ M3(int) }); ok {
		a.M3(n)
	}
}

func t04(l *v79q.Log, n int) {
	if a, ok := v79q.Get4(l).(interface{ M4(int) }); ok {
		a.M4(n)
	}
}

func t05(l *v79q.Log, n int) {
	if a, ok := v79q.Get5(l).(interface{ M5(int) }); ok {
		a.M5(n)
	}
}

func t06(l *v79q.Log, n int) {
	if a, ok := v79q.Get6(l).(interface{ M6(int) }); ok {
		a.M6(n)
	}
}

func t07(l *v79q.Log, n int) {
	if a, ok := v79q.Get7(l).(interface{ M7(int) }); ok {
		a.M7(n)
	}
}

func t08(l *v79q.Log, n int) {
	if a, ok := v79q.Get8(l)[0].Hook.(interface{ M8(int) }); ok {
		a.M8(n)
	}
}

func t09(l *v79q.Log, n int) {
	for x := range v79q.All9(l) {
		if a, ok := x.(interface{ M9(int) }); ok {
			a.M9(n)
		}
	}
}

func t10(l *v79q.Log, n int) {
	if a, ok := v79q.Get10(l).(interface{ M10(int) }); ok {
		a.M10(n)
	}
}
