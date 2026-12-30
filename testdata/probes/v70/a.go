package v70

import "probe/v70q"

func t01(l *v70q.Log, n int) {
	if a, ok := v70q.Get1(l).(interface{ M1(int) }); ok {
		a.M1(n)
	}
}

func t02(l *v70q.Log, n int) {
	if a, ok := v70q.Get2(l).(interface{ M2(int) }); ok {
		a.M2(n)
	}
}

func t03(l *v70q.Log, n int) {
	if a, ok := v70q.Get3(l).(interface{ M3(int) }); ok {
		a.M3(n)
	}
}

func t04(l *v70q.Log, n int) {
	if a, ok := v70q.Get4(l).V.(interface{ M4(int) }); ok {
		a.M4(n)
	}
}

func t05(l *v70q.Log, n int) {
	if a, ok := v70q.Get5(l)[0].(interface{ M5(int) }); ok {
		a.M5(n)
	}
}

func t06(l *v70q.Log, n int) {
	if a, ok := v70q.Get6(l).(interface{ M6(int) }); ok {
		a.M6(n)
	}
}

func t07(l *v70q.Log, n int) {
	if a, ok := v70q.Get7(l).(interface{ M7(int) }); ok {
		a.M7(n)
	}
}

func t08(l *v70q.Log, n int) {
	if a, ok := v70q.Get8(l).(interface{ M8(int) }); ok {
		a.M8(n)
	}
}

func t09(l *v70q.Log, n int) {
	if a, ok := v70q.Get9(l).(interface{ M9(int) }); ok {
		a.M9(n)
	}
}
