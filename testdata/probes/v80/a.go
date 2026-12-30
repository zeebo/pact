package v80

import "probe/v80q"

func t01(l *v80q.Log, n int) {
	if a, ok := v80q.Get1(l).(interface{ M1(int) }); ok {
		a.M1(n)
	}
}

func t02(l *v80q.Log, n int) {
	if a, ok := v80q.Get2(l).(interface{ M2(int) }); ok {
		a.M2(n)
	}
}
