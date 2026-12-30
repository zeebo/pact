// Probes for never store / noescape: each e* method keeps its receiver
// somewhere that outlives the call. Called under RLock on a field held by
// value, each r* must be reported; with //pact:noescape declared, each d*
// must be reported in its body.
package v44

import (
	"context"
	"os"
	"os/signal"
	"runtime"
	"sync"
	"sync/atomic"
	"time"
	"weak"
)

type sub struct {
	n  int
	ch chan os.Signal
}

func (s *sub) bump()     { s.n++ }
func (s *sub) peek() int { return s.n }

type key struct{ p *sub }

var (
	reg     = map[*sub]bool{}
	regKey  = map[key]int{}
	regAny  = map[any]bool{}
	hooks   []func()
	peeks   []func() int
	onTick  func()
	all     []*sub
	ctxKeep context.Context
	ap      atomic.Pointer[sub]
	wp      weak.Pointer[sub]
	sm      sync.Map
	set     map[*sub]struct{}
)

func register(p *sub) { reg[p] = true }

func keep[T any](dst *T, v T) { *dst = v }

var slot *sub

func (s *sub) e01() { reg[s] = true }
func (s *sub) e02() { regKey[key{s}] = 1 }
func (s *sub) e03() { regAny[s] = true }
func (s *sub) e04() { hooks = append(hooks, s.bump) }
func (s *sub) e05() { peeks = append(peeks, s.peek) }
func (s *sub) e06() { onTick = func() { _ = s.n } }
func (s *sub) e07() { copy(all, []*sub{s}) }
func (s *sub) e08() { all = append(all, []*sub{s}...) }
func (s *sub) e09() { ctxKeep = context.WithValue(context.Background(), key{}, s) }
func (s *sub) e10() { ap.Store(s) }
func (s *sub) e11() { wp = weak.Make(s) }
func (s *sub) e12() { sm.Store("k", s) }
func (s *sub) e13() { sm.Store(s, 1) }
func (s *sub) e14() { register(s) }
func (s *sub) e15() { keep(&slot, s) }
func (s *sub) e16() { time.AfterFunc(time.Second, s.bump) }
func (s *sub) e17() { signal.Notify(s.ch) }
func (s *sub) e18() { runtime.SetFinalizer(s, func(*sub) {}) }
func (s *sub) e19() { set = map[*sub]struct{}{s: {}} }
func (s *sub) e20() {
	m := map[*sub]bool{}
	m[s] = true
	for k := range m {
		all = append(all, k)
	}
}
func (s *sub) e21() { delete(reg, s); reg[s] = false }
func (s *sub) e22() {
	f := s.bump
	hooks = append(hooks, func() { f() })
}
func (s *sub) e23() { runtime.AddCleanup(&slot, func(p *sub) { p.n++ }, s) }
func (s *sub) e24() { sync.OnceFunc(s.bump) }

type Stats struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		sub sub
	}
}

func (s *Stats) r01() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e01() }
func (s *Stats) r02() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e02() }
func (s *Stats) r03() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e03() }
func (s *Stats) r04() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e04() }
func (s *Stats) r05() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e05() }
func (s *Stats) r06() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e06() }
func (s *Stats) r07() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e07() }
func (s *Stats) r08() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e08() }
func (s *Stats) r09() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e09() }
func (s *Stats) r10() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e10() }
func (s *Stats) r11() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e11() }
func (s *Stats) r12() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e12() }
func (s *Stats) r13() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e13() }
func (s *Stats) r14() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e14() }
func (s *Stats) r15() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e15() }
func (s *Stats) r16() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e16() }
func (s *Stats) r17() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e17() }
func (s *Stats) r18() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e18() }
func (s *Stats) r19() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e19() }
func (s *Stats) r20() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e20() }
func (s *Stats) r21() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e21() }
func (s *Stats) r22() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e22() }
func (s *Stats) r23() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e23() }
func (s *Stats) r24() { s.mu.RLock(); defer s.mu.RUnlock(); s.mu.sub.e24() }

// the same bodies with the promise written down

//pact:noescape s
func (s *sub) d01() { reg[s] = true }

//pact:noescape s
func (s *sub) d02() { regKey[key{s}] = 1 }

//pact:noescape s
func (s *sub) d04() { hooks = append(hooks, s.bump) }

//pact:noescape s
func (s *sub) d05() { peeks = append(peeks, s.peek) }

//pact:noescape s
func (s *sub) d19() { set = map[*sub]struct{}{s: {}} }

//pact:noescape s
func (s *sub) d20() {
	m := map[*sub]bool{}
	m[s] = true
	for k := range m {
		all = append(all, k)
	}
}
