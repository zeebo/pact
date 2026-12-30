// Keeping the receiver through library helpers that the prelude describes.
// Unannotated methods called under RLock: every r* must be reported.
package v46

import (
	"bytes"
	"maps"
	"slices"
	"sync"
)

type sub struct {
	n   int
	buf []byte
}

var (
	byVal  = map[string]*sub{}
	all    []*sub
	keep   [][]byte
	keepM  map[string]*sub
	bufOut []byte
)

func (s *sub) e01() { maps.Copy(byVal, map[string]*sub{"k": s}) }
func (s *sub) e02() { all = slices.Insert(all, 0, s) }
func (s *sub) e03() { all = slices.Clone([]*sub{s}) }
func (s *sub) e04() { keepM = maps.Clone(map[string]*sub{"k": s}) }
func (s *sub) e05() { all = slices.Concat(all, []*sub{s}) }
func (s *sub) e06() { all = slices.Collect(slices.Values([]*sub{s})) }
func (s *sub) e07() { all = slices.AppendSeq(all, slices.Values([]*sub{s})) }
func (s *sub) e08() { all = slices.Repeat([]*sub{s}, 2) }
func (s *sub) e09() { all = slices.Grow([]*sub{s}, 4) }
func (s *sub) e10() { all = slices.Clip([]*sub{s}) }
func (s *sub) e11() { all = slices.Compact([]*sub{s}) }
func (s *sub) e12() { all = slices.Replace(all, 0, 0, s) }
func (s *sub) e13() { keep = append(keep, s.buf) }
func (s *sub) e14() { keep = append(keep, bytes.TrimSpace(s.buf)) }
func (s *sub) e15() { keep = bytes.Fields(s.buf) }
func (s *sub) e16() { bufOut = bytes.TrimPrefix(s.buf, []byte("x")) }
func (s *sub) e17() { keep = append(keep, slices.Clip(s.buf)) }
func (s *sub) e18() { bufOut = slices.Grow(s.buf, 0) }
func (s *sub) e19() { keep = bytes.Split(s.buf, []byte(",")) }
func (s *sub) e20() { bufOut, _, _ = bytes.Cut(s.buf, []byte(",")) }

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
