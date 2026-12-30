package main

import (
	"bytes"
	"fmt"
	"sync"
)

type Stats struct {
	//pact:guarded
	mu struct {
		sync.RWMutex
		hist [4]int
		buf  bytes.Buffer
	}
}

// Record takes only the read lock, then writes.
func (s *Stats) Record(i int) {
	s.mu.RLock()
	defer s.mu.RUnlock()
	s.mu.hist[i&3]++
}

func (s *Stats) Log(b byte) {
	s.mu.RLock()
	defer s.mu.RUnlock()
	s.mu.buf.WriteByte(b)
}

func (s *Stats) Total() int {
	s.mu.RLock()
	defer s.mu.RUnlock()
	t := 0
	for _, v := range s.mu.hist {
		t += v
	}
	return t
}

func main() {
	var s Stats
	var wg sync.WaitGroup
	for g := 0; g < 4; g++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := 0; i < 20000; i++ {
				s.Record(i)
				s.Log('x')
			}
		}()
	}
	wg.Wait()
	fmt.Println("total", s.Total(), "want", 4*20000)
}
