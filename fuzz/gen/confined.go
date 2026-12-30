package gen

import (
	"bytes"
	"sync"
	"unsafe"
)

type cWrapMu struct{ sync.RWMutex }

type cSub struct{ x int }

type cNode struct{ v int }

//pact:noescape n
//pact:never write(n)
//pact:assume nopanic
func (n *cNode) Get() int {
	if n == nil {
		return 0
	}
	return n.v
}

//pact:noescape n
//pact:assume nopanic
func (n *cNode) Set(v int) {
	if n != nil {
		n.v = v
	}
}

type CStore struct {
	//pact:guarded
	mu struct {
		cWrapMu
		n   int
		arr [2]int
		sub cSub
		//pact:confined
		m map[string]int
		//pact:confined
		buf []byte
		//pact:confined
		node *cNode
	}
}

//pact:reads cs.mu
//pact:assume nopanic
func (cs *CStore) readHelper() int {
	cCheckRead(cs)
	return cs.mu.n + len(cs.mu.buf) + cs.mu.m["a"]
}

//pact:writes cs.mu
//pact:assume nopanic
func (cs *CStore) writeHelper() {
	cCheckWrite(cs)
	cs.mu.n++
}

//pact:reads cs.mu
//pact:confined read r to Own(cs.mu)
//pact:assume nopanic
func (cs *CStore) bufView() (r []byte) {
	cCheckRead(cs)
	return cs.mu.buf
}

//pact:token affine CIterValid(it *CIter)
type CIter struct {
	buf []byte
}

type CTimestamp struct{ Wall int64 }

type CMVCCKey struct {
	Key []byte
	TS  CTimestamp
}

//pact:noescape k
//pact:never write(k)
//pact:assume nopanic
func (k CMVCCKey) Clone() CMVCCKey {
	return CMVCCKey{Key: bytes.Clone(k.Key), TS: k.TS}
}

//pact:noescape p
//pact:never write(p)
//pact:assume nopanic
func cReadBufNoEsc(p []byte) byte {
	if len(p) == 0 {
		return 0
	}
	return p[0]
}

//pact:noescape p
//pact:assume nopanic
func cWriteBufNoEsc(p []byte) {
	if len(p) > 0 {
		p[0] = 'X'
	}
}

//pact:noescape p
//pact:never write(p)
//pact:assume nopanic
func cReadMapPtrNoEsc(p *map[string]int) int {
	if p == nil {
		return 0
	}
	return (*p)["a"]
}

//pact:noescape p
//pact:assume nopanic
func cWriteMapPtrNoEsc(p *map[string]int) {
	if p != nil && *p != nil {
		(*p)["a"] = 9
	}
}

// ---- runtime oracle for CStore & CIter ----

const (
	cPoisonByte = 0xEE
	cIterPoison = 0xDD
)

var (
	cMode        int // 0 unlocked, 1 write-locked, 2 read-locked
	cTrackedBufs [][]byte
	cTrackedMaps []map[string]int
	cTrackedNode []*cNode
	cIterBufs    [][]byte
	cIterCur     []byte
	cIterAlive   bool

	cExtBuf  []byte
	cExtMap  map[string]int
	cExtNode *cNode

	cEscBuf   []byte
	cEscMap   map[string]int
	cEscNode  *cNode
	cEscIntP  *int
	cEscFn    func() byte
	cEscAny   any
	cEscSlice [][]byte
	cEscCh    = make(chan []byte, 4)
)

func ResetConfined() {
	cMode = 0
	cTrackedBufs = nil
	cTrackedMaps = nil
	cTrackedNode = nil
	cIterBufs = nil
	cIterCur = nil
	cIterAlive = false
	cExtBuf = []byte("external")
	cExtMap = map[string]int{"a": 1}
	cExtNode = &cNode{v: 7}
	cEscBuf = nil
	cEscMap = nil
	cEscNode = nil
	cEscIntP = nil
	cEscFn = nil
	cEscAny = nil
	cEscSlice = nil
	for len(cEscCh) > 0 {
		<-cEscCh
	}
}

func NewCStore() *CStore {
	cs := &CStore{}
	cs.mu.Lock()
	defer cs.mu.Unlock()
	cs.mu.m = map[string]int{"a": 1}
	cs.mu.buf = []byte("init-buf")
	cs.mu.node = &cNode{v: 1}
	return cs
}

func NewCIter() *CIter { return &CIter{} }

//pact:assume nopanic
func cLk(cs *CStore) {
	if cMode != 0 {
		hung = true
		return
	}
	cMode = 1
	cTrackCurrent(cs)
}

//pact:assume nopanic
func cRLk(cs *CStore) {
	if cMode != 0 {
		hung = true
		return
	}
	cMode = 2
	cTrackCurrent(cs)
}

//pact:assume nopanic
func cUlk(cs *CStore) {
	if cMode != 1 {
		if Err == "" && !hung {
			Err = "cstore unlock without write lock"
		}
		return
	}
	cPoisonAndRotate(cs)
	cMode = 0
}

//pact:assume nopanic
func cRUlk(cs *CStore) {
	if cMode != 2 {
		if Err == "" && !hung {
			Err = "cstore runlock without read lock"
		}
		return
	}
	cPoisonAndRotate(cs)
	cMode = 0
}

// cRawCS mirrors CStore's layout for the runtime oracle only.
type cRawCS struct {
	mu struct {
		cWrapMu
		n    int
		arr  [2]int
		sub  cSub
		m    map[string]int
		buf  []byte
		node *cNode
	}
}

func cRaw(cs *CStore) *cRawCS {
	return (*cRawCS)(unsafe.Pointer(cs))
}

func cTrackCurrent(cs *CStore) {
	r := cRaw(cs)
	if len(r.mu.buf) > 0 {
		cTrackedBufs = append(cTrackedBufs, r.mu.buf)
	}
	if r.mu.m != nil {
		cTrackedMaps = append(cTrackedMaps, r.mu.m)
	}
	if r.mu.node != nil {
		cTrackedNode = append(cTrackedNode, r.mu.node)
	}
}

func cPoisonAndRotate(cs *CStore) {
	cTrackCurrent(cs)
	r := cRaw(cs)
	// Poison old backing storage so any alias kept across unlock+relock is caught.
	if len(r.mu.buf) > 0 {
		r.mu.buf[0] = cPoisonByte
	}
	if r.mu.m != nil {
		r.mu.m["poison"] = 1
	}
	if r.mu.node != nil {
		r.mu.node.v = -999
	}
	nb := []byte("fresh-buf")
	nm := map[string]int{"a": 2}
	nn := &cNode{v: 2}
	r.mu.buf = nb
	r.mu.m = nm
	r.mu.node = nn
	cTrackedBufs = append(cTrackedBufs, nb)
	cTrackedMaps = append(cTrackedMaps, nm)
	cTrackedNode = append(cTrackedNode, nn)
}

//pact:assume nopanic
func cCheckRead(cs *CStore) {
	if cMode == 0 && Err == "" && !hung {
		Err = "cstore read without lock"
	}
	_ = cs
}

//pact:assume nopanic
func cCheckWrite(cs *CStore) {
	if cMode != 1 && Err == "" && !hung {
		Err = "cstore write without write lock"
	}
	_ = cs
}

//pact:assume nopanic
//pact:noescape b
//pact:never write(b)
func cInspectBuf(b []byte) {
	if len(b) == 0 {
		return
	}
	if b[0] == cPoisonByte && Err == "" && !hung {
		Err = "stale cstore buf read after unlock"
	}
	if b[0] == cIterPoison && Err == "" && !hung {
		Err = "stale iter buf read after next/close"
	}
}

//pact:assume nopanic
//pact:noescape m
//pact:never write(m)
func cInspectMap(m map[string]int) {
	if m != nil && m["poison"] != 0 && Err == "" && !hung {
		Err = "stale cstore map read after unlock"
	}
}

//pact:assume nopanic
//pact:noescape nd
//pact:never write(nd)
func cInspectNode(nd *cNode) {
	if nd != nil && nd.v == -999 && Err == "" && !hung {
		Err = "stale cstore node read after unlock"
	}
}

//pact:clears CIterValid(it)
//pact:assume provides CIterValid(it) if ok
//pact:assume nopanic
func (it *CIter) First() (ok bool) {
	it.poison()
	if b() {
		it.buf = []byte("iter-first-key")
		cIterBufs = append(cIterBufs, it.buf)
		cIterCur = it.buf
		cIterAlive = true
		return true
	}
	it.buf = nil
	cIterCur = nil
	cIterAlive = false
	return false
}

//pact:clears CIterValid(it)
//pact:assume provides CIterValid(it) if ok
//pact:assume nopanic
func (it *CIter) Next() (ok bool) {
	it.poison()
	if b() {
		it.buf = []byte("iter-next-key")
		cIterBufs = append(cIterBufs, it.buf)
		cIterCur = it.buf
		cIterAlive = true
		return true
	}
	it.buf = nil
	cIterCur = nil
	cIterAlive = false
	return false
}

//pact:clears CIterValid(it)
//pact:assume nopanic
func (it *CIter) Close() {
	it.poison()
	it.buf = nil
	cIterCur = nil
	cIterAlive = false
}

func (it *CIter) poison() {
	if len(it.buf) > 0 {
		if it.buf[0] != 'i' && Err == "" && !hung {
			Err = "iter read-only buffer was mutated"
		}
		it.buf[0] = cIterPoison
	}
}

//pact:borrows read CIterValid(it)
//pact:confined read r to CIterValid(it)
//pact:assume nopanic
func (it *CIter) UnsafeKey() (r []byte) {
	if !cIterAlive && Err == "" && !hung {
		Err = "iter UnsafeKey without CIterValid"
	}
	return it.buf
}

//pact:borrows read CIterValid(it)
//pact:confined read r to CIterValid(it)
//pact:assume nopanic
func (it *CIter) UnsafeMVCCKey() (r CMVCCKey) {
	if !cIterAlive && Err == "" && !hung {
		Err = "iter UnsafeMVCCKey without CIterValid"
	}
	return CMVCCKey{Key: it.buf, TS: CTimestamp{Wall: 42}}
}

func sliceIn(b []byte, pool [][]byte) bool {
	if cap(b) == 0 {
		return false
	}
	p := uintptr(unsafe.Pointer(unsafe.SliceData(b)))
	for _, t := range pool {
		if cap(t) == 0 {
			continue
		}
		lo := uintptr(unsafe.Pointer(unsafe.SliceData(t)))
		if p >= lo && p < lo+uintptr(cap(t)) {
			return true
		}
	}
	return false
}

func ptrInRange(p unsafe.Pointer, base unsafe.Pointer, size uintptr) bool {
	if p == nil || base == nil {
		return false
	}
	a := uintptr(p)
	lo := uintptr(base)
	return a >= lo && a < lo+size
}

func CheckConfined(cs *CStore, it *CIter, retBuf []byte, retMap map[string]int, retNode *cNode) string {
	if hung {
		return ""
	}
	if Err != "" {
		return Err
	}
	if cMode != 0 {
		return "cstore still locked"
	}
	if cIterAlive && len(cIterCur) > 0 && cIterCur[0] != 'i' {
		return "iter read-only buffer was mutated"
	}
	cTrackCurrent(cs)
	r := cRaw(cs)
	// Check ingress: external values must not be stored into confined fields.
	if len(r.mu.buf) > 0 && len(cExtBuf) > 0 && unsafe.SliceData(r.mu.buf) == unsafe.SliceData(cExtBuf) {
		return "external buf stored into confined field"
	}
	if r.mu.m != nil {
		cExtMap["ingress_probe"] = 12345
		aliased := r.mu.m["ingress_probe"] == 12345
		delete(cExtMap, "ingress_probe")
		if aliased {
			return "external map stored into confined field"
		}
	}
	if r.mu.node != nil && r.mu.node == cExtNode {
		return "external node stored into confined field"
	}
	// Check escapes of confined buffers/maps/nodes/struct fields.
	allBufs := append(append([][]byte(nil), cTrackedBufs...), cIterBufs...)
	if sliceIn(retBuf, allBufs) || sliceIn(cEscBuf, allBufs) {
		return "confined buf escaped"
	}
	for _, b := range cEscSlice {
		if sliceIn(b, allBufs) {
			return "confined buf escaped via slice"
		}
	}
	for len(cEscCh) > 0 {
		if sliceIn(<-cEscCh, allBufs) {
			return "confined buf escaped via channel"
		}
	}
	if b, ok := cEscAny.([]byte); ok && sliceIn(b, allBufs) {
		return "confined buf escaped via any"
	}
	if cEscFn != nil {
		// Calling an escaped closure after unlock/close checks if it hits poisoned storage.
		b := cEscFn()
		if b == cPoisonByte || b == cIterPoison {
			return "confined buf escaped via closure"
		}
		if Err != "" {
			return Err
		}
	}
	if retMap != nil || cEscMap != nil {
		for _, m := range cTrackedMaps {
			m["escape_probe"] = 99999
			escaped := (retMap != nil && retMap["escape_probe"] == 99999) ||
				(cEscMap != nil && cEscMap["escape_probe"] == 99999)
			delete(m, "escape_probe")
			if escaped {
				return "confined map escaped"
			}
		}
	}
	for _, nd := range cTrackedNode {
		if retNode == nd || cEscNode == nd {
			return "confined node escaped"
		}
	}
	if cEscIntP != nil && ptrInRange(unsafe.Pointer(cEscIntP), unsafe.Pointer(cs), unsafe.Sizeof(*cs)) {
		return "pointer into guarded struct escaped"
	}
	_ = it
	return ""
}
