package check

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"

	"github.com/zeebo/pact/internal/events"
)

// fn analyzes one function, together with the function literals that run in
// place: those it calls directly or defers.
type fn struct {
	*checker
	node      ast.Node
	fnBody    *ast.BlockStmt
	name      string
	sig       *types.Signature
	contract  *Contract // never nil
	bind      binding   // placeholders to entry values
	captured  map[*types.Var]bool
	sliceSafe *sliceSafety

	assigned        map[*types.Var]bool
	dirty           map[*types.Var]string
	nonEscapingAddr map[*types.Var]bool
	outerFns        map[*types.Var]*Contract
	localFns        map[*types.Var]*Contract
	noAddr          map[*types.Var]bool

	st              *state
	frames          []*frame
	evMode          bool
	evRoot          *events.Func
	evLocals        map[*types.Var]bool
	evGraphs        map[*events.Func]*evGraph
	evCur           *evBlockState
	evLitDirs       map[token.Pos][]directive // lit.Pos() -> directives on that literal
	intKinds        map[term]types.BasicKind
	intHeadroom     map[term]int64
	termTypes       map[term]types.Type
	dataOf          map[term]term     // unsafe.SliceData/StringData term -> backing slice/string term
	doneOf          map[term]term     // ctx.Done() channel term -> ctx term
	names           map[string]string // ids to source text
	loopInvReported map[token.Pos]bool
	reporting       bool
	tooBig          bool
	quiet           bool            // evaluating something whose value is unreachable
	rechecking      bool            // re-checking earlier same-statement events after a call
	mayPanicCount   int             // incremented whenever mayPanicKind runs on a live state
	probe           bool            // inferring nopanic; suppress reports and record panics
	panicked        bool            // set during probe when a panic or error is possible
	probeNonNil     uint64          // receiver/parameter non-nil assumptions during probe
	probeFnNoPanic  uint64          // receiver/parameter nopanic function assumptions during probe
	probeMinLen     []minLenReq     // receiver/parameter min-len assumptions during probe
	discoverMinLen  bool            // record constant min-len needs instead of panicking
	needMinLen      map[int]int64   // slot -> required min len discovered during probe
	lenParams       []lenParamSlot  // entry slice/string slots for min-len discovery
	trackRet        bool            // record integer return bounds and non-nil results during probe
	retBounds       []retBoundState // per-result return bounds collected across returns
	retNonNilInit   bool            // whether retNonNil has seen at least one reachable return
	retNonNil       uint64          // bit i = result i proven != nil on every reachable return
}

type lenParamSlot struct {
	slot int
	id   term
}

type retBoundState struct {
	init  bool
	hasLo bool
	lo    int64
	hasHi bool
	hi    int64
}

type probeResult struct {
	panicked   bool
	needMinLen map[int]int64
	bounds     []retBound
	retNonNil  uint64
}

// A frame is the outermost function or an inlined literal being run.
type frame struct {
	eg    *evGraph
	block int
	evLit *events.Func // nil for the outermost
	sig   *types.Signature
	exits []*state
}

func newFn(c *checker, node ast.Node, body *ast.BlockStmt, sig *types.Signature, ct *Contract, name string) *fn {
	return newFnWithOuter(c, node, body, sig, ct, name, nil)
}

func newFnWithOuter(c *checker, node ast.Node, body *ast.BlockStmt, sig *types.Signature, ct *Contract, name string, outerFns map[*types.Var]*Contract) *fn {
	if ct == nil {
		ct = new(Contract)
	}
	f := &fn{
		checker: c, node: node, fnBody: body, name: name, sig: sig, contract: ct,
		captured: map[*types.Var]bool{}, assigned: map[*types.Var]bool{}, dirty: map[*types.Var]string{},
		nonEscapingAddr: map[*types.Var]bool{}, outerFns: outerFns, localFns: map[*types.Var]*Contract{},
		noAddr:   map[*types.Var]bool{},
		intKinds: map[term]types.BasicKind{}, intHeadroom: map[term]int64{}, termTypes: map[term]types.Type{},
		dataOf: map[term]term{}, doneOf: map[term]term{}, names: map[string]string{}, loopInvReported: map[token.Pos]bool{},
		evGraphs: map[*events.Func]*evGraph{},
	}
	return f
}

func (f *fn) getSliceSafety() *sliceSafety {
	if f.sliceSafe == nil {
		ef := f.evRoot
		if ef == nil && f.node != nil {
			ef = f.checker.evFuncForNode(f.node)
		}
		ss := f.checker.analyzeSliceSafetyFromEvents(ef, f.checker.typeParamOps)
		f.sliceSafe = &ss
	}
	return f.sliceSafe
}

// clean reports whether v changes only through this function's own statements.
func (f *fn) clean(v *types.Var) bool {
	if v == nil || f.dirty[v] != "" {
		return false
	}
	if f.evMode {
		return f.captured[v] || f.evLocals[v]
	}
	return f.captured[v] || v.Pos() >= f.node.Pos() && v.Pos() < f.node.End()
}

const addrIndex = 600

func (f *fn) addrOf(v *types.Var) term {
	if v == nil || v.IsField() || f.noAddr[v] || v.Pkg() != f.pass.Pkg || !v.Pos().IsValid() {
		return ""
	}
	pv := f.addrs[v]
	if pv == nil {
		pv = types.NewVar(v.Pos(), v.Pkg(), "&"+v.Name(), types.NewPointer(v.Type()))
		f.addrs[v] = pv
	}
	if t, ok := f.st.env[pv]; ok {
		return t
	}
	id := fmt.Sprintf("%s%d.%d%s", idOpen, v.Pos(), addrIndex, idClose)
	f.names[id] = pv.Name()
	return id
}

func typeIntBounds(typ types.Type) (lo, hi int64, hasLo, hasHi bool) {
	if typ == nil {
		return 0, 0, false, false
	}
	b, ok := under(typ).(*types.Basic)
	if !ok || b.Info()&types.IsInteger == 0 {
		return 0, 0, false, false
	}
	switch b.Kind() {
	case types.Uint8:
		return 0, 255, true, true
	case types.Uint16:
		return 0, 65535, true, true
	case types.Int8:
		return -128, 127, true, true
	case types.Int16:
		return -32768, 32767, true, true
	case types.Uint32, types.Uint, types.Uint64, types.Uintptr:
		return 0, 0, true, false
	}
	return 0, 0, false, false
}

func (f *fn) learnTypeBounds(t term, typ types.Type) {
	if t == "" || isConst(t) {
		return
	}
	lo, hi, hasLo, hasHi := typeIntBounds(typ)
	if hasLo {
		f.learn(le(constTerm(constant.MakeInt64(lo)), t, 0))
	}
	if hasHi {
		f.learn(le(t, constTerm(constant.MakeInt64(hi)), 0))
	}
}

func addTypeBounds(s *state, t term, typ types.Type) {
	if t == "" || isConst(t) {
		return
	}
	lo, hi, hasLo, hasHi := typeIntBounds(typ)
	if hasLo {
		s.atoms[le(constTerm(constant.MakeInt64(lo)), t, 0)] = true
		s.th = nil
	}
	if hasHi {
		s.atoms[le(t, constTerm(constant.MakeInt64(hi)), 0)] = true
		s.th = nil
	}
}

const maxInferredMinLen = 1 << 16

func (f *fn) resolveNeedLen(x term, minVal int64) (int, int64, bool) {
	if !f.discoverMinLen || x == "" || minVal < 1 || minVal > maxInferredMinLen || len(f.lenParams) == 0 {
		return 0, 0, false
	}
	th := f.st.theory()
	nx := th.norm("len(" + x + ")")
	for _, lp := range f.lenParams {
		if th.norm("len("+lp.id+")") == nx {
			return lp.slot, minVal, true
		}
	}
	for _, lp := range f.lenParams {
		np := th.norm("len(" + lp.id + ")")
		if off, ok := th.dist(np, nx); ok {
			if off2, ok2 := th.dist(nx, np); ok2 && off2 == -off {
				need := minVal + off
				if need >= 1 && need <= maxInferredMinLen {
					return lp.slot, need, true
				}
			}
		}
	}
	return 0, 0, false
}

func (f *fn) recordNeedMinLen(slot int, minVal int64) {
	if f.needMinLen == nil {
		f.needMinLen = map[int]int64{}
	}
	if minVal > f.needMinLen[slot] {
		f.needMinLen[slot] = minVal
	}
}

func (f *fn) recordRetBounds(vals []term) {
	res := f.sig.Results()
	if res.Len() == 0 {
		return
	}
	if len(f.retBounds) == 0 {
		f.retBounds = make([]retBoundState, res.Len())
	}
	th := f.st.theory()
	for i := range min(len(vals), res.Len()) {
		t := vals[i]
		if i < 64 && canBeNil(res.At(i).Type()) {
			nonNil := t != "" && f.st.entails(ne(t, "nil"))
			if !f.retNonNilInit {
				if nonNil {
					f.retNonNil |= 1 << i
				}
			} else if !nonNil {
				f.retNonNil &^= 1 << i
			}
		}
		b, ok := under(res.At(i).Type()).(*types.Basic)
		if !ok || b.Info()&types.IsInteger == 0 {
			continue
		}
		var lo, hi int64
		var hasLo, hasHi bool
		if t != "" {
			nt := th.norm(t)
			if d, ok := th.dist(zero, nt); ok && -d > -1<<40 && -d < 1<<40 {
				lo, hasLo = -d, true
			}
			if d, ok := th.dist(nt, zero); ok && d > -1<<40 && d < 1<<40 {
				hi, hasHi = d, true
			}
		}
		rb := &f.retBounds[i]
		if !rb.init {
			*rb = retBoundState{init: true, hasLo: hasLo, lo: lo, hasHi: hasHi, hi: hi}
		} else {
			rb.hasLo = rb.hasLo && hasLo
			if rb.hasLo && lo < rb.lo {
				rb.lo = lo
			}
			rb.hasHi = rb.hasHi && hasHi
			if rb.hasHi && hi > rb.hi {
				rb.hi = hi
			}
		}
	}
	f.retNonNilInit = true
}

func (f *fn) extractedRetBounds() []retBound {
	res := f.sig.Results()
	var out []retBound
	for i, rb := range f.retBounds {
		if !rb.init || (!rb.hasLo && !rb.hasHi) {
			continue
		}
		tLo, tHi, tHasLo, tHasHi := typeIntBounds(res.At(i).Type())
		if (!rb.hasLo || (tHasLo && rb.lo <= tLo)) && (!rb.hasHi || (tHasHi && rb.hi >= tHi)) {
			continue
		}
		out = append(out, retBound{
			Result: i,
			HasLo:  rb.hasLo,
			Lo:     rb.lo,
			HasHi:  rb.hasHi,
			Hi:     rb.hi,
		})
	}
	return out
}

func (f *fn) recordKind(t term, typ types.Type) {
	if t == "" || isConst(t) || typ == nil {
		return
	}
	if _, exists := f.termTypes[t]; !exists {
		f.termTypes[t] = typ
	}
	if b, ok := under(typ).(*types.Basic); ok && b.Info()&types.IsInteger != 0 {
		if _, exists := f.intKinds[t]; !exists {
			f.intKinds[t] = b.Kind()
		}
	}
}

func (f *fn) typeOfTerm(t term) types.Type {
	return f.typeOfTermDepth(t, 0)
}

func (f *fn) typeOfTermDepth(t term, depth int) types.Type {
	if t == "" || isConst(t) || depth > 8 {
		return nil
	}
	if typ := f.termTypes[t]; typ != nil {
		return typ
	}
	if head, _, ok := parseCallTerm(t); ok {
		if head == "len" {
			return types.Typ[types.Int]
		}
		if fk, isFn := strings.CutPrefix(head, "fn:"); isFn {
			if dot := strings.LastIndex(fk, "."); dot > 0 {
				pkgPath, name := fk[:dot], fk[dot+1:]
				var pkg *types.Package
				if f.pkg != nil && f.pkg.Path() == pkgPath {
					pkg = f.pkg
				} else if f.pkg != nil {
					for _, imp := range f.pkg.Imports() {
						if imp.Path() == pkgPath {
							pkg = imp
							break
						}
					}
				}
				if pkg != nil {
					if fn, ok := pkg.Scope().Lookup(name).(*types.Func); ok && fn.Signature().Results().Len() == 1 {
						return fn.Signature().Results().At(0).Type()
					}
				}
			}
			return nil
		}
		if base, name, ok2 := splitTopField(head); ok2 {
			if bt := f.typeOfTermDepth(base, depth+1); bt != nil {
				if obj, _, _ := types.LookupFieldOrMethod(bt, false, f.pkg, name); obj != nil {
					if fn, ok := obj.(*types.Func); ok && fn.Signature().Results().Len() == 1 {
						return fn.Signature().Results().At(0).Type()
					}
				}
			}
		}
	} else if base, name, ok := splitTopField(t); ok {
		if bt := f.typeOfTermDepth(base, depth+1); bt != nil {
			if obj, _, _ := types.LookupFieldOrMethod(bt, true, f.pkg, name); obj != nil {
				if v, ok := obj.(*types.Var); ok && v.IsField() {
					return v.Type()
				}
			}
		}
	}
	for v, vt := range f.st.env {
		if vt == t {
			return v.Type()
		}
	}
	if nt := f.st.theory().norm(t); nt != t {
		return f.typeOfTermDepth(nt, depth+1)
	}
	return nil
}

func (f *fn) termKind(t term) types.BasicKind {
	if strings.HasPrefix(t, "len(") {
		return types.Int
	}
	return f.intKinds[t]
}

func (f *fn) report(pos token.Pos, format string, args ...any) {
	if f.reporting && !f.st.dead() {
		if f.probe {
			f.panicked = true
			return
		}
		f.errorf(pos, format, args...)
	}
}

// ---- naming ----

// fresh returns a new id for the value made at pos.
func (f *fn) fresh(pos token.Pos, i int, text string) term {
	id := fmt.Sprintf("%s%d.%d%s", idOpen, pos, i, idClose)
	if f.st.mentions(id) { // made again: what we knew was about the old value
		old := "‹old" + strings.TrimPrefix(id, idOpen)
		for v, t := range f.st.env {
			if strings.Contains(t, old) {
				delete(f.st.env, v)
			}
		}
		for a := range f.st.atoms {
			if a.mentions(old) {
				delete(f.st.atoms, a)
			}
		}
		hasOldMust := false
		for t := range f.st.toks {
			if strings.Contains(t.args, old) {
				if f.kind(t.name) != Must {
					delete(f.st.toks, t)
				} else {
					hasOldMust = true
				}
			}
		}
		if hasOldMust {
			// Preserve previously unreachable Must tokens so renaming id -> old cannot overwrite them.
			prev := "‹old_" + strings.TrimPrefix(old, "‹old")
			for f.st.mentions(prev) {
				prev = "‹old_" + strings.TrimPrefix(prev, "‹old")
			}
			f.st.rename(old, prev)
		}
		f.st.rename(id, old)
	}
	for _, fr := range f.frames {
		if fr.eg != nil {
			fr.eg.site[id] = fr.block
		}
	}
	if text != "" {
		f.names[id] = text
	}
	return id
}

// describe renders a term using the variables that hold it now.
func (f *fn) describe(t term) string {
	if t == "" {
		return "?"
	}
	if isConst(t) { // not the variable that happens to hold it
		return plainTerm(t)
	}
	for _, v := range slices.SortedFunc(maps.Keys(f.st.env), byPos) {
		if f.st.env[v] == t && v.Name() != "" && v.Name() != "_" && !strings.HasPrefix(v.Name(), "‹") {
			return v.Name()
		}
	}
	if head, args, ok := parseCallTerm(t); ok {
		dargs := make([]string, len(args))
		for i, a := range args {
			dargs[i] = f.describe(a)
		}
		if head == "len" {
			return "len(" + strings.Join(dargs, ", ") + ")"
		}
		if fk, isFn := strings.CutPrefix(head, "fn:"); isFn {
			return f.short(fk) + "(" + strings.Join(dargs, ", ") + ")"
		}
		if recv, meth, ok2 := splitTopField(head); ok2 {
			return f.describe(recv) + "." + meth + "(" + strings.Join(dargs, ", ") + ")"
		}
	}
	if base, field, ok := splitTopField(t); ok {
		return f.describe(base) + "." + field
	}
	if s := f.names[t]; s != "" {
		return s
	}
	for _, b := range f.bind {
		if b[1] == t {
			return plainTerm(b[0])
		}
	}
	return "…"
}

// declared renders a term of the function's own contract with the names in its
// signature.
func (f *fn) declared(t term) string {
	for i, v := range slices.Collect(f.sig.Params().Variables()) {
		if hasName(v) {
			t = strings.ReplaceAll(t, ph("p", i), v.Name())
		}
	}
	for i, v := range slices.Collect(f.sig.Results().Variables()) {
		if hasName(v) {
			t = strings.ReplaceAll(t, ph("r", i), v.Name())
		}
	}
	if r := f.sig.Recv(); r != nil && hasName(r) {
		t = strings.ReplaceAll(t, recvPH, r.Name())
	}
	return plainTerm(t)
}

func (f *fn) tokStr(t tok) string {
	var s []string
	for _, x := range t.terms() {
		s = append(s, f.describe(x))
	}
	return f.short(t.name) + "(" + strings.Join(s, ", ") + ")"
}

func (f *fn) str(a Assert) string {
	switch {
	case len(a.Or) > 0:
		return f.str(a.Or[0]) + " or " + f.str(a.Or[1])
	case len(a.Cmp) > 0:
		return showAtom(a.Cmp[0], f.describe)
	}
	return f.tokStr(mkTok(a.Token, a.Args))
}

// ---- tokens ----

// add gives the function a token.
func (f *fn) add(t tok, h hold, pos token.Pos) {
	if f.kind(t.name) != Fact {
		if u, ok := f.st.find(t); ok {
			f.report(pos, "%s is already held, and there can only be one", f.tokStr(u))
			delete(f.st.toks, u)
			f.expireTethers(u.name, u.terms())
		}
		// Nobody can have the full permit while someone has a share of it.
		other := t
		if full, read := strings.CutPrefix(t.name, readPrefix); read {
			other.name = full
		} else {
			other.name = readPrefix + t.name
		}
		if u, ok := f.st.find(other); ok {
			f.report(pos, "%s is already held, so there can be no %s", f.tokStr(u), f.tokStr(t))
			delete(f.st.toks, u)
			f.expireTethers(u.name, u.terms())
		}
	} else if u, ok := f.st.find(t); ok && f.st.toks[u].certain() {
		return
	}
	f.st.toks[t] = h
}

const implied = "‹if›" // a pseudo token: a comparison that holds if its guard does

const ctxDoneTok = "‹ctx.Done›"    // a fact token: ctx.Done() has returned
const noRecoverTok = "‹norecover›" // a fact token: function value does not directly call recover()

func (f *fn) learnContextDone(ch term) {
	if ch == "" || len(f.doneOf) == 0 {
		return
	}
	ctx := f.doneOf[ch]
	if ctx == "" {
		th := f.st.theory()
		nc := th.norm(ch)
		for k, v := range f.doneOf {
			if th.norm(k) == nc {
				ctx = v
				break
			}
		}
	}
	if ctx != "" {
		f.st.toks[mkTok(ctxDoneTok, []term{ctx})] = hold{}
	}
}

// clearTok deletes any held permit (full or read) matching a, without error if absent.
func (f *fn) clearTok(a Assert) {
	if a.Token == "" {
		return
	}
	for _, name := range []string{a.Token, readPrefix + a.Token} {
		t := mkTok(name, a.Args)
		for u, ok := f.st.find(t); ok; u, ok = f.st.find(t) {
			delete(f.st.toks, u)
		}
	}
	f.expireTethers(a.Token, a.Args)
}

func (f *fn) give(a Assert, cond []Atom, pos token.Pos) {
	f.giveProp(a, cond, pos, 0)
}

func (f *fn) giveProp(a Assert, cond []Atom, pos token.Pos, depth int) {
	var open []Atom
	for _, c := range cond {
		if f.st.entails(c.not()) {
			return
		}
		if !f.st.entails(c) {
			open = append(open, c)
		}
	}
	h := whenAll(open)
	if len(a.Cmp) > 0 {
		if h.certain() {
			f.learn(a.Cmp[0])
		} else if !h.unknown {
			x := a.Cmp[0]
			op := fmt.Sprintf("c:%s:%d", x.Op, x.K)
			base := mkTok(implied, []term{x.A, x.B, op})
			if cur, ok := f.st.toks[base]; !ok || cur.same(h) {
				f.st.toks[base] = h
			} else {
				for i := 1; i <= 4; i++ {
					k := mkTok(implied, []term{x.A, x.B, op, fmt.Sprintf("c:%d", i)})
					if cur, ok := f.st.toks[k]; !ok || cur.same(h) {
						f.st.toks[k] = h
						break
					}
				}
			}
		}
		if depth == 0 && len(f.pureCallDefs) > 0 {
			f.learnPureCallDefsInTerm(a.Cmp[0].A, pos, 1)
			f.learnPureCallDefsInTerm(a.Cmp[0].B, pos, 1)
		}
		return
	}
	if h.unknown && f.kind(a.Token) != Must {
		return
	}
	f.add(mkTok(a.Token, a.Args), h, pos)
	if h.unknown || depth >= 4 {
		return
	}
	f.propagateToken(a, open, pos, depth+1)
}

func (f *fn) propagateToken(a Assert, open []Atom, pos token.Pos, depth int) {
	if a.Token == "" {
		return
	}
	base := strings.TrimPrefix(a.Token, readPrefix)
	if td := f.tokens[base]; td != nil && (len(td.If) > 0 || len(td.When) > 0) {
		var b binding
		for i, t := range a.Args {
			b = append(b, [2]string{ph("p", i), t})
		}
		for _, x := range td.If {
			f.giveProp(b.assert(x), open, pos, depth)
		}
		for _, w := range td.When {
			cond := append(slices.Clone(open), b.atoms(w.If)...)
			f.giveProp(b.assert(w.A), cond, pos, depth)
		}
	}
	for _, r := range *f.rules {
		if r.Becomes || r.Then.Token != "" || len(r.Then.Cmp) != 1 {
			continue
		}
		if len(r.If) != 1 || r.If[0].Token == "" || !ruleTokMatches(r.If[0].Token, a.Token) {
			continue
		}
		for _, sub := range f.unifyAll(r.If[0].Args, a.Args, nil) {
			if !f.ruleVarsMatch(r, sub, false) {
				continue
			}
			then := sub.assert(r.Then)
			if len(then.Cmp) == 1 && !strings.Contains(then.Cmp[0].A+then.Cmp[0].B, patVar) {
				f.giveProp(then, open, pos, depth)
			}
		}
	}
}

func (c *checker) tokenHasImpliedCmp(tokName string) bool {
	if tokName == "" {
		return false
	}
	base := strings.TrimPrefix(tokName, readPrefix)
	if td := c.tokens[base]; td != nil && (len(td.If) > 0 || len(td.When) > 0) {
		return true
	}
	for _, r := range *c.rules {
		if r.Becomes || r.Then.Token != "" || len(r.Then.Cmp) != 1 {
			continue
		}
		if len(r.If) == 1 && r.If[0].Token != "" && ruleTokMatches(r.If[0].Token, tokName) {
			return true
		}
	}
	return false
}

func (f *fn) checkTokenIf(a Assert, pos token.Pos) {
	if a.Token == "" {
		return
	}
	base := strings.TrimPrefix(a.Token, readPrefix)
	td := f.tokens[base]
	if td == nil || (len(td.If) == 0 && len(td.When) == 0) {
		return
	}
	var b binding
	for i, t := range a.Args {
		b = append(b, [2]string{ph("p", i), t})
	}
	who := f.str(a) + " requires"
	for _, x := range td.If {
		f.take(b.assert(x), pos, who)
	}
	for _, w := range td.When {
		conds := b.atoms(w.If)
		skip := false
		for _, c := range conds {
			if f.entails(c.not()) {
				skip = true
				break
			}
		}
		if skip {
			continue
		}
		st := f.st
		f.st = st.clone()
		for _, c := range conds {
			f.learn(c)
		}
		if !f.st.dead() {
			var parts []string
			for _, c := range conds {
				parts = append(parts, showAtom(c, f.describe))
			}
			f.take(b.assert(w.A), pos, f.str(a)+" (when "+strings.Join(parts, " && ")+") requires")
		}
		f.st = st
	}
}

func (f *fn) checkTokenIfCond(a Assert, cond []Atom, pos token.Pos) {
	if a.Token == "" {
		return
	}
	base := strings.TrimPrefix(a.Token, readPrefix)
	td := f.tokens[base]
	if td == nil || (len(td.If) == 0 && len(td.When) == 0) {
		return
	}
	if len(cond) == 0 {
		f.checkTokenIf(a, pos)
		return
	}
	saved := f.st
	f.st = saved.clone()
	for _, c := range cond {
		f.learn(c)
	}
	if !f.st.dead() {
		f.checkTokenIf(a, pos)
	}
	f.st = saved
}

// learn records a fact about values, and anything it implies.
func (f *fn) learn(a Atom) {
	if f.quiet {
		return
	}
	f.st.learn(a)
	for {
		again := false
		for t, h := range f.st.toks {
			if t.name == implied && h.certain() {
				delete(f.st.toks, t)
				x := t.terms()
				var b Atom
				b.A, b.B = x[0], x[1]
				p := strings.Split(x[2], ":")
				b.Op = p[1]
				fmt.Sscan(p[2], &b.K)
				f.st.learn(b)
				again = true
				break
			}
		}
		if !again {
			return
		}
	}
}

// meaning binds asserts of the function's own contract to its entry values,
// and replaces abstract tokens by what they stand for.
func (f *fn) meaning(as []Assert) (out []Assert) {
	for _, a := range as {
		out = append(out, f.stands(f.bind.assert(a))...)
	}
	return out
}

// stands returns what a stands for, or a itself if it isn't defined here.
func (f *fn) stands(a Assert) []Assert {
	if out, ok := f.expand(a); ok {
		return out
	}
	return []Assert{a}
}

// expand replaces an abstract token by its definition for the field that its
// argument is. It fails if there is none.
func (f *fn) expand(a Assert) ([]Assert, bool) {
	if a.Token == "" || !f.abstract(a.Token) {
		return []Assert{a}, true
	}
	key := strings.TrimPrefix(a.Token, readPrefix)
	d := f.defs[key+"@"+a.Place]
	if d == nil {
		return nil, false
	}
	base, ok := strings.CutSuffix(a.Args[0], d.Field[strings.LastIndex(d.Field, "."):])
	if !ok {
		return nil, false
	}
	var out []Assert
	for _, x := range d.A {
		x = x.replace(recvPH, base)
		if key != a.Token && !strings.HasPrefix(x.Token, readPrefix) {
			x.Token = readPrefix + x.Token
		}
		out = append(out, x)
	}
	return out, true
}

// check finds a held token, or explains why it isn't available. Facts may also
// follow from rules.
func (f *fn) check(a Assert) (tok, string) {
	t := mkTok(a.Token, a.Args)
	u, ok := f.st.find(t)
	if !ok || !f.st.toks[u].certain() {
		if f.kind(a.Token) == Fact && f.derive(a, 0) {
			return t, ""
		}
	}
	if !ok {
		return t, "isn't established here"
	}
	h := f.st.toks[u]
	if h.unknown {
		return u, "is held on only some of the paths here"
	}
	if strings.Contains(h.guard[0].A+h.guard[0].B, ".path"+idClose) {
		return u, "is held on only some of the paths here"
	}
	if !h.certain() {
		if shown := h.show(f.describe); !strings.Contains(shown, "…") {
			return u, "holds only if " + shown
		}
		return u, "is held on only some of the paths here"
	}
	return u, ""
}

// lendable is like check, but a read permit may also come from the full permit
// or from a rule, since the borrower gives it back.
func (f *fn) lendable(a Assert) (tok, string) {
	t, why := f.check(a)
	full, read := strings.CutPrefix(a.Token, readPrefix)
	if why == "" || !read {
		return t, why
	}
	if _, w := f.check(Assert{Token: full, Args: a.Args}); w == "" {
		return tok{}, ""
	}
	if f.derive(a, 0) {
		return tok{}, ""
	}
	return t, why
}

const patVar = idOpen + "x_"

func (f *fn) deriveInState(s *state, a Assert) bool {
	saved := f.st
	f.st = s
	ok := f.derive(a, 0)
	f.st = saved
	return ok
}

// derive tries to prove a from rules.
func (f *fn) derive(a Assert, depth int) bool {
	return f.deriveRec(a, depth, nil)
}

func (f *fn) deriveRec(a Assert, depth int, seen []tok) bool {
	if depth > 3 {
		return false
	}
	goal := mkTok(a.Token, a.Args)
	if slices.Contains(seen, goal) {
		return false
	}
	seen = append(seen, goal)
	for _, r := range *f.rules {
		if r.Becomes || r.Then.Token == "" || r.Then.Token != a.Token {
			continue
		}
		for _, sub := range f.unifyAll(r.Then.Args, a.Args, nil) {
			if f.ruleVarsMatch(r, sub, true) && f.hyps(r, r.If, sub, depth, seen) {
				return true
			}
		}
	}
	return false
}

// entails reports whether a follows from known comparisons or comparison rules.
func (f *fn) entails(a Atom) bool {
	return f.st.entails(a) || f.deriveCmp(a, 0)
}

func (f *fn) deriveCmp(want Atom, depth int) bool {
	if depth > 3 {
		return false
	}
	for _, r := range *f.rules {
		if r.Becomes || r.Then.Token != "" || len(r.Then.Cmp) != 1 {
			continue
		}
		pat := r.Then.Cmp[0]
		if pat.Op != want.Op || pat.K != want.K {
			continue
		}
		for _, sub := range f.unifyAll([]term{pat.A, pat.B}, []term{want.A, want.B}, nil) {
			if f.ruleVarsMatch(r, sub, true) && f.hyps(r, r.If, sub, depth, nil) {
				return true
			}
		}
		if pat.symmetric() {
			for _, sub := range f.unifyAll([]term{pat.A, pat.B}, []term{want.B, want.A}, nil) {
				if f.ruleVarsMatch(r, sub, true) && f.hyps(r, r.If, sub, depth, nil) {
					return true
				}
			}
		}
	}
	return false
}

func (f *fn) ruleVarsMatch(r Rule, sub binding, partial bool) bool {
	for _, vt := range r.Vars {
		if vt[1] == "" {
			continue
		}
		var val term
		for _, s := range sub {
			if s[0] == vt[0] {
				val = s[1]
				break
			}
		}
		if val == "" {
			if partial {
				continue
			}
			return false
		}
		got := f.typeOfTerm(val)
		if got == nil || canonType(got) != vt[1] {
			return false
		}
	}
	return true
}

// equivTerms returns terms known equal to t in the current state, including
// compound terms oriented away by th.sub and raw equalities in st.atoms.
func (f *fn) equivTerms(t term) []term {
	th := f.st.theory()
	want := th.norm(t)
	seen := map[term]bool{}
	var out []term
	add := func(x term) {
		if x != "" && !seen[x] {
			seen[x] = true
			out = append(out, x)
		}
	}
	add(t)
	add(want)
	for k, v := range th.sub {
		if th.norm(v) == want {
			add(k)
		} else if !isConst(v) {
			if r := replaceTerm(want, v, k); r != want && th.norm(r) == want {
				add(r)
			}
		}
	}
	for a := range f.st.atoms {
		if a.Op == "==" && th.norm(a.A) == want {
			add(a.A)
			add(a.B)
		}
	}
	if len(out) > 2 {
		slices.Sort(out[2:])
	}
	return out
}

// unifyAll returns all bindings matching pattern terms against real ones.
func (f *fn) unifyAll(pat, args []term, sub binding) []binding {
	subs := []binding{slices.Clone(sub)}
	for i, p0 := range pat {
		var next []binding
		for _, cur := range subs {
			p := p0
			for _, s := range cur {
				p = strings.ReplaceAll(p, s[0], s[1])
			}
			if !strings.Contains(p, patVar) {
				if f.st.entails(eq(p, args[i])) {
					next = append(next, cur)
				}
				continue
			}
			if strings.HasPrefix(p, patVar) && atomicID(p) {
				b := append(slices.Clone(cur), [2]string{p, args[i]})
				next = append(next, b)
				continue
			}
			idx := strings.Index(p, patVar)
			end := strings.Index(p[idx:], idClose)
			if end < 0 {
				continue
			}
			pv := p[idx : idx+end+len(idClose)]
			if strings.Contains(p[idx+len(pv):], patVar) {
				continue
			}
			prefix, suffix := p[:idx], p[idx+len(pv):]
			seenVal := map[term]bool{}
			for _, cand := range f.equivTerms(args[i]) {
				if strings.HasPrefix(cand, prefix) && strings.HasSuffix(cand, suffix) && len(cand) > len(prefix)+len(suffix) {
					val := cand[len(prefix) : len(cand)-len(suffix)]
					if !seenVal[val] {
						seenVal[val] = true
						b := append(slices.Clone(cur), [2]string{pv, val})
						next = append(next, b)
						if len(next) >= 16 {
							break
						}
					}
				}
			}
		}
		if len(next) == 0 {
			return nil
		}
		subs = next
	}
	return subs
}

func ruleTokMatches(want, have string) bool {
	if want == have {
		return true
	}
	return strings.TrimPrefix(want, readPrefix) == strings.TrimPrefix(have, readPrefix)
}

func (f *fn) hasRuleTok(name string, args []term) bool {
	if u, ok := f.st.find(mkTok(name, args)); ok && f.st.toks[u].certain() {
		return true
	}
	var alt string
	if full, isRead := strings.CutPrefix(name, readPrefix); isRead {
		alt = full
	} else if f.kind(name) != Fact {
		alt = readPrefix + name
	}
	if alt != "" {
		if u, ok := f.st.find(mkTok(alt, args)); ok && f.st.toks[u].certain() {
			return true
		}
	}
	return false
}

// hyps proves the premises of a rule, tokens before comparisons, trying each
// held token for variables that aren't settled yet.
func (f *fn) hyps(r Rule, as []Assert, sub binding, depth int, seen []tok) bool {
	for i, a := range as {
		if a.Token == "" {
			continue
		}
		rest := append(slices.Clone(as[:i]), as[i+1:]...)
		b := sub.assert(a)
		if !strings.Contains(strings.Join(b.Args, ""), patVar) {
			return (f.hasRuleTok(b.Token, b.Args) || f.deriveRec(b, depth+1, seen)) && f.hyps(r, rest, sub, depth, seen)
		}
		for _, t := range sortedKeys(f.st.toks, func(t tok) string { return t.name + t.args }) {
			if !ruleTokMatches(a.Token, t.name) || !f.st.toks[t].certain() {
				continue
			}
			for _, s2 := range f.unifyAll(b.Args, t.terms(), sub) {
				if f.hyps(r, rest, s2, depth, seen) {
					return true
				}
			}
		}
		if depth < 2 {
			for _, derived := range f.groundDerived(a.Token) {
				if slices.Contains(seen, derived) {
					continue
				}
				for _, s2 := range f.unifyAll(b.Args, derived.terms(), sub) {
					if f.hyps(r, rest, s2, depth+1, append(seen, derived)) {
						return true
					}
				}
			}
		}
		return false
	}
	if !f.ruleVarsMatch(r, sub, false) {
		return false
	}
	for _, a := range as {
		x := sub.assert(a).Cmp[0]
		if strings.Contains(x.A+x.B, patVar) || !(f.st.entails(x) || f.deriveCmp(x, depth+1)) {
			return false
		}
	}
	return true
}

// groundDerived returns concrete facts with token name tk derivable in one step
// from held tokens in f.st.toks.
func (f *fn) groundDerived(tk string) []tok {
	var out []tok
	seen := map[tok]bool{}
	var match func(r Rule, as []Assert, sub binding)
	match = func(r Rule, as []Assert, sub binding) {
		if len(out) >= 32 {
			return
		}
		for i, a := range as {
			if a.Token == "" {
				continue
			}
			rest := append(slices.Clone(as[:i]), as[i+1:]...)
			b := sub.assert(a)
			for _, t := range sortedKeys(f.st.toks, func(t tok) string { return t.name + t.args }) {
				if !ruleTokMatches(a.Token, t.name) || !f.st.toks[t].certain() {
					continue
				}
				for _, s2 := range f.unifyAll(b.Args, t.terms(), sub) {
					match(r, rest, s2)
				}
			}
			return
		}
		if !f.ruleVarsMatch(r, sub, false) {
			return
		}
		for _, a := range as {
			x := sub.assert(a).Cmp[0]
			if strings.Contains(x.A+x.B, patVar) || !f.st.entails(x) {
				return
			}
		}
		then := sub.assert(r.Then)
		if strings.Contains(strings.Join(then.Args, ""), patVar) {
			return
		}
		d := mkTok(then.Token, then.Args)
		if !seen[d] {
			seen[d] = true
			out = append(out, d)
		}
	}
	for _, r := range *f.rules {
		if r.Becomes || r.Then.Token != tk {
			continue
		}
		match(r, r.If, nil)
	}
	return out
}

// become applies a declared conversion.
func (f *fn) become(from, to Assert, pos token.Pos) {
	for _, r := range *f.rules {
		if !r.Becomes || r.If[0].Token != from.Token || r.Then.Token != to.Token {
			continue
		}
		for _, sub := range f.unifyAll(r.If[0].Args, from.Args, nil) {
			if len(f.unifyAll(r.Then.Args, to.Args, sub)) > 0 {
				if _, ok := f.take(from, pos, "this needs"); ok {
					f.checkTokenIf(to, pos)
					f.give(to, nil, pos)
				}
				return
			}
		}
	}
	f.report(pos, "no rule says that %s becomes %s", f.str(from), f.str(to))
}

// take checks a and uses it up if it is a permit. It returns the token taken.
func (f *fn) take(a Assert, pos token.Pos, who string) (tok, bool) {
	return f.takeOpt(a, pos, who, true)
}

func (f *fn) takeNoExpire(a Assert, pos token.Pos, who string) (tok, bool) {
	return f.takeOpt(a, pos, who, false)
}

func (f *fn) takeOpt(a Assert, pos token.Pos, who string, expire bool) (tok, bool) {
	switch {
	case len(a.Or) > 0:
		return tok{}, f.takeEither(a, pos, who)
	case len(a.Cmp) > 0:
		if !f.entails(a.Cmp[0]) {
			if len(f.pureCallDefs) > 0 {
				f.learnPureCallDefsInTerm(a.Cmp[0].A, pos, 1)
				f.learnPureCallDefsInTerm(a.Cmp[0].B, pos, 1)
			}
			if !f.entails(a.Cmp[0]) {
				f.report(pos, "%s %s, which isn't proven here", who, f.str(a))
				return tok{}, false
			}
		}
		return tok{}, true
	}
	t, why := f.check(a)
	if why != "" {
		f.report(pos, "%s %s, which %s", who, f.str(a), why)
		if f.kind(a.Token) != Fact {
			delete(f.st.toks, t) // consumed on any path where it was held
			if expire {
				f.expireTethers(a.Token, a.Args)
			}
		}
		return t, false
	}
	if f.kind(t.name) != Fact {
		delete(f.st.toks, t)
		if expire {
			f.expireTethers(t.name, t.terms())
		}
	}
	return t, true
}

func (f *fn) takeEither(a Assert, pos token.Pos, who string) bool {
	ok := func(x Assert) (certain bool, guard Atom, t tok) {
		if len(x.Cmp) > 0 {
			return f.entails(x.Cmp[0]), Atom{}, tok{}
		}
		u, held := f.st.find(mkTok(x.Token, x.Args))
		if !held || f.st.toks[u].unknown || len(f.st.toks[u].and) > 0 {
			return false, Atom{}, u
		}
		return f.st.toks[u].certain(), f.st.toks[u].guard[0], u
	}
	c0, g0, t0 := ok(a.Or[0])
	c1, g1, t1 := ok(a.Or[1])
	use := func(t tok) {
		if t.name != "" && f.kind(t.name) != Fact {
			delete(f.st.toks, t)
			f.expireTethers(t.name, t.terms())
		}
	}
	switch {
	case c0:
		use(t0)
	case c1:
		use(t1)
	case g0 != Atom{} && g1 != Atom{} && g0.not() == g1:
		use(t0)
		use(t1)
	default:
		f.report(pos, "%s %s, and neither is established here", who, f.str(a))
		return false
	}
	return true
}

// leaks reports must tokens that nobody will give up.
func (f *fn) leaks(pos token.Pos, when string) {
	if f.st.dead() {
		return
	}
	for _, t := range sortedKeys(f.st.toks, func(t tok) string { return t.name + t.args }) {
		if f.kind(t.name) == Must {
			some := ""
			if h := f.st.toks[t]; h.unknown || strings.Contains(h.guard[0].A+h.guard[0].B, ".path"+idClose) {
				some = " on some paths"
			} else if !h.certain() {
				if shown := h.show(f.describe); strings.Contains(shown, "…") {
					some = " on some paths"
				} else {
					some = " when " + shown
				}
			}
			f.report(pos, "%s is still held%s %s", f.tokStr(t), some, when)
		}
	}
}

// ---- running a function ----

func (c *checker) function(node ast.Node, body *ast.BlockStmt, sig *types.Signature, ct *Contract, name string) {
	c.neversFromEvents(node, sig, ct)
	if ct == nil && !c.relevant(node) {
		return
	}
	ef := c.evFuncForNode(node)
	if ef == nil {
		if c.evPkg != nil && name != "_" {
			c.errorf(node.Pos(), "internal error: no lowered events for %s", name)
		}
		return
	}
	f := newFn(c, node, body, sig, ct, name)
	f.st = newState()
	f.evGraphs = map[*events.Func]*evGraph{}
	f.evStart(ef, nil, nil)
}

func (c *checker) probeNoPanic(node ast.Node, body *ast.BlockStmt, sig *types.Signature, ct *Contract, name string, nonNil, fnNoPanic uint64, minLen []minLenReq, discover, trackRet bool) probeResult {
	ef := c.evFuncForNode(node)
	if ef == nil {
		return probeResult{panicked: true}
	}
	f := newFn(c, node, body, sig, ct, name)
	f.probe = true
	f.probeNonNil = nonNil
	f.probeFnNoPanic = fnNoPanic
	f.probeMinLen = minLen
	f.discoverMinLen = discover
	f.trackRet = trackRet
	f.st = newState()
	f.evStart(ef, nil, nil)
	res := probeResult{panicked: f.panicked, needMinLen: f.needMinLen}
	if trackRet && !f.panicked {
		res.bounds = f.extractedRetBounds()
		if f.retNonNilInit {
			res.retNonNil = f.retNonNil
		}
	}
	return res
}

func (f *fn) zeroValue(v *types.Var) term {
	return f.zeroTypeValue(v.Type(), v.Pos(), 0, v.Name())
}

func (f *fn) zeroTypeValue(typ types.Type, pos token.Pos, idx int, name string) term {
	switch t := typ.Underlying().(type) {
	case *types.Basic:
		switch {
		case t.Info()&types.IsInteger != 0:
			return zero
		case t.Info()&types.IsBoolean != 0:
			return "false"
		}
	case *types.Pointer, *types.Slice, *types.Map, *types.Chan, *types.Signature:
		return "nil"
	case *types.Interface:
		if _, tp := types.Unalias(typ).(*types.TypeParam); !tp {
			return "nil"
		}
	}
	id := f.fresh(pos, idx, name)
	f.recordKind(id, typ)
	f.learnZeroFacts(typ, id, pos)
	return id
}

func (f *fn) frame() *frame { return f.frames[len(f.frames)-1] }

func (f *fn) holdsAny() bool {
	for t := range f.st.toks {
		if f.kind(t.name) != Fact {
			return true
		}
	}
	return false
}

func elemOf(t types.Type) types.Type {
	if c, ok := under(t).(*types.Chan); ok {
		return c.Elem()
	}
	return nil
}

func src(e ast.Expr) string {
	s := types.ExprString(e)
	if len(s) > 40 {
		s = s[:37] + "..."
	}
	return s
}

func (c *checker) hasNoCopy(t types.Type) types.Type {
	return c.hasNoCopyWalk(t, map[*types.Named]bool{})
}

func (c *checker) hasNoCopyWalk(t types.Type, seen map[*types.Named]bool) types.Type {
	if t == nil || isPtr(t) {
		return nil
	}
	if op := c.op(t, "copy"); op != nil && op.Never {
		return t
	}
	t = types.Unalias(t)
	if n, ok := t.(*types.Named); ok {
		if seen[n] {
			return nil
		}
		seen[n] = true
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for fd := range u.Fields() {
			if found := c.hasNoCopyWalk(fd.Type(), seen); found != nil {
				return found
			}
		}
	case *types.Array:
		if u.Len() > 0 {
			return c.hasNoCopyWalk(u.Elem(), seen)
		}
	}
	return nil
}

func (c *checker) hasNoAddr(t types.Type) types.Type {
	return c.hasNoAddrWalk(t, map[*types.Named]bool{})
}

func (c *checker) hasNoAddrWalk(t types.Type, seen map[*types.Named]bool) types.Type {
	if t == nil || isPtr(t) {
		return nil
	}
	if op := c.op(t, "addr"); op != nil && op.Never {
		return t
	}
	t = types.Unalias(t)
	if n, ok := t.(*types.Named); ok {
		if seen[n] {
			return nil
		}
		seen[n] = true
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for fd := range u.Fields() {
			if found := c.hasNoAddrWalk(fd.Type(), seen); found != nil {
				return found
			}
		}
	case *types.Array:
		if u.Len() > 0 {
			return c.hasNoAddrWalk(u.Elem(), seen)
		}
	}
	return nil
}

func (c *checker) hasAccessType(t types.Type) types.Type {
	return c.hasAccessTypeWalk(t, "", map[*types.Named]bool{})
}

func (c *checker) hasAccessTypeWalk(t types.Type, curKey string, seen map[*types.Named]bool) types.Type {
	if t == nil || isPtr(t) {
		return nil
	}
	if curKey == "" {
		curKey = typeKey(t)
	}
	if c.hasAccessKey(curKey) {
		return t
	}
	t = types.Unalias(t)
	if n, ok := t.(*types.Named); ok {
		if seen[n] {
			return nil
		}
		seen[n] = true
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for fd := range u.Fields() {
			if found := c.hasAccessTypeWalk(fd.Type(), fieldTypeKey(curKey, fd), seen); found != nil {
				return found
			}
		}
	case *types.Array:
		if u.Len() > 0 {
			return c.hasAccessTypeWalk(u.Elem(), "", seen)
		}
	}
	return nil
}

func (c *checker) hasOwnedType(t types.Type) types.Type {
	return c.hasOwnedTypeWalk(t, map[*types.Named]bool{})
}

func (c *checker) hasOwnedTypeWalk(t types.Type, seen map[*types.Named]bool) types.Type {
	if t == nil || isPtr(t) {
		return nil
	}
	if c.owned[typeKey(t)] {
		return t
	}
	t = types.Unalias(t)
	if n, ok := t.(*types.Named); ok {
		if seen[n] {
			return nil
		}
		seen[n] = true
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for fd := range u.Fields() {
			if found := c.hasOwnedTypeWalk(fd.Type(), seen); found != nil {
				return found
			}
		}
	case *types.Array:
		if u.Len() > 0 {
			return c.hasOwnedTypeWalk(u.Elem(), seen)
		}
	}
	return nil
}

// isImmutableConst reports whether fk is a user //pact:const field whose
// by-value contents cannot be modified (excluding //pact:assume const,
// anonymous //pact:guarded / //pact:owned containers, and lock/def fields).
func (c *checker) isImmutableConst(fk string) bool {
	if fk == "" || !c.consts[fk] || c.assumedConsts[fk] || len(c.defsOf(fk)) > 0 {
		return false
	}
	if i := strings.LastIndex(fk, "."); i >= 0 && c.owned[fk[:i]+"$"+fk[i+1:]] {
		return false
	}
	return true
}

func (c *checker) hasConst(t types.Type) types.Type {
	if t == nil {
		return nil
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		if k := typeKey(t); k != "" {
			prefix := k + "."
			anonPrefix := k + "$"
			for ck := range c.consts {
				if c.assumedConsts[ck] {
					continue
				}
				if strings.HasPrefix(ck, prefix) || strings.HasPrefix(ck, anonPrefix) {
					return t
				}
			}
		}
		for fd := range u.Fields() {
			if found := c.hasConst(fd.Type()); found != nil {
				return found
			}
		}
	case *types.Array:
		return c.hasConst(u.Elem())
	}
	return nil
}

func (c *checker) hasDefs(t types.Type) (types.Type, string) {
	if t == nil || len(c.defs) == 0 {
		return nil, ""
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		if k := typeKey(t); k != "" {
			for _, d := range c.defs {
				if strings.HasPrefix(d.Field, k+".") || strings.HasPrefix(d.Field, k+"$") {
					return t, strings.ReplaceAll(d.Field[len(k)+1:], "$", ".")
				}
			}
		}
		for fd := range u.Fields() {
			if st, field := c.hasDefs(fd.Type()); st != nil {
				return st, field
			}
		}
	case *types.Array:
		return c.hasDefs(u.Elem())
	}
	return nil, ""
}

// finish ends the current frame normally, after its deferred calls have run.
func (f *fn) finish(vals []term, pos token.Pos) {
	fr := f.frame()
	res := fr.sig.Results()
	for i := range vals {
		if v := res.At(i); v.Name() != "" && v.Name() != "_" {
			vals[i] = ""
			if f.clean(v) {
				vals[i] = f.variable(v)
			}
		}
		if vals[i] == "" {
			vals[i] = f.fresh(pos, 100+i, "")
		}
	}
	if fr.evLit != nil {
		for i, v := range fr.eg.resVars {
			f.st.env[v] = vals[i]
		}
		fr.exits = append(fr.exits, f.st)
		return
	}
	if f.trackRet && !f.st.dead() {
		f.recordRetBounds(vals)
	}
	if f.contract.provesExitsGoroutine() {
		f.report(pos, "%s says exits goroutine, so it must not return normally", f.name)
	}
	b := slices.Clone(f.bind)
	for i, t := range vals {
		b = append(b, [2]string{ph("r", i), t})
		if t != "nil" && f.names[t] == "" {
			if v := res.At(i); v.Name() != "" {
				f.names[t] = v.Name()
			}
		}
	}
	f.checkConfinedReturn(vals, b, pos)
	f.returnBorrows(pos, "at this return")
	var todo []Clause
	for _, cl := range f.contract.Clauses {
		if cl.Verb == "provides" {
			todo = append(todo, cl)
		}
	}
	splits := 256
	f.settle(todo, b, pos, &splits)
}

// settle checks what the function provides, splitting into cases where a
// condition isn't decided yet.
func (f *fn) settle(todo []Clause, b binding, pos token.Pos, splits *int) {
	if f.st.dead() {
		return
	}
	if len(todo) == 0 {
		f.leaks(pos, "at this return")
		return
	}
	cl := todo[0]
	conds := b.atoms(cl.If)
	for _, c := range conds {
		if f.entails(c.not()) {
			f.settle(todo[1:], b, pos, splits)
			return
		}
	}
	st := f.st
	yes := st.clone()
	f.st = yes
	for _, c := range conds {
		if f.entails(c) {
			f.learn(c)
			continue
		}
		if *splits <= 0 {
			f.tooBig = true
			f.report(pos, "%s is too complicated for the analysis to settle", f.name)
			return
		}
		*splits--
		no := f.st.clone()
		f.st = no
		f.learn(c.not())
		f.settle(todo[1:], b, pos, splits)
		f.st = yes
		f.learn(c)
		if f.st.dead() {
			return
		}
	}
	if f.st.dead() {
		return
	}
	var as []Assert
	for _, a := range cl.A {
		as = append(as, f.stands(b.assert(a))...)
	}
	for _, a := range as {
		if cl.Assumed {
			f.checkTokenIf(a, pos)
			if a.Token != "" && f.kind(a.Token) != Fact {
				if t, ok := f.st.find(mkTok(a.Token, a.Args)); ok {
					delete(f.st.toks, t)
				}
			}
			continue
		}
		who := f.name + " provides"
		if len(cl.If) > 0 {
			var parts []string
			for _, c := range cl.If {
				parts = append(parts, showAtom(c, f.declared))
			}
			who = "when " + strings.Join(parts, " && ") + ", " + who
		}
		f.take(a, pos, who)
	}
	f.settle(todo[1:], b, pos, splits)
}

// returnBorrows checks that what was lent to the function is still there.
func (f *fn) returnBorrows(pos token.Pos, when string) {
	for _, cl := range f.contract.Clauses {
		if cl.Verb != "borrows" {
			continue
		}
		for _, a := range f.meaning(cl.A) {
			if cl.Assumed {
				if t, ok := f.st.find(mkTok(a.Token, a.Args)); ok && a.Token != "" && f.kind(a.Token) != Fact {
					delete(f.st.toks, t)
				}
				continue
			}
			if a.Token == "" {
				continue // comparisons can't stop being true
			}
			if strings.HasPrefix(a.Token, readPrefix) {
				if t, why := f.lendable(a); why != "" {
					f.report(pos, "%s was only borrowed and %s %s", f.str(a), strings.Replace(why, "isn't established here", "isn't held any more", 1), when)
					delete(f.st.toks, t)
				} else if t.name != "" {
					delete(f.st.toks, t)
				}
				continue
			}
			if t, why := f.check(a); why != "" {
				f.report(pos, "%s was only borrowed and %s %s", f.str(a), strings.Replace(why, "isn't established here", "isn't held any more", 1), when)
				delete(f.st.toks, t)
			} else if f.kind(t.name) != Fact {
				delete(f.st.toks, t)
			}
		}
	}
}

// ---- deferred calls and panics ----

func (f *fn) runDefers(lvl int) {
	for len(f.st.defers[lvl]) > 0 {
		ds := f.st.defers[lvl]
		d := ds[len(ds)-1]
		f.st.defers[lvl] = ds[: len(ds)-1 : len(ds)-1]
		if d.when != (Atom{}) {
			if f.st.entails(d.when.not()) {
				continue
			}
			if f.st.entails(d.when) {
				d.when = Atom{}
			}
		}
		before := f.st.clone()
		if d.when != (Atom{}) {
			f.learn(d.when)
		}
		args := strings.Split(d.args, "\x00")
		runOne := func() {
			f.evPerformDefer(d, args)
		}
		runOne()
		if d.multi {
			once := f.st.clone()
			runOne()
			j := joiner{c: f.checker, at: fmt.Sprintf("d%d", d.pos()), kill: func(string) bool { return false }, lost: func(s *state, t tok) {
				old := f.st
				f.st = s
				f.report(d.pos(), "%s is still held when its value goes out of reach here", f.tokStr(t))
				f.st = old
			}}
			f.st = j.join([]*state{before, once, f.st})
			continue
		}
		if d.when != (Atom{}) {
			after := f.st
			f.st = before
			f.learn(d.when.not())
			before, f.st = f.st, after
		}
		if d.may || d.when != (Atom{}) {
			j := joiner{c: f.checker, at: fmt.Sprintf("d%d", d.pos()), kill: func(string) bool { return false }, lost: func(s *state, t tok) {
				old := f.st
				f.st = s
				f.report(d.pos(), "%s is still held when its value goes out of reach here", f.tokStr(t))
				f.st = old
			}}
			f.st = j.join([]*state{before, f.st})
		}
	}
}

func (c *checker) posInNoPanicSpan(pos token.Pos) bool {
	for _, sp := range c.noPanicSpans {
		if pos >= sp[0] && pos < sp[1] {
			return true
		}
	}
	return false
}

func (f *fn) inNoPanicSpan(pos token.Pos) bool {
	for _, sp := range f.noPanicSpans {
		if pos >= sp[0] && pos < sp[1] {
			if f.node != nil {
				if sp[0] >= f.node.Pos() && sp[1] <= f.node.End() {
					return true
				}
			} else if f.evRoot != nil && sp[0] >= f.evRoot.Pos {
				return true
			}
		}
	}
	return false
}

// mayPanic checks the path on which the operation at pos panics.
func (f *fn) mayPanic(pos token.Pos, why string) {
	f.mayPanicKind(pos, why, true, false)
}

func (f *fn) mayPanicKind(pos token.Pos, why string, recoverable, exits bool) {
	if f.st.dead() {
		return
	}
	f.mayPanicCount++
	if !exits && f.inNoPanicSpan(pos) {
		return
	}
	if f.probe {
		f.panicked = true
		return
	}
	if f.contract.proves("nopanic") {
		if exits {
			f.report(pos, "%s is nopanic, but %s exits", f.name, why)
		} else {
			f.report(pos, "%s is nopanic, but %s may panic", f.name, why)
		}
	}
	st, frames := f.st, f.frames
	defer func() { f.st, f.frames = st, frames }()
	f.st = st.clone()
	for lvl := len(f.frames) - 1; lvl >= 0; lvl-- {
		f.frames = frames[: lvl+1 : lvl+1]
		mayRec := recoverable && slices.ContainsFunc(f.st.defers[lvl], func(d deferred) bool {
			if d.noRec {
				return false
			}
			if d.when != (Atom{}) && f.st.entails(d.when.not()) {
				return false
			}
			return f.evMayRecover(d)
		})
		mustRec := recoverable && slices.ContainsFunc(f.st.defers[lvl], func(d deferred) bool {
			return f.evMustRecover(d)
		})
		f.runDefers(lvl)
		if mayRec {
			saved := f.st.clone()
			fr := f.frame()
			res := fr.sig.Results()
			vals := make([]term, res.Len())
			for i := range vals {
				v := res.At(i)
				if v.Name() == "" || v.Name() == "_" {
					f.madeZero(v.Type(), pos)
					vals[i] = f.zeroTypeValue(v.Type(), pos, 100+i, "")
				}
			}
			f.finish(vals, pos)
			if mustRec {
				return
			}
			f.st = saved
		}
		if lvl > 0 {
			f.st.defers = f.st.defers[:lvl]
		}
	}
	when := "if " + why + " panics"
	if exits {
		when = "if " + why + " exits"
	}
	f.returnBorrows(pos, when)
	f.leaks(pos, when)
}

// closure checks a literal that will run at some other time. It knows the
// facts true now, and holds only the asserts in given.
func (f *fn) localFnContract(v *types.Var) *Contract {
	if v == nil || f.assigned[v] || f.dirty[v] != "" {
		return nil
	}
	return f.localFns[v]
}

func stripNoPanic(ct *Contract) *Contract {
	if ct == nil {
		return nil
	}
	out := &Contract{Fns: ct.Fns}
	for _, cl := range ct.Clauses {
		if cl.Verb != "nopanic" {
			out.Clauses = append(out.Clauses, cl)
		}
	}
	return out
}

func (f *fn) paramSlotIfEntry(v *types.Var) (int, bool) {
	if v == nil || !f.clean(v) {
		return 0, false
	}
	slot := -1
	place := ""
	if v == f.sig.Recv() {
		slot = 0
		place = recvPH
	} else if i := f.paramIndex(v); i >= 0 {
		slot = i + 1
		place = ph("p", i)
	}
	if slot < 0 {
		return 0, false
	}
	cur := f.variable(v)
	if cur == "" {
		return 0, false
	}
	for _, b := range f.bind {
		if b[0] == place && f.st.entails(eq(cur, b[1])) {
			return slot, true
		}
	}
	return 0, false
}

// relevant reports whether anything in root could involve a contract. If not,
// there is nothing to track and nothing to report.
func (c *checker) relevant(root ast.Node) bool {
	for pos := range c.body {
		if pos >= root.Pos() && pos < root.End() {
			return true
		}
	}
	for lp := range c.loopInvs {
		if lp.Pos() >= root.Pos() && lp.End() <= root.End() {
			return true
		}
	}
	for _, sp := range c.noPanicSpans {
		if sp[0] >= root.Pos() && sp[1] <= root.End() {
			return true
		}
	}
	found := false
	ast.Inspect(root, func(n ast.Node) bool {
		if found {
			return false
		}
		switch n := n.(type) {
		case *ast.FuncLit:
			if len(c.litDirs[n]) > 0 {
				found = true
			}
		case *ast.Ident:
			if fn, ok := c.info.Uses[n].(*types.Func); ok && c.matters(c.contract(fn)) {
				found = true
			}
			if v, ok := c.info.ObjectOf(n).(*types.Var); ok && len(c.varInvariants[v]) > 0 {
				found = true
			}
		}
		if e, ok := n.(ast.Expr); ok {
			if t := c.info.TypeOf(e); t != nil && (c.isSpecialType(t) || (c.hasAnyNewReq && c.typeContainsNewReq(t))) {
				found = true
			}
		}
		return !found
	})
	return found
}
