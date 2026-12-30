package events

import (
	"fmt"
	"go/token"
	"slices"
)

// Validate checks structural well-formedness of f:
//   - all referenced ValIDs are in bounds and typed
//   - every ValLocal is defined once and defined before use in its block
//   - no KindUnknown events
//   - every block ends with a terminator matching Succs
//   - Phi edges reference valid predecessor blocks
//   - when fset != nil and f is a declared/literal function with valid extent,
//     every valid Event.Pos falls within [f.Pos, f.End]
func Validate(f *Func, fset *token.FileSet) []error {
	var errs []error
	errf := func(format string, args ...any) {
		errs = append(errs, fmt.Errorf(f.Name+": "+format, args...))
	}

	if len(f.Vals) == 0 || f.Vals[0].Kind != ValInvalid {
		errf("Vals[0] must be ValInvalid sentinel")
		return errs
	}

	checkVal := func(where string, id ValID) {
		if id <= 0 || int(id) >= len(f.Vals) {
			errf("%s: ValID %d out of range [1, %d)", where, id, len(f.Vals))
			return
		}
		if f.Vals[id].Kind == ValInvalid {
			errf("%s: references ValInvalid (v%d)", where, id)
		}
	}

	for i := 1; i < len(f.Vals); i++ {
		v := f.Vals[i]
		if v.ID != ValID(i) {
			errf("Vals[%d].ID = %d", i, v.ID)
		}
		if v.Type == nil && v.Kind != ValInvalid {
			errf("v%d (%s): nil Type", i, v.Name)
		}
	}
	for i, id := range f.Params {
		checkVal(fmt.Sprintf("param[%d]", i), id)
	}
	for i, id := range f.FreeVars {
		checkVal(fmt.Sprintf("freevar[%d]", i), id)
	}

	defCount := make([]int, len(f.Vals))
	checkExtent := fset != nil && (f.Kind == FuncDeclared || f.Kind == FuncLiteral) && f.Pos.IsValid() && f.End.IsValid()
	var fnFile *token.File
	if checkExtent {
		fnFile = fset.File(f.Pos)
	}

	nBlocks := len(f.Blocks)
	for bi, b := range f.Blocks {
		if b.Index != bi {
			errf("block %d has Index=%d", bi, b.Index)
		}
		if len(b.Events) == 0 {
			errf("b%d: empty block", bi)
			continue
		}
		for ei, ev := range b.Events {
			loc := fmt.Sprintf("b%d[%d](%s)", bi, ei, ev.Kind)
			if ev.Kind == KindUnknown {
				errf("%s: KindUnknown", loc)
			}
			isLast := ei == len(b.Events)-1
			if ev.Kind.IsTerminator() && !isLast {
				errf("%s: terminator before end of block", loc)
			}
			if isLast && !ev.Kind.IsTerminator() {
				errf("%s: block does not end with terminator", loc)
			}
			if ev.Result != 0 {
				checkVal(loc+".result", ev.Result)
				if ev.Result > 0 && int(ev.Result) < len(f.Vals) {
					defCount[ev.Result]++
					v := f.Vals[ev.Result]
					if v.Kind != ValLocal {
						errf("%s: result v%d has Kind=%s, want local", loc, ev.Result, v.Kind)
					}
					if v.DefBlock != bi || v.DefEvent != ei {
						errf("%s: result v%d has Def=(%d,%d)", loc, ev.Result, v.DefBlock, v.DefEvent)
					}
				}
			}

			checkUse := func(where string, id ValID, allowSameBlockLater bool) {
				checkVal(where, id)
				if id <= 0 || int(id) >= len(f.Vals) {
					return
				}
				v := f.Vals[id]
				if v.Kind == ValLocal {
					if v.DefBlock < 0 || v.DefBlock >= nBlocks {
						errf("%s: uses v%d with invalid DefBlock %d", where, id, v.DefBlock)
					} else if v.DefBlock == bi && !allowSameBlockLater && v.DefEvent >= ei {
						errf("%s: uses v%d before its definition at b%d[%d]", where, id, v.DefBlock, v.DefEvent)
					}
				}
			}

			for oi, op := range ev.Ops {
				checkUse(fmt.Sprintf("%s.%s[%d]", loc, op.Role, oi), op.Val, false)
			}
			for pi, pe := range ev.PhiEdges {
				if !slices.Contains(b.Preds, pe.Pred) {
					errf("%s: phi edge[%d] pred b%d not in block Preds %v", loc, pi, pe.Pred, b.Preds)
				}
				checkUse(fmt.Sprintf("%s.phi[%d]", loc, pi), pe.Val, true)
			}
			for si, sc := range ev.SelectCases {
				checkUse(fmt.Sprintf("%s.select[%d].chan", loc, si), sc.Chan, false)
				if sc.Dir == SelectSend {
					checkUse(fmt.Sprintf("%s.select[%d].send", loc, si), sc.Send, false)
				}
			}
			if ev.Ghost != nil {
				for name, id := range ev.Ghost.Locals {
					checkVal(fmt.Sprintf("%s.ghost.local[%s]", loc, name), id)
				}
			}

			switch ev.Kind {
			case If:
				wantSuccs := []int{ev.TrueBlock, ev.FalseBlock}
				if !slices.Equal(b.Succs, wantSuccs) {
					errf("%s: If targets %v != Succs %v", loc, wantSuccs, b.Succs)
				}
				if ev.TrueBlock < 0 || ev.TrueBlock >= nBlocks || ev.FalseBlock < 0 || ev.FalseBlock >= nBlocks {
					errf("%s: If target out of range", loc)
				}
			case Jump:
				wantSuccs := []int{ev.TargetBlock}
				if !slices.Equal(b.Succs, wantSuccs) {
					errf("%s: Jump target %v != Succs %v", loc, wantSuccs, b.Succs)
				}
				if ev.TargetBlock < 0 || ev.TargetBlock >= nBlocks {
					errf("%s: Jump target out of range", loc)
				}
			case Return, Panic:
				if len(b.Succs) != 0 {
					errf("%s: %s block has Succs %v", loc, ev.Kind, b.Succs)
				}
			}

			if checkExtent && ev.Pos.IsValid() && fnFile != nil {
				evFile := fset.File(ev.Pos)
				if evFile != fnFile || ev.Pos < f.Pos || ev.Pos > f.End {
					errf("%s: pos %s outside function extent [%s, %s]", loc, fset.Position(ev.Pos), fset.Position(f.Pos), fset.Position(f.End))
				}
			}
		}
	}

	for i := 1; i < len(f.Vals); i++ {
		if f.Vals[i].Kind == ValLocal && defCount[i] != 1 {
			errf("local v%d (%s) defined %d times, want 1", i, f.Vals[i].Name, defCount[i])
		}
	}

	return errs
}
