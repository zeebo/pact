package events

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
)

func shortType(t types.Type) string {
	if t == nil {
		return "<nil>"
	}
	return types.TypeString(t, func(p *types.Package) string { return p.Name() })
}

func formatValRef(f *Func, id ValID) string {
	v := f.ValOf(id)
	if v == nil {
		return fmt.Sprintf("v%d", id)
	}
	switch v.Kind {
	case ValConst:
		if v.IsNil {
			return fmt.Sprintf("nil:%s", shortType(v.Type))
		}
		if v.Const != nil {
			return fmt.Sprintf("%s:%s", v.Const.ExactString(), shortType(v.Type))
		}
		return fmt.Sprintf("const:%s", shortType(v.Type))
	case ValGlobal:
		return fmt.Sprintf("@%s", v.Name)
	case ValBuiltin:
		return v.Name
	case ValFunc:
		if v.Func != nil {
			return v.Func.Name
		}
		return v.Name
	default:
		if v.Name != "" {
			return fmt.Sprintf("v%d(%s)", id, v.Name)
		}
		return fmt.Sprintf("v%d", id)
	}
}

func formatFlags(fl Flags) string {
	if fl == 0 {
		return ""
	}
	var parts []string
	if fl&FlagWhole != 0 {
		parts = append(parts, "whole")
	}
	if fl&FlagInit != 0 {
		parts = append(parts, "init")
	}
	if fl&FlagCommaOk != 0 {
		parts = append(parts, "commaok")
	}
	if fl&FlagHeap != 0 {
		parts = append(parts, "heap")
	}
	if fl&FlagString != 0 {
		parts = append(parts, "string")
	}
	if fl&FlagDiscard != 0 {
		parts = append(parts, "discard")
	}
	return "[" + strings.Join(parts, ",") + "]"
}

// FormatEvent formats a single Event into one readable line.
func FormatEvent(f *Func, ev Event, fset *token.FileSet) string {
	var b strings.Builder
	if ev.Result != 0 {
		v := f.ValOf(ev.Result)
		if v != nil && v.Name != "" {
			fmt.Fprintf(&b, "v%d(%s) = ", ev.Result, v.Name)
		} else {
			fmt.Fprintf(&b, "v%d = ", ev.Result)
		}
	}
	b.WriteString(ev.Kind.String())
	if ev.Sub != SubNone {
		b.WriteByte('.')
		b.WriteString(ev.Sub.String())
	}
	if ev.CallKind != CallKindNone {
		b.WriteByte('.')
		b.WriteString(ev.CallKind.String())
	}
	if fl := formatFlags(ev.Flags); fl != "" {
		b.WriteString(fl)
	}

	switch ev.Kind {
	case Alloc, Box, Assert, Convert:
		if ev.Type != nil {
			fmt.Fprintf(&b, " <%s>", shortType(ev.Type))
		}
	case Addr:
		if ev.Sub == AddrField {
			if ev.Field != nil {
				fmt.Fprintf(&b, " .%s", ev.Field.Name())
			} else {
				fmt.Fprintf(&b, " #%d", ev.FieldIndex)
			}
		}
	case Proj:
		if ev.Sub == ProjField {
			if ev.Field != nil {
				fmt.Fprintf(&b, " .%s", ev.Field.Name())
			} else {
				fmt.Fprintf(&b, " #%d", ev.FieldIndex)
			}
		}
	case Extract:
		fmt.Fprintf(&b, " #%d", ev.FieldIndex)
	case UnOp, BinOp:
		fmt.Fprintf(&b, " %s", ev.Op.String())
	case Closure:
		if ev.Func != nil {
			fmt.Fprintf(&b, " %s(%s)", ev.Func.Name, ev.Func.Kind)
		}
	case Call:
		switch ev.CallKind {
		case CallStatic:
			if ev.Func != nil {
				fmt.Fprintf(&b, " %s(%s)", ev.Func.Name, ev.Func.Kind)
			}
		case CallInvoke:
			if ev.Method != nil {
				fmt.Fprintf(&b, " .%s", ev.Method.Name())
			}
		case CallBuiltin:
			fmt.Fprintf(&b, " %s", ev.Builtin)
		}
	case Phi:
		for _, pe := range ev.PhiEdges {
			fmt.Fprintf(&b, " [b%d: %s]", pe.Pred, formatValRef(f, pe.Val))
		}
	case Select:
		if ev.Blocking {
			b.WriteString(" blocking")
		} else {
			b.WriteString(" nonblocking")
		}
		for _, sc := range ev.SelectCases {
			if sc.Dir == SelectSend {
				fmt.Fprintf(&b, " [send %s <- %s]", formatValRef(f, sc.Chan), formatValRef(f, sc.Send))
			} else {
				fmt.Fprintf(&b, " [recv <-%s]", formatValRef(f, sc.Chan))
			}
		}
	case If:
		for _, op := range ev.Ops {
			fmt.Fprintf(&b, " %s:%s", op.Role, formatValRef(f, op.Val))
		}
		fmt.Fprintf(&b, " -> b%d, b%d", ev.TrueBlock, ev.FalseBlock)
	case Jump:
		fmt.Fprintf(&b, " -> b%d", ev.TargetBlock)
	case Ghost:
		if ev.Ghost != nil {
			fmt.Fprintf(&b, " %s %s", ev.Ghost.Verb, ev.Ghost.Text)
		}
	}

	if ev.Kind != If {
		for _, op := range ev.Ops {
			if op.Role == RoleArg || op.Role == RoleBind || op.Role == RoleResult {
				fmt.Fprintf(&b, " %s%d:%s", op.Role, op.Index, formatValRef(f, op.Val))
			} else {
				fmt.Fprintf(&b, " %s:%s", op.Role, formatValRef(f, op.Val))
			}
		}
	}

	if fset != nil && ev.Pos.IsValid() {
		p := fset.Position(ev.Pos)
		fmt.Fprintf(&b, " @%s:%d", filepath.Base(p.Filename), p.Line)
	}
	return b.String()
}

// FormatFunc renders f in the canonical text form.
func FormatFunc(f *Func, fset *token.FileSet) string {
	var b strings.Builder
	fmt.Fprintf(&b, "func %s (", f.Name)
	for i, pid := range f.Params {
		if i > 0 {
			b.WriteString(", ")
		}
		v := f.ValOf(pid)
		if v != nil {
			role := "param"
			if f.HasRecv && i == 0 {
				role = "recv"
			}
			fmt.Fprintf(&b, "%s v%d(%s): %s", role, pid, v.Name, shortType(v.Type))
		}
	}
	b.WriteString(")")
	if len(f.FreeVars) > 0 {
		b.WriteString(" free(")
		for i, fid := range f.FreeVars {
			if i > 0 {
				b.WriteString(", ")
			}
			v := f.ValOf(fid)
			if v != nil {
				fmt.Fprintf(&b, "v%d(%s): %s", fid, v.Name, shortType(v.Type))
			}
		}
		b.WriteString(")")
	}
	fmt.Fprintf(&b, " [%s]\n", f.Kind)
	for _, blk := range f.Blocks {
		fmt.Fprintf(&b, "b%d:", blk.Index)
		if blk.Comment != "" {
			fmt.Fprintf(&b, " # %s", blk.Comment)
		}
		b.WriteByte('\n')
		for _, ev := range blk.Events {
			b.WriteString("  ")
			b.WriteString(FormatEvent(f, ev, fset))
			b.WriteByte('\n')
		}
	}
	return b.String()
}

// Parse parses a simple event program written in text form for unit testing
// check logic without Go source.
//
// Syntax:
//
//	func Name (p1: int, p2: *int)
//	b0:
//	  v3 = alloc.local <int>
//	  store.mem addr:v3 val:p1
//	  v4 = load.mem addr:v3
//	  return result0:v4
func Parse(src string) (*Func, error) {
	lines := strings.Split(src, "\n")
	var f *Func
	byName := map[string]ValID{}
	var cur *Block

	parseType := func(s string) types.Type {
		s = strings.TrimSpace(s)
		if s == "" || s == "any" {
			return types.Universe.Lookup("any").Type()
		}
		if strings.HasPrefix(s, "*") {
			inner := s[1:]
			switch inner {
			case "int":
				return types.NewPointer(types.Typ[types.Int])
			case "bool":
				return types.NewPointer(types.Typ[types.Bool])
			case "string":
				return types.NewPointer(types.Typ[types.String])
			default:
				return types.NewPointer(types.NewStruct(nil, nil))
			}
		}
		if strings.HasPrefix(s, "[]") {
			return types.NewSlice(types.Typ[types.Int])
		}
		if strings.HasPrefix(s, "map[") {
			return types.NewMap(types.Typ[types.String], types.Typ[types.Int])
		}
		if strings.HasPrefix(s, "chan ") {
			return types.NewChan(types.SendRecv, types.Typ[types.Int])
		}
		switch s {
		case "int":
			return types.Typ[types.Int]
		case "bool":
			return types.Typ[types.Bool]
		case "string":
			return types.Typ[types.String]
		case "byte":
			return types.Typ[types.Byte]
		case "error":
			return types.Universe.Lookup("error").Type()
		default:
			return types.Typ[types.UntypedNil]
		}
	}

	resolveVal := func(tok string) (ValID, error) {
		if id, ok := byName[tok]; ok {
			return id, nil
		}
		if strings.HasPrefix(tok, "nil") {
			id := f.AddVal(Val{Kind: ValConst, Name: "nil", IsNil: true, Type: types.Typ[types.UntypedNil], DefBlock: -1, DefEvent: -1})
			return id, nil
		}
		if n, err := strconv.ParseInt(tok, 10, 64); err == nil {
			id := f.AddVal(Val{Kind: ValConst, Name: tok, Const: constant.MakeInt64(n), Type: types.Typ[types.Int], DefBlock: -1, DefEvent: -1})
			return id, nil
		}
		if tok == "true" || tok == "false" {
			id := f.AddVal(Val{Kind: ValConst, Name: tok, Const: constant.MakeBool(tok == "true"), Type: types.Typ[types.Bool], DefBlock: -1, DefEvent: -1})
			return id, nil
		}
		return 0, fmt.Errorf("unknown value %q", tok)
	}

	for ln, raw := range lines {
		line := strings.TrimSpace(raw)
		if idx := strings.Index(line, "#"); idx >= 0 {
			line = strings.TrimSpace(line[:idx])
		}
		if line == "" {
			continue
		}
		if strings.HasPrefix(line, "func ") {
			rest := strings.TrimSpace(strings.TrimPrefix(line, "func "))
			lp := strings.IndexByte(rest, '(')
			rp := strings.LastIndexByte(rest, ')')
			if lp < 0 || rp < lp {
				return nil, fmt.Errorf("line %d: malformed func header %q", ln+1, line)
			}
			name := strings.TrimSpace(rest[:lp])
			f = NewFunc(name, types.NewSignatureType(nil, nil, nil, nil, nil, false))
			f.Kind = FuncDeclared
			paramStr := strings.TrimSpace(rest[lp+1 : rp])
			if paramStr != "" {
				for i, p := range strings.Split(paramStr, ",") {
					p = strings.TrimSpace(p)
					pname, ptype, ok := strings.Cut(p, ":")
					if !ok {
						return nil, fmt.Errorf("line %d: param %q missing type", ln+1, p)
					}
					pname = strings.TrimSpace(pname)
					ty := parseType(ptype)
					id := f.AddVal(Val{
						Kind:       ValParam,
						Name:       pname,
						Type:       ty,
						ParamIndex: i,
						DefBlock:   -1,
						DefEvent:   -1,
					})
					f.Params = append(f.Params, id)
					byName[pname] = id
				}
			}
			continue
		}
		if f == nil {
			return nil, fmt.Errorf("line %d: expected func header first", ln+1)
		}
		if strings.HasSuffix(line, ":") && strings.HasPrefix(line, "b") {
			idx, err := strconv.Atoi(line[1 : len(line)-1])
			if err != nil {
				return nil, fmt.Errorf("line %d: bad block label %q", ln+1, line)
			}
			for len(f.Blocks) <= idx {
				f.Blocks = append(f.Blocks, &Block{Index: len(f.Blocks)})
			}
			cur = f.Blocks[idx]
			continue
		}
		if cur == nil {
			return nil, fmt.Errorf("line %d: event outside block", ln+1)
		}

		var resName string
		evText := line
		if lhs, rhs, ok := strings.Cut(line, "="); ok && !strings.HasPrefix(strings.TrimSpace(lhs), "ghost") {
			if !strings.ContainsAny(strings.TrimSpace(lhs), " .:") {
				resName = strings.TrimSpace(lhs)
				evText = strings.TrimSpace(rhs)
			}
		}

		toks := strings.Fields(evText)
		if len(toks) == 0 {
			continue
		}
		head := toks[0]
		var ev Event
		if bi := strings.IndexByte(head, '['); bi >= 0 && strings.HasSuffix(head, "]") {
			for fl := range strings.SplitSeq(head[bi+1:len(head)-1], ",") {
				switch fl {
				case "whole":
					ev.Flags |= FlagWhole
				case "init":
					ev.Flags |= FlagInit
				case "commaok":
					ev.Flags |= FlagCommaOk
				case "heap":
					ev.Flags |= FlagHeap
				case "string":
					ev.Flags |= FlagString
				case "discard":
					ev.Flags |= FlagDiscard
				}
			}
			head = head[:bi]
		}
		parts := strings.Split(head, ".")
		kind, err := parseKind(parts[0])
		if err != nil {
			return nil, fmt.Errorf("line %d: %w", ln+1, err)
		}
		ev.Kind = kind
		if len(parts) >= 2 {
			ev.Sub = parseSubKind(kind, parts[1])
		}
		if len(parts) >= 3 {
			ev.CallKind = parseCallKind(parts[2])
		}

		if ev.Kind == Ghost {
			rest := strings.TrimSpace(strings.TrimPrefix(evText, toks[0]))
			verb, text, _ := strings.Cut(rest, " ")
			ev.Ghost = &GhostData{Verb: verb, Text: strings.TrimSpace(text)}
		} else {
			for i := 1; i < len(toks); i++ {
				t := toks[i]
				if t == "->" {
					if ev.Kind == Jump && i+1 < len(toks) {
						tb, err := strconv.Atoi(strings.TrimPrefix(toks[i+1], "b"))
						if err != nil {
							return nil, fmt.Errorf("line %d: bad jump target %q", ln+1, toks[i+1])
						}
						ev.TargetBlock = tb
						cur.Succs = []int{tb}
					} else if ev.Kind == If && i+2 < len(toks) {
						t1, err1 := strconv.Atoi(strings.TrimSuffix(strings.TrimPrefix(toks[i+1], "b"), ","))
						t2, err2 := strconv.Atoi(strings.TrimPrefix(toks[i+2], "b"))
						if err1 != nil || err2 != nil {
							return nil, fmt.Errorf("line %d: bad if targets", ln+1)
						}
						ev.TrueBlock, ev.FalseBlock = t1, t2
						cur.Succs = []int{t1, t2}
					}
					break
				}
				if strings.HasPrefix(t, "<") && strings.HasSuffix(t, ">") {
					ev.Type = parseType(t[1 : len(t)-1])
					continue
				}
				if roleStr, valStr, ok := strings.Cut(t, ":"); ok {
					role, idx, okRole := parseRole(roleStr)
					if okRole {
						vid, err := resolveVal(valStr)
						if err != nil {
							return nil, fmt.Errorf("line %d: %w", ln+1, err)
						}
						ev.Ops = append(ev.Ops, Operand{Role: role, Index: idx, Val: vid})
						continue
					}
				}
				if ev.Kind == Call && ev.CallKind == CallStatic && ev.Func == nil {
					ev.Func = &FuncRef{Name: t, Kind: FuncDeclared}
					continue
				}
				if ev.Kind == Call && ev.CallKind == CallBuiltin && ev.Builtin == "" {
					ev.Builtin = t
					continue
				}
				if ev.Kind == Closure && ev.Func == nil {
					ev.Func = &FuncRef{Name: t, Kind: FuncDeclared}
					continue
				}
			}
		}

		evIdx := len(cur.Events)
		if resName != "" {
			ty := ev.Type
			if ty == nil {
				ty = types.Typ[types.Int]
			}
			if ev.Kind == Alloc && ev.Sub != AllocMakeSlice && ev.Sub != AllocMakeMap && ev.Sub != AllocMakeChan {
				ty = types.NewPointer(ty)
			}
			id := f.AddVal(Val{
				Kind:     ValLocal,
				Name:     resName,
				Type:     ty,
				DefBlock: cur.Index,
				DefEvent: evIdx,
			})
			byName[resName] = id
			ev.Result = id
		}
		cur.Events = append(cur.Events, ev)
	}

	if f == nil {
		return nil, fmt.Errorf("empty event program")
	}
	// Wire Preds from Succs.
	for _, b := range f.Blocks {
		for _, s := range b.Succs {
			if s >= 0 && s < len(f.Blocks) {
				if !slices.Contains(f.Blocks[s].Preds, b.Index) {
					f.Blocks[s].Preds = append(f.Blocks[s].Preds, b.Index)
				}
			}
		}
	}
	return f, nil
}

func parseKind(s string) (Kind, error) {
	switch s {
	case "alloc":
		return Alloc, nil
	case "addr":
		return Addr, nil
	case "load":
		return Load, nil
	case "store":
		return Store, nil
	case "box":
		return Box, nil
	case "assert":
		return Assert, nil
	case "convert":
		return Convert, nil
	case "closure":
		return Closure, nil
	case "call":
		return Call, nil
	case "rundefers":
		return RunDefers, nil
	case "send":
		return Send, nil
	case "recv":
		return Recv, nil
	case "select":
		return Select, nil
	case "range":
		return Range, nil
	case "next":
		return Next, nil
	case "unop":
		return UnOp, nil
	case "binop":
		return BinOp, nil
	case "proj":
		return Proj, nil
	case "extract":
		return Extract, nil
	case "phi":
		return Phi, nil
	case "if":
		return If, nil
	case "jump":
		return Jump, nil
	case "return":
		return Return, nil
	case "panic":
		return Panic, nil
	case "ghost":
		return Ghost, nil
	default:
		return KindUnknown, fmt.Errorf("unknown event kind %q", s)
	}
}

func parseSubKind(k Kind, s string) SubKind {
	switch k {
	case Alloc:
		switch s {
		case "local":
			return AllocLocalVar
		case "heap":
			return AllocHeapVar
		case "complit":
			return AllocCompLit
		case "slicelit":
			return AllocSliceLit
		case "varargs":
			return AllocVarArgs
		case "new":
			return AllocNew
		case "makeslice":
			return AllocMakeSlice
		case "makemap":
			return AllocMakeMap
		case "makechan":
			return AllocMakeChan
		case "synthetic":
			return AllocSynthetic
		}
	case Addr:
		switch s {
		case "field":
			return AddrField
		case "index":
			return AddrIndex
		case "slice":
			return AddrSlice
		case "slice2array":
			return AddrSliceToArrayPtr
		case "local":
			return AddrLocal
		}
	case Load:
		switch s {
		case "mem":
			return LoadMem
		case "map":
			return LoadMap
		case "string":
			return LoadString
		}
	case Store:
		switch s {
		case "mem":
			return StoreMem
		case "map":
			return StoreMap
		}
	case Box:
		switch s {
		case "concrete":
			return BoxConcrete
		case "interface":
			return BoxInterface
		case "typeparam":
			return BoxTypeParam
		}
	case Convert:
		switch s {
		case "name":
			return ConvName
		case "repr":
			return ConvRepr
		case "unsafe":
			return ConvUnsafe
		case "typeparam":
			return ConvTypeParam
		}
	case Call:
		switch s {
		case "direct":
			return CallDirect
		case "go":
			return CallGo
		case "defer":
			return CallDefer
		}
	case Proj:
		switch s {
		case "field":
			return ProjField
		case "index":
			return ProjIndex
		}
	}
	return SubNone
}

func parseCallKind(s string) CallKind {
	switch s {
	case "static":
		return CallStatic
	case "invoke":
		return CallInvoke
	case "indirect":
		return CallIndirect
	case "builtin":
		return CallBuiltin
	}
	return CallKindNone
}

func parseRole(s string) (Role, int, bool) {
	switch s {
	case "addr":
		return RoleAddr, 0, true
	case "base":
		return RoleBase, 0, true
	case "index":
		return RoleIndex, 0, true
	case "low":
		return RoleLow, 0, true
	case "high":
		return RoleHigh, 0, true
	case "max":
		return RoleMax, 0, true
	case "key":
		return RoleKey, 0, true
	case "val":
		return RoleValue, 0, true
	case "x":
		return RoleX, 0, true
	case "y":
		return RoleY, 0, true
	case "callee":
		return RoleCallee, 0, true
	case "recv":
		return RoleRecv, 0, true
	case "chan":
		return RoleChan, 0, true
	case "cond":
		return RoleCond, 0, true
	case "len":
		return RoleLen, 0, true
	case "cap":
		return RoleCap, 0, true
	}
	for _, pref := range []struct {
		p string
		r Role
	}{
		{"arg", RoleArg},
		{"bind", RoleBind},
		{"result", RoleResult},
	} {
		if strings.HasPrefix(s, pref.p) {
			if n, err := strconv.Atoi(s[len(pref.p):]); err == nil {
				return pref.r, n, true
			}
		}
	}
	return 0, 0, false
}
