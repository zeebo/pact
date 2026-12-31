// Package events defines pact's Go-syntax-independent event IR.
//
// An event stream records what a Go function does in evaluation order:
// allocations, address computations, memory loads and stores, interface boxing,
// type assertions, conversions, closures/function values, calls (direct, go,
// defer), channel operations, control flow, and ghost directives.
//
// This package must not import go/ast or golang.org/x/tools/go/ssa.
package events

import (
	"go/constant"
	"go/token"
	"go/types"
)

// Package holds the lowered event streams for one Go package.
type Package struct {
	Pkg   *types.Package
	Fset  *token.FileSet
	Funcs []*Func
	// ByObj maps declared *types.Func objects to their lowered Func.
	ByObj map[*types.Func]*Func
	// BlankBoxes records compile-time interface conversions discarded into the
	// blank identifier (e.g. `var _ I = T{}`), which go/ssa elides.
	BlankBoxes []BlankBox
}

// BlankBox is a compile-time interface conversion assigned to `_`.
type BlankBox struct {
	Pos     token.Pos
	DeclPos token.Pos
	From    types.Type
	To      types.Type
}

// FuncKind describes how a function originated.
type FuncKind uint8

const (
	FuncDeclared FuncKind = iota
	FuncLiteral
	FuncInit
	FuncBound
	FuncThunk
	FuncWrapper
	FuncInstance
	FuncExternal
	FuncSynthetic
)

func (k FuncKind) String() string {
	switch k {
	case FuncDeclared:
		return "declared"
	case FuncLiteral:
		return "literal"
	case FuncInit:
		return "init"
	case FuncBound:
		return "bound"
	case FuncThunk:
		return "thunk"
	case FuncWrapper:
		return "wrapper"
	case FuncInstance:
		return "instance"
	case FuncExternal:
		return "external"
	case FuncSynthetic:
		return "synthetic"
	default:
		return "unknown"
	}
}

// FuncRef identifies a function referenced by a Call or Closure event.
type FuncRef struct {
	Name       string
	Obj        *types.Func // declared *types.Func, if any
	Origin     *types.Func // origin generic *types.Func, if an instance
	Target     *types.Func // underlying method for bound/thunk/wrapper, if any
	Sig        *types.Signature
	Kind       FuncKind
	TypeArgs   []types.Type
	ReceiverTy types.Type // concrete receiver type for bound/thunk/wrapper, if any
	PkgPath    string
	Anon       *Func // local Func when Kind == FuncLiteral (or synthetic in same pkg)
}

// Func is the lowered event CFG for one Go function, method, or literal.
type Func struct {
	Name         string
	Obj          *types.Func
	Origin       *types.Func
	Sig          *types.Signature
	Kind         FuncKind
	TypeParams   *types.TypeParamList
	TypeArgs     []types.Type
	Parent       *Func
	Anons        []*Func
	Pos          token.Pos
	End          token.Pos
	HasRecv      bool // true when Sig.Recv() != nil; Params[0] is receiver
	Params       []ValID
	FreeVars     []ValID
	Vals         []Val // 1-indexed; Vals[0] is invalid sentinel
	Blocks       []*Block
	RecoverBlock int // -1 if none
}

// NewFunc allocates a Func with the 0-index sentinel Val pre-populated.
func NewFunc(name string, sig *types.Signature) *Func {
	return &Func{
		Name:         name,
		Sig:          sig,
		Vals:         []Val{{ID: 0, Kind: ValInvalid}},
		RecoverBlock: -1,
	}
}

// AddVal appends a Val and assigns its dense ValID.
func (f *Func) AddVal(v Val) ValID {
	id := ValID(len(f.Vals))
	v.ID = id
	f.Vals = append(f.Vals, v)
	return id
}

// ValOf returns a pointer to the Val for id, or nil if invalid.
func (f *Func) ValOf(id ValID) *Val {
	if id <= 0 || int(id) >= len(f.Vals) {
		return nil
	}
	return &f.Vals[id]
}

// Block is a basic block of events ending in a terminator event.
type Block struct {
	Index   int
	Comment string
	Preds   []int
	Succs   []int
	Events  []Event
}

// ValID densely identifies a value within a Func (0 means none/invalid).
type ValID int

// ValKind classifies a value.
type ValKind uint8

const (
	ValInvalid ValKind = iota
	ValParam
	ValFreeVar
	ValGlobal
	ValConst
	ValFunc
	ValBuiltin
	ValLocal
)

func (k ValKind) String() string {
	switch k {
	case ValParam:
		return "param"
	case ValFreeVar:
		return "freevar"
	case ValGlobal:
		return "global"
	case ValConst:
		return "const"
	case ValFunc:
		return "func"
	case ValBuiltin:
		return "builtin"
	case ValLocal:
		return "local"
	default:
		return "invalid"
	}
}

// Val describes a single SSA value in a Func.
type Val struct {
	ID         ValID
	Kind       ValKind
	Name       string
	Source     string // source expression text for diagnostics
	Type       types.Type
	Obj        types.Object // *types.Var, *types.Func, *types.Builtin, etc.
	ParamIndex int          // 0-based index for ValParam or ValFreeVar
	Const      constant.Value
	IsNil      bool
	Func       *FuncRef
	DefBlock   int // defining block index for ValLocal (-1 otherwise)
	DefEvent   int // defining event index within DefBlock (-1 otherwise)
}

// Kind classifies an Event.
type Kind uint8

const (
	KindUnknown Kind = iota
	Alloc
	Addr
	Load
	Store
	Box
	Assert
	Convert
	Closure
	Call
	RunDefers
	Send
	Recv
	Select
	Range
	Next
	UnOp
	BinOp
	Proj
	Extract
	Phi
	If
	Jump
	Return
	Panic
	Ghost
)

func (k Kind) String() string {
	switch k {
	case Alloc:
		return "alloc"
	case Addr:
		return "addr"
	case Load:
		return "load"
	case Store:
		return "store"
	case Box:
		return "box"
	case Assert:
		return "assert"
	case Convert:
		return "convert"
	case Closure:
		return "closure"
	case Call:
		return "call"
	case RunDefers:
		return "rundefers"
	case Send:
		return "send"
	case Recv:
		return "recv"
	case Select:
		return "select"
	case Range:
		return "range"
	case Next:
		return "next"
	case UnOp:
		return "unop"
	case BinOp:
		return "binop"
	case Proj:
		return "proj"
	case Extract:
		return "extract"
	case Phi:
		return "phi"
	case If:
		return "if"
	case Jump:
		return "jump"
	case Return:
		return "return"
	case Panic:
		return "panic"
	case Ghost:
		return "ghost"
	default:
		return "unknown"
	}
}

// IsTerminator reports whether k ends a basic block.
func (k Kind) IsTerminator() bool {
	switch k {
	case If, Jump, Return, Panic:
		return true
	}
	return false
}

// SubKind refines an Event's Kind.
type SubKind uint8

const (
	SubNone SubKind = iota

	// Alloc subkinds.
	AllocLocalVar
	AllocHeapVar
	AllocCompLit
	AllocSliceLit
	AllocVarArgs
	AllocNew
	AllocMakeSlice
	AllocMakeMap
	AllocMakeChan
	AllocSynthetic

	// Addr subkinds.
	AddrField
	AddrIndex
	AddrSlice
	AddrSliceToArrayPtr
	AddrLocal

	// Load subkinds.
	LoadMem
	LoadMap
	LoadString

	// Store subkinds.
	StoreMem
	StoreMap

	// Box subkinds.
	BoxConcrete
	BoxInterface
	BoxTypeParam

	// Convert subkinds.
	ConvName
	ConvRepr
	ConvUnsafe
	ConvTypeParam

	// Call subkinds.
	CallDirect
	CallGo
	CallDefer

	// Proj subkinds.
	ProjField
	ProjIndex
)

func (s SubKind) String() string {
	switch s {
	case SubNone:
		return ""
	case AllocLocalVar:
		return "local"
	case AllocHeapVar:
		return "heap"
	case AllocCompLit:
		return "complit"
	case AllocSliceLit:
		return "slicelit"
	case AllocVarArgs:
		return "varargs"
	case AllocNew:
		return "new"
	case AllocMakeSlice:
		return "makeslice"
	case AllocMakeMap:
		return "makemap"
	case AllocMakeChan:
		return "makechan"
	case AllocSynthetic:
		return "synthetic"
	case AddrField:
		return "field"
	case AddrIndex:
		return "index"
	case AddrSlice:
		return "slice"
	case AddrSliceToArrayPtr:
		return "slice2array"
	case AddrLocal:
		return "local"
	case LoadMem:
		return "mem"
	case LoadMap:
		return "map"
	case LoadString:
		return "string"
	case StoreMem:
		return "mem"
	case StoreMap:
		return "map"
	case BoxConcrete:
		return "concrete"
	case BoxInterface:
		return "interface"
	case BoxTypeParam:
		return "typeparam"
	case ConvName:
		return "name"
	case ConvRepr:
		return "repr"
	case ConvUnsafe:
		return "unsafe"
	case ConvTypeParam:
		return "typeparam"
	case CallDirect:
		return "direct"
	case CallGo:
		return "go"
	case CallDefer:
		return "defer"
	case ProjField:
		return "field"
	case ProjIndex:
		return "index"
	default:
		return "unknown"
	}
}

// CallKind classifies the callee of a Call event.
type CallKind uint8

const (
	CallKindNone CallKind = iota
	CallStatic
	CallInvoke
	CallIndirect
	CallBuiltin
)

func (c CallKind) String() string {
	switch c {
	case CallStatic:
		return "static"
	case CallInvoke:
		return "invoke"
	case CallIndirect:
		return "indirect"
	case CallBuiltin:
		return "builtin"
	default:
		return ""
	}
}

// Flags carries boolean attributes on an Event.
type Flags uint16

const (
	FlagWhole   Flags = 1 << iota // load or store of a whole struct or array
	FlagInit                      // store that is part of a composite literal's initialization
	FlagCommaOk                   // two-value (v, ok) lookup, recv, or type assert
	FlagHeap                      // heap allocation (for complit/new/varargs/slicelit)
	FlagString                    // range/next over a string (not map)
	FlagDiscard                   // expression result discarded (e.g. `_ = &v`)
)

// Role identifies the semantic role of an operand in an Event.
type Role uint8

const (
	RoleAddr Role = iota
	RoleBase
	RoleIndex
	RoleLow
	RoleHigh
	RoleMax
	RoleKey
	RoleValue
	RoleX
	RoleY
	RoleCallee
	RoleRecv
	RoleArg
	RoleBind
	RoleChan
	RoleResult
	RoleCond
	RoleLen
	RoleCap
)

func (r Role) String() string {
	switch r {
	case RoleAddr:
		return "addr"
	case RoleBase:
		return "base"
	case RoleIndex:
		return "index"
	case RoleLow:
		return "low"
	case RoleHigh:
		return "high"
	case RoleMax:
		return "max"
	case RoleKey:
		return "key"
	case RoleValue:
		return "val"
	case RoleX:
		return "x"
	case RoleY:
		return "y"
	case RoleCallee:
		return "callee"
	case RoleRecv:
		return "recv"
	case RoleArg:
		return "arg"
	case RoleBind:
		return "bind"
	case RoleChan:
		return "chan"
	case RoleResult:
		return "result"
	case RoleCond:
		return "cond"
	case RoleLen:
		return "len"
	case RoleCap:
		return "cap"
	default:
		return "unknown"
	}
}

// Operand pairs a Role (and optional index for arg/bind/result) with a ValID.
type Operand struct {
	Role  Role
	Index int // 0-based for RoleArg, RoleBind, RoleResult
	Val   ValID
}

// PhiEdge pairs a predecessor block index with the incoming ValID.
type PhiEdge struct {
	Pred int
	Val  ValID
}

// SelectDir is the direction of a SelectCase.
type SelectDir uint8

const (
	SelectRecv SelectDir = iota
	SelectSend
)

// SelectCase describes one communication case in a Select event.
type SelectCase struct {
	Dir  SelectDir
	Chan ValID
	Send ValID // valid when Dir == SelectSend
	Pos  token.Pos
}

// GhostData holds a body directive placed in the event stream without
// interpreting its meaning.
type GhostData struct {
	Verb          string
	Text          string
	Assume        bool
	IsLoop        bool
	Pos           token.Pos
	LoopBackPreds []int            // predecessor block indices that are loop back-edges (when IsLoop)
	Locals        map[string]ValID // local variable names in lexical scope -> their slot ValID
}

// Event is one lowered operation in a basic block.
type Event struct {
	Kind        Kind
	Sub         SubKind
	CallKind    CallKind
	Flags       Flags
	Result      ValID // 0 if void
	Ops         []Operand
	Pos         token.Pos
	Source      string
	Type        types.Type  // allocated, boxed, asserted, or converted target type
	Field       *types.Var  // for AddrField, ProjField
	FieldIndex  int         // for AddrField, ProjField, Extract
	Op          token.Token // for UnOp, BinOp
	Func        *FuncRef    // for Closure, CallStatic
	Method      *types.Func // for CallInvoke
	Builtin     string      // for CallBuiltin
	PhiEdges    []PhiEdge
	SelectCases []SelectCase
	Blocking    bool
	TrueBlock   int
	FalseBlock  int
	TargetBlock int
	Stmt        int // 1-based enclosing simple-statement ID within Func (0 if none)
	Ghost       *GhostData
}

// OpByRole returns the first ValID with the given Role, or 0 if absent.
func (e *Event) OpByRole(r Role) ValID {
	for _, op := range e.Ops {
		if op.Role == r {
			return op.Val
		}
	}
	return 0
}
