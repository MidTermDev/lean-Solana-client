import Leanc.Syntax
/-! The typed program: flat tables, and every reference an index into one of them, 0 = none. Parser and elaborator thread one `Prog`; after
`finishDecls` nothing changes it: liveness, prover and generator return side tables.

An array inside `Prog` changes only through the helpers below: they take it out of the structure
first, so that it is changed in place. A helper that adds a row returns the `Prog` alone; the new
row's id is the table's size before the call.

Where only one branch after the call uses that id, read it after the call (`p.exprs.size - 1`):
official Lean moves a value that one branch alone uses into that branch, behind the call; the
`Prog` is then still referred to at the call and the helper copies its table, on every call
(100,000 rows: 35 s for 50 ms). The seed does not; so the compiler built by official Lean alone is slow. -/
namespace Leanc

inductive TK where
  | nil | nat | u8 | u16 | u32 | u64 | usize | bool | chr | unit | enum | str | bytes | array | option
  | prod | struct_ | ind | never | io
  deriving BEq, Inhabited

structure Ty where       -- a type is its index in Prog.tys (hash-consed there); 0 = none
  kind : TK
  elem : Nat             -- array, option: the element; io: the base type
  a : Nat
  b : Nat
  decl : Nat             -- struct_, ind, enum: index in Prog.decls
  ioTy : Nat             -- on a base type: its IO view, 0 until asked for
  deriving Inhabited

structure Field where
  name : Name
  ty : Nat
  dflt : Nat             -- node of the default value, 0 = none
  deriving Inhabited

structure Ctor where
  name : Name
  fields : Array Field
  deriving Inhabited

structure TypeDecl where
  name : Name
  node : Nat
  ctors : Array Ctor
  resolved : Bool
  resolving : Bool
  ty : Nat
  deriving Inhabited

inductive EK where
  | nil | int | str | loc | glob | call | op | ctor | proj | update | ite | let_ | seq | assign | loop
  | ret | brk | cont | block | mtch | arrLit | unit
  deriving BEq, Inhabited

inductive Op where
  | nil | add | sub | mul | div | mod | and | or | xor | shl | shr | not | eq | ne | lt | le | gt | ge | lnot
  | conv | arrGet | arrSet | arrSize | arrPush | arrReplicate | arrEmpty | arrPop | baGet | baSet | baSize
  | baPush | tag | optGet | rtcall | cast | intrin | panic | baLe | baPutLe | mulHi | cpu | vec | hot
  deriving BEq, Inhabited

inductive PK where
  | nil | wild | var | int | ctor
  deriving BEq, Inhabited

structure Pat where      -- a pattern is its index in Prog.pats
  kind : PK
  var : Nat
  num : UInt64
  ty : Nat
  sub : Array Nat
  deriving Inhabited

structure Arm where
  pats : Array Nat
  body : Nat
  deriving Inhabited

structure Expr where     -- an expression is its index in Prog.exprs; 0 = none
  kind : EK
  ty : Nat
  line : Nat
  op : Op                -- kind op: the operation
  num : UInt64
  num2 : UInt64
  var : Nat              -- loc, let_, assign: index in the owning body's vars
  fn : Nat
  glob : Nat
  a : Nat
  b : Nat
  c : Nat
  args : Array Nat
  fields : Array Nat
  arms : Array Arm
  own : ByteArray        -- rtcall: 'o' owned / 'b' borrowed, one per argument
  block : Nat            -- ret: the block it leaves
  deriving Inhabited

structure Var where
  name : Name            -- 0: a temporary of the compiler
  ty : Nat
  isParam : Bool
  isMut : Bool
  slot : Nat             -- parameters: the position
  deriving Inhabited

structure Func where
  name : Name
  node : Nat
  ext : Name
  ptypes : Array Nat
  pnames : Array Name
  ret : Nat
  intrin : Nat
  sigDone : Bool
  queued : Bool
  compiled : Bool
  body : Nat
  vars : Array Var
  deriving Inhabited

structure Global where
  name : Name
  node : Nat
  ty : Nat               -- 0 while its initialiser is being elaborated
  init : Nat
  vars : Array Var
  compiled : Bool
  stored : Bool          -- has an index
  index : Nat
  deriving Inhabited

structure Builtin where
  name : ByteArray
  sig : ByteArray
  kind : Nat
  arg : Nat
  rt : ByteArray
  arg2 : Nat
  over : Bool
  convFrom : Nat
  convTo : Nat
  deriving Inhabited

structure Options where
  input : ByteArray
  output : ByteArray
  incDirs : Array ByteArray
  verbose : Bool
  map : ByteArray
  hasMap : Bool
  unproven : ByteArray
  hasUnproven : Bool
  proven : Array ByteArray   -- at most 16
  kernel : Array ByteArray   -- at most 16
  whole : Bool
  keepChecks : Bool
  deriving Inhabited

/-- Everything the front end builds. Parser and elaborator thread it; later passes only read it. -/
structure Prog where
  names : Names
  nodes : Array Node         -- every module's syntax; ids are global
  tys : Array Ty             -- 1..12 the primitives, then derived and declared ones
  decls : Array TypeDecl
  funcs : Array Func
  globals : Array Global
  exprs : Array Expr
  pats : Array Pat
  kernel : ByteArray         -- per expression: the source proves this access
  strs : Array ByteArray     -- string literals, in order of first occurrence (ids from 0)
  work : Array Nat           -- functions in queue order = code order
  gwork : Array Nat          -- constants, in the order their initialisers were completed
  nglobals : Nat
  funcOf : Array Nat         -- name -> id, 0 = absent: the seven name tables
  globalOf : Array Nat
  declOf : Array Nat
  aliasOf : Array Nat
  ctorDecl : Array Nat
  ctorTag : Array Nat
  builtinOf : Array Nat      -- row of the builtin table + 1
  dynOf : Array Nat          -- index in dyn + 1
  dyn : Array Builtin
  cxDecl : Nat               -- the body in hand (`Cx`), saved and restored around a constant
  scopeName : Array Name
  scopeVar : Array Nat
  nscope : Nat
  vars : Array Var
  block : Nat
  loopDepth : Nat
  doVars : Nat               -- the variables of the do block in hand start here
  action : Nat               -- inside a nested action `(← ...)` (outside any do block of its own): the loop
                             -- depth at its start, + 1; 0 outside
  deriving Inhabited

structure LiveOut where
  move : ByteArray           -- per expression: this read hands the value over
  fnMoved : Array ByteArray  -- per function, per variable: some read moves it
  glMoved : Array ByteArray
  err : ByteArray            -- empty: no error
  deriving Inhabited

structure ProveOut where
  safe : ByteArray           -- per expression: 0 not examined, 1 proven, 2 not proven
  kernel : ByteArray         -- Prog.kernel plus what the prover adds
  reached : ByteArray        -- per function
  total : Array Nat          -- the five kinds of check
  done : Array Nat
  byKernel : Array Nat
  missed : Nat
  deriving Inhabited

-- ---------------------------------------------------------------- kinds
/-- The integer types. -/
def TK.isInt (k : TK) : Bool :=
  match k with
  | .nat | .u8 | .u16 | .u32 | .u64 | .usize => true
  | _ => false

/-- The types that are heap objects. -/
def TK.isPtr (k : TK) : Bool :=
  match k with
  | .str | .bytes | .array | .option | .prod | .struct_ | .ind => true
  | _ => false

/-- The number of a kind of expression, for internal errors. -/
def EK.code (k : EK) : Nat :=
  match k with
  | .nil => 0 | .int => 1 | .str => 2 | .loc => 3 | .glob => 4 | .call => 5 | .op => 6 | .ctor => 7
  | .proj => 8 | .update => 9 | .ite => 10 | .let_ => 11 | .seq => 12 | .assign => 13 | .loop => 14
  | .ret => 15 | .brk => 16 | .cont => 17 | .block => 18 | .mtch => 19 | .arrLit => 20 | .unit => 21

/-- The number of an operation: a builtin's `arg`, the prover's `A.op` atoms, internal errors. -/
def Op.code (o : Op) : Nat :=
  match o with
  | .nil => 0 | .add => 1 | .sub => 2 | .mul => 3 | .div => 4 | .mod => 5 | .and => 6 | .or => 7
  | .xor => 8 | .shl => 9 | .shr => 10 | .not => 11 | .eq => 12 | .ne => 13 | .lt => 14 | .le => 15
  | .gt => 16 | .ge => 17 | .lnot => 18 | .conv => 19 | .arrGet => 20 | .arrSet => 21 | .arrSize => 22
  | .arrPush => 23 | .arrReplicate => 24 | .arrEmpty => 25 | .arrPop => 26 | .baGet => 27 | .baSet => 28
  | .baSize => 29 | .baPush => 30 | .tag => 31 | .optGet => 32 | .rtcall => 33 | .cast => 34
  | .intrin => 35 | .panic => 36 | .baLe => 37 | .baPutLe => 38 | .mulHi => 39 | .cpu => 40 | .vec => 41
  | .hot => 42

/-- The comparisons. -/
def Op.isCmp (o : Op) : Bool :=
  match o with
  | .eq | .ne | .lt | .le | .gt | .ge => true
  | _ => false

-- The vector operations, in `Expr.num2` of an `Op.vec`.
def V.add32 : UInt64 := 1
def V.xor : UInt64 := 2
def V.ror32 : UInt64 := 3
def V.add16 : UInt64 := 4
def V.sub16 : UInt64 := 5
def V.add64 : UInt64 := 6
def V.and : UInt64 := 7
def V.srl64 : UInt64 := 8
def V.sll64 : UInt64 := 9
def V.madd52lo : UInt64 := 10
def V.madd52hi : UInt64 := 11
def V.move : UInt64 := 12
def V.set32 : UInt64 := 13
def V.add32x3 : UInt64 := 14
def V.xorror32 : UInt64 := 15
def V.unpckldq : UInt64 := 16
def V.unpckhdq : UInt64 := 17
def V.unpcklqdq : UInt64 := 18
def V.unpckhqdq : UInt64 := 19
def V.shuf128 : UInt64 := 20
def V.quarter32 : UInt64 := 21

-- The intrinsics, in `Expr.num2` of an `Op.intrin` and in `Func.intrin`.
def IN.syscall : UInt64 := 1
def IN.load8 : UInt64 := 2
def IN.load16 : UInt64 := 3
def IN.load32 : UInt64 := 4
def IN.load64 : UInt64 := 5
def IN.store8 : UInt64 := 6
def IN.store16 : UInt64 := 7
def IN.store32 : UInt64 := 8
def IN.store64 : UInt64 := 9
def IN.copy : UInt64 := 10
def IN.fill : UInt64 := 11
def IN.memeq : UInt64 := 12
def IN.cas32 : UInt64 := 13
def IN.cas64 : UInt64 := 14
def IN.xadd64 : UInt64 := 15
def IN.xchg32 : UInt64 := 16
def IN.pause : UInt64 := 17
def IN.rdtsc : UInt64 := 18
def IN.call : UInt64 := 19
def IN.sha256 : UInt64 := 20
def IN.move : UInt64 := 21
def IN.zerorun : UInt64 := 22
def IN.plainrun : UInt64 := 23
def IN.ptr : UInt64 := 24
def IN.ofptr : UInt64 := 25
def IN.dropped : UInt64 := 26

-- The twelve primitive types: their ids in `Prog.tys`.
def T.nat : Nat := 1
def T.u8 : Nat := 2
def T.u16 : Nat := 3
def T.u32 : Nat := 4
def T.u64 : Nat := 5
def T.usize : Nat := 6
def T.bool : Nat := 7
def T.chr : Nat := 8
def T.unit : Nat := 9
def T.str : Nat := 10
def T.bytes : Nat := 11
def T.never : Nat := 12

-- ---------------------------------------------------------------- row 0 of each table, and what a new row starts from
def noTy : Ty := ⟨.nil, 0, 0, 0, 0, 0⟩
def noDecl : TypeDecl := ⟨0, 0, Array.empty, false, false, 0⟩
def noExpr : Expr := ⟨.nil, 0, 0, .nil, 0, 0, 0, 0, 0, 0, 0, 0, Array.empty, Array.empty, Array.empty, ByteArray.empty, 0⟩
def noPat : Pat := ⟨.nil, 0, 0, 0, Array.empty⟩
def noVar : Var := ⟨0, 0, false, false, 0⟩
def noFunc : Func := ⟨0, 0, 0, Array.empty, Array.empty, 0, 0, false, false, false, 0, Array.empty⟩
def noGlobal : Global := ⟨0, 0, 0, 0, Array.empty, false, false, 0⟩

-- Row `i` of a table; past its end, row 0, which means none.
@[inline] def Prog.node (p : Prog) (i : Nat) : Node := if h : i < p.nodes.size then p.nodes[i] else noNode
@[inline] def Prog.ty (p : Prog) (i : Nat) : Ty := if h : i < p.tys.size then p.tys[i] else noTy
@[inline] def Prog.decl (p : Prog) (i : Nat) : TypeDecl := if h : i < p.decls.size then p.decls[i] else noDecl
@[inline] def Prog.func (p : Prog) (i : Nat) : Func := if h : i < p.funcs.size then p.funcs[i] else noFunc
@[inline] def Prog.glob (p : Prog) (i : Nat) : Global := if h : i < p.globals.size then p.globals[i] else noGlobal
@[inline] def Prog.expr (p : Prog) (i : Nat) : Expr := if h : i < p.exprs.size then p.exprs[i] else noExpr
@[inline] def Prog.pat (p : Prog) (i : Nat) : Pat := if h : i < p.pats.size then p.pats[i] else noPat

/-- The program before the first module: the names of `Names.init`, row 0 of every table, the twelve
primitive types. -/
def Prog.init : Prog :=
  ⟨Names.init, #[noNode],
   #[noTy, ⟨.nat, 0, 0, 0, 0, 0⟩, ⟨.u8, 0, 0, 0, 0, 0⟩, ⟨.u16, 0, 0, 0, 0, 0⟩, ⟨.u32, 0, 0, 0, 0, 0⟩,
     ⟨.u64, 0, 0, 0, 0, 0⟩, ⟨.usize, 0, 0, 0, 0, 0⟩, ⟨.bool, 0, 0, 0, 0, 0⟩, ⟨.chr, 0, 0, 0, 0, 0⟩,
     ⟨.unit, 0, 0, 0, 0, 0⟩, ⟨.str, 0, 0, 0, 0, 0⟩, ⟨.bytes, 0, 0, 0, 0, 0⟩, ⟨.never, 0, 0, 0, 0, 0⟩],
   #[noDecl], #[noFunc], #[noGlobal], #[noExpr], #[noPat], ByteArray.empty.push 0, Array.empty, Array.empty,
   Array.empty, 0, Array.empty, Array.empty, Array.empty, Array.empty, Array.empty, Array.empty, Array.empty,
   Array.empty, Array.empty, 0, Array.empty, Array.empty, 0, Array.empty, 0, 0, 0, 0⟩

-- ---------------------------------------------------------------- names
def Prog.intern (p : Prog) (b : ByteArray) : Prog × Nat :=
  let nm := p.names
  let p := { p with names := ⟨ByteArray.empty, Array.empty, Array.empty⟩ }
  let (nm, id) := nm.intern b
  ({ p with names := nm }, id)

/-- The text of a name. -/
def Prog.name (p : Prog) (n : Name) : ByteArray := p.names.get n

-- ---------------------------------------------------------------- the tables
def Prog.pushNode (p : Prog) (n : Node) : Prog :=
  let xs := p.nodes
  let p := { p with nodes := Array.empty }
  { p with nodes := xs.push n }

def Prog.setNode (p : Prog) (i : Nat) (n : Node) : Prog :=
  let xs := p.nodes
  let p := { p with nodes := Array.empty }
  { p with nodes := xs.set! i n }

def Prog.pushTy (p : Prog) (t : Ty) : Prog :=
  let xs := p.tys
  let p := { p with tys := Array.empty }
  { p with tys := xs.push t }

def Prog.setTy (p : Prog) (i : Nat) (t : Ty) : Prog :=
  let xs := p.tys
  let p := { p with tys := Array.empty }
  { p with tys := if h : i < xs.size then xs.set i t else xs }

def Prog.pushDecl (p : Prog) (d : TypeDecl) : Prog :=
  let xs := p.decls
  let p := { p with decls := Array.empty }
  { p with decls := xs.push d }

def Prog.setDecl (p : Prog) (i : Nat) (d : TypeDecl) : Prog :=
  let xs := p.decls
  let p := { p with decls := Array.empty }
  { p with decls := if h : i < xs.size then xs.set i d else xs }

def Prog.pushFunc (p : Prog) (f : Func) : Prog :=
  let xs := p.funcs
  let p := { p with funcs := Array.empty }
  { p with funcs := xs.push f }

def Prog.setFunc (p : Prog) (i : Nat) (f : Func) : Prog :=
  let xs := p.funcs
  let p := { p with funcs := Array.empty }
  { p with funcs := if h : i < xs.size then xs.set i f else xs }

def Prog.pushGlobal (p : Prog) (g : Global) : Prog :=
  let xs := p.globals
  let p := { p with globals := Array.empty }
  { p with globals := xs.push g }

def Prog.setGlobal (p : Prog) (i : Nat) (g : Global) : Prog :=
  let xs := p.globals
  let p := { p with globals := Array.empty }
  { p with globals := if h : i < xs.size then xs.set i g else xs }

/-- A new expression, and its `kernel` byte. -/
def Prog.pushExpr (p : Prog) (e : Expr) : Prog :=
  let xs := p.exprs
  let ks := p.kernel
  let p := { p with exprs := Array.empty, kernel := ByteArray.empty }
  { p with exprs := xs.push e, kernel := ks.push 0 }

def Prog.setExpr (p : Prog) (i : Nat) (e : Expr) : Prog :=
  let xs := p.exprs
  let p := { p with exprs := Array.empty }
  { p with exprs := if h : i < xs.size then xs.set i e else xs }

def Prog.setKernel (p : Prog) (i : Nat) (v : UInt8) : Prog :=
  let ks := p.kernel
  let p := { p with kernel := ByteArray.empty }
  { p with kernel := if h : i < ks.size then ks.set i v else ks }

def Prog.pushPat (p : Prog) (x : Pat) : Prog :=
  let xs := p.pats
  let p := { p with pats := Array.empty }
  { p with pats := xs.push x }

def Prog.pushWork (p : Prog) (f : Nat) : Prog :=
  let xs := p.work
  let p := { p with work := Array.empty }
  { p with work := xs.push f }

def Prog.pushGwork (p : Prog) (g : Nat) : Prog :=
  let xs := p.gwork
  let p := { p with gwork := Array.empty }
  { p with gwork := xs.push g }

def Prog.pushDyn (p : Prog) (b : Builtin) : Prog :=
  let xs := p.dyn
  let p := { p with dyn := Array.empty }
  { p with dyn := xs.push b }

/-- The id of a string literal: that of an equal one, or a new one. -/
def Prog.internStr (p : Prog) (s : ByteArray) : Prog × Nat := Id.run do
  for h : i in [0:p.strs.size] do
    have : i < p.strs.size := h.upper
    if p.strs[i] == s then
      return (p, i)
  let id := p.strs.size
  let xs := p.strs
  let q := { p with strs := Array.empty }
  return ({ q with strs := xs.push s }, id)

-- ---------------------------------------------------------------- the body in hand
/-- A new variable of the body in hand; `name` 0 for a temporary. -/
def Prog.newVar (p : Prog) (name : Name) (ty : Nat) (isMut : Bool) : Prog :=
  let x := p.ty ty
  let v : Var := ⟨name, if x.kind == TK.io then x.elem else ty, false, isMut, 0⟩
  let xs := p.vars
  let p := { p with vars := Array.empty }
  { p with vars := xs.push v }

def Prog.setVar (p : Prog) (i : Nat) (v : Var) : Prog :=
  let xs := p.vars
  let p := { p with vars := Array.empty }
  { p with vars := if h : i < xs.size then xs.set i v else xs }

/-- Puts a variable in scope. The caller has tested the limit of 1,024. -/
def Prog.bind (p : Prog) (name : Name) (v : Nat) : Prog :=
  let n := p.nscope
  let ns := p.scopeName
  let vs := p.scopeVar
  let p := { p with scopeName := Array.empty, scopeVar := Array.empty }
  if h : n < ns.size ∧ n < vs.size then { p with scopeName := ns.set n name, scopeVar := vs.set n v, nscope := n + 1 }
  else { p with scopeName := ns.push name, scopeVar := vs.push v, nscope := ns.size + 1 }

-- ---------------------------------------------------------------- the name tables
/-- A table indexed by name: grows with zeros; a put overwrites. -/
def mapPut (m0 : Array Nat) (key : Name) (val : Nat) : Array Nat := Id.run do
  let mut m := m0
  while m.size <= key do
    m := m.push 0
  return m.set! key val

/-- 0 for a name the table has not seen. -/
def mapGet (m : Array Nat) (key : Name) : Nat :=
  if key < m.size then m[key]! else 0

def Prog.putFunc (p : Prog) (k : Name) (v : Nat) : Prog :=
  let m := p.funcOf
  let p := { p with funcOf := Array.empty }
  { p with funcOf := mapPut m k v }

def Prog.putGlobal (p : Prog) (k : Name) (v : Nat) : Prog :=
  let m := p.globalOf
  let p := { p with globalOf := Array.empty }
  { p with globalOf := mapPut m k v }

def Prog.putDecl (p : Prog) (k : Name) (v : Nat) : Prog :=
  let m := p.declOf
  let p := { p with declOf := Array.empty }
  { p with declOf := mapPut m k v }

def Prog.putAlias (p : Prog) (k : Name) (v : Nat) : Prog :=
  let m := p.aliasOf
  let p := { p with aliasOf := Array.empty }
  { p with aliasOf := mapPut m k v }

def Prog.putCtor (p : Prog) (k : Name) (decl : Nat) (tag : Nat) : Prog :=
  let m := p.ctorDecl
  let t := p.ctorTag
  let p := { p with ctorDecl := Array.empty, ctorTag := Array.empty }
  { p with ctorDecl := mapPut m k decl, ctorTag := mapPut t k tag }

def Prog.putBuiltin (p : Prog) (k : Name) (v : Nat) : Prog :=
  let m := p.builtinOf
  let p := { p with builtinOf := Array.empty }
  { p with builtinOf := mapPut m k v }

def Prog.putDyn (p : Prog) (k : Name) (v : Nat) : Prog :=
  let m := p.dynOf
  let p := { p with dynOf := Array.empty }
  { p with dynOf := mapPut m k v }

-- ---------------------------------------------------------------- expressions
/-- Argument `i`, or 0 past the end (the generator reads the second argument of one-argument
operators). -/
def Expr.argAt (x : Expr) (i : Nat) : Nat :=
  if i < x.args.size then x.args[i]! else 0

-- ---------------------------------------------------------------- the type table
def Prog.derive (p : Prog) (kind : TK) (elem a b : Nat) : Prog × Nat := Id.run do
  for i in [13:p.tys.size] do
    let t := p.ty i
    if t.kind == kind && t.elem == elem && t.a == a && t.b == b then
      return (p, i)
  let id := p.tys.size
  return (p.pushTy ⟨kind, elem, a, b, 0, 0⟩, id)

def Prog.tyArray (p : Prog) (elem : Nat) : Prog × Nat := p.derive TK.array elem 0 0
def Prog.tyOption (p : Prog) (elem : Nat) : Prog × Nat := p.derive TK.option elem 0 0
def Prog.tyProd (p : Prog) (a b : Nat) : Prog × Nat := p.derive TK.prod 0 a b

/-- The IO view of a type: a row of its own, made once. Never assume one cannot sit inside another type. -/
def Prog.tyIo (p : Prog) (t : Nat) : Prog × Nat :=
  let x := p.ty t
  if x.kind == TK.io then (p, t)
  else if x.ioTy != 0 then (p, x.ioTy)
  else
    let id := p.tys.size
    let p := p.pushTy ⟨.io, t, 0, 0, 0, 0⟩
    (p.setTy t { x with ioTy := id }, id)

/-- The type without its IO view. -/
def Prog.tyStrip (p : Prog) (t : Nat) : Nat :=
  let x := p.ty t
  if x.kind == TK.io then x.elem else t

def Prog.tyIsPtr (p : Prog) (t : Nat) : Bool := (p.ty (p.tyStrip t)).kind.isPtr
def Prog.tyIsInt (p : Prog) (t : Nat) : Bool := (p.ty (p.tyStrip t)).kind.isInt

def Prog.tyBits (p : Prog) (t : Nat) : Nat :=
  match (p.ty (p.tyStrip t)).kind with
  | .u8 => 8
  | .u16 => 16
  | .u32 | .chr => 32
  | .bool => 1
  | _ => 64

partial def Prog.tyName (p : Prog) (t : Nat) : ByteArray :=
  let x := p.ty t
  match x.kind with
  | .nil => "?".toUTF8
  | .io => "IO ".toUTF8 ++ p.tyName x.elem
  | .array => "Array ".toUTF8 ++ p.tyName x.elem
  | .option => "Option ".toUTF8 ++ p.tyName x.elem
  | .prod => "(".toUTF8 ++ p.tyName x.a ++ " × ".toUTF8 ++ p.tyName x.b ++ ")".toUTF8
  | .struct_ | .ind | .enum => p.names.get (p.decl x.decl).name
  | .nat => "Nat".toUTF8
  | .u8 => "UInt8".toUTF8
  | .u16 => "UInt16".toUTF8
  | .u32 => "UInt32".toUTF8
  | .u64 => "UInt64".toUTF8
  | .usize => "USize".toUTF8
  | .bool => "Bool".toUTF8
  | .chr => "Char".toUTF8
  | .unit => "Unit".toUTF8
  | .str => "String".toUTF8
  | .bytes => "ByteArray".toUTF8
  | .never => "<never>".toUTF8

def Prog.tyNctors (p : Prog) (t : Nat) : Nat :=
  let x := p.ty (p.tyStrip t)
  match x.kind with
  | .option | .bool => 2
  | .prod => 1
  | .struct_ | .ind | .enum => (p.decl x.decl).ctors.size
  | _ => 0

def Prog.tyCtorNfields (p : Prog) (t : Nat) (tag : Nat) : Nat :=
  let x := p.ty (p.tyStrip t)
  match x.kind with
  | .option => tag
  | .prod => 2
  | .struct_ | .ind =>
    let cs := (p.decl x.decl).ctors
    if h : tag < cs.size then cs[tag].fields.size else 0
  | _ => 0

def Prog.tyCtorField (p : Prog) (t : Nat) (tag : Nat) (i : Nat) : Nat :=
  let x := p.ty (p.tyStrip t)
  match x.kind with
  | .option => x.elem
  | .prod => if i == 0 then x.a else x.b
  | .struct_ | .ind =>
    let cs := (p.decl x.decl).ctors
    if h : tag < cs.size then
      let fs := cs[tag].fields
      if h2 : i < fs.size then fs[i].ty else 0
    else 0
  | _ => 0

-- ---------------------------------------------------------------- errors at a node
def errorAt (p : Prog) (node : Nat) (msg : ByteArray) : IO Unit := do
  let n := p.node node
  fatalAt (if n.file == 0 then "?".toUTF8 else p.names.get n.file) n.line n.col msg

end Leanc
