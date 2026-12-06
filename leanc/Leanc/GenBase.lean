import Leanc.Enc
import Leanc.Live
/-! The generator's state `Gen` and what does not call back into `gen` (C: gen.c 26-731, 1742-1870):
labels and fixups, the data section, the frame and the rax cache, panic stubs and erasable checks,
reference counting, constants, paths, register choice, drop functions.

Every byte of code goes through the encoders of `Enc.lean`; the wrappers below take `code` out of the
state first, so that it is appended to in place (plan 4.4). What C writes into shared objects (a
function's label, a type's drop label, a string's address, a block's label) is a table here, indexed by
the same id. Order is the output: data is laid out, drop functions queued and stubs made in the order
they are first asked for (codegen-1 20). -/
namespace Leanc

def Pn.bounds : UInt64 := 1        -- the panic kinds Rt.panic knows (C: gen.c 22)
def Pn.natOverflow : UInt64 := 2
def Pn.mtch : UInt64 := 3
def Pn.option : UInt64 := 4
def Pn.proof : UInt64 := 8

/-- No condition: an unconditional jump (C passes -1 to panic_if). -/
def CC.always : UInt64 := 16

def Gen.immortal : UInt64 := 0x4000000000000000   -- the count of an object in the data section
def Gen.dataBase : UInt64 := 0x10000000
def Gen.bssBase : UInt64 := 0x20000000

structure Gen where
  code : ByteArray
  data : ByteArray
  labelPos : Array Nat      -- label l at l - 1: its code offset + 1, 0 = not placed yet
  fixAt : Array Nat         -- the rel32 fields to fill at the end, and their labels
  fixLabel : Array Nat
  placedAt : Nat            -- the offset of the last place, + 1; 0 = none (C: ~0)
  raxVar : Nat              -- rax holds this variable + 1 as of offset raxAt; 0 = nothing
  raxAt : Nat
  tagObj : Array UInt64     -- the shared object of each nullary tag; 0 = not laid out
  strAddr : Array UInt64    -- per string literal; 0 = not laid out
  fnLabel : Array Nat       -- per function; 0 = never asked for (C: Func.label)
  dropLabel : Array Nat     -- per stripped type (C: Type.drop_label)
  dropQueue : Array Nat     -- the types whose drop function was asked for, in that order
  globalLabel : Array Nat   -- per constant's index: its initialiser
  blkLabel : Array Nat      -- per block expression (C: Expr.label, Expr.depth)
  blkDepth : Array Nat
  vars : Array Var          -- the body in hand (read only)
  slot : Array Nat          -- per variable: its frame slot (C: Var.slot of a local)
  reg : Array UInt64        -- per variable: its register, 0 = none
  uses : Array UInt64
  moved : ByteArray         -- per variable: some read hands it over (liveness, then gen.c 1420)
  nslots : Nat
  scope : Array Nat         -- the live variables of pointer type, to release
  stubLabel : Array Nat     -- the panic stubs of the body in hand
  stubKind : Array UInt64
  stubLine : Array Nat
  lpBrk : Nat               -- the innermost loop: its labels, its scope depth; lpBrk 0 = none
  lpCont : Nat
  lpDepth : Nat
  move : ByteArray          -- read only: LiveOut.move, ProveOut.safe and .kernel, --keep-checks
  safe : ByteArray
  kern : ByteArray
  keep : Bool
  deriving Inhabited

def Gen.init (p : Prog) (lv : LiveOut) (pr : ProveOut) (o : Options) : Gen :=
  ⟨ByteArray.empty, ByteArray.empty, Array.empty, Array.empty, Array.empty, 0, 0, 0,
   Array.replicate 256 0, Array.replicate p.strs.size 0, Array.replicate p.funcs.size 0,
   Array.replicate p.tys.size 0, Array.empty, Array.replicate (p.nglobals + 1) 0,
   Array.replicate p.exprs.size 0, Array.replicate p.exprs.size 0, Array.empty, Array.empty,
   Array.empty, Array.empty, ByteArray.empty, 0, Array.empty, Array.empty, Array.empty, Array.empty,
   0, 0, 0, lv.move, pr.safe, pr.kernel, o.keepChecks⟩

-- ---------------------------------------------------------------- bytes (gen.c 67-201)

def Gen.takeCode (g : Gen) : Gen × ByteArray :=
  let c := g.code
  ({ g with code := ByteArray.empty }, c)

def Gen.b1 (g0 : Gen) (x : UInt64) : Gen :=   -- C: gen.c 68
  let (g, c) := g0.takeCode
  { g with code := c.push x.toUInt8 }

def Gen.u32 (g0 : Gen) (x : UInt64) : Gen :=
  let (g, c) := g0.takeCode
  { g with code := Enc.u32 c x }

def Gen.bytes (g0 : Gen) (b : ByteArray) : Gen :=
  let (g, c) := g0.takeCode
  { g with code := c ++ b }

def Gen.insMem (g0 : Gen) (w op0 op1 reg base disp : UInt64) : Gen :=
  let (g, c) := g0.takeCode
  { g with code := Enc.insMem c w op0 op1 reg base disp }

def Gen.insRR (g0 : Gen) (w op0 op1 reg rm : UInt64) : Gen :=
  let (g, c) := g0.takeCode
  { g with code := Enc.insRR c w op0 op1 reg rm }

def Gen.insIdx (g0 : Gen) (w op0 op1 reg base idx scale : UInt64) : Gen :=   -- (disp is always 24)
  let (g, c) := g0.takeCode
  { g with code := Enc.insIdx c w op0 op1 reg base idx scale 24 }

def Gen.movRM (g0 : Gen) (reg base disp : UInt64) : Gen :=
  let (g, c) := g0.takeCode
  { g with code := Enc.movRM c reg base disp }

def Gen.movMR (g0 : Gen) (base disp reg : UInt64) : Gen :=
  let (g, c) := g0.takeCode
  { g with code := Enc.movMR c base disp reg }

def Gen.movRR (g0 : Gen) (dst src : UInt64) : Gen :=
  let (g, c) := g0.takeCode
  { g with code := Enc.movRR c dst src }

def Gen.movRI (g0 : Gen) (reg imm : UInt64) : Gen :=
  let (g, c) := g0.takeCode
  { g with code := Enc.movRI c reg imm }

def Gen.storeImm (g0 : Gen) (base disp imm : UInt64) : Gen :=
  let (g, c) := g0.takeCode
  { g with code := Enc.storeImm c base disp imm }

def Gen.pushR (g0 : Gen) (reg : UInt64) : Gen :=
  let (g, c) := g0.takeCode
  { g with code := Enc.pushR c reg }

def Gen.popR (g0 : Gen) (reg : UInt64) : Gen :=
  let (g, c) := g0.takeCode
  { g with code := Enc.popR c reg }

def Gen.pushImm (g0 : Gen) (imm : UInt64) : Gen :=
  let (g, c) := g0.takeCode
  { g with code := Enc.pushImm c imm }

def Gen.aluRR (g0 : Gen) (op dst src : UInt64) : Gen :=
  let (g, c) := g0.takeCode
  { g with code := Enc.aluRR c op dst src }

def Gen.aluRM (g0 : Gen) (op reg base disp : UInt64) : Gen :=
  let (g, c) := g0.takeCode
  { g with code := Enc.aluRM c op reg base disp }

def Gen.aluRI (g0 : Gen) (op reg imm : UInt64) : Gen :=
  let (g, c) := g0.takeCode
  { g with code := Enc.aluRI c op reg imm }

def Gen.testRR (g0 : Gen) (x y : UInt64) : Gen :=
  let (g, c) := g0.takeCode
  { g with code := Enc.testRR c x y }

def Gen.shiftRI (g0 : Gen) (w kind reg n : UInt64) : Gen :=
  let (g, c) := g0.takeCode
  { g with code := Enc.shiftRI c w kind reg n }

def Gen.shiftCL (g0 : Gen) (w kind reg : UInt64) : Gen :=
  let (g, c) := g0.takeCode
  { g with code := Enc.shiftCL c w kind reg }

def Gen.setccMovzx (g0 : Gen) (cc : UInt64) : Gen :=
  let (g, c) := g0.takeCode
  { g with code := Enc.setccMovzx c cc }

def Gen.cmov (g0 : Gen) (cc dst src : UInt64) : Gen :=
  let (g, c) := g0.takeCode
  { g with code := Enc.cmov c cc dst src }

def Gen.jcc8 (g0 : Gen) (cc : UInt64) : Gen :=   -- the place to patch is then code.size
  let (g, c) := g0.takeCode
  { g with code := Enc.jcc8 c cc }

def Gen.jmp8 (g0 : Gen) : Gen :=
  let (g, c) := g0.takeCode
  { g with code := Enc.jmp8 c }

def Gen.incMem (g0 : Gen) (base : UInt64) : Gen :=
  let (g, c) := g0.takeCode
  { g with code := Enc.incMem c base }

def Gen.decMem (g0 : Gen) (base : UInt64) : Gen :=
  let (g, c) := g0.takeCode
  { g with code := Enc.decMem c base }

def Gen.cmpMemImm8 (g0 : Gen) (base disp imm : UInt64) : Gen :=
  let (g, c) := g0.takeCode
  { g with code := Enc.cmpMemImm8 c base disp imm }

def Gen.sha256 (g0 : Gen) : Gen :=
  let (g, c) := g0.takeCode
  { g with code := Enc.sha256Block c }

def Gen.truncate (g0 : Gen) (reg bits : UInt64) : IO Gen := do   -- C: gen.c 194-201
  if bits == 8 && reg >= 4 then
    fatal "internal: truncate8 on high register".toUTF8
  let (g, c) := g0.takeCode
  return { g with code := Enc.truncate c reg bits }

def Gen.patch8 (g0 : Gen) (pos : Nat) : IO Gen := do   -- C: gen.c 182-186
  let d := g0.code.size - pos
  if d > 127 then
    fatal "internal: short jump out of range".toUTF8
  let (g, c) := g0.takeCode
  return { g with code := c.set! (pos - 1) d.toUInt8 }

-- ---------------------------------------------------------------- labels (gen.c 28-65, 162-173)

/-- Label numbers never reach the output. -/
def Gen.newLabel (g0 : Gen) : Gen × Nat :=   -- C: gen.c 38-48
  let a := g0.labelPos
  let n := a.size
  let g := { g0 with labelPos := Array.empty }
  ({ g with labelPos := a.push 0 }, n + 1)

/-- A label placed here also tells the rax cache that a jump may arrive. -/
def Gen.place (g0 : Gen) (l : Nat) : Gen :=   -- C: gen.c 50-53
  let n := g0.code.size
  let a := g0.labelPos
  let g := { g0 with labelPos := Array.empty }
  { g with labelPos := a.set! (l - 1) (n + 1), placedAt := n + 1 }

def Gen.fix (g0 : Gen) (l : Nat) : Gen :=   -- C: gen.c 54-65
  let n := g0.code.size
  let xs := g0.fixAt
  let ls := g0.fixLabel
  let c := g0.code
  let g := { g0 with fixAt := Array.empty, fixLabel := Array.empty, code := ByteArray.empty }
  { g with fixAt := xs.push n, fixLabel := ls.push l, code := Enc.u32 c 0 }

def Gen.jmp (g : Gen) (l : Nat) : Gen := (g.b1 0xE9).fix l   -- C: gen.c 162-165
def Gen.jcc (g : Gen) (cc : UInt64) (l : Nat) : Gen := ((g.b1 0x0F).b1 (cc ||| 0x80)).fix l   -- C: gen.c 166-169
def Gen.call (g : Gen) (l : Nat) : Gen := (g.b1 0xE8).fix l   -- C: gen.c 170-173

-- ---------------------------------------------------------------- the data section (gen.c 203-229)

def Gen.align8 (d0 : ByteArray) : ByteArray := Id.run do
  let mut d := d0
  while d.size % 8 != 0 do
    d := d.push 0
  return d

/-- A string literal's object, laid out at its first use. -/
def Gen.strAt (g0 : Gen) (p : Prog) (id : Nat) : Gen × UInt64 := Id.run do   -- C: gen.c 204-216
  let have_ := g0.strAddr[id]!
  if have_ != 0 then
    return (g0, have_)
  let s := p.strs[id]!
  let d0 := g0.data
  let xs := g0.strAddr
  let g := { g0 with data := ByteArray.empty, strAddr := Array.empty }
  let d := Gen.align8 d0
  let addr := d.size.toUInt64 + Gen.dataBase
  let d := (Enc.u64 (Enc.u64 (Enc.u64 d Gen.immortal) s.size.toUInt64) s.size.toUInt64 ++ s).push 0
  return ({ g with data := d, strAddr := xs.set! id addr }, addr)

/-- Nullary constructors of boxed types are shared immortal objects, one per tag number. -/
def Gen.tagAt (g0 : Gen) (tag : UInt64) : IO (Gen × UInt64) := do   -- C: gen.c 220-229
  if tag >= 256 then
    fatal "too many constructors".toUTF8
  let have_ := g0.tagObj[tag.toNat]!
  if have_ != 0 then
    return (g0, have_)
  let d0 := g0.data
  let xs := g0.tagObj
  let g := { g0 with data := ByteArray.empty, tagObj := Array.empty }
  let d := Gen.align8 d0
  let addr := d.size.toUInt64 + Gen.dataBase
  return ({ g with data := Enc.u64 (Enc.u64 d Gen.immortal) tag, tagObj := xs.set! tag.toNat addr }, addr)

-- ---------------------------------------------------------------- the frame (gen.c 231-273)

def Gen.disp (g : Gen) (v : Nat) : UInt64 :=   -- C: gen.c 248
  let x := g.vars[v]!
  if x.isParam then (16 + 8 * x.slot).toUInt64 else 0 - 8 * (g.slot[v]! + 1).toUInt64

/-- Reading into rax what was just read or written from rax, with nothing emitted since and no jump
arriving in between, needs no instruction. -/
def Gen.loadVar (g0 : Gen) (reg : UInt64) (v : Nat) : Gen :=   -- C: gen.c 255-260
  if reg == R.rax && g0.raxVar == v + 1 && g0.raxAt == g0.code.size && g0.placedAt != g0.code.size + 1 then g0
  else
    let r := g0.reg[v]!
    let d := g0.disp v
    let g := if r != 0 then g0.movRR reg r else g0.movRM reg R.rbp d
    let n := g.code.size
    if reg == R.rax then { g with raxVar := v + 1, raxAt := n } else g

def Gen.storeVar (g0 : Gen) (v : Nat) (reg : UInt64) : Gen :=   -- C: gen.c 261-265
  let r := g0.reg[v]!
  let d := g0.disp v
  let g := if r != 0 then g0.movRR r reg else g0.movMR R.rbp d reg
  let n := g.code.size
  if reg == R.rax then { g with raxVar := v + 1, raxAt := n } else g

def Gen.bindSlot (g0 : Gen) (v : Nat) : Gen :=   -- C: gen.c 266-268
  if g0.vars[v]!.isParam then g0
  else
    let n := g0.nslots
    let a := g0.slot
    let g := { g0 with slot := Array.empty }
    { g with slot := a.set! v n, nslots := n + 1 }

def Gen.scopePush (g0 : Gen) (p : Prog) (v : Nat) : IO Gen := do   -- C: gen.c 269-273
  if !p.tyIsPtr g0.vars[v]!.ty then
    return g0
  if g0.scope.size == 4096 then
    fatal "scope too deep".toUTF8
  let a := g0.scope
  let g := { g0 with scope := Array.empty }
  return { g with scope := a.push v }

def Gen.fnLabelOf (g0 : Gen) (f : Nat) : Gen × Nat :=   -- C: gen.c 275-278
  let have_ := g0.fnLabel[f]!
  if have_ != 0 then (g0, have_)
  else
    let (g1, l) := g0.newLabel
    let a := g1.fnLabel
    let g := { g1 with fnLabel := Array.empty }
    ({ g with fnLabel := a.set! f l }, l)

def Gen.rtLabel (g : Gen) (p : Prog) (name : ByteArray) : IO (Gen × Nat) := do   -- C: gen.c 279-283
  let f := mapGet p.funcOf (p.names.find name)   -- findFunc (ElabDecl.lean), which this file does not import
  if f == 0 || !p.funcs[f]!.queued then
    fatal ("internal: runtime function ".toUTF8 ++ name ++ " not available".toUTF8)
  return g.fnLabelOf f

-- ---------------------------------------------------------------- panics (gen.c 285-304)

def Gen.panicIf (g0 : Gen) (cc kind : UInt64) (line : Nat) : IO Gen := do   -- C: gen.c 285-298
  let mut l := 0
  for i in [0:g0.stubLabel.size] do
    if g0.stubKind[i]! == kind && g0.stubLine[i]! == line then
      l := g0.stubLabel[i]!
  let mut g := g0
  if l == 0 then
    if g.stubLabel.size == 4096 then
      fatal "function too large".toUTF8
    let (q, nl) := g.newLabel
    let ls := q.stubLabel
    let ks := q.stubKind
    let ns := q.stubLine
    let q := { q with stubLabel := Array.empty, stubKind := Array.empty, stubLine := Array.empty }
    g := { q with stubLabel := ls.push nl, stubKind := ks.push kind, stubLine := ns.push line }
    l := nl
  return if cc == CC.always then g.jmp l else g.jcc cc l

/-- A check the prover showed can never fire is not emitted, unless asked for to catch a wrong proof.
Only the jump goes: the compare before it is the caller's. -/
def Gen.checkIf (g : Gen) (p : Prog) (e : Nat) (cc kind : UInt64) : IO Gen := do   -- C: gen.c 301-304
  if Bytes.get0 g.safe e != 1 && Bytes.get0 g.kern e == 0 then
    g.panicIf cc kind p.exprs[e]!.line
  else if g.keep then
    g.panicIf cc Pn.proof p.exprs[e]!.line
  else
    return g

-- ---------------------------------------------------------------- reference counting (gen.c 306-361)

def Gen.dropLabelOf (g0 : Gen) (p : Prog) (t0 : Nat) : Gen × Nat :=   -- C: gen.c 310-324
  let t := p.tyStrip t0
  let have_ := g0.dropLabel[t]!
  if have_ != 0 then (g0, have_)
  else
    let (g1, l) := g0.newLabel
    let a := g1.dropLabel
    let q := g1.dropQueue
    let g := { g1 with dropLabel := Array.empty, dropQueue := Array.empty }
    ({ g with dropLabel := a.set! t l, dropQueue := q.push t }, l)

/-- Drops the reference in `reg`. Clobbers everything except rax (if keepRax). -/
def Gen.release (g0 : Gen) (p : Prog) (reg : UInt64) (t : Nat) (keepRax : Bool) : IO Gen := do   -- C: gen.c 327-336
  let g := (g0.decMem reg).jcc8 CC.ne
  let skip := g.code.size
  let g := if keepRax then g.pushR R.rax else g
  let g := g.pushR reg
  let (g, l) := g.dropLabelOf p t
  let g := (g.call l).popR R.rcx
  let g := if keepRax then g.popR R.rax else g
  g.patch8 skip

def Gen.releaseVar (g0 : Gen) (p : Prog) (v : Nat) (keepRax : Bool) : IO Gen := do   -- C: gen.c 338-347
  let mv := Bytes.get0 g0.moved v != 0
  let d := g0.disp v
  let t := g0.vars[v]!.ty
  let g := g0.movRM R.rcx R.rbp d
  let g := if mv then (g.testRR R.rcx R.rcx).jcc8 CC.e else g
  let skip := g.code.size
  let g ← g.release p R.rcx t keepRax
  if mv then g.patch8 skip else return g

/-- Releases scope entries [depth, end) without popping them. -/
def Gen.cleanupTo (g0 : Gen) (p : Prog) (depth : Nat) (keepRax : Bool) : IO Gen := do   -- C: gen.c 350-352
  let mut g := g0
  let mut i := g.scope.size
  while i > depth do
    i := i - 1
    let v := g.scope[i]!
    g ← g.releaseVar p v keepRax
  return g

def Gen.scopePopTo (g0 : Gen) (p : Prog) (depth : Nat) (keepRax : Bool) : IO Gen := do   -- C: gen.c 353-356
  let mut g ← g0.cleanupTo p depth keepRax
  let mut a := g.scope
  g := { g with scope := Array.empty }
  while a.size > depth do
    a := a.pop
  return { g with scope := a }

def Gen.hasValue (p : Prog) (t : Nat) : Bool :=   -- C: gen.c 358-361
  let k := p.tys[p.tyStrip t]!.kind
  k != TK.unit && k != TK.never

-- ---------------------------------------------------------------- constants and paths (gen.c 363-391)

def Gen.globalAddr (p : Prog) (gl : Nat) : UInt64 :=   -- C: gen.c 366
  Gen.bssBase + 0x1000 + 16 * p.globals[gl]!.index.toUInt64

/-- Makes sure the constant is initialised; leaves its slot's address in rcx. -/
def Gen.globalReady (g0 : Gen) (p : Prog) (gl : Nat) : IO Gen := do   -- C: gen.c 370-378
  let a := Gen.globalAddr p gl
  let g := ((g0.movRI R.rcx a).insMem 0 0x80 Enc.no 7 R.rcx 0).b1 0   -- cmp byte [rcx], 0
  let g := g.jcc8 CC.ne
  let ok := g.code.size
  let l := g.globalLabel[p.globals[gl]!.index]!
  let g := (g.call l).movRI R.rcx a
  g.patch8 ok

/-- A borrowed read of a path (a local, a constant, fields of either) into `reg`. -/
partial def Gen.path (g0 : Gen) (p : Prog) (e : Nat) (reg : UInt64) : IO Gen := do   -- C: gen.c 381-391
  let x := p.exprs[e]!
  if x.kind == EK.loc then
    return g0.loadVar reg x.var
  else if x.kind == EK.glob then
    let g ← g0.globalReady p x.glob
    return g.movRM reg R.rcx 8
  else
    let g ← g0.path p x.a reg
    return g.movRM reg reg (16 + 8 * x.num)

def Gen.isSimple (p : Prog) (e : Nat) : Bool :=   -- C: gen.c 393-396
  let x := p.exprs[e]!
  if x.kind == EK.int then x.num <= 0x7fffffff else x.kind == EK.loc && !p.tyIsPtr x.ty

/-- `op rax, <simple>`. -/
def Gen.aluSimple (g : Gen) (p : Prog) (op : UInt64) (e : Nat) : Gen :=   -- C: gen.c 397-401
  let x := p.exprs[e]!
  if x.kind == EK.int then g.aluRI op R.rax x.num
  else
    let r := g.reg[x.var]!
    let d := g.disp x.var
    if r != 0 then g.aluRR op R.rax r else g.aluRM op R.rax R.rbp d

def Gen.cmpCC (o : Op) : UInt64 :=   -- C: gen.c 418-427
  match o with
  | .eq => CC.e
  | .ne => CC.ne
  | .lt => CC.b
  | .le => CC.be
  | .gt => CC.a
  | _ => CC.ae

/-- The power of two `v` is, + 1; 0 when it is none. -/
def Gen.log2 (v : UInt64) : Nat := Id.run do   -- C: gen.c 488-493
  if v == 0 || (v &&& (v - 1)) != 0 then
    return 0
  let mut n := 0
  for i in [0:64] do
    if v >>> i.toUInt64 == 1 then
      n := i
  return n + 1

/-- Releases the borrowed temporaries left in the operand area, keeping rax. -/
def Gen.releaseTemps (g0 : Gen) (p : Prog) (args : Array Nat) (temps : ByteArray) : IO Gen := do   -- C: gen.c 689-695
  let mut g := g0
  for i in [0:temps.size] do
    if temps[i]! != 0 then
      g := g.movRM R.rcx R.rsp (8 * i).toUInt64
      g ← g.release p R.rcx p.exprs[args[i]!]!.ty true
  return g

def Gen.allocObj (g0 : Gen) (p : Prog) (nfields : Nat) (tag : UInt64) : IO Gen := do   -- C: gen.c 697-703
  let g := g0.pushImm (16 + 8 * nfields).toUInt64
  let (g, l) ← g.rtLabel p "Rt.alloc".toUTF8
  let g := ((g.call l).popR R.rcx).storeImm R.rax 0 1
  return g.storeImm R.rax 8 tag

def Gen.pathHasGlobal (p : Prog) (e : Nat) : Bool :=   -- C: gen.c 708-711
  p.exprs[Live.leaf p e]!.kind == EK.glob

-- ---------------------------------------------------------------- registers (gen.c 1742-1775)

/-- How much each local is used, a use inside a loop counting eight times (and so on, loop in loop). -/
partial def Gen.countUses (g0 : Gen) (p : Prog) (e : Nat) (w : UInt64) : Gen := Id.run do   -- C: gen.c 1744-1755
  if e == 0 then
    return g0
  let x := p.exprs[e]!
  let mut g := g0
  let mut add : UInt64 := 0
  if x.kind == EK.loc || x.kind == EK.let_ || x.kind == EK.assign then
    add := w
  -- `let x := Fast.hot ...`: the program says this one is worth a register
  if x.kind == EK.let_ && x.a != 0 && p.exprs[x.a]!.kind == EK.op && p.exprs[x.a]!.op == Op.hot then
    add := add + 0x10000000000
  if add != 0 then
    let u := g.uses
    g := { g with uses := Array.empty }
    g := { g with uses := u.set! x.var (u[x.var]! + add) }
  let inner := if x.kind == EK.loop && w < 4096 then w * 8 else w
  g := g.countUses p x.a inner
  g := g.countUses p x.b inner
  g := g.countUses p x.c inner
  for a in x.args do
    g := g.countUses p a w
  for arm in x.arms do
    g := g.countUses p arm.body w
  return g

def Gen.keepReg (n : Nat) : UInt64 := if n == 0 then R.rbx else (11 + n).toUInt64   -- rbx, r12..r15

/-- The registers a function keeps for itself across calls: the five busiest plain-number locals. -/
def Gen.assignRegs (g0 : Gen) (p : Prog) (body : Nat) : Gen × Nat := Id.run do   -- C: gen.c 1757-1775
  let nv := g0.vars.size
  let mut g := { g0 with uses := Array.replicate nv 0, reg := Array.replicate nv 0 }
  g := g.countUses p body 1
  let mut n := 0
  for _ in [0:5] do
    let mut best := 0
    for i in [0:nv] do
      let v := g.vars[i]!
      if g.reg[i]! == 0 && g.uses[i]! >= 3 && !p.tyIsPtr v.ty && Gen.hasValue p v.ty then
        if best == 0 || g.uses[i]! > g.uses[best - 1]! then
          best := i + 1
    if best == 0 then
      break
    let r := g.reg
    g := { g with reg := Array.empty }
    g := { g with reg := r.set! (best - 1) (Gen.keepReg n) }
    n := n + 1
  return (g, n)

-- ---------------------------------------------------------------- drop functions (gen.c 1813-1870)

/-- Strings, byte arrays and arrays: release the elements of an array of pointers, then free. -/
def Gen.dropArray (g0 : Gen) (p : Prog) (t : Nat) (freeFn : Nat) : IO Gen := do   -- C: gen.c 1818-1840
  let x := p.tys[t]!
  let mut g := g0
  if x.kind == TK.array && p.tyIsPtr x.elem then
    g := g.pushImm 0   -- [rbp-8] = index
    let (q, head) := g.newLabel
    let (q, done) := q.newLabel
    g := (((q.place head).movRM R.rcx R.rbp 16).movRM R.rax R.rbp 0xFFFFFFFFFFFFFFF8).aluRM ALU.cmp R.rax R.rcx 8
    g := (g.jcc CC.ae done).insIdx 1 0x8B Enc.no R.rax R.rcx R.rax 3
    g ← g.release p R.rax x.elem false
    g := (((g.incMem R.rsp).jmp head).place done)   -- index++
  g := (g.movRM R.rax R.rbp 16).movRM R.rcx R.rax 16   -- capacity
  if x.kind == TK.array then
    g := g.shiftRI 1 4 R.rcx 3
  g := (((g.aluRI ALU.add R.rcx 24).pushR R.rcx).pushR R.rax).call freeFn
  return g

/-- Option, pairs, structures, inductives: release the pointer fields of the constructor, then free.
Nullary constructors are immortal. -/
def Gen.dropObj (g0 : Gen) (p : Prog) (t : Nat) (freeFn : Nat) : IO Gen := do   -- C: gen.c 1842-1867
  let nc := p.tyNctors t
  let (q, done) := g0.newLabel
  let mut g := q
  for c in [0:nc] do
    let nf := p.tyCtorNfields t c
    if nf != 0 then
      let (q, next) := g.newLabel
      g := q.movRM R.rax R.rbp 16
      if nc > 1 then
        g := (g.cmpMemImm8 R.rax 8 c.toUInt64).jcc CC.ne next
      for i in [0:nf] do
        let ft := p.tyCtorField t c i
        if p.tyIsPtr ft then
          g := (g.movRM R.rax R.rbp 16).movRM R.rax R.rax (16 + 8 * i).toUInt64
          g ← g.release p R.rax ft false
      g := (((g.pushImm (16 + 8 * nf).toUInt64).movRM R.rax R.rbp 16).pushR R.rax).call freeFn
      g := (g.jmp done).place next
  return g.place done

/-- Called when a count reaches zero, with the object as the one argument at [rbp+16]. -/
def Gen.drop (g0 : Gen) (p : Prog) (t : Nat) : IO Gen := do   -- C: gen.c 1813-1870
  let l := g0.dropLabel[t]!
  let g := ((g0.place l).b1 0x55).movRR R.rbp R.rsp
  let (g, freeFn) ← g.rtLabel p "Rt.free".toUTF8
  let k := p.tys[t]!.kind
  let g ← if k == TK.str || k == TK.bytes || k == TK.array then g.dropArray p t freeFn else g.dropObj p t freeFn
  return (g.b1 0xC9).b1 0xC3

end Leanc
