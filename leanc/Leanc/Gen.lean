import Leanc.GenVec
/-! The generator's walk (C: gen.c 393-1811): every value is 8 bytes, an expression's result is left in
rax, locals live in frame slots (up to five plain numbers in rbx, r12-r15), temporaries on the machine
stack. Operands of a call are evaluated into an outgoing area: compound operands first, then the
deferred ones (locals, literals, borrowed paths), the contract shared with liveness.

One function per C function; the cases of `gen` and `gen_op` are each their own function (R16). -/
namespace Leanc

def Gen.flag (b : Bool) : UInt64 := if b then 1 else 0

/-- An internal error where a `Gen` is owed. -/
def Gen.bad (g : Gen) (msg : ByteArray) : IO Gen := do
  fatal msg
  return g

def Gen.lineMsg (line : Nat) (msg : ByteArray) : ByteArray := Bytes.dec "line ".toUTF8 line ++ msg

/-- A deferred operand, or a leaf of the tree, into rax: a literal, a string's object, a local (moved
out of, or its count raised, when it is a pointer taken as owned), or a borrowed path. -/
def Gen.leaf (g0 : Gen) (p : Prog) (a : Nat) (m : UInt8) : IO Gen := do   -- C: gen.c 667-683, 1462-1471
  let x := p.exprs[a]!
  if x.kind == EK.int then
    return g0.movRI R.rax x.num
  else if x.kind == EK.str then
    let (g, addr) := g0.strAt p x.num.toNat
    return g.movRI R.rax addr
  else if x.kind == EK.loc then
    let g := g0.loadVar R.rax x.var
    if p.tyIsPtr x.ty && m == 111 then
      if Bytes.get0 g.move a != 0 then
        let d := g.disp x.var
        return g.storeImm R.rbp d 0
      else
        return g.incMem R.rax
    else
      return g
  else
    g0.path p a R.rax

/-- `mov rsi, [rax+8]; sub rsi, w` and the two checks of a store of `w` bytes at rdx. -/
def Gen.checkLe (g0 : Gen) (p : Prog) (e : Nat) (w : UInt64) : IO Gen := do   -- C: gen.c 1191-1195, 1670-1674
  let g ← ((g0.movRM R.rsi R.rax 8).aluRI ALU.sub R.rsi w).checkIf p e CC.b Pn.bounds
  (g.aluRR ALU.cmp R.rdx R.rsi).checkIf p e CC.a Pn.bounds

/-- The store of `w` bytes of rcx at [rax + rdx + 24]. -/
def Gen.storeLe (g0 : Gen) (w : UInt64) : Gen :=   -- C: gen.c 1197-1198, 1679-1680
  let g := if w == 2 then g0.b1 0x66 else g0
  g.insIdx (Gen.flag (w == 8)) 0x89 Enc.no R.rcx R.rax R.rdx 0

/-- `(x >>> c) ||| (x <<< (w - c))` of one local: the `>>>` operand, or 0. C fault: no test of Nat. -/
def Gen.rotOf (p : Prog) (x : Expr) (bits : Nat) : Nat :=   -- C: gen.c 505-509
  let a := p.exprs[x.argAt 0]!
  let b := p.exprs[x.argAt 1]!
  if !((x.op == Op.or || x.op == Op.xor) && (bits == 32 || bits == 64) && a.kind == EK.op && b.kind == EK.op) then 0
  else
    let rid := if a.op == Op.shr then x.argAt 0 else x.argAt 1
    let r := p.exprs[rid]!
    let l := p.exprs[if a.op == Op.shr then x.argAt 1 else x.argAt 0]!
    let rc := p.exprs[r.argAt 1]!
    let lc := p.exprs[l.argAt 1]!
    let rv := p.exprs[r.argAt 0]!
    let lv := p.exprs[l.argAt 0]!
    if r.op == Op.shr && l.op == Op.shl && rc.kind == EK.int && lc.kind == EK.int && rv.kind == EK.loc
        && lv.kind == EK.loc && rv.var == lv.var && rc.num > 0 && rc.num < bits.toUInt64
        && rc.num + lc.num == bits.toUInt64 then rid else 0

/-- Eight bytes at a time while eight are left, then `repe cmpsb` for the rest. -/
def Gen.memeq (g0 : Gen) : IO Gen := do   -- C: gen.c 922-942
  let g := ((g0.popR R.rsi).popR R.rdi).popR R.rcx
  let top := g.code.size
  let g := (g.aluRI ALU.cmp R.rcx 8).jcc8 CC.b
  let tail := g.code.size
  let g := ((g.movRM R.rax R.rsi 0).insMem 1 0x3B Enc.no R.rax R.rdi 0).jcc8 CC.ne   -- cmp rax, [rdi]
  let differ := g.code.size
  let g := (((g.aluRI ALU.add R.rsi 8).aluRI ALU.add R.rdi 8).aluRI ALU.sub R.rcx 8).b1 0xEB
  let n := g.code.size
  let g ← (g.b1 (top.toUInt64 - (n + 1).toUInt64)).patch8 tail
  let g ← (((g.aluRR ALU.cmp R.rax R.rax).b1 0xF3).b1 0xA6).patch8 differ   -- ZF = 1: nothing left is equal
  return g.setccMovzx CC.e

/-- The intrinsics whose operands are popped into registers (all but the three that take none). -/
def Gen.intrinOps (g0 : Gen) (which : UInt64) : IO Gen := do   -- C: gen.c 900-991
  let g := g0
  if which == IN.syscall then
    return (((((((g.popR R.rax).popR R.rdi).popR R.rsi).popR R.rdx).popR R.r10).popR R.r8).popR R.r9).bytes (unhex "0F05".toUTF8)
  else if which == IN.load8 then return (g.popR R.rcx).insMem 0 0x0F 0xB6 R.rax R.rcx 0
  else if which == IN.load16 then return (g.popR R.rcx).insMem 0 0x0F 0xB7 R.rax R.rcx 0
  else if which == IN.load32 then return (g.popR R.rcx).insMem 0 0x8B Enc.no R.rax R.rcx 0
  else if which == IN.load64 then return (g.popR R.rcx).movRM R.rax R.rcx 0
  else if which == IN.store8 then return ((g.popR R.rcx).popR R.rax).insMem 0 0x88 Enc.no R.rax R.rcx 0
  else if which == IN.store16 then return (((g.popR R.rcx).popR R.rax).b1 0x66).insMem 0 0x89 Enc.no R.rax R.rcx 0
  else if which == IN.store32 then return ((g.popR R.rcx).popR R.rax).insMem 0 0x89 Enc.no R.rax R.rcx 0
  else if which == IN.store64 then return ((g.popR R.rcx).popR R.rax).movMR R.rcx 0 R.rax
  else if which == IN.copy then return ((((g.popR R.rdi).popR R.rsi).popR R.rcx).b1 0xF3).b1 0xA4   -- dst src n
  else if which == IN.fill then return ((((g.popR R.rdi).popR R.rax).popR R.rcx).b1 0xF3).b1 0xAA   -- dst byte n
  else if which == IN.memeq then g.memeq
  else if which == IN.cas32 then   -- addr expected new -> previous value
    (((((g.popR R.rdi).popR R.rax).popR R.rsi).b1 0xF0).insMem 0 0x0F 0xB1 R.rsi R.rdi 0).truncate R.rax 32
  else if which == IN.cas64 then
    return ((((g.popR R.rdi).popR R.rax).popR R.rsi).b1 0xF0).insMem 1 0x0F 0xB1 R.rsi R.rdi 0
  else if which == IN.xadd64 then   -- addr delta -> previous value
    return (((g.popR R.rdi).popR R.rax).b1 0xF0).insMem 1 0x0F 0xC1 R.rax R.rdi 0
  else if which == IN.xchg32 then   -- addr value -> previous value
    (((g.popR R.rdi).popR R.rax).insMem 0 0x87 Enc.no R.rax R.rdi 0).truncate R.rax 32
  else if which == IN.pause then return (g.b1 0xF3).b1 0x90
  else if which == IN.move then return (((g.popR R.rdi).popR R.rsi).popR R.rcx).bytes Enc.codeMove   -- dst src n
  else if which == IN.zerorun then return ((g.popR R.rsi).popR R.rcx).bytes Enc.codeZerorun
  else if which == IN.plainrun then return ((g.popR R.rsi).popR R.rcx).bytes Enc.codePlainrun
  else if which == IN.sha256 then return (((g.popR R.rdi).popR R.rsi).popR R.rcx).sha256   -- state data blocks
  else if which == IN.call then   -- address, then rdi rsi rdx; it must keep rbx, rbp and r12-r15
    return (((((g.popR R.rax).popR R.rdi).popR R.rsi).popR R.rdx).b1 0xFF).b1 0xD0
  else if which == IN.rdtsc then
    return ((((g.b1 0x0F).b1 0x31).shiftRI 1 4 R.rdx 32).aluRR ALU.or R.rax R.rdx)
  else
    g.bad (Bytes.dec "internal: unknown intrinsic ".toUTF8 which.toNat)

/-- Fast.cpuBits: leaf 7's feature bits, without AVX-512 unless the OS saves its state. -/
def Gen.opCpu (g0 : Gen) : IO Gen := do   -- C: gen.c 1210-1235
  let g := (((g0.pushR R.rbx).movRI R.rax 1).b1 0x0F).b1 0xA2   -- cpuid
  let g := (((((g.movRR R.rsi R.rcx).movRI R.rax 7).movRI R.rcx 0).b1 0x0F).b1 0xA2).movRR R.rdi R.rcx
  let g := ((g.insRR 0 0x0F 0xBA 4 R.rsi).b1 27).jcc8 CC.ae   -- bt esi, 27
  let noXsave := g.code.size
  let g := ((((g.movRI R.rcx 0).b1 0x0F).b1 0x01).b1 0xD0).aluRI ALU.and R.rax 0xE6   -- xgetbv
  let g := (g.aluRI ALU.cmp R.rax 0xE6).jcc8 CC.e
  let saved := g.code.size
  let g ← g.patch8 noXsave
  let g ← ((g.movRI R.rax 0x3FDCFFFF).aluRR ALU.and R.rbx R.rax).patch8 saved
  return (((g.shiftRI 1 4 R.rdi 32).insRR 0 0x89 Enc.no R.rbx R.rax).aluRR ALU.or R.rax R.rdi).popR R.rbx

-- ---------------------------------------------------------------- patterns (gen.c 1349-1405)

def Gen.patLoad (g0 : Gen) (root : Nat) (path : Array UInt64) (reg : UInt64) : Gen := Id.run do   -- C: gen.c 1350-1353
  let mut g := g0.loadVar reg root
  for i in path do
    g := g.movRM reg reg (16 + 8 * i)
  return g

partial def Gen.patTest (g0 : Gen) (p : Prog) (q : Nat) (root : Nat) (path : Array UInt64) (fail : Nat) : Gen := Id.run do   -- C: gen.c 1355-1376
  let pt := p.pats[q]!
  if pt.kind == PK.int then
    let g := g0.patLoad root path R.rax
    let g := if pt.num <= 0x7fffffff then g.aluRI ALU.cmp R.rax pt.num else (g.movRI R.rcx pt.num).aluRR ALU.cmp R.rax R.rcx
    return g.jcc CC.ne fail
  else if pt.kind == PK.ctor then
    let mut h := g0
    if p.tyNctors pt.ty > 1 then
      h := ((h.patLoad root path R.rax).cmpMemImm8 R.rax 8 pt.num).jcc CC.ne fail
    for i in [0:pt.sub.size] do
      h := h.patTest p pt.sub[i]! root (path.push i.toUInt64) fail
    return h
  else
    return g0

partial def Gen.patBind (g0 : Gen) (p : Prog) (q : Nat) (root : Nat) (path : Array UInt64) : IO Gen := do   -- C: gen.c 1378-1391
  let pt := p.pats[q]!
  if pt.kind == PK.var then
    let g := (g0.bindSlot pt.var).patLoad root path R.rax
    let g := if p.tyIsPtr pt.ty then g.incMem R.rax else g
    (g.storeVar pt.var R.rax).scopePush p pt.var
  else if pt.kind == PK.ctor then
    let mut h := g0
    for i in [0:pt.sub.size] do
      h ← h.patBind p pt.sub[i]! root (path.push i.toUInt64)
    return h
  else
    return g0

/-- A constructor pattern whose fields are all bound directly can take the fields out of a uniquely
referenced scrutinee instead of copying them. -/
def Gen.patCanSteal (p : Prog) (q : Nat) : Bool := Id.run do   -- C: gen.c 1396-1405
  let pt := p.pats[q]!
  if pt.kind != PK.ctor || pt.sub.size == 0 then
    return false
  for s in pt.sub do
    let x := p.pats[s]!
    if !(x.kind == PK.var || (x.kind == PK.wild && !p.tyIsPtr x.ty)) then
      return false
  return true

/-- The fields of a unique scrutinee are taken and its cell freed; a shared one is copied from. The
scrutinee is marked moved here, while code is generated (C order: releases emitted before see it
unmarked). -/
def Gen.steal (g0 : Gen) (p : Prog) (q : Nat) (root : Nat) : IO Gen := do   -- C: gen.c 1419-1446
  let pt := p.pats[q]!
  let mv := g0.moved
  let g := { g0 with moved := ByteArray.empty }
  let g := { g with moved := mv.set! root 1 }
  let d := g.disp root
  let g := (g.movRM R.rax R.rbp d).cmpMemImm8 R.rax 0 1
  let (g, shared) := g.newLabel
  let (g, bound) := g.newLabel
  let mut h := g.jcc CC.ne shared
  for k in [0:pt.sub.size] do
    let s := p.pats[pt.sub[k]!]!
    if s.kind == PK.var then
      h := ((h.bindSlot s.var).movRM R.rcx R.rax (16 + 8 * k).toUInt64).storeVar s.var R.rcx
  h := (h.pushImm (16 + 8 * pt.sub.size).toUInt64).pushR R.rax
  let (q2, l) ← h.rtLabel p "Rt.free".toUTF8
  h := ((((q2.call l).aluRI ALU.add R.rsp 16).storeImm R.rbp d 0).jmp bound).place shared
  for k in [0:pt.sub.size] do
    let s := p.pats[pt.sub[k]!]!
    if s.kind == PK.var then
      h := h.movRM R.rcx R.rax (16 + 8 * k).toUInt64
      if p.tyIsPtr s.ty then
        h := h.incMem R.rcx
      h := h.storeVar s.var R.rcx
  h := h.place bound
  for k in [0:pt.sub.size] do
    let s := p.pats[pt.sub[k]!]!
    if s.kind == PK.var then
      h ← h.scopePush p s.var
  return h

def Gen.armBind (g : Gen) (p : Prog) (q : Nat) (root : Nat) : IO Gen :=   -- C: gen.c 1417-1449
  if Gen.patCanSteal p q then g.steal p q root else g.patBind p q root Array.empty

/-- The bit of each pointer field of constructor 0: what Rt.objUnique must count up in a copy. -/
def Gen.ptrMask (p : Prog) (t : Nat) (nf : Nat) : UInt64 := Id.run do   -- C: gen.c 1572-1574
  let mut mask : UInt64 := 0
  for i in [0:nf] do
    if p.tyIsPtr (p.tyCtorField t 0 i) then
      mask := mask ||| ((1 : UInt64) <<< i.toUInt64)
  return mask

mutual

-- ---------------------------------------------------------------- operands, branches (gen.c 403-486, 651-731)

/-- a in rax, b in rcx. -/
partial def Gen.two (g0 : Gen) (p : Prog) (a b : Nat) : IO Gen := do   -- C: gen.c 404-416
  let y := p.exprs[b]!
  let g ← g0.gen p a
  if Gen.isSimple p b then
    return if y.kind == EK.int then g.movRI R.rcx y.num else g.loadVar R.rcx y.var
  else
    let g ← (g.pushR R.rax).gen p b
    return (g.movRR R.rcx R.rax).popR R.rax

/-- `op rax, b` with a in rax: b folded in when it is simple. -/
partial def Gen.aluTwo (g0 : Gen) (p : Prog) (op : UInt64) (a b : Nat) : IO Gen := do   -- C: gen.c 430-439, 533-539
  if Gen.isSimple p b then
    let g ← g0.gen p a
    return g.aluSimple p op b
  else
    let g ← g0.two p a b
    return g.aluRR op R.rax R.rcx

/-- The operands of a commutative operation: a simple left one is folded in after the right one. -/
partial def Gen.aluOperands (g0 : Gen) (p : Prog) (op : UInt64) (a b : Nat) : IO Gen := do   -- C: gen.c 516-525
  if Gen.isSimple p b || !Gen.isSimple p a then
    g0.aluTwo p op a b
  else
    let g ← g0.gen p b
    return g.aluSimple p op a

/-- Jumps to `l` when `e` evaluates to `wh`; falls through otherwise. -/
partial def Gen.branch (g0 : Gen) (p : Prog) (e : Nat) (l : Nat) (wh : Bool) : IO Gen := do   -- C: gen.c 442-486
  let x := p.exprs[e]!
  let isBool := x.kind == EK.ite && p.tyStrip x.ty == T.bool
  if x.kind == EK.op && x.op.isCmp then
    let g ← g0.aluTwo p ALU.cmp (x.argAt 0) (x.argAt 1)
    let cc := Gen.cmpCC x.op
    return g.jcc (if wh then cc else cc ^^^ 1) l
  else if x.kind == EK.op && x.op == Op.lnot then
    g0.branch p (x.argAt 0) l (!wh)
  else if x.kind == EK.int then
    return if (x.num != 0) == wh then g0.jmp l else g0
  else if isBool && p.exprs[x.c]!.kind == EK.int && p.exprs[x.c]!.num == 0 then   -- a && b
    if !wh then
      let g ← g0.branch p x.a l false
      g.branch p x.b l false
    else
      let (g, skip) := g0.newLabel
      let g ← g.branch p x.a skip false
      let g ← g.branch p x.b l true
      return g.place skip
  else if isBool && p.exprs[x.b]!.kind == EK.int && p.exprs[x.b]!.num == 1 then   -- a || b
    if wh then
      let g ← g0.branch p x.a l true
      g.branch p x.c l true
    else
      let (g, skip) := g0.newLabel
      let g ← g.branch p x.a skip true
      let g ← g.branch p x.c l false
      return g.place skip
  else
    let g ← g0.gen p e
    return (g.testRR R.rax R.rax).jcc (if wh then CC.ne else CC.e) l

/-- Operands into an outgoing area, operand i at [rsp + 8i]: compound ones first, then the deferred
ones. The second result marks the borrowed temporaries the caller releases. -/
partial def Gen.operands (g0 : Gen) (p : Prog) (args : Array Nat) (modes : ByteArray) : IO (Gen × ByteArray) := do   -- C: gen.c 654-686
  let n := args.size
  let mut temps := ByteArray.empty
  let mut g := g0
  if n != 0 then
    g := g.aluRI ALU.sub R.rsp (8 * n).toUInt64
  for i in [0:n] do
    let a := args[i]!
    let m := (Bytes.get0 modes i).toUInt8
    if Live.operandDeferred p a m then
      temps := temps.push 0
    else
      g ← g.gen p a
      g := g.movMR R.rsp (8 * i).toUInt64 R.rax
      temps := temps.push (if m == 98 && p.tyIsPtr p.exprs[a]!.ty then 1 else 0)
  for i in [0:n] do
    let a := args[i]!
    let x := p.exprs[a]!
    let m := (Bytes.get0 modes i).toUInt8
    if Live.operandDeferred p a m then
      if x.kind == EK.int && x.num <= 0x7fffffff then
        g := g.storeImm R.rsp (8 * i).toUInt64 x.num
      else
        g ← g.leaf p a m
        g := g.movMR R.rsp (8 * i).toUInt64 R.rax
  return (g, temps)

partial def Gen.genOpt (g : Gen) (p : Prog) (e : Nat) : IO Gen :=
  if e == 0 then pure g else g.gen p e

/-- A pointer to `obj` in rcx and the value of `idx` (if any) in rax; true when rcx is an owned
temporary the caller must release. -/
partial def Gen.borrowIdx (g0 : Gen) (p : Prog) (obj idx : Nat) : IO (Gen × Bool) := do   -- C: gen.c 713-731
  if Live.isPath p obj then
    let save := idx != 0 && Gen.pathHasGlobal p obj   -- initialising a constant may call
    let g ← g0.genOpt p idx
    let g := if save then g.pushR R.rax else g
    let g ← g.path p obj R.rcx
    return (if save then g.popR R.rax else g, false)
  else
    let g ← g0.gen p obj
    if idx != 0 then
      let g ← (g.pushR R.rax).gen p idx
      return (g.popR R.rcx, true)
    else
      return (g.movRR R.rcx R.rax, true)

-- ---------------------------------------------------------------- arithmetic (gen.c 495-649)

partial def Gen.arith (g0 : Gen) (p : Prog) (e : Nat) : IO Gen :=   -- C: gen.c 495-501, 647-649
  match p.exprs[e]!.op with
  | .add | .and | .or | .xor => g0.arithAlu p e
  | .sub => g0.arithSub p e
  | .mul => g0.arithMul p e
  | .div | .mod => g0.arithDiv p e
  | .shl | .shr => g0.arithShift p e
  | _ => g0.bad (Bytes.dec "internal: gen_arith op ".toUTF8 (Op.code p.exprs[e]!.op))

partial def Gen.arithAlu (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 502-531
  let x := p.exprs[e]!
  let a := x.argAt 0
  let b := x.argAt 1
  let t := p.tyStrip x.ty
  let bits := p.tyBits t
  let alu := if x.op == Op.add then ALU.add else if x.op == Op.and then ALU.and else if x.op == Op.or then ALU.or else ALU.xor
  let rid := Gen.rotOf p x bits
  if rid != 0 then   -- a single rotate instruction
    let r := p.exprs[rid]!
    let g := g0.loadVar R.rax p.exprs[r.argAt 0]!.var
    return (g.insRR (Gen.flag (bits == 64)) 0xC1 Enc.no 1 R.rax).b1 p.exprs[r.argAt 1]!.num   -- ror
  else
    let g ← g0.aluOperands p alu a b
    if x.op != Op.add then
      return g
    else if p.tys[t]!.kind == TK.nat then
      g.checkIf p e CC.b Pn.natOverflow
    else
      g.truncate R.rax bits.toUInt64

partial def Gen.arithSub (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 532-546
  let x := p.exprs[e]!
  let t := p.tyStrip x.ty
  let g ← g0.aluTwo p ALU.sub (x.argAt 0) (x.argAt 1)
  if p.tys[t]!.kind == TK.nat then   -- truncated subtraction: a - b = 0 when b > a
    return (g.movRI R.rcx 0).cmov CC.b R.rax R.rcx
  else
    g.truncate R.rax (p.tyBits t).toUInt64

partial def Gen.arithMul (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 547-556
  let x := p.exprs[e]!
  let t := p.tyStrip x.ty
  let g ← g0.two p (x.argAt 0) (x.argAt 1)
  if p.tys[t]!.kind == TK.nat then
    (g.insRR 1 0xF7 Enc.no 4 R.rcx).checkIf p e CC.b Pn.natOverflow   -- mul rcx
  else
    (g.insRR 1 0x0F 0xAF R.rax R.rcx).truncate R.rax (p.tyBits t).toUInt64   -- imul rax, rcx

/-- Lean: x / 0 = 0 and x % 0 = x. -/
partial def Gen.arithDiv (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 557-593
  let x := p.exprs[e]!
  let y := p.exprs[x.argAt 1]!
  let k := Gen.log2 y.num
  if y.kind == EK.int && k != 0 then
    let g ← g0.gen p (x.argAt 0)
    if x.op == Op.div then
      return if k != 1 then g.shiftRI 1 5 R.rax (k - 1).toUInt64 else g
    else if y.num - 1 <= 0x7fffffff then
      return g.aluRI ALU.and R.rax (y.num - 1)
    else
      return (g.movRI R.rcx (y.num - 1)).aluRR ALU.and R.rax R.rcx
  else
    let g ← g0.two p (x.argAt 0) (x.argAt 1)
    let check := !(y.kind == EK.int && y.num != 0)
    let g := if check then (g.testRR R.rcx R.rcx).jcc8 CC.e else g
    let zr := g.code.size
    let g := (g.movRI R.rdx 0).insRR 1 0xF7 Enc.no 6 R.rcx   -- div rcx
    let g := if x.op == Op.mod then g.movRR R.rax R.rdx else g
    if !check then
      return g
    else if x.op == Op.div then
      let g := g.jmp8
      let fin := g.code.size
      let g ← g.patch8 zr
      (g.movRI R.rax 0).patch8 fin
    else
      g.patch8 zr

partial def Gen.arithShift (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 594-646
  let x := p.exprs[e]!
  let y := p.exprs[x.argAt 1]!
  let t := p.tyStrip x.ty
  let nat := p.tys[t]!.kind == TK.nat
  let bits := (p.tyBits t).toUInt64
  let kind : UInt64 := if x.op == Op.shl then 4 else 5
  let shl := x.op == Op.shl
  if y.kind == EK.int then
    let g ← g0.gen p (x.argAt 0)
    let n := y.num
    if nat && n >= 64 then
      if !shl then return g.movRI R.rax 0
      else (g.testRR R.rax R.rax).checkIf p e CC.ne Pn.natOverflow   -- only 0 <<< n stays representable
    else if nat && n != 0 then
      let g ← if shl then (((g.movRR R.rdx R.rax).shiftRI 1 5 R.rdx (64 - n)).testRR R.rdx R.rdx).checkIf p e CC.ne Pn.natOverflow
        else pure g
      return g.shiftRI 1 kind R.rax n
    else if nat then
      return g
    else
      let m := n % bits   -- Lean: the shift is taken modulo the width
      let g := if m != 0 then g.shiftRI (Gen.flag (bits == 64)) kind R.rax m else g
      if shl then g.truncate R.rax bits else return g
  else
    let g ← g0.two p (x.argAt 0) (x.argAt 1)
    if nat && !shl then
      return (((g.shiftCL 1 5 R.rax).aluRI ALU.cmp R.rcx 64).movRI R.rdx 0).cmov CC.ae R.rax R.rdx
    else if nat then
      let g ← (g.aluRI ALU.cmp R.rcx 64).checkIf p e CC.ae Pn.natOverflow
      let g := ((((g.movRR R.rdx R.rax).shiftCL 1 4 R.rax).movRR R.rsi R.rax).shiftCL 1 5 R.rsi).aluRR ALU.cmp R.rsi R.rdx
      g.checkIf p e CC.ne Pn.natOverflow
    else
      let g := if bits < 32 then g.aluRI ALU.and R.rcx (bits - 1) else g
      let g := g.shiftCL (Gen.flag (bits == 64)) kind R.rax
      if shl then g.truncate R.rax bits else return g

-- ---------------------------------------------------------------- intrinsics (gen.c 882-899)

partial def Gen.intrin (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 882-900
  let x := p.exprs[e]!
  let which := x.num2
  if which == IN.ptr then
    -- the address of a heap object, meaningful while a variable keeps the object alive
    let a := x.argAt 0
    if !Live.isPath p a then
      fatal (Gen.lineMsg x.line ": leanc_ptr needs a variable (the object must outlive the pointer)".toUTF8)
    g0.path p a R.rax
  else if which == IN.ofptr || which == IN.dropped then
    g0.gen p (x.argAt 0)
  else
    let (g, _temps) ← g0.operands p x.args (Live.opModes p e)
    g.intrinOps which

-- ---------------------------------------------------------------- operations (gen.c 994-1347)

partial def Gen.op (g0 : Gen) (p : Prog) (e : Nat) : IO Gen :=   -- C: gen.c 994-999, 1345-1347
  match p.exprs[e]!.op with
  | .add | .sub | .mul | .div | .mod | .and | .or | .xor | .shl | .shr => g0.arith p e
  | .not => g0.opNot p e
  | .eq | .ne | .lt | .le | .gt | .ge => g0.opCmp p e
  | .lnot => g0.opLnot p e
  | .conv => g0.opConv p e
  | .cast | .hot => g0.gen p (p.exprs[e]!.argAt 0)
  | .arrGet | .baGet => g0.opGet p e
  | .arrSize | .baSize | .tag => g0.opSize p e
  | .optGet => g0.opOptGet p e
  | .arrSet | .baSet => g0.opSet p e
  | .arrPush | .baPush => g0.opPush p e
  | .arrPop => g0.opPop p e
  | .arrReplicate => g0.opReplicate p e
  | .arrEmpty => g0.opEmpty p e
  | .panic => g0.opPanic p e
  | .baLe => g0.opBaLe p e
  | .baPutLe => g0.opPutLe p e
  | .mulHi => g0.opMulHi p e
  | .cpu => g0.opCpu
  | .vec => g0.opVec p e
  | .rtcall => g0.opRtcall p e
  | .intrin => g0.intrin p e
  | _ => g0.bad (Bytes.dec "internal: gen_op ".toUTF8 (Op.code p.exprs[e]!.op))

partial def Gen.opNot (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1004-1008
  let x := p.exprs[e]!
  let g ← g0.gen p (x.argAt 0)
  (g.insRR 1 0xF7 Enc.no 2 R.rax).truncate R.rax (p.tyBits x.ty).toUInt64

partial def Gen.opCmp (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1009-1012
  let x := p.exprs[e]!
  let g ← g0.aluTwo p ALU.cmp (x.argAt 0) (x.argAt 1)
  return g.setccMovzx (Gen.cmpCC x.op)

partial def Gen.opLnot (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1013-1016
  let g ← g0.gen p (p.exprs[e]!.argAt 0)
  return g.aluRI ALU.xor R.rax 1

partial def Gen.opConv (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1017-1022
  let x := p.exprs[e]!
  let g ← g0.gen p (x.argAt 0)
  let src := p.tyBits p.exprs[x.argAt 0]!.ty
  let dst := p.tyBits x.ty
  if dst < src then g.truncate R.rax dst.toUInt64 else return g

partial def Gen.opGet (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1026-1038
  let x := p.exprs[e]!
  let (g, temp) ← g0.borrowIdx p (x.argAt 0) (x.argAt 1)
  -- the one place where a proven check loses its compare too
  let unproven := Bytes.get0 g.safe e != 1 && Bytes.get0 g.kern e == 0
  let g := if unproven || g.keep then g.aluRM ALU.cmp R.rax R.rcx 8 else g
  let g ← g.checkIf p e CC.ae Pn.bounds
  let g := if x.op == Op.baGet then g.insIdx 0 0x0F 0xB6 R.rax R.rcx R.rax 0 else g.insIdx 1 0x8B Enc.no R.rax R.rcx R.rax 3
  let g := if x.op != Op.baGet && p.tyIsPtr x.ty then g.incMem R.rax else g
  if temp then g.release p R.rcx p.exprs[x.argAt 0]!.ty true else return g

partial def Gen.opSize (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1039-1044
  let x := p.exprs[e]!
  let (g, temp) ← g0.borrowIdx p (x.argAt 0) 0
  let g := g.movRM R.rax R.rcx 8
  if temp then g.release p R.rcx p.exprs[x.argAt 0]!.ty true else return g

partial def Gen.opOptGet (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1045-1053
  let x := p.exprs[e]!
  let (g, temp) ← g0.borrowIdx p (x.argAt 0) 0
  let g ← (g.cmpMemImm8 R.rcx 8 0).checkIf p e CC.e Pn.option
  let g := g.movRM R.rax R.rcx 16
  let g := if p.tyIsPtr x.ty then g.incMem R.rax else g
  if temp then g.release p R.rcx p.exprs[x.argAt 0]!.ty true else return g

/-- Not unique: the runtime gives a copy of its own (Rt.baUnique or Rt.arrUnique). -/
partial def Gen.opSet (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1054-1080
  let x := p.exprs[e]!
  let ba := x.op == Op.baSet
  let et := if ba then T.u8 else p.tys[p.tyStrip x.ty]!.elem
  let ptrEt := p.tyIsPtr et
  let (g, _temps) ← g0.operands p x.args (Live.opModes p e)   -- [rsp] array, [rsp+8] index, [rsp+16] value
  let g := ((g.movRM R.rax R.rsp 0).cmpMemImm8 R.rax 0 1).jcc8 CC.e
  let fast := g.code.size
  let g := (if ba then g else g.pushImm (Gen.flag ptrEt)).pushR R.rax
  let (g, l) ← g.rtLabel p (if ba then "Rt.baUnique".toUTF8 else "Rt.arrUnique".toUTF8)
  let g ← ((g.call l).aluRI ALU.add R.rsp (if ba then 8 else 16)).patch8 fast
  let g ← ((g.movRM R.rdx R.rsp 8).aluRM ALU.cmp R.rdx R.rax 8).checkIf p e CC.ae Pn.bounds
  let g := g.movRM R.rcx R.rsp 16
  let g := if ba then g.insIdx 0 0x88 Enc.no R.rcx R.rax R.rdx 0
    else if ptrEt then (g.insIdx 1 0x8B Enc.no R.rsi R.rax R.rdx 3).insIdx 1 0x89 Enc.no R.rcx R.rax R.rdx 3
    else g.insIdx 1 0x89 Enc.no R.rcx R.rax R.rdx 3
  let g := g.aluRI ALU.add R.rsp 24
  if !ba && ptrEt then g.release p R.rsi et true else return g

partial def Gen.opPush (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1081-1107
  let x := p.exprs[e]!
  let ba := x.op == Op.baPush
  let et := if ba then T.u8 else p.tys[p.tyStrip x.ty]!.elem
  let g := g0.aluRI ALU.sub R.rsp 8   -- a third slot for the flag of the slow path
  let (g, _temps) ← g.operands p x.args (Live.opModes p e)   -- [rsp] array, [rsp+8] value
  let g := (((g.storeImm R.rsp 16 (Gen.flag (p.tyIsPtr et))).movRM R.rax R.rsp 0).cmpMemImm8 R.rax 0 1).jcc8 CC.ne
  let slow1 := g.code.size
  let g := ((g.movRM R.rdx R.rax 8).aluRM ALU.cmp R.rdx R.rax 16).jcc8 CC.ae
  let slow2 := g.code.size
  let g := g.movRM R.rcx R.rsp 8
  let g := if ba then g.insIdx 0 0x88 Enc.no R.rcx R.rax R.rdx 0 else g.insIdx 1 0x89 Enc.no R.rcx R.rax R.rdx 3
  let g := ((g.aluRI ALU.add R.rdx 1).movMR R.rax 8 R.rdx).jmp8
  let done := g.code.size
  let g ← g.patch8 slow1
  let g ← g.patch8 slow2
  let (g, l) ← g.rtLabel p (if ba then "Rt.baPush".toUTF8 else "Rt.arrPush".toUTF8)
  let g ← (g.call l).patch8 done
  return g.aluRI ALU.add R.rsp 24

partial def Gen.opPop (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1108-1129
  let x := p.exprs[e]!
  let et := p.tys[p.tyStrip x.ty]!.elem
  let g ← g0.gen p (x.argAt 0)
  let g := (g.cmpMemImm8 R.rax 0 1).jcc8 CC.e
  let fast := g.code.size
  let g := (g.pushImm (Gen.flag (p.tyIsPtr et))).pushR R.rax
  let (g, l) ← g.rtLabel p "Rt.arrUnique".toUTF8
  let g ← ((g.call l).aluRI ALU.add R.rsp 16).patch8 fast
  let g := ((g.movRM R.rdx R.rax 8).testRR R.rdx R.rdx).jcc8 CC.e
  let empty := g.code.size
  let g := (g.aluRI ALU.sub R.rdx 1).movMR R.rax 8 R.rdx
  let g ← if p.tyIsPtr et then (g.insIdx 1 0x8B Enc.no R.rsi R.rax R.rdx 3).release p R.rsi et true else pure g
  g.patch8 empty

partial def Gen.opReplicate (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1130-1140
  let x := p.exprs[e]!
  let et := p.tys[p.tyStrip x.ty]!.elem
  let g := g0.aluRI ALU.sub R.rsp 8
  let (g, temps) ← g.operands p x.args (Live.opModes p e)
  let g := g.storeImm R.rsp 16 (Gen.flag (p.tyIsPtr et))
  let (g, l) ← g.rtLabel p "Rt.arrReplicate".toUTF8
  let g ← (g.call l).releaseTemps p x.args temps
  return g.aluRI ALU.add R.rsp 24

partial def Gen.opEmpty (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1141-1146
  let g ← g0.gen p (p.exprs[e]!.argAt 0)
  let (g, l) ← (g.pushR R.rax).rtLabel p "Rt.arrNew".toUTF8
  return (g.call l).popR R.rcx

/-- The message is evaluated as owned although liveness reads it borrowed: the call does not return. -/
partial def Gen.opPanic (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1147-1152
  let x := p.exprs[e]!
  let g ← g0.gen p (x.argAt 0)
  let g := (g.pushImm x.line.toUInt64).pushR R.rax
  let (g, l) := g.fnLabelOf x.fn
  return g.call l

/-- rcx = the array, rax = the index; in range: one load. Otherwise the runtime reads what bytes there are. -/
partial def Gen.opBaLe (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1153-1178
  let x := p.exprs[e]!
  let w := x.num2
  let (g, temp) ← g0.borrowIdx p (x.argAt 0) (x.argAt 1)
  let g := ((g.movRM R.rdx R.rcx 8).aluRI ALU.sub R.rdx w).jcc8 CC.b
  let slow1 := g.code.size
  let g := (g.aluRR ALU.cmp R.rax R.rdx).jcc8 CC.a
  let slow2 := g.code.size
  let g := if w == 8 then g.insIdx 1 0x8B Enc.no R.rax R.rcx R.rax 0
    else if w == 4 then g.insIdx 0 0x8B Enc.no R.rax R.rcx R.rax 0
    else g.insIdx 0 0x0F 0xB7 R.rax R.rcx R.rax 0
  let g := g.jmp8
  let done := g.code.size
  let g ← g.patch8 slow1
  let g ← g.patch8 slow2
  let g := (((g.pushR R.rcx).pushImm w).pushR R.rax).pushR R.rcx
  let (g, l) ← g.rtLabel p "Rt.baLe".toUTF8
  let g ← (((g.call l).aluRI ALU.add R.rsp 24).popR R.rcx).patch8 done
  if temp then g.release p R.rcx p.exprs[x.argAt 0]!.ty true else return g

partial def Gen.opPutLe (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1179-1201
  let x := p.exprs[e]!
  let w := x.num2
  let (g, _temps) ← g0.operands p x.args (Live.opModes p e)   -- [rsp] array, [rsp+8] index, [rsp+16] value
  let g := ((g.movRM R.rax R.rsp 0).cmpMemImm8 R.rax 0 1).jcc8 CC.e
  let fast := g.code.size
  let (g, l) ← (g.pushR R.rax).rtLabel p "Rt.baUnique".toUTF8
  let g ← ((g.call l).aluRI ALU.add R.rsp 8).patch8 fast
  let g ← (g.movRM R.rdx R.rsp 8).checkLe p e w
  return ((g.movRM R.rcx R.rsp 16).storeLe w).aluRI ALU.add R.rsp 24

partial def Gen.opMulHi (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1205-1209
  let x := p.exprs[e]!
  let g ← g0.two p (x.argAt 0) (x.argAt 1)
  return (g.insRR 1 0xF7 Enc.no 4 R.rcx).movRR R.rax R.rdx   -- mul rcx: rdx:rax = rax * rcx

/-- d = a (op) b on 64-byte slots of a byte array, in place (the instructions: GenVec.lean). -/
partial def Gen.opVec (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1236-1265
  let x := p.exprs[e]!
  let (slots, top) ← Gen.vecSlots p e
  let scalar := x.num2 == V.set32   -- the last argument is a number computed at run time: first
  let g ← if scalar then g0.gen p (x.argAt 2) else pure g0
  let g := if scalar then g.pushR R.rax else g
  let g ← g.gen p (x.argAt 0)
  let g := (g.cmpMemImm8 R.rax 0 1).jcc8 CC.e
  let fast := g.code.size
  let (g, l) ← (g.pushR R.rax).rtLabel p "Rt.baUnique".toUTF8
  let g ← ((g.call l).aluRI ALU.add R.rsp 8).patch8 fast
  let g := if scalar then g.popR R.rcx else g
  let g ← ((g.movRM R.rdx R.rax 8).aluRI ALU.cmp R.rdx (64 * (top + 1))).checkIf p e CC.b Pn.bounds
  g.vecOps x.num2 slots

partial def Gen.opRtcall (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1335-1341
  let x := p.exprs[e]!
  let (g, temps) ← g0.operands p x.args (Live.opModes p e)
  let (g, l) := g.fnLabelOf x.fn
  let g ← (g.call l).releaseTemps p x.args temps
  return if x.args.size != 0 then g.aluRI ALU.add R.rsp (8 * x.args.size).toUInt64 else g

-- ---------------------------------------------------------------- match (gen.c 1407-1458)

/-- Every arm's tests first, then its bindings, its body, the release of what it bound. -/
partial def Gen.genMatch (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1407-1458
  let x := p.exprs[e]!
  let (g1, fin) := g0.newLabel
  let value := Gen.hasValue p x.ty
  let mut g := g1
  for arm in x.arms do
    let (q, next) := g.newLabel
    g := q
    let depth := g.scope.size
    for i in [0:arm.pats.size] do
      g := g.patTest p arm.pats[i]! p.exprs[x.args[i]!]!.var Array.empty next
    for i in [0:arm.pats.size] do
      g ← g.armBind p arm.pats[i]! p.exprs[x.args[i]!]!.var
    g ← g.gen p arm.body
    g ← g.scopePopTo p depth value
    g := (g.jmp fin).place next   -- also after the last arm, and after a body that never returns
  g ← g.checkIf p e CC.always Pn.mtch
  return g.place fin

-- ---------------------------------------------------------------- expressions (gen.c 1460-1740)

partial def Gen.gen (g0 : Gen) (p : Prog) (e : Nat) : IO Gen :=   -- C: gen.c 1460-1740
  match p.exprs[e]!.kind with
  | .int | .str | .loc => g0.leaf p e 111
  | .unit => pure g0
  | .glob => g0.genGlobal p e
  | .call => g0.genCall p e
  | .op => g0.op p e
  | .ctor => g0.genCtor p e
  | .arrLit => g0.genArrLit p e
  | .proj => g0.genProj p e
  | .update => g0.genUpdate p e
  | .ite => g0.genIf p e
  | .let_ => g0.genLet p e
  | .seq => g0.genSeq p e
  | .assign => g0.genAssign p e
  | .loop => g0.genLoop p e
  | .brk => g0.genJump p true
  | .cont => g0.genJump p false
  | .ret => g0.genReturn p e
  | .block => g0.genBlock p e
  | .mtch => g0.genMatch p e
  | _ => g0.bad (Bytes.dec "internal: gen: unknown node ".toUTF8 (EK.code p.exprs[e]!.kind))

partial def Gen.genGlobal (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1472-1476
  let x := p.exprs[e]!
  let g ← g0.globalReady p x.glob
  let g := g.movRM R.rax R.rcx 8
  return if p.tyIsPtr x.ty then g.incMem R.rax else g

partial def Gen.genCall (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1477-1486
  let x := p.exprs[e]!
  let n := x.args.size
  if n > 60 then
    fatal (Gen.lineMsg x.line ": too many arguments".toUTF8)
  let (g, _temps) ← g0.operands p x.args (Live.opModes p e)
  let (g, l) := g.fnLabelOf x.fn
  let g := g.call l
  return if n != 0 then g.aluRI ALU.add R.rsp (8 * n).toUInt64 else g

partial def Gen.genCtor (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1488-1506
  let x := p.exprs[e]!
  let n := x.args.size
  if n == 0 then
    let (g, a) ← g0.tagAt x.num
    return g.movRI R.rax a
  else
    if n > 60 then
      fatal (Gen.lineMsg x.line ": constructors with more than 60 fields are not supported".toUTF8)
    let (g1, _temps) ← g0.operands p x.args (Live.opModes p e)
    let mut g ← g1.allocObj p n x.num
    for i in [0:n] do
      g := (g.movRM R.rcx R.rsp (8 * i).toUInt64).movMR R.rax (16 + 8 * i).toUInt64 R.rcx
    return g.aluRI ALU.add R.rsp (8 * n).toUInt64

/-- A long literal is filled in place, in the order the operand contract prescribes: compound elements
first, then plain ones. -/
partial def Gen.arrLitLong (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1511-1528
  let x := p.exprs[e]!
  let n := x.args.size
  let (g1, l) ← (g0.pushImm n.toUInt64).rtLabel p "Rt.arrNew".toUTF8
  let mut g := (((g1.call l).popR R.rcx).storeImm R.rax 8 n.toUInt64).pushR R.rax
  for pass in [0:2] do
    for i in [0:n] do
      let a := x.args[i]!
      if Live.operandDeferred p a 111 == (pass == 1) then
        g ← g.gen p a
        g := (g.movRM R.rcx R.rsp 0).movMR R.rcx (24 + 8 * i).toUInt64 R.rax
  return g.popR R.rax

partial def Gen.genArrLit (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1507-1541
  let x := p.exprs[e]!
  let n := x.args.size
  if n > 60 then
    g0.arrLitLong p e
  else
    let (g1, _temps) ← g0.operands p x.args (Live.opModes p e)
    let (g2, l) ← (g1.pushImm n.toUInt64).rtLabel p "Rt.arrNew".toUTF8
    let mut g := ((g2.call l).popR R.rcx).storeImm R.rax 8 n.toUInt64
    for i in [0:n] do
      g := (g.movRM R.rcx R.rsp (8 * i).toUInt64).movMR R.rax (24 + 8 * i).toUInt64 R.rcx
    return if n != 0 then g.aluRI ALU.add R.rsp (8 * n).toUInt64 else g

partial def Gen.genProj (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1542-1556
  let x := p.exprs[e]!
  let off := 16 + 8 * x.num
  if Live.isPath p x.a then
    let g ← g0.path p x.a R.rax
    let g := g.movRM R.rax R.rax off
    return if p.tyIsPtr x.ty then g.incMem R.rax else g
  else
    let g ← g0.gen p x.a
    let g := (g.movRR R.rcx R.rax).movRM R.rax R.rcx off
    let g := if p.tyIsPtr x.ty then g.incMem R.rax else g
    g.release p R.rcx p.exprs[x.a]!.ty true

/-- `{ base with f1 := v1, ... }`: the values, then the base, into the area; a shared base is copied. -/
partial def Gen.genUpdate (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1557-1600
  let x := p.exprs[e]!
  let n := x.args.size
  let t := p.tyStrip x.ty
  let nf := p.tyCtorNfields t 0
  if nf > 64 then
    fatal (Gen.lineMsg x.line ": structure update on a structure with more than 64 fields".toUTF8)
  let mut modes := ByteArray.empty
  for _ in [0:n + 1] do
    modes := modes.push 111
  let (g, _temps) ← g0.operands p (x.args.push x.a) modes   -- [rsp+8i] value i, [rsp+8n] base
  let g := ((g.movRM R.rax R.rsp (8 * n).toUInt64).cmpMemImm8 R.rax 0 1).jcc8 CC.e
  let fast := g.code.size
  let g := (((g.movRI R.rcx (Gen.ptrMask p t nf)).pushR R.rcx).pushImm nf.toUInt64).pushR R.rax
  let (g, l) ← g.rtLabel p "Rt.objUnique".toUTF8
  let g1 ← (((g.call l).aluRI ALU.add R.rsp 24).movMR R.rsp (8 * n).toUInt64 R.rax).patch8 fast
  let mut h := g1
  for i in [0:n] do
    let off := (16 + 8 * x.fields[i]!).toUInt64
    h := h.movRM R.rcx R.rsp (8 * i).toUInt64
    if p.tyIsPtr p.exprs[x.args[i]!]!.ty then   -- keep the old value for release
      h := (h.movRM R.rdx R.rax off).movMR R.rsp (8 * i).toUInt64 R.rdx
    h := h.movMR R.rax off R.rcx
  for i in [0:n] do
    let at_ := p.exprs[x.args[i]!]!.ty
    if p.tyIsPtr at_ then
      h := h.movRM R.rcx R.rsp (8 * i).toUInt64
      h ← h.release p R.rcx at_ false
  return (h.movRM R.rax R.rsp (8 * n).toUInt64).aluRI ALU.add R.rsp (8 * (n + 1)).toUInt64

partial def Gen.genIf (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1601-1614
  let x := p.exprs[e]!
  let (g, els) := g0.newLabel
  let (g, fin) := g.newLabel
  let g ← g.branch p x.a els false
  let g ← g.gen p x.b
  if p.exprs[x.c]!.kind == EK.unit then
    return g.place els
  else
    let g ← ((g.jmp fin).place els).gen p x.c
    return g.place fin

/-- The slot is taken after the initialiser: slots are numbered in order of completion. -/
partial def Gen.genLet (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1615-1624
  let x := p.exprs[e]!
  let g ← g0.gen p x.a
  let g := (g.bindSlot x.var).storeVar x.var R.rax
  let depth := g.scope.size
  let g ← g.scopePush p x.var
  let g ← g.gen p x.b
  g.scopePopTo p depth (Gen.hasValue p x.ty)

partial def Gen.genSeq (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1625-1630
  let x := p.exprs[e]!
  let n := x.args.size
  let mut g := g0
  for i in [0:n] do
    let a := x.args[i]!
    g ← g.gen p a
    let t := p.exprs[a]!.ty
    if i + 1 < n && p.tyIsPtr t then
      g ← g.release p R.rax t false
  return g

/-- The value in rcx, the index in rdx. -/
partial def Gen.valIdx (g0 : Gen) (p : Prog) (idx v : Nat) : IO Gen := do   -- C: gen.c 1641-1652
  let y := p.exprs[idx]!
  if Gen.isSimple p idx then
    let g ← g0.gen p v
    let g := g.movRR R.rcx R.rax
    return if y.kind == EK.int then g.movRI R.rdx y.num else g.loadVar R.rdx y.var
  else
    let g ← g0.gen p idx
    let g ← (g.pushR R.rax).gen p v
    return (g.movRR R.rcx R.rax).popR R.rdx

/-- `x := x.set! i v` (or a wider store) with this the last use of the old x: if nobody else holds the
array, the element is stored where it is and x is not touched. -/
partial def Gen.assignInPlace (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1638-1682
  let x := p.exprs[e]!
  let ue := x.a
  let u := p.exprs[ue]!
  let ba := u.op != Op.arrSet
  let w : UInt64 := if u.op == Op.baPutLe then u.num2 else if u.op == Op.baSet then 1 else 8
  let g ← g0.valIdx p (u.argAt 1) (u.argAt 2)
  let d := g.disp x.var
  let g := ((g.movRM R.rax R.rbp d).cmpMemImm8 R.rax 0 1).jcc8 CC.e
  let fast := g.code.size
  let g := (g.pushR R.rcx).pushR R.rdx   -- shared after all: a copy of its own, which becomes x
  let g := (if ba then g else g.pushImm 0).pushR R.rax
  let (g, l) ← g.rtLabel p (if ba then "Rt.baUnique".toUTF8 else "Rt.arrUnique".toUTF8)
  let g := ((((g.call l).aluRI ALU.add R.rsp (if ba then 8 else 16)).popR R.rdx).popR R.rcx).movMR R.rbp d R.rax
  let g ← g.patch8 fast
  let g ← if w == 1 || !ba then (g.aluRM ALU.cmp R.rdx R.rax 8).checkIf p ue CC.ae Pn.bounds else g.checkLe p ue w
  if !ba then return g.insIdx 1 0x89 Enc.no R.rcx R.rax R.rdx 3
  else if w == 1 then return g.insIdx 0 0x88 Enc.no R.rcx R.rax R.rdx 0
  else return g.storeLe w

partial def Gen.genAssign (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1631-1699
  let x := p.exprs[e]!
  let u := p.exprs[x.a]!
  let a0 := p.exprs[u.argAt 0]!
  if u.kind == EK.op && (u.op == Op.arrSet || u.op == Op.baSet || u.op == Op.baPutLe) && a0.kind == EK.loc
      && a0.var == x.var && Bytes.get0 g0.move (u.argAt 0) != 0
      && !(u.op == Op.arrSet && p.tyIsPtr p.tys[p.tyStrip u.ty]!.elem) then
    g0.assignInPlace p e
  else
    let g ← g0.gen p x.a
    let t := g.vars[x.var]!.ty
    if p.tyIsPtr t then
      let d := g.disp x.var
      let mv := Bytes.get0 g.moved x.var != 0
      let g := (g.movRM R.rcx R.rbp d).movMR R.rbp d R.rax
      let g := if mv then (g.testRR R.rcx R.rcx).jcc8 CC.e else g
      let skip := g.code.size
      let g ← g.release p R.rcx t false
      if mv then g.patch8 skip else return g
    else
      return g.storeVar x.var R.rax

partial def Gen.genLoop (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1700-1713
  let x := p.exprs[e]!
  let (g, brk) := g0.newLabel
  let (g, cont) := g.newLabel
  let depth := g.scope.size
  let (g, head) := g.newLabel
  let g ← (g.place head).genOpt2 p x.a brk
  let sb := g.lpBrk
  let sc := g.lpCont
  let sd := g.lpDepth
  let g := { g with lpBrk := brk, lpCont := cont, lpDepth := depth }
  let g ← g.gen p x.b
  let g := { g with lpBrk := sb, lpCont := sc, lpDepth := sd }
  let g ← (g.place cont).genOpt p x.c
  return (g.jmp head).place brk

/-- The loop's condition, if it has one: out of the loop when false. -/
partial def Gen.genOpt2 (g : Gen) (p : Prog) (c : Nat) (brk : Nat) : IO Gen :=
  if c == 0 then pure g else g.branch p c brk false

partial def Gen.genJump (g0 : Gen) (p : Prog) (brk : Bool) : IO Gen := do   -- C: gen.c 1714-1721
  let depth := g0.lpDepth
  let g ← g0.cleanupTo p depth false
  return g.jmp (if brk then g.lpBrk else g.lpCont)

/-- The block left is the innermost one being generated (codegen-2 4); its label and depth by id. -/
partial def Gen.genReturn (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1722-1726
  let x := p.exprs[e]!
  let g ← g0.gen p x.a
  let depth := g.blkDepth[x.block]!
  let g ← g.cleanupTo p depth (Gen.hasValue p p.exprs[x.block]!.ty)
  let l := g.blkLabel[x.block]!
  return g.jmp l

partial def Gen.genBlock (g0 : Gen) (p : Prog) (e : Nat) : IO Gen := do   -- C: gen.c 1727-1736
  let sb := g0.lpBrk
  let sc := g0.lpCont
  let sd := g0.lpDepth
  let (g, l) := g0.newLabel
  let depth := g.scope.size
  let ls := g.blkLabel
  let ds := g.blkDepth
  let g := { g with blkLabel := Array.empty, blkDepth := Array.empty, lpBrk := 0 }
  let g := { g with blkLabel := ls.set! e l, blkDepth := ds.set! e depth }
  let g ← g.gen p p.exprs[e]!.a
  let g := g.place l
  return { g with lpBrk := sb, lpCont := sc, lpDepth := sd }

end

-- ---------------------------------------------------------------- bodies (gen.c 1777-1811)

/-- The `regs` trace line of the body just generated (harness/EXPORT.md 6); written by a trace line. -/
def Gen.regsText (g : Gen) (serial : Nat) : ByteArray := Id.run do
  let mut nkept := 0
  for r in g.reg do
    if r != 0 then
      nkept := nkept + 1
  let mut b := Bytes.dec ((Bytes.dec ((Bytes.dec ((Bytes.dec "b ".toUTF8 serial).push 32) g.vars.size).push 32) nkept).push 32) g.nslots
  b := b.push 10
  for i in [0:g.vars.size] do
    let v := g.vars[i]!
    b := Bytes.dec (b ++ "u ".toUTF8) i
    b := Bytes.dec (b.push 32) (if v.isParam then v.slot else g.slot[i]!)
    b := Bytes.dec ((Bytes.dec (b.push 32) g.reg[i]!.toNat).push 32) g.uses[i]!.toNat
    b := (Bytes.dec (b.push 32) (Bytes.get0 g.moved i).toNat).push 10
  return b

/-- One function or one constant's initialiser (`store`: the constant, 0 = none). The caller's values of
the registers the body keeps go to the first frame slots; the panic stubs follow `ret`. -/
def Gen.body (g0 : Gen) (p : Prog) (body : Nat) (vars : Array Var) (moved0 : ByteArray) (nparams : Nat) (store : Nat) : IO Gen := do   -- C: gen.c 1777-1811
  let nv := vars.size
  let mut moved := ByteArray.empty
  for i in [0:nv] do
    moved := moved.push (Bytes.get0 moved0 i).toUInt8
  let g0 := { g0 with vars := vars, slot := Array.replicate nv 0, moved := moved }
  let (g1, nkept) := g0.assignRegs p body
  let g2 := ((g1.b1 0x55).movRR R.rbp R.rsp).insRR 1 0x81 Enc.no 5 R.rsp   -- sub rsp, imm32
  let frameAt := g2.code.size
  let mut g := g2.u32 0
  for i in [0:nkept] do
    g := g.movMR R.rbp (0 - 8 * (i + 1).toUInt64) (Gen.keepReg i)
  for i in [0:nparams] do
    let r := g.reg[i]!
    if r != 0 then
      let d := g.disp i
      g := g.movRM r R.rbp d
  g := { g with nslots := nkept, scope := Array.empty, stubLabel := Array.empty, stubKind := Array.empty,
                stubLine := Array.empty, lpBrk := 0, lpCont := 0, lpDepth := 0, raxVar := 0 }
  for i in [0:nparams] do
    g ← g.scopePush p i
  g ← g.gen p body
  g ← g.scopePopTo p 0 (Gen.hasValue p p.exprs[body]!.ty)
  if store != 0 then
    g := ((g.movRI R.rcx (Gen.globalAddr p store)).movMR R.rcx 8 R.rax).storeImm R.rcx 0 1
  for i in [0:nkept] do
    g := g.movRM (Gen.keepReg i) R.rbp (0 - 8 * (i + 1).toUInt64)
  g := (g.b1 0xC9).b1 0xC3   -- leave; ret
  let frame := (8 * g.nslots.toUInt64 + 15) &&& 0xFFFFFFF0
  let (q, c) := g.takeCode
  g := { q with code := Enc.put32 c frameAt frame }
  for i in [0:g.stubLabel.size] do
    let l := g.stubLabel[i]!
    let line := g.stubLine[i]!.toUInt64
    let kind := g.stubKind[i]!
    g := ((g.place l).pushImm line).pushImm kind
    let (q2, rl) ← g.rtLabel p "Rt.panic".toUTF8
    g := q2.call rl
  return g

end Leanc
