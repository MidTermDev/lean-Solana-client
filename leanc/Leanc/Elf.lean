import Leanc.Gen
/-! Program order, the map, the ELF image (C: gen.c 1872-1961). -/
namespace Leanc

def Elf.u16 (b : ByteArray) (v : UInt64) : ByteArray := (b.push v.toUInt8).push (v >>> 8).toUInt8

/-- One program header: type, flags, offset, address (twice), size in the file, in memory, alignment. -/
def Elf.ph (b : ByteArray) (ty flags off addr filesz memsz align : UInt64) : ByteArray :=
  Enc.u64 (Enc.u64 (Enc.u64 (Enc.u64 (Enc.u64 (Enc.u64 (Enc.u32 (Enc.u32 b ty) flags) off) addr) addr) filesz) memsz) align

/-- ELF64 executable: headers, text (RX), data (RW), bss (RW). -/
def Elf.image (code data : ByteArray) (nglobals : Nat) : ByteArray := Id.run do   -- C: gen.c 1931-1960
  let bssSize := 0x2000 + 16 * nglobals.toUInt64
  let textSz := 0x1000 + code.size.toUInt64
  let dataOff := (textSz + 0xfff) &&& 0xFFFFFFFFFFFFF000
  let mut o := unhex "7f454c46020101000000000000000000".toUTF8
  o := Enc.u32 (Elf.u16 (Elf.u16 o 2) 62) 1   -- ET_EXEC, x86-64
  o := Enc.u32 (Enc.u64 (Enc.u64 (Enc.u64 o 0x401000) 64) 0) 0   -- entry, phoff, shoff, flags
  o := Elf.u16 (Elf.u16 (Elf.u16 (Elf.u16 (Elf.u16 (Elf.u16 o 64) 56) 4) 64) 0) 0
  o := Elf.ph o 1 5 0 0x400000 textSz textSz 0x1000
  o := Elf.ph o 1 6 dataOff Gen.dataBase data.size.toUInt64 data.size.toUInt64 0x1000
  o := Elf.ph o 1 6 0 Gen.bssBase 0 bssSize 0x1000
  o := Elf.ph o 0x6474e551 6 0 0 0 0 16   -- GNU_STACK
  while o.size < 0x1000 do
    o := o.push 0
  o := o ++ code
  while o.size < dataOff.toNat do
    o := o.push 0
  return o ++ data

/-- The map: one line per function emitted, in work order, then the constants, then the end. -/
def Elf.map (g : Gen) (p : Prog) (emitted : ByteArray) : ByteArray := Id.run do   -- C: gen.c 1915-1923
  let base : UInt64 := 0x401000
  let mut m := ByteArray.empty
  for i in [0:p.work.size] do
    if emitted[i]! != 0 then
      let f := p.work[i]!
      m := (Bytes.hex m (base + (g.labelPos[g.fnLabel[f]! - 1]! - 1).toUInt64)).push 32 ++ p.name p.funcs[f]!.name
      m := m.push 10
  for i in [0:p.gwork.size] do
    let l := g.globalLabel[p.globals[p.gwork[i]!]!.index]!
    m := Bytes.dec (Bytes.hex m (base + (g.labelPos[l - 1]! - 1).toUInt64) ++ " (constant ".toUTF8) i
    m := m ++ ")\n".toUTF8
  return Bytes.hex m (base + g.code.size.toUInt64) ++ " (end)\n".toUTF8

/-- A function marked @[inline] is emitted on its own only if a call to it remains somewhere. -/
def Elf.isInline (p : Prog) (f : Nat) : Bool :=
  let n := p.funcs[f]!.node
  n != 0 && p.nodes[n]!.flag / 4 % 2 == 1

def Gen.program (p : Prog) (lv : LiveOut) (pr : ProveOut) (o : Options) (mainFn : Nat) : IO (ByteArray × ByteArray) := do   -- C: gen.c 1872-1961
  let mut g := Gen.init p lv pr o
  for gl in p.gwork do   -- the labels of the constants' initialisers
    let (q, l) := g.newLabel
    let ls := q.globalLabel
    g := { q with globalLabel := Array.empty }
    g := { g with globalLabel := ls.set! p.globals[gl]!.index l }
  -- the entry point: the initial stack pointer (argc, argv, envp) for the runtime, main, exit_group
  g := (g.movRI R.rcx Gen.bssBase).movMR R.rcx 0 R.rsp
  let (q, ml) := g.fnLabelOf mainFn
  g := q.call ml
  g := if p.tys[p.tyStrip p.funcs[mainFn]!.ret]!.kind == TK.unit then g.movRI R.rdi 0 else g.movRR R.rdi R.rax
  g := ((g.movRI R.rax 231).b1 0x0F).b1 0x05
  let mut emitted := ByteArray.empty
  for _ in [0:p.work.size] do
    emitted := emitted.push 0
  --T let mut serial := 0
  for i in [0:p.work.size] do
    let f := p.work[i]!
    if !Elf.isInline p f then
      emitted := emitted.set! i 1
      let fn := p.funcs[f]!
      let (q, l) := g.fnLabelOf f
      g ← (q.place l).body p fn.body fn.vars lv.fnMoved[f]! fn.ptypes.size 0
      --T if (← Dbg.on "regs".toUTF8) then Dbg.out (g.regsText serial)
      --T serial := serial + 1
  for gl in p.gwork do
    let x := p.globals[gl]!
    let l := g.globalLabel[x.index]!
    g ← (g.place l).body p x.init x.vars lv.glMoved[gl]! 0 gl
    --T if (← Dbg.on "regs".toUTF8) then Dbg.out (g.regsText serial)
    --T serial := serial + 1
  let mut again := true
  while again do
    again := false
    for i in [0:p.work.size] do
      let f := p.work[i]!
      let l := g.fnLabel[f]!
      if emitted[i]! == 0 && l != 0 then
        emitted := emitted.set! i 1
        again := true
        let fn := p.funcs[f]!
        g ← (g.place l).body p fn.body fn.vars lv.fnMoved[f]! fn.ptypes.size 0
        --T if (← Dbg.on "regs".toUTF8) then Dbg.out (g.regsText serial)
        --T serial := serial + 1
  let mut k := 0
  while k < g.dropQueue.size do   -- the queue grows while it is walked
    let t := g.dropQueue[k]!
    g ← g.drop p t
    k := k + 1
  let map := if o.hasMap then Elf.map g p emitted else ByteArray.empty
  let (q, c0) := g.takeCode
  g := q
  let mut c := c0
  for i in [0:g.fixAt.size] do
    let l := g.fixLabel[i]!
    let target := g.labelPos[l - 1]!
    if target == 0 then
      fatal (Bytes.dec "internal: unresolved label ".toUTF8 l)
    c := Enc.put32 c g.fixAt[i]! ((target - 1).toUInt64 - (g.fixAt[i]! + 4).toUInt64)
  return (Elf.image c g.data p.nglobals, map)

end Leanc
