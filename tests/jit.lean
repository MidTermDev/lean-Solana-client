import Solana.Sbpf
import Encoding.Hex

/-! Programs as machine code (`Solana.Jit`) against the interpreter.

Compiled by leanc, a program is translated into x86-64 code a run at a
time, as it first reaches each part, and run that way; under the official toolchain nothing is, and the
interpreter does everything. So the expected output of this test, which
the official toolchain wrote, is what the interpreter makes of 1,500 random
programs, and leanc's output is what the machine code makes of them: equal
files mean the two agree. (Each program is also run both ways here, and
compared.)

The programs are random but not shapeless: arithmetic of every kind and
width, loads and stores in the frame, the heap, the account's data, the
program's own file and nowhere at all, jumps forward and (rarely) back,
calls into the middle of things, returns, and now and then an instruction
that does not exist. They end by writing their registers and some memory
into an account, so that what a program computed is seen, not only whether
it finished. -/

def wrap (code : ByteArray) : ByteArray := Id.run do
  let names := Hex.decode "002e74657874002e736873747274616200"   -- "", ".text", ".shstrtab"
  let table := 64 + code.size + 24
  let mut f := Sbpf.zeros ByteArray.empty (table + 192)
  f := (Hex.decode "7f454c46020101").copySlice 0 f 0 7
  f := Sbpf.storeAt f 16 2 3
  f := Sbpf.storeAt f 18 2 247
  f := Sbpf.storeAt f 24 8 64
  f := Sbpf.storeAt f 40 8 table.toUInt64
  f := Sbpf.storeAt f 60 2 3
  f := Sbpf.storeAt f 62 2 2
  f := code.copySlice 0 f 64 code.size
  f := names.copySlice 0 f (64 + code.size) names.size
  f := Sbpf.storeAt f (table + 64) 4 1
  f := Sbpf.storeAt f (table + 64 + 16) 8 64
  f := Sbpf.storeAt f (table + 64 + 24) 8 64
  f := Sbpf.storeAt f (table + 64 + 32) 8 code.size.toUInt64
  f := Sbpf.storeAt f (table + 128) 4 7
  f := Sbpf.storeAt f (table + 128 + 24) 8 (64 + code.size).toUInt64
  f := Sbpf.storeAt f (table + 128 + 32) 8 names.size.toUInt64
  return f

/-- One instruction: opcode, registers, 16-bit offset, 32-bit constant. -/
def ins (b : ByteArray) (opc dst src off imm : UInt64) : ByteArray :=
  Fast.push32 (Fast.push16 ((b.push opc.toUInt8).push ((src <<< 4) ||| dst).toUInt8) off) imm

/-- A 64-bit constant into a register: two slots. -/
def wideConstant (b : ByteArray) (dst v : UInt64) : ByteArray :=
  ins (ins b 0x18 dst 0 0 v) 0 0 0 0 (v >>> 32)

def step (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def aluOps : Array UInt64 := #[0x00, 0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80, 0x90, 0xa0, 0xb0, 0xc0, 0xd0, 0x00, 0xb0]
def jumpOps : Array UInt64 := #[0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0xa0, 0xb0, 0xc0, 0xd0]
def constants : Array UInt64 := #[0, 1, 2, 7, 31, 32, 63, 64, 0xFFFFFFFF, 0x80000000, 0x7FFFFFFF, 0xFFFF, 1000, 0xFFFFFFF8, 3, 0xDEADBEEF]
def strange : Array UInt64 := #[0x06, 0xe7, 0x8c, 0x0d, 0xd7, 0x9d, 0x00, 0x61]

/-- Where the account's data, the heap and the program's code are. -/
def dataAddress : UInt64 := Sbpf.inputStart + 96
def heapAddress : UInt64 := 0x300000000
def codeAddress : UInt64 := Sbpf.programStart + 64

/-- A program of about `n` random instructions, from `seed`. r8 and r9 point at the heap and at the
account's data and are never changed, r7 points somewhere that can usually be read, r0-r6 are fair game. -/
def randomProgram (seed : UInt64) (n : Nat) : ByteArray := Id.run do
  let mut s := step (seed + 1)
  let mut b := ByteArray.emptyWithCapacity 4096
  b := wideConstant b 9 dataAddress
  b := wideConstant b 8 heapAddress
  for g in [3:7] do
    s := step s
    b := wideConstant b g.toUInt64 (s ^^^ (s >>> 29))
  b := ins b 0xbf 7 9 0 0
  for _ in [0:n] do
    s := step s
    let r := s >>> 11
    let choice := r % 100
    let dst := (r >>> 8) % 7
    let src := (r >>> 12) % 11
    let named := (r >>> 16) &&& 1
    let imm := if (r >>> 17) &&& 1 == 0 then constants[((r >>> 18) % 16).toNat]! else (s >>> 7) &&& 0xFFFFFFFF
    let pick := r >>> 24
    if choice < 40 then
      let op := aluOps[(pick % 16).toNat]!
      if op == 0xd0 then
        b := ins b ((named <<< 3) ||| 0xd4) dst 0 0 (if pick % 9 == 0 then 7 else if (pick >>> 4) % 3 == 0 then 16 else if (pick >>> 4) % 3 == 1 then 32 else 64)
      else
        b := ins b (op ||| (named <<< 3) ||| (if (pick >>> 4) &&& 1 == 0 then 7 else 4)) dst src 0 imm
    else if choice < 62 then
      let cls := 1 + pick % 3
      let width := ((pick >>> 2) % 4) <<< 3
      let wherever := (pick >>> 4) % 16
      -- r7 is a pointer that moves about (see below); once in a long while, the base is any register at all
      let base : UInt64 := if wherever < 6 then 10 else if wherever < 10 then 9 else if wherever < 12 then 8
        else if wherever < 15 || (pick >>> 20) % 6 != 0 then 7 else (pick >>> 8) % 10
      let far := pick >>> 8
      let off : UInt64 := if base == 10 then 0 - 8 * (1 + far % 70) else if base == 7 then far % 64 else far % 1500
      if cls == 1 then
        b := ins b (0x61 ||| width) dst base off 0
      else if cls == 2 then
        b := ins b (0x62 ||| width) base 0 off imm
      else
        b := ins b (0x63 ||| width) base src off 0
    else if choice < 80 then
      let op := jumpOps[(pick % 11).toNat]!
      let far := pick >>> 9
      let off : UInt64 := if (pick >>> 4) % 24 == 0 then 0 - (1 + far % 6) else far % 7
      b := ins b (op ||| (named <<< 3) ||| 5) (if (pick >>> 12) % 40 == 0 then 10 else dst) src off imm
    else if choice < 83 then
      b := wideConstant b dst (s ^^^ (s <<< 13))
    else if choice < 86 then
      b := ins b 0xb7 dst 0 0 imm
    else if choice < 89 then
      b := ins b 0x05 0 0 (pick % 6) 0
    else if choice < 92 then
      let far := pick >>> 3
      b := ins b 0x85 0 0 0 (if pick % 5 == 0 then 0 - (1 + far % 9) else far % 12)
    else if choice < 93 then
      b := ins b 0x95 0 0 0 0
    else if choice < 95 then
      -- a call through a register: nearly always to an instruction that exists
      if pick % 8 != 0 then
        let slot := (pick >>> 4) % (n.toUInt64 + 20)
        b := wideConstant b dst (codeAddress + 8 * slot)
      b := ins b 0x8d 0 0 0 dst
    else if choice < 96 then
      if pick % 6 == 0 then
        b := ins b strange[((pick >>> 2) % 8).toNat]! dst src 0 imm
      else
        b := ins b 0xbf dst (if pick % 2 == 0 then 10 else 9) 0 0
    else
      -- r7: at the frame, the heap, the data or the program's own code, then a little further on
      let some := pick >>> 2
      let region : UInt64 := if some % 16 == 0 then 3 else some % 3
      let far := pick >>> 6
      b := if region == 0 then ins (ins b 0xbf 7 10 0 0) 0x07 7 0 0 (0 - 8 * (8 + far % 400))
        else if region == 3 then wideConstant b 7 (codeAddress + far % 600)
        else ins (ins b 0xbf 7 (if region == 1 then 8 else 9) 0 0) 0x07 7 0 0 (far % 1200)
  -- the registers and a little of the frame and the heap, into the account
  for g in [0:8] do
    b := ins b 0x7b 9 g.toUInt64 (1600 + 8 * g.toUInt64) 0
  for i in [0:6] do
    b := ins b 0x79 0 10 (0 - 8 * (1 + 9 * i.toUInt64)) 0
    b := ins b 0x7b 9 0 (1700 + 8 * i.toUInt64) 0
  for i in [0:4] do
    b := ins b 0x79 0 8 (64 * i.toUInt64) 0
    b := ins b 0x7b 9 0 (1800 + 8 * i.toUInt64) 0
  b := ins b 0xb7 0 0 0 0
  return ins b 0x95 0 0 0 0

/-- The same in sBPF v2's encodings (the file says v2): its loads and stores, products and quotients, a
constant's upper half, sign-extending 32-bit moves, and functions that move the stack pointer themselves. -/
def wrapV2 (code : ByteArray) : ByteArray := Sbpf.storeAt (wrap code) 48 4 2

def wideV2 (b : ByteArray) (dst v : UInt64) : ByteArray :=
  ins (ins b 0xb4 dst 0 0 (v &&& 0xFFFFFFFF)) 0xf7 dst 0 0 (v >>> 32)

def aluV2 : Array UInt64 := #[0x00, 0x10, 0x40, 0x50, 0x60, 0x70, 0xa0, 0xb0, 0xc0, 0xd0, 0x00, 0x10, 0xb0, 0x40, 0x60, 0x70]
def pqrV2 : Array UInt64 := #[0x80, 0x20, 0xa0, 0x40, 0x60, 0xc0, 0xe0, 0x80]
def sizesV2 : Array UInt64 := #[0x20, 0x30, 0x80, 0x90]
def strangeV2 : Array UInt64 := #[0xd4, 0x18, 0x61, 0x24, 0x7b, 0x26, 0x37, 0xe7]

def randomProgramV2 (seed : UInt64) (n : Nat) : ByteArray := Id.run do
  let mut s := step (seed + 7)
  let mut b := ByteArray.emptyWithCapacity 4096
  b := wideV2 b 9 dataAddress
  b := wideV2 b 8 heapAddress
  for g in [3:7] do
    s := step s
    b := wideV2 b g.toUInt64 (s ^^^ (s >>> 29))
  b := ins b 0xbf 7 9 0 0
  -- (how far r10 has been moved down, to keep it inside the stack)
  let mut down : UInt64 := 0
  for _ in [0:n] do
    s := step s
    let r := s >>> 11
    let choice := r % 100
    let dst := (r >>> 8) % 7
    let src := (r >>> 12) % 11
    let named := (r >>> 16) &&& 1
    let imm := if (r >>> 17) &&& 1 == 0 then constants[((r >>> 18) % 16).toNat]! else (s >>> 7) &&& 0xFFFFFFFF
    let pick := r >>> 24
    if choice < 30 then
      let op := aluV2[(pick % 16).toNat]!
      if op == 0xd0 then
        b := ins b 0xdc dst 0 0 (if pick % 9 == 0 then 7 else if (pick >>> 4) % 3 == 0 then 16 else if (pick >>> 4) % 3 == 1 then 32 else 64)
      else
        b := ins b (op ||| (named <<< 3) ||| (if (pick >>> 4) &&& 1 == 0 then 7 else 4)) dst src 0 imm
    else if choice < 40 then
      let kind := pqrV2[(pick % 8).toNat]!
      let wide : UInt64 := if (pick >>> 3) &&& 3 != 0 then 0x10 else 0
      b := ins b (kind ||| wide ||| (named <<< 3) ||| 6) dst (if named == 1 && src == 10 then 3 else src) 0 imm
    else if choice < 60 then
      let kind := pick % 3
      let size := sizesV2[((pick >>> 2) % 4).toNat]!
      let wherever := (pick >>> 4) % 16
      let base : UInt64 := if wherever < 6 then 10 else if wherever < 10 then 9 else if wherever < 12 then 8
        else if wherever < 15 || (pick >>> 20) % 6 != 0 then 7 else (pick >>> 8) % 10
      let far := pick >>> 8
      let off : UInt64 := if base == 10 then 0 - 8 * (1 + far % 70) else if base == 7 then far % 64 else far % 1500
      if kind == 0 then
        b := ins b (size ||| 0x0c) dst base off 0
      else if kind == 1 then
        b := ins b (size ||| 0x07) base 0 off imm
      else
        b := ins b (size ||| 0x0f) base (if src == 10 then 2 else src) off 0
    else if choice < 76 then
      let op := jumpOps[(pick % 11).toNat]!
      let far := pick >>> 9
      let off : UInt64 := if (pick >>> 4) % 24 == 0 then 0 - (1 + far % 6) else far % 7
      b := ins b (op ||| (named <<< 3) ||| 5) (if (pick >>> 12) % 40 == 0 then 10 else dst) src off imm
    else if choice < 79 then
      b := wideV2 b dst (s ^^^ (s <<< 13))
    else if choice < 82 then
      b := ins b 0xb7 dst 0 0 imm
    else if choice < 85 then
      b := ins b 0x05 0 0 (pick % 6) 0
    else if choice < 88 then
      let far := pick >>> 3
      b := ins b 0x85 0 0 0 (if pick % 5 == 0 then 0 - (1 + far % 9) else far % 12)
    else if choice < 89 then
      b := ins b 0x95 0 0 0 0
    else if choice < 91 then
      if pick % 8 != 0 then
        let slot := (pick >>> 4) % (n.toUInt64 + 20)
        b := wideV2 b dst (codeAddress + 8 * slot)
      b := ins b 0x8d 0 dst 0 0
    else if choice < 94 then
      -- the stack pointer moves down a little, or back up
      if down >= 512 || (pick % 3 == 0 && down != 0) then
        b := ins b 0x07 10 0 0 down
        down := 0
      else
        b := ins b 0x07 10 0 0 (0 - 64)
        down := down + 64
    else if choice < 95 then
      if pick % 4 == 0 then
        b := ins b strangeV2[((pick >>> 2) % 8).toNat]! dst src 0 imm
      else
        b := ins b 0xbc dst (if pick % 2 == 0 then 10 else 9) 0 0
    else
      let some := pick >>> 2
      let region : UInt64 := if some % 16 == 0 then 3 else some % 3
      let far := pick >>> 6
      b := if region == 0 then ins (ins b 0xbf 7 10 0 0) 0x07 7 0 0 (0 - 8 * (8 + far % 400))
        else if region == 3 then wideV2 b 7 (codeAddress + far % 600)
        else ins (ins b 0xbf 7 (if region == 1 then 8 else 9) 0 0) 0x07 7 0 0 (far % 1200)
  for g in [0:8] do
    b := ins b 0x9f 9 g.toUInt64 (1600 + 8 * g.toUInt64) 0
  for i in [0:6] do
    b := ins b 0x9c 0 10 (0 - 8 * (1 + 9 * i.toUInt64)) 0
    b := ins b 0x9f 9 0 (1700 + 8 * i.toUInt64) 0
  for i in [0:4] do
    b := ins b 0x9c 0 8 (64 * i.toUInt64) 0
    b := ins b 0x9f 9 0 (1800 + 8 * i.toUInt64) 0
  b := ins b 0xb7 0 0 0 0
  return ins b 0x95 0 0 0 0

/-- Programs that copy, fill and compare memory by system call, at addresses and lengths that are often
fine and sometimes not (past a region's end, overlapping, nowhere, nothing at all): the calls are marked as
such by hand, as a program's file would name them. -/
def memLengths : Array UInt64 := #[0, 1, 3, 8, 16, 33, 250, 300, 999, 1200, 2048, 2600, 5000, 64, 7, 100]

def memRoom (s len size : UInt64) : UInt64 := if len < size then (s >>> 8) % (size - len) else 0

def memPointer (s len : UInt64) : UInt64 :=
  let k := s % 16
  if k < 4 then dataAddress + memRoom s len 2048
  else if k < 8 then heapAddress + memRoom s len 32768
  else if k < 11 then Sbpf.stackStart + (4096 : UInt64) - len - (8 : UInt64) * ((s >>> 8) % 100)
  else if k < 13 then codeAddress + memRoom s len 400
  else if k == 13 then dataAddress + (2040 : UInt64) + (s >>> 8) % 20
  else if k == 14 then (s >>> 3)
  else Sbpf.inputStart + (s >>> 8) % 120

def randomMemProgram (seed : UInt64) (n : Nat) : ByteArray × Array UInt64 := Id.run do
  let mut s := step (seed + 99)
  let mut b := ByteArray.emptyWithCapacity 4096
  let mut marks : Array UInt64 := Array.emptyWithCapacity 64
  b := wideConstant b 9 dataAddress
  for _ in [0:n] do
    s := step s
    let r := s >>> 11
    s := step s
    let len := if (s >>> 40) % 6 == 0 then memLengths[(s % 16).toNat]! else (s >>> 20) % 300
    b := wideConstant b 3 len
    for g in [1:5] do
      if g != 3 then
        s := step s
        b := wideConstant b g.toUInt64 (memPointer s (if g == 4 then 4 else len))
    if r % 5 == 0 then
      -- (now and then a copy within one place, which may overlap)
      b := ins b 0xbf 2 1 0 0
      b := ins b 0x07 2 0 0 ((r >>> 4) % 40)
    marks := marks.push ((b.size / 8).toUInt64 + 1)
    b := ins b 0x85 0 0 0 0
    marks := marks.push ((4 : UInt64) + (r >>> 8) % 4)
    b := ins b 0x79 5 9 ((8 : UInt64) * ((r >>> 12) % 200)) 0
    b := ins b 0x7b 9 0 ((1600 : UInt64) + (8 : UInt64) * ((r >>> 20) % 50)) 0
  for g in [0:6] do
    b := ins b 0x7b 9 g.toUInt64 (1900 + 8 * g.toUInt64) 0
  b := ins b 0xb7 0 0 0 0
  return (ins b 0x95 0 0 0 0, marks)

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

def le64 (v : UInt64) : ByteArray := Wire.putU64 (ByteArray.emptyWithCapacity 8) v

/-- A cheap checksum (the test runs interpreted too, where SHA-256 of every result would take minutes). -/
def mix (h0 : UInt64) (b : ByteArray) : UInt64 := Id.run do
  let mut h := h0
  for i in [0:(b.size + 7) / 8] do
    h := (h ^^^ Wire.u64 b (8 * i)) * 0x100000001b3
    h := h ^^^ (h >>> 29)
  return h

def main : IO Unit := do
  let programId := key "program"
  let clock : Sbpf.Clock := ⟨1, 0, 0, 0, 0⟩
  let metas : Array Sbpf.Meta := #[⟨0, false, true⟩]
  let mut initial := ByteArray.emptyWithCapacity 2048
  for i in [0:256] do
    initial := initial ++ le64 (step i.toUInt64)
  let accounts : Array Sbpf.Account := #[⟨key "account", programId, 1000000, initial, false⟩]
  let mut digest : UInt64 := 0xcbf29ce484222325
  let mut succeeded := 0
  let mut overBudget := 0
  let mut differ := 0
  let mut translatedAsExpected := true
  for k in [0:1500] do
    let program := Sbpf.load (wrap (randomProgram k.toUInt64 (20 + k % 60)))
    if (program.native != 0) != (Fast.compiled && Fast.anyShift) then
      translatedAsExpected := false
    -- three budgets: one that ends most programs early, in the middle of anything
    let budget : UInt64 := if k % 3 == 0 then 700 else if k % 3 == 1 then 150 else 37 + (k.toUInt64 % 50)
    let m := (Sbpf.Machine.create clock budget).add programId program
    let st := Sbpf.process m accounts programId metas ByteArray.empty
    -- (under the official toolchain the first run was the interpreter's already)
    let reference := if Fast.compiled then Sbpf.process { m with interpret := true } accounts programId metas ByteArray.empty else st
    let outcome := Sbpf.outcome st
    if outcome != Sbpf.outcome reference || st.units != reference.units || st.accounts[0]!.data != reference.accounts[0]!.data then
      differ := differ + 1
      IO.println s!"program {k}: machine code says {outcome} after {st.units} units, the interpreter {Sbpf.outcome reference} after {reference.units}"
    if st.status == Sbpf.finished then
      succeeded := succeeded + 1
    if st.status == Sbpf.budgetExceeded then
      overBudget := overBudget + 1
    let data := mix 0 st.accounts[0]!.data
    digest := mix (mix digest outcome.toUTF8) (le64 st.units ++ le64 data)
    if k < 60 then
      IO.println s!"program {k}: {outcome}, {st.units} units, data {data}"
  IO.println s!"1500 programs: {succeeded} finished, {overBudget} ran out of budget, the rest failed otherwise"
  IO.println s!"all outcomes, units and data together: {digest}"
  IO.println s!"machine code and interpreter differ on {differ}"
  IO.println s!"translated exactly where it should be: {translatedAsExpected}"
  -- the same for sBPF v2
  let mut digest2 : UInt64 := 0xcbf29ce484222325
  let mut succeeded2 := 0
  let mut differ2 := 0
  let mut translated2 := true
  for k in [0:1500] do
    let program := Sbpf.load (wrapV2 (randomProgramV2 k.toUInt64 (20 + k % 60)))
    if program.version != 2 || (program.native != 0) != (Fast.compiled && Fast.anyShift) then
      translated2 := false
    let budget : UInt64 := if k % 3 == 0 then 700 else if k % 3 == 1 then 150 else 37 + (k.toUInt64 % 50)
    let m := (Sbpf.Machine.create clock budget).add programId program
    let st := Sbpf.process m accounts programId metas ByteArray.empty
    let reference := if Fast.compiled then Sbpf.process { m with interpret := true } accounts programId metas ByteArray.empty else st
    let outcome := Sbpf.outcome st
    if outcome != Sbpf.outcome reference || st.units != reference.units || st.accounts[0]!.data != reference.accounts[0]!.data then
      differ2 := differ2 + 1
      IO.println s!"v2 program {k}: machine code says {outcome} after {st.units} units, the interpreter {Sbpf.outcome reference} after {reference.units}"
    if st.status == Sbpf.finished then
      succeeded2 := succeeded2 + 1
    digest2 := mix (mix digest2 outcome.toUTF8) (le64 st.units ++ le64 (mix 0 st.accounts[0]!.data))
  IO.println s!"1500 v2 programs: {succeeded2} finished; all outcomes, units and data together: {digest2}"
  IO.println s!"v2: machine code and interpreter differ on {differ2}; translated where it should be: {translated2}"
  -- and the system calls on memory
  let mut digest3 : UInt64 := 0xcbf29ce484222325
  let mut succeeded3 := 0
  let mut differ3 := 0
  for k in [0:1500] do
    let (code, marks) := randomMemProgram k.toUInt64 (3 + k % 12)
    let parsed := Sbpf.parse (wrap code)
    let mut syscalls := parsed.syscalls
    for hm : m in [0:marks.size / 2] do
      have : m < marks.size / 2 := hm.upper
      let pc := (marks[2 * m]'(by omega)).toNat - 1
      if h : pc < syscalls.size then
        syscalls := syscalls.set pc (marks[2 * m + 1]'(by omega)) h
    let program := ({ parsed with syscalls := syscalls } : Sbpf.Program).translated
    let budget : UInt64 := if k % 4 != 3 then 4000 else 60 + (k.toUInt64 % 200)
    let m := (Sbpf.Machine.create clock budget).add programId program
    let st := Sbpf.process m accounts programId metas ByteArray.empty
    let reference := if Fast.compiled then Sbpf.process { m with interpret := true } accounts programId metas ByteArray.empty else st
    let outcome := Sbpf.outcome st
    if outcome != Sbpf.outcome reference || st.units != reference.units || st.accounts[0]!.data != reference.accounts[0]!.data then
      differ3 := differ3 + 1
      IO.println s!"memory call program {k}: machine code says {outcome} after {st.units} units, the interpreter {Sbpf.outcome reference} after {reference.units}"
    if st.status == Sbpf.finished then
      succeeded3 := succeeded3 + 1
    digest3 := mix (mix digest3 outcome.toUTF8) (le64 st.units ++ le64 (mix 0 st.accounts[0]!.data))
  IO.println s!"1500 programs calling on memory: {succeeded3} finished; all outcomes, units and data together: {digest3}"
  IO.println s!"memory calls: machine code and interpreter differ on {differ3}"

  -- The translation itself is plain Lean, so both compilers must write the same bytes.
  let (head, dispatch, leave) := Jit.entry 2 1
  let (run, cold, _) := Jit.trace #[0x00000000000000b7, 0x0000000000000095] #[0, 0] #[0, 0] ByteArray.empty 2 0 0
    (Sbpf.programStart + 64) 0 (Jit.startOf 2) (Jit.coldOf 2) dispatch leave
  IO.println s!"mov r0, 0; exit: a way in of {head.size} bytes (dispatch at {dispatch}, out at {leave}); the run from 0: {Hex.encode run}, and apart: {Hex.encode cold}"
  let image ← IO.FS.readBinFile "tests/programs/counter.so"
  let p := Sbpf.parse image
  let (_, dispatch, leave) := Jit.entry p.count p.roRegion
  let starts := Jit.starts p.code p.syscalls p.calls p.count p.version.toUInt64
  let mut runs := ByteArray.empty
  for pc in [0:p.count] do
    let (run, cold, _) := Jit.trace p.code p.syscalls p.calls starts p.count pc p.version.toUInt64 p.textAddr 0
      (Jit.startOf p.count) (Jit.coldOf p.count) dispatch leave
    runs := runs ++ run ++ cold
  IO.println s!"counter.so: {p.count} instructions; a run from each: {runs.size} bytes, {Hex.encode (Sha256.hash runs)}"
