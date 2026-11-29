import Fast

/-!
# sBPF programs as the processor's own instructions

The interpreter (`Solana.Sbpf`) takes about sixty machine instructions to
carry out one instruction of a program: fetch it, find out what it is, find
its registers, do it, count it. This file translates a program once, when
it is loaded, into x86-64 code that does the same thing directly: an sBPF
register is a machine register, an addition is an `add`.

The interpreter stays the definition of what a program does, and the
translation leans on it. The translated code only does what is ordinary:
arithmetic, loads and stores inside the program's memory, jumps, and calls
and returns between the program's own functions. Whenever something else
comes up (a system call, the end of the program, an address outside the
memory, a division by zero, a budget about to run out, an instruction this
file does not translate) it stops and says at which instruction, and the
interpreter carries that instruction out as it always has, errors
included. Nothing has to be right twice.

Under the official Lean toolchain no code is ever run this way (see
`Fast.codeLoad`), so there the interpreter does everything; the tests
compare the two.

## What the translated code is given

The interpreter's registers are an array of 64-bit words, and the
translated code works on that same array, extended (`cpu` below):

    0-10    the registers r0 to r10
    11      the instruction to run next
    12      instructions counted so far
    13      the budget
    14      how many of the program's own calls are in progress
    15      scratch
    16-70   where each of the five 4 GiB regions of the address space is
    72-     the saved registers of each call in progress, six words each

and on the program's memory (stack, heap, input: one byte array) and its
file (the read-only region).

## Registers

    r0-r9   rbx rdi rsi rcx r8 r9 r10 r11 r12 r13
    r10     kept in `cpu`; r14 holds the machine address it stands for
    r15     instructions counted
    rbp     `cpu`
    rax rdx scratch

r10 is the frame pointer, which programs cannot write: it always points one
frame (4096 bytes) above the bottom of the current function's frame. A load
or store at `r10 − 8` therefore needs no check and is one `mov` relative to
r14. Every other access is checked against the tables in `cpu`.

## Counting

Instructions are counted a block at a time. A block is a run of
instructions entered only at its top; before running it the code adds its
length to the count and checks the budget. If the block cannot be finished
within the budget it is not started: the interpreter runs it, one
instruction at a time, to the exact point where the budget ends.
-/

namespace Sbpf

-- The virtual address space of a program.
def programStart : UInt64 := 0x100000000
def stackStart : UInt64 := 0x200000000
def inputStart : UInt64 := 0x400000000
def frameBytes : Nat := 4096
def maxDepth : Nat := 64
def stackBytes : Nat := 262144

-- (The low 32 or 16 bits as a signed number, without asking which sign: flipping the sign bit and taking
-- its weight away again leaves a positive number as it was and wraps a negative one round to the top.)
@[inline] def sext32 (x : UInt64) : UInt64 := ((x &&& 0xFFFFFFFF) ^^^ 0x80000000) - 0x80000000
@[inline] def sext16 (x : UInt64) : UInt64 := ((x &&& 0xFFFF) ^^^ 0x8000) - 0x8000

end Sbpf

namespace Jit

-- ------------------------------------------------------------ the layout of `cpu`

def cPc : Nat := 11
def cUnits : Nat := 12
def cBudget : Nat := 13
def cCalls : Nat := 14
def cTemp : Nat := 15
/-- For each region 0-4: the first offset inside it that is mapped. -/
def cLow : Nat := 16
/-- For each region: the machine address of that first offset (filled in by the code itself on entry). -/
def cBase : Nat := 21
/-- For each width (1, 2, 4, 8 bytes) and region: how many offsets from `cLow` on can be read at that width. -/
def cRead : Nat := 26
/-- The same for writing. -/
def cWrite : Nat := 46
/-- For each region: where its first mapped byte is inside the array that holds it. -/
def cOffset : Nat := 66
def cFrames : Nat := 72
/-- `cFrames + 6 * Sbpf.maxDepth` (written out: an array of this size is then seen to have it). -/
def cpuWords : Nat := 456

/-- Where the six words saved for call `n` in progress begin. (`n` is below `Sbpf.maxDepth`: the remainder
only makes that visible.) -/
@[inline] def frame (n : UInt64) : Nat := cFrames + 6 * (n % Sbpf.maxDepth.toUInt64).toNat

/-- A register named by a 4-bit field of an instruction is a word of `cpu`. -/
theorem mask_lt (x : UInt64) : (x &&& 15).toNat < cpuWords :=
  Nat.lt_of_le_of_lt (by rw [UInt64.toNat_and]; exact Nat.and_le_right) (by decide)

/-- The six words saved for a call are words of `cpu`, past the registers. -/
theorem frame_lt (n : UInt64) : 16 ≤ frame n ∧ frame n + 5 < cpuWords := by
  have : (n % Sbpf.maxDepth.toUInt64).toNat < 64 := by rw [UInt64.toNat_mod]; exact Nat.mod_lt _ (by decide)
  unfold frame cFrames cpuWords; omega

-- ------------------------------------------------------------ x86-64, as much of it as is needed

def rax : UInt64 := 0
def rdx : UInt64 := 2
def rbp : UInt64 := 5
def rsi : UInt64 := 6
def rdi : UInt64 := 7
def r14 : UInt64 := 14
def r15 : UInt64 := 15

/-- The machine register that holds sBPF register `g` (0-9). -/
def hostOf (g : UInt64) : UInt64 :=
  if g >= 4 then g + 4 else if g == 0 then 3 else if g == 1 then 7 else if g == 2 then 6 else 1

/-- What comes before the opcode: the operand-size prefix and REX. `w` is the width of the operation:
0 = 32 bits, 1 = 64, 2 = 16, 3 = 8 (which always takes a REX, so that registers 4-7 mean their low bytes). -/
def lead (b : ByteArray) (w reg index base : UInt64) : ByteArray :=
  let b := if w == 2 then b.push 0x66 else b
  let wide : UInt64 := if w == 1 then 0x48 else 0x40
  let rex := wide ||| ((reg >>> 3) <<< 2) ||| ((index >>> 3) <<< 1) ||| (base >>> 3)
  if rex != 0x40 || w == 3 then b.push rex.toUInt8 else b

/-- An opcode: one byte, or 0F and a byte if `op` is 0x100 or more. -/
def opcode (b : ByteArray) (op : UInt64) : ByteArray :=
  if op >= 0x100 then (b.push 0x0F).push (op &&& 0xFF).toUInt8 else b.push op.toUInt8

/-- `op reg, rm` on two registers. -/
def rr (b : ByteArray) (w op reg rm : UInt64) : ByteArray :=
  (opcode (lead b w reg 0 rm) op).push (((reg &&& 7) <<< 3) ||| (rm &&& 7) ||| 0xC0).toUInt8

/-- `op reg, [base + disp]`. -/
def rm (b : ByteArray) (w op reg base disp : UInt64) : ByteArray :=
  let b := opcode (lead b w reg 0 base) op
  let r := (reg &&& 7) <<< 3
  let low := base &&& 7
  let mode : UInt64 := if disp == 0 && low != 5 then 0 else if disp + 128 < 256 then 0x40 else 0x80
  let b := b.push (mode ||| r ||| low).toUInt8
  let b := if low == 4 then b.push 0x24 else b
  if mode == 0x40 then b.push disp.toUInt8 else if mode == 0x80 then Fast.push32 b disp else b

/-- `op reg, [base + index * 2^scale + disp]`, the displacement always four bytes. -/
def rx (b : ByteArray) (w op reg base index scale disp : UInt64) : ByteArray :=
  let b := opcode (lead b w reg index base) op
  let b := b.push (((reg &&& 7) <<< 3) ||| 0x84).toUInt8
  let b := b.push ((scale <<< 6) ||| ((index &&& 7) <<< 3) ||| (base &&& 7)).toUInt8
  Fast.push32 b disp

/-- Add (0), or (1), and (4), subtract (5), exclusive or (6), compare (7) a constant to a register. -/
def ri (b : ByteArray) (w ext reg imm : UInt64) : ByteArray :=
  if imm + 128 < 256 then (rr b w 0x83 ext reg).push imm.toUInt8
  else Fast.push32 (rr b w 0x81 ext reg) imm

/-- Loads a 64-bit constant in the shortest way. -/
def loadConstant (b : ByteArray) (reg value : UInt64) : ByteArray :=
  if value < 0x100000000 then
    Fast.push32 ((lead b 0 0 0 reg).push (0xB8 ||| (reg &&& 7)).toUInt8) value
  else if value >= 0xFFFFFFFF80000000 then
    Fast.push32 (rr b 1 0xC7 0 reg) value
  else
    Fast.push64 ((lead b 1 0 0 reg).push (0xB8 ||| (reg &&& 7)).toUInt8) value

/-- A shift by the count in any register (BMI2): 0 = left, 1 = right, 2 = right keeping the sign. -/
def shiftBy (b : ByteArray) (w which dst src count : UInt64) : ByteArray :=
  let pp : UInt64 := if which == 0 then 1 else if which == 1 then 3 else 2
  let b := b.push 0xC4
  let b := b.push ((((dst >>> 3) ^^^ 1) <<< 7) ||| (((src >>> 3) ^^^ 1) <<< 5) ||| 0x42).toUInt8
  let b := b.push ((w <<< 7) ||| ((count ^^^ 15) <<< 3) ||| pp).toUInt8
  (b.push 0xF7).push (((dst &&& 7) <<< 3) ||| (src &&& 7) ||| 0xC0).toUInt8

/-- A jump on condition `cc` whose target is not known yet; the four bytes to fill in are the last four. -/
def jumpIf (b : ByteArray) (cc : UInt64) : ByteArray :=
  Fast.push32 ((b.push 0x0F).push (0x80 ||| cc).toUInt8) 0

def jump (b : ByteArray) : ByteArray := Fast.push32 (b.push 0xE9) 0

/-- Writes the four bytes `v` at `at_`, in what is already emitted. -/
def patch (b : ByteArray) (at_ : Nat) (v : UInt64) : ByteArray :=
  if h : 4 ≤ b.size ∧ at_ ≤ b.size - 4 then Fast.put32 b at_ v else b

/-- Makes the jump whose last four bytes are at `site` go to `target`. -/
def aim (b : ByteArray) (site target : Nat) : ByteArray :=
  patch b site (target.toUInt64 - (site.toUInt64 + 4))

def jumpTo (b : ByteArray) (target : Nat) : ByteArray :=
  let b := jump b
  aim b (b.size - 4) target

/-- A word of `cpu`, as a displacement from rbp. -/
@[inline] def slot (i : Nat) : UInt64 := (8 * i).toUInt64

-- ------------------------------------------------------------ what can be translated

/-- No instruction writes r10. (The rule that makes a frame access checkable when the program is
translated rather than when it runs. Every program a validator accepts keeps it.) -/
def frameSafe (code : Array UInt64) : Bool := Id.run do
  for word in code do
    let cls := word &&& 7
    if (cls == 7 || cls == 4 || cls == 1 || word &&& 0xFF == 0x18) && (word >>> 8) &&& 15 == 10 then
      return false
  return true

/-- Where the call instruction `word` at `pc` goes, for a call that names its target. -/
def callTarget (word : UInt64) (pc : Nat) (call : UInt64) (v3 : Bool) : UInt64 :=
  if !v3 && call != 0 then call - 1 else Sbpf.sext32 (word >>> 32) + pc.toUInt64 + (1 : UInt64)

/-- How the instruction `word` at `pc` is handled: 0 = translated, 1 = translated, and the last of its
block (a jump, a call, a return), 2 = left to the interpreter. `syscall` and `call` are the program's
notes about a call instruction at `pc`. -/
def classOf (word : UInt64) (pc count : Nat) (syscall call : UInt64) (v3 : Bool) : UInt64 :=
  let opc := word &&& 0xFF
  let cls := opc &&& 7
  let op := opc &&& 0xF0
  let d := (word >>> 8) &&& 15
  let s := (word >>> 12) &&& 15
  let named := word &&& 8 != 0
  let imm32 := word >>> 32
  if cls == 7 || cls == 4 then
    if op == 0xd0 then (if cls == 4 && (imm32 == 16 || imm32 == 32 || imm32 == 64) then 0 else 2)
    else if op > 0xd0 then 2
    else if op == 0x30 || op == 0x90 then (if named then (if s == 10 then 2 else 0) else if imm32 == 0 then 2 else 0)
    else 0
  else if cls == 1 || cls == 2 || cls == 3 then
    if word &&& 0xe0 != 0x60 then 2 else if cls == 3 && s == 10 then 2 else 0
  else if cls == 5 then
    if opc == 0x05 || opc == 0x95 then 1
    else if opc == 0x8d then (if (if v3 then d else imm32 &&& 15) > 9 then 2 else 1)
    else if opc == 0x85 then
      if syscall != 0 || (v3 && s != 1) then 2
      else if callTarget word pc call v3 >= count.toUInt64 then 2
      else 1
    else if op == 0 || op == 0x80 || op == 0x90 || op > 0xd0 then 2
    else if d == 10 then 2
    else 1
  else if opc == 0x18 then (if pc + 1 < count then 0 else 2)
  else 2

/-- Where a jump instruction at `pc` goes when it is taken. -/
@[inline] def jumpTarget (word : UInt64) (pc : Nat) : UInt64 :=
  (pc + 1).toUInt64 + Sbpf.sext16 (word >>> 16)

/-- How each instruction is handled (`classOf`, and 3 for the second half of a two-slot constant). -/
def kinds (code syscalls calls : Array UInt64) (count : Nat) (v3 : Bool)
    (h : count ≤ code.size ∧ count ≤ syscalls.size ∧ count ≤ calls.size) : ByteArray := Id.run do
  let mut kind : Vector UInt8 (count + 1) := Vector.replicate (count + 1) 0
  let mut pc := 0
  repeat
    if hp : pc < count then
      let word := code[pc]'(by omega)
      let k := classOf word pc count (syscalls[pc]'(by omega)) (calls[pc]'(by omega)) v3
      kind := kind.set pc k.toUInt8
      if word &&& 0xFF == 0x18 && k == 0 then
        kind := kind.set (pc + 1) 3
        pc := pc + 2
      else
        pc := pc + 1
    else
      break
  return Fast.bytes kind

/-- Where the translation can be entered: each instruction that begins a block, unless it is one left
to the interpreter. -/
def blockStarts (kind : ByteArray) (code calls : Array UInt64) (count entry : Nat) (v3 : Bool)
    (h : count ≤ code.size ∧ count ≤ calls.size) : ByteArray := Id.run do
  let mut starts : Vector UInt8 (count + 1) := Vector.replicate (count + 1) 0
  starts := starts.set 0 1
  if he : entry < count then
    starts := starts.set entry 1
  -- (`kind` has an entry for each instruction)
  let n := min count kind.size
  for ha : at_ in [0:n] do
    have : at_ < n := ha.upper
    let k := kind[at_]'(by omega)
    if k == 1 || k == 2 then
      starts := starts.set (at_ + 1) 1
    if k == 1 then
      let word := code[at_]'(by omega)
      let opc := word &&& 0xFF
      if opc != 0x95 && opc != 0x8d then
        let target := if opc == 0x85 then callTarget word at_ (calls[at_]'(by omega)) v3 else jumpTarget word at_
        if ht : target.toNat < count then
          starts := starts.set target.toNat 1
  -- nothing begins in the second half of a constant, at an instruction the interpreter carries out, or
  -- past the last instruction
  for ha : at_ in [0:n] do
    have : at_ < n := ha.upper
    if kind[at_]'(by omega) >= 2 then
      starts := starts.set at_ 0
  return Fast.bytes (starts.set count 0)

/-- How many instructions the block that begins at `pc` runs. -/
def blockLength (kind starts : ByteArray) (count pc : Nat) (h : count ≤ kind.size ∧ count ≤ starts.size) : Nat := Id.run do
  let mut n := 0
  for hq : q in [pc:count] do
    have : q < count := hq.upper
    let k := kind[q]'(by omega)
    if k == 3 then
      continue
    if (q != pc && starts[q]'(by omega) != 0) || k == 2 then
      break
    n := n + 1
    if k == 1 then
      break
  return n

-- ------------------------------------------------------------ pieces of code

/-- Leaves in rax the machine address of the bytes at sBPF address `base + off` (`base` a register,
10 included), having checked that `2^width` of them can be read (or written). The two jumps taken when they
cannot are at `faultA` and `faultB` bytes before the end of what is emitted. -/
def address (b : ByteArray) (base off width : UInt64) (write : Bool) : ByteArray :=
  let b := if base == 10 then rm b 1 0x8B rax rbp (slot 10) else b
  let from_ := if base == 10 then rax else hostOf base
  let b := if off == 0 then (if base == 10 then b else rr b 1 0x89 from_ rax) else rm b 1 0x8D rax from_ off
  let b := rr b 1 0x89 rax rdx                                  -- mov rdx, rax
  let b := (rr b 1 0xC1 5 rdx).push 32                          -- shr rdx, 32: the region
  let b := (rr b 1 0x83 7 rdx).push 4                           -- cmp rdx, 4
  let b := jumpIf b 7
  let b := rr b 0 0x89 rax rax                                  -- mov eax, eax: the offset in the region
  let b := rx b 1 0x2B rax rbp rdx 3 (slot cLow)                -- sub rax, [low]
  let b := rx b 1 0x3B rax rbp rdx 3 (slot (if write then cWrite else cRead) + 40 * width)
  let b := jumpIf b 3
  rx b 1 0x03 rax rbp rdx 3 (slot cBase)                        -- add rax, [base]

def faultA : Nat := 36
def faultB : Nat := 12

/-- Notes a way out: the jump whose last four bytes are at `site` leaves for the interpreter at
instruction `pc`, with `uncounted` instructions of the block counted and not run. -/
def fault (faults : Array UInt64) (site pc : Nat) (uncounted : UInt64) : Array UInt64 :=
  ((faults.push site.toUInt64).push pc.toUInt64).push uncounted

/-- With the number of calls in progress in rax (and room for one more): saves r6-r9, the frame pointer
and the instruction to return to, and moves up one frame. -/
def pushFrame (b : ByteArray) (next : UInt64) : ByteArray := Id.run do
  let mut b := b
  b := (rr b 1 0xFF 0 rax)                                       -- inc rax
  b := rm b 1 0x89 rax rbp (slot cCalls)
  b := (((b.push 0x48).push 0x8D).push 0x14).push 0x40           -- lea rdx, [rax + rax*2]
  b := (rr b 1 0xC1 4 rdx).push 4                                -- shl rdx, 4: 48 bytes a frame
  let at_ := slot cFrames - 48
  for i in [0:4] do
    b := rx b 1 0x89 (hostOf (6 + i.toUInt64)) rbp rdx 0 (at_ + 8 * i.toUInt64)
  b := rm b 1 0x8B rax rbp (slot 10)
  b := rx b 1 0x89 rax rbp rdx 0 (at_ + 32)
  b := Fast.push32 (rx b 1 0xC7 0 rbp rdx 0 (at_ + 40)) next
  b := Fast.push32 (rr b 1 0x81 0 rax) Sbpf.frameBytes.toUInt64  -- add rax, 4096
  b := rm b 1 0x89 rax rbp (slot 10)
  b := Fast.push32 (rr b 1 0x81 0 r14) Sbpf.frameBytes.toUInt64
  return b

-- ------------------------------------------------------------ the translation

/-- Append one admitted ALU instruction. A guarded division records its rel32 field
at the same absolute offset used by the final fault-stub relocation pass. -/
def aluCode (b : ByteArray) (faults : Array UInt64) (pc : Nat) (uncounted : UInt64)
    (cls op d s : UInt64) (named : Bool) (imm32 : UInt64) : ByteArray × Array UInt64 := Id.run do
  let mut b := b
  let mut faults := faults
  let imm := Sbpf.sext32 imm32
  let w : UInt64 := if cls == 7 then 1 else 0
  let dh := hostOf d
  -- the second operand, if it is a register: r10 is fetched into rax
  if named && s == 10 then
    b := rm b 1 0x8B rax rbp (slot 10)
  let sh := if s == 10 then rax else hostOf s
  if op == 0x00 || op == 0x10 || op == 0x40 || op == 0x50 || op == 0xa0 then
    let ext : UInt64 := if op == 0x00 then 0 else if op == 0x10 then 5 else if op == 0x40 then 1 else if op == 0x50 then 4 else 6
    b := if named then rr b w (ext * 8 + 1) sh dh else ri b w ext dh imm
    if w == 0 && (op == 0x00 || op == 0x10) then
      b := rr b 1 0x63 dh dh                                -- the 32-bit sum, sign-extended
  else if op == 0x20 then
    b := if named then rr b w 0x1AF dh sh else Fast.push32 (rr b w 0x69 dh dh) imm
    if w == 0 then
      b := rr b 1 0x63 dh dh
  else if op == 0x30 || op == 0x90 then
    if named then
      b := rr b w 0x85 sh sh
      b := jumpIf b 4
      faults := fault faults (b.size - 4) pc uncounted
    else
      b := Fast.push32 (rm b w 0xC7 0 rbp (slot cTemp)) imm
    b := rr b w 0x89 dh rax
    b := rr b 0 0x31 rdx rdx
    b := if named then rr b w 0xF7 6 sh else rm b w 0xF7 6 rbp (slot cTemp)
    b := rr b w 0x89 (if op == 0x30 then rax else rdx) dh
  else if op == 0x60 || op == 0x70 || op == 0xc0 then
    let which : UInt64 := if op == 0x60 then 0 else if op == 0x70 then 1 else 2
    if named then
      b := shiftBy b w which dh dh sh
    else
      let n := imm &&& (if w == 1 then 63 else 31)
      if n == 0 then
        b := if w == 0 then rr b 0 0x89 dh dh else b
      else
        b := (rr b w 0xC1 (if which == 0 then 4 else if which == 1 then 5 else 7) dh).push n.toUInt8
  else if op == 0x80 then
    b := rr b w 0xF7 3 dh
  else if op == 0xb0 then
    if named then
      b := if s == 10 then rr b w 0x89 rax dh else rr b w 0x89 sh dh
    else
      b := loadConstant b dh (if w == 1 then imm else imm32)
  else
    -- byte order: the low 2, 4 or 8 bytes, reversed if `named`
    if imm32 == 16 then
      if named then
        b := (rr b 2 0xC1 0 dh).push 8                      -- rol r16, 8
      b := rr b 0 0x1B7 dh dh                               -- movzx r32, r16
    else if imm32 == 32 then
      b := if named then ((lead b 0 0 0 dh).push 0x0F).push (0xC8 ||| (dh &&& 7)).toUInt8 else rr b 0 0x89 dh dh
    else if named then
      b := ((lead b 1 0 0 dh).push 0x0F).push (0xC8 ||| (dh &&& 7)).toUInt8
  return (b, faults)

/-- Translates a program. Returns the machine code and, for each instruction, whether the code can be
entered there; or two empty arrays if this program is left to the interpreter altogether.

The code is entered at its first byte with rdi = `cpu`, rsi = the memory, rdx = the program's file, and
returns with `cpu[cPc]` naming the instruction the interpreter is to carry out next. -/
def compile (code syscalls calls : Array UInt64) (count entry : Nat) (v3 : Bool) (textAddr roRegion : UInt64)
    : ByteArray × ByteArray := Id.run do
  if count == 0 || count > 0x1000000 || code.size < count || syscalls.size < count || calls.size < count || !(frameSafe code) then
    return (ByteArray.empty, ByteArray.empty)
  -- (the same `count`, now seen to be within each array)
  let count := min count (min code.size (min syscalls.size calls.size))
  have hc : count ≤ code.size ∧ count ≤ syscalls.size ∧ count ≤ calls.size := by omega
  let kind := kinds code syscalls calls count v3 hc
  let starts := blockStarts kind code calls count entry v3 ⟨hc.1, hc.2.2⟩
  -- (and again: `kind` and `starts` have an entry for each instruction)
  let count := min count (min kind.size starts.size)
  have hk : count ≤ kind.size ∧ count ≤ starts.size := by omega
  let mut b := ByteArray.emptyWithCapacity (count * 24 + 4096)

  -- Entry: keep the caller's registers, find the regions, load the program's registers.
  b := (b.push 0x53).push 0x55
  for r in [12:16] do
    b := (b.push 0x41).push (0x50 + r - 8).toUInt8
  b := rr b 1 0x89 rdi rbp
  for r in [0:5] do
    b := rm b 1 0x8B rax rbp (slot (cOffset + r))
    b := rr b 1 0x01 (if r.toUInt64 == roRegion then rdx else rsi) rax
    b := rm b 1 0x89 rax rbp (slot (cBase + r))
  b := rm b 1 0x8B r14 rbp (slot 10)
  b := loadConstant b rax Sbpf.stackStart
  b := rr b 1 0x29 rax r14
  b := rm b 1 0x03 r14 rbp (slot (cBase + 2))
  for g in [0:10] do
    b := rm b 1 0x8B (hostOf g.toUInt64) rbp (slot g)
  b := rm b 1 0x8B r15 rbp (slot cUnits)
  b := rm b 1 0x8B rax rbp (slot cPc)
  -- Dispatch: go to the block that begins at the instruction in rax, or back to the interpreter if no
  -- block begins there.
  let dispatch := b.size
  b := rm b 1 0x89 rax rbp (slot cPc)
  b := Fast.push32 (((b.push 0x48).push 0x8D).push 0x15) 0      -- lea rdx, [rip + table]
  let tableSite := b.size - 4
  b := ((b.push 0x8B).push 0x04).push 0x82                      -- mov eax, [rdx + rax*4]
  b := rr b 0 0x85 rax rax
  b := jumpIf b 4
  let noBlock := b.size - 4
  b := rr b 1 0x01 rdx rax
  b := (b.push 0xFF).push 0xE0                                  -- jmp rax
  -- Leave: put the program's registers back in `cpu`.
  let leave := b.size
  b := aim b noBlock leave
  for g in [0:10] do
    b := rm b 1 0x89 (hostOf g.toUInt64) rbp (slot g)
  b := rm b 1 0x89 r15 rbp (slot cUnits)
  for r in [0:4] do
    b := (b.push 0x41).push (0x5F - r).toUInt8
  b := ((b.push 0x5D).push 0x5B).push 0xC3
  while b.size % 4 != 0 do
    b := b.push 0x90
  -- The table: for each instruction, how far past the table its block begins (0: none begins there).
  let table := b.size
  b := aim b tableSite table
  b := Fast.pushZeros b (4 * (count + 1))

  -- where the code for each instruction that begins a block is (jumps go there)
  let mut placed := Vector.replicate (count + 1) (0 : UInt64)
  -- jumps to fill in when everything is placed: (site, target instruction)
  let mut jumps : Array UInt64 := Array.emptyWithCapacity 1024
  -- ways out for an instruction that cannot be carried out here (see `fault`)
  let mut faults : Array UInt64 := Array.emptyWithCapacity 1024
  let mut uncounted : UInt64 := 0   -- instructions of the current block counted and not yet translated
  let mut open_ := false
  for hp : pc in [0:count] do
    have : pc < count := hp.upper
    have : pc < count + 1 := Nat.lt_succ_of_lt this
    let k := kind[pc]'(by omega)
    if k >= 2 then
      if k == 3 then
        continue
      -- the interpreter's: say which instruction and leave
      placed := placed.set pc b.size.toUInt64
      b := Fast.push32 (rm b 1 0xC7 0 rbp (slot cPc)) pc.toUInt64
      b := jumpTo b leave
      open_ := false
      continue
    if starts[pc]'(by omega) != 0 || !open_ then
      placed := placed.set pc b.size.toUInt64
      b := patch b (table + 4 * pc) (b.size - table).toUInt64
      uncounted := (blockLength kind starts count pc hk).toUInt64
      open_ := true
      b := ri b 1 0 r15 uncounted
      b := rm b 1 0x3B r15 rbp (slot cBudget)
      b := jumpIf b 7
      faults := fault faults (b.size - 4) pc uncounted
    let word := code[pc]'(by omega)
    let opc := word &&& 0xFF
    let cls := opc &&& 7
    let op := opc &&& 0xF0
    let d := (word >>> 8) &&& 15
    let s := (word >>> 12) &&& 15
    let named := word &&& 8 != 0
    let off := Sbpf.sext16 (word >>> 16)
    let imm32 := word >>> 32
    let imm := Sbpf.sext32 imm32
    if cls == 7 || cls == 4 then
      let (out, sites) := aluCode b faults pc uncounted cls op d s named imm32
      b := out
      faults := sites
    else if cls == 1 || cls == 2 || cls == 3 then
      let width := word &&& 0x18
      let size : UInt64 := if width == 0x00 then 4 else if width == 0x08 then 2 else if width == 0x10 then 1 else 8
      let log : UInt64 := if size == 1 then 0 else if size == 2 then 1 else if size == 4 then 2 else 3
      let base := if cls == 1 then s else d
      -- inside the current frame: no check needed
      let framed := base == 10 && off + 4096 <= 4096 - size
      let at_ := if framed then r14 else rax
      let disp := if framed then off else 0
      if !framed then
        b := address b base off log (cls != 1)
        faults := fault (fault faults (b.size - faultA) pc uncounted) (b.size - faultB) pc uncounted
      if cls == 1 then
        let dh := hostOf d
        b := if size == 8 then rm b 1 0x8B dh at_ disp else if size == 4 then rm b 0 0x8B dh at_ disp
          else if size == 2 then rm b 0 0x1B7 dh at_ disp else rm b 0 0x1B6 dh at_ disp
      else if cls == 3 then
        let sh := hostOf s
        b := if size == 8 then rm b 1 0x89 sh at_ disp else if size == 4 then rm b 0 0x89 sh at_ disp
          else if size == 2 then rm b 2 0x89 sh at_ disp else rm b 3 0x88 sh at_ disp
      else
        b := if size == 8 then Fast.push32 (rm b 1 0xC7 0 at_ disp) imm
          else if size == 4 then Fast.push32 (rm b 0 0xC7 0 at_ disp) imm
          else if size == 2 then Fast.push16 (rm b 2 0xC7 0 at_ disp) imm
          else (rm b 3 0xC6 0 at_ disp).push imm.toUInt8
    else if cls == 5 then
      if opc == 0x05 then
        let target := jumpTarget word pc
        b := jump b
        jumps := (jumps.push (b.size - 4).toUInt64).push target
      else if opc == 0x95 then
        -- return to the caller inside the program (the end of the program is the interpreter's)
        b := rm b 1 0x8B rax rbp (slot cCalls)
        b := rr b 1 0x85 rax rax
        b := jumpIf b 4
        faults := fault faults (b.size - 4) pc uncounted
        b := rr b 1 0xFF 1 rax                                  -- dec rax
        b := rm b 1 0x89 rax rbp (slot cCalls)
        b := (((b.push 0x48).push 0x8D).push 0x14).push 0x40    -- lea rdx, [rax + rax*2]
        b := (rr b 1 0xC1 4 rdx).push 4
        for i in [0:4] do
          b := rx b 1 0x8B (hostOf (6 + i.toUInt64)) rbp rdx 0 (slot cFrames + 8 * i.toUInt64)
        b := rx b 1 0x8B rax rbp rdx 0 (slot cFrames + 32)
        b := rm b 1 0x89 rax rbp (slot 10)
        b := Fast.push32 (rr b 1 0x81 5 r14) Sbpf.frameBytes.toUInt64
        b := rx b 1 0x8B rax rbp rdx 0 (slot cFrames + 40)
        b := jumpTo b dispatch
      else if opc == 0x85 || opc == 0x8d then
        if opc == 0x8d then
          -- through a register: the instruction it points at, which must exist
          b := rr b 1 0x89 (hostOf (if v3 then d else imm32 &&& 15)) rax
          b := loadConstant b rdx textAddr
          b := rr b 1 0x29 rdx rax
          b := (rr b 1 0xC1 5 rax).push 3
          b := Fast.push32 (rr b 1 0x81 7 rax) count.toUInt64
          b := jumpIf b 3
          faults := fault faults (b.size - 4) pc uncounted
          b := rm b 1 0x89 rax rbp (slot cTemp)
        b := rm b 1 0x8B rax rbp (slot cCalls)
        b := (rr b 1 0x83 7 rax).push (Sbpf.maxDepth - 1).toUInt8
        b := jumpIf b 3
        faults := fault faults (b.size - 4) pc uncounted
        b := pushFrame b (pc + 1).toUInt64
        if opc == 0x8d then
          b := rm b 1 0x8B rax rbp (slot cTemp)
          b := jumpTo b dispatch
        else
          let target := callTarget word pc (calls[pc]'(by omega)) v3
          b := jump b
          jumps := (jumps.push (b.size - 4).toUInt64).push target
      else
        -- a conditional jump
        let dh := hostOf d
        if named && s == 10 then
          b := rm b 1 0x8B rax rbp (slot 10)
        let sh := if s == 10 then rax else hostOf s
        if op == 0x40 then
          b := if named then rr b 1 0x85 sh dh else Fast.push32 (rr b 1 0xF7 0 dh) imm
        else
          b := if named then rr b 1 0x39 sh dh else ri b 1 7 dh imm
        -- x86's condition for each: equal 4, above 7, above or equal 3, not equal 5, greater 15, greater
        -- or equal 13, below 2, below or equal 6, less 12, less or equal 14
        let cc : UInt64 := if op == 0x10 then 4 else if op == 0x20 then 7 else if op == 0x30 then 3
          else if op == 0x40 || op == 0x50 then 5 else if op == 0x60 then 15 else if op == 0x70 then 13
          else if op == 0xa0 then 2 else if op == 0xb0 then 6 else if op == 0xc0 then 12 else 14
        let target := jumpTarget word pc
        b := jumpIf b cc
        jumps := (jumps.push (b.size - 4).toUInt64).push target
    else
      -- a 64-bit constant, in two slots (`classOf` saw that the second is there)
      b := loadConstant b (hostOf d) (imm32 ||| (((if h1 : pc + 1 < count then code[pc + 1]'(by omega) else 0) >>> 32) <<< 32))
    uncounted := uncounted - 1
    if k == 1 then
      open_ := false
  -- past the last instruction
  placed := placed.set count b.size.toUInt64 (by omega)
  b := Fast.push32 (rm b 1 0xC7 0 rbp (slot cPc)) count.toUInt64
  b := jumpTo b leave
  -- A jump goes to where its target begins a block. A target where none does (outside the program, or
  -- the second half of a constant) is the interpreter's: name it and leave.
  for hi : i in [0:jumps.size / 2] do
    have : i < jumps.size / 2 := hi.upper
    let site := (jumps[2 * i]'(by omega)).toNat
    let target := jumps[2 * i + 1]'(by omega)
    let place := if ht : target.toNat ≤ count then placed[target.toNat]'(by omega) else 0
    if place != 0 then
      b := aim b site place.toNat
    else
      b := aim b site b.size
      b := loadConstant b rax target
      b := rm b 1 0x89 rax rbp (slot cPc)
      b := jumpTo b leave
  -- The ways out: uncount what was not run, name the instruction, leave. (The two jumps of one memory
  -- access come one after the other and share theirs.)
  let mut at_ := 0
  for hi : i in [0:faults.size / 3] do
    have : i < faults.size / 3 := hi.upper
    let site := (faults[3 * i]'(by omega)).toNat
    let pc := faults[3 * i + 1]'(by omega)
    let unrun := faults[3 * i + 2]'(by omega)
    if i == 0 || pc != faults[3 * i - 2]'(by omega) || unrun != faults[3 * i - 1]'(by omega) then
      at_ := b.size
      b := ri b 1 5 r15 unrun
      b := Fast.push32 (rm b 1 0xC7 0 rbp (slot cPc)) pc
      b := jumpTo b leave
    b := aim b site at_
  return (b, starts)

/-- Says in `cpu` that of region `r` the `size` bytes from its first mapped offset can be read, and written
if `writable`: for each width, how many offsets an access of that width can begin at. -/
def reaches (cpu0 : Vector UInt64 cpuWords) (r size : Nat) (writable : Bool) (hr : r < 5) : Vector UInt64 cpuWords := Id.run do
  let mut cpu := cpu0
  for hw : width in [0:4] do
    have : width < 4 := hw.upper
    let bytes := if width == 0 then 1 else if width == 1 then 2 else if width == 2 then 4 else 8
    let reach := if size >= bytes then (size - bytes).toUInt64 + 1 else 0
    cpu := cpu.set (cRead + 5 * width + r) reach (by unfold cRead cpuWords; omega)
    cpu := cpu.set (cWrite + 5 * width + r) (if writable then reach else 0) (by unfold cWrite cpuWords; omega)
  return cpu

/-- Fills in the parts of `cpu` that say where the program's memory is: the stack (region 2), the heap
(3) and the input (4) in the memory array one after another, and the read-only part of the program's
file. `roLow`, `roHigh`, `roFile` as in `Sbpf.Program`. -/
def prepare (cpu0 : Vector UInt64 cpuWords) (budget : UInt64) (heap inputLen : Nat) (roRegion : UInt64)
    (roLow roHigh roFile : Nat) : Vector UInt64 cpuWords := Id.run do
  let mut cpu := cpu0.set cBudget budget (by decide)
  let ro := roRegion.toNat
  for hr : r in [0:5] do
    have : r < 5 := hr.upper
    let size := if r == 2 then Sbpf.stackBytes else if r == 3 then heap else if r == 4 then inputLen
      else if r == ro && roHigh > roLow then roHigh - roLow else 0
    cpu := cpu.set (cLow + r) (if r == ro then roLow.toUInt64 else 0) (by unfold cLow cpuWords; omega)
    cpu := cpu.set (cOffset + r) (if r == 2 then 0 else if r == 3 then Sbpf.stackBytes.toUInt64
      else if r == 4 then (Sbpf.stackBytes + heap).toUInt64 else if r == ro then roFile.toUInt64 else 0)
      (by unfold cOffset cpuWords; omega)
    cpu := reaches cpu r size (r >= 2) hr.upper
  return cpu

/-- Says which stretch of the input (region 4) the translated code may use without asking: `size`
bytes from offset `low`, to read, or to read and write. Anything else there goes to the interpreter,
which knows where each account's data ends, and then moves the stretch. -/
def window (cpu : Vector UInt64 cpuWords) (heap : Nat) (stretch : Nat × Nat × Bool) : Vector UInt64 cpuWords :=
  let (low, size, writable) := stretch
  reaches ((cpu.set (cLow + 4) low.toUInt64 (by decide)).set (cOffset + 4) ((Sbpf.stackBytes + heap).toUInt64 + low.toUInt64) (by decide))
    4 size writable (by decide)

end Jit
