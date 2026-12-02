import Fast

/-!
# sBPF programs as the processor's own instructions

The interpreter (`Solana.Sbpf`) takes about sixty machine instructions to
carry out one instruction of a program: fetch it, find out what it is, find
its registers, do it, count it. This file translates a program into x86-64
code that does the same thing directly: an sBPF register is a machine
register, an addition is an `add`. It translates lazily, a run of
instructions at a time, as the program first reaches each part, and chains
the runs together with jumps patched in as their targets appear (the design
of toly's lean-svm-jit, https://github.com/aeyakovenko/lean-svm-jit): a
program runs as machine code from its first call, and only the code that
runs is ever translated.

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
    72-455  the saved registers of each call in progress, six words each
    456     the most calls in progress at once; 457 the highest address stored at in the stack
            outside the current frame (which part of the stack the run may have written)
    458-490 three spare stretches of the input, eleven words each (see `moveTo`)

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
r14. Every other access is checked against the tables in `cpu`. (In sBPF v2 a
function moves r10 itself, by `add r10, imm`: there r10 lives in `cpu` alone,
every access through it is checked, and r14 is not used.)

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
/-- The most calls in progress there have been at once, while the code ran (how deep its frames went). -/
def cDeepest : Nat := 456
/-- The highest machine address the code stored at in the stack outside the current frame (0: none). -/
def cStackTop : Nat := 457
/-- Three spare stretches of the input (region 4), eleven words each: where it begins, its machine address
(filled in by the code on entry), its place in the memory array, and how many offsets can be read, then
written, at each width (see `moveTo`). -/
def cWin : Nat := 458
/-- `cFrames + 6 * Sbpf.maxDepth`, the two above and the spares (written out: an array of this size is then
seen to have it). -/
def cpuWords : Nat := 491

@[inline] def winAt (j : Nat) : Nat := cWin + 11 * j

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
def rcx : UInt64 := 1
def rdx : UInt64 := 2
def rbx : UInt64 := 3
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
notes about a call instruction at `pc`; `ver` is the program's sBPF version. In v2 r10 lives in `cpu`
alone, so of what writes a register only `add r10, imm` may name it. -/
def classOf (word : UInt64) (pc count : Nat) (syscall call : UInt64) (ver : UInt64) : UInt64 :=
  let v3 := ver >= 3
  let v2 := ver == 2
  let opc := word &&& 0xFF
  let cls := opc &&& 7
  let op := opc &&& 0xF0
  let d := (word >>> 8) &&& 15
  let s := (word >>> 12) &&& 15
  let named := word &&& 8 != 0
  let imm32 := word >>> 32
  if v2 && (cls == 4 || cls == 7) && (op == 0x20 || op == 0x30 || op == 0x80 || op == 0x90) then
    -- v2's loads (32-bit class, from a register's address) and stores (64-bit class)
    if cls == 4 then (if named && d != 10 then 0 else 2) else if named && s == 10 then 2 else 0
  else if v2 && d == 10 && opc != 0x07 && (cls == 4 || cls == 7 || cls == 6) then 2
  else if v2 && opc == 0xf7 then 0
  else if v2 && cls == 6 then
    -- v2's products and quotients
    let kind := opc &&& 0xe0
    if named && s == 10 then 2
    else if kind == 0x80 then 0
    else if kind == 0x20 || kind == 0xa0 then (if opc &&& 0x10 != 0 then 0 else 2)
    else if !named && imm32 == 0 then 2
    else 0
  else if cls == 7 || cls == 4 then
    if op == 0xd0 then (if cls == 4 && (imm32 == 16 || imm32 == 32 || imm32 == 64) && !(v2 && opc == 0xd4) then 0 else 2)
    else if op > 0xd0 then 2
    else if op == 0x30 || op == 0x90 then (if named then (if s == 10 then 2 else 0) else if imm32 == 0 then 2 else 0)
    else 0
  else if cls == 1 || cls == 2 || cls == 3 then
    if v2 || word &&& 0xe0 != 0x60 then 2 else if cls == 3 && s == 10 then 2 else 0
  else if cls == 5 then
    if opc == 0x05 || opc == 0x95 then 1
    else if opc == 0x8d then (if (if v3 then d else if v2 then s else imm32 &&& 15) > 9 then 2 else 1)
    else if opc == 0x85 then
      if syscall >= 4 && syscall <= 7 then 0
      else if syscall != 0 || (v3 && s != 1) then 2
      else if callTarget word pc call v3 >= count.toUInt64 then 2
      else 1
    else if op == 0 || op == 0x80 || op == 0x90 || op > 0xd0 then 2
    else if d == 10 then 2
    else 1
  else if opc == 0x18 then (if !v2 && pc + 1 < count then 0 else 2)
  else 2

/-- Where a jump instruction at `pc` goes when it is taken. -/
@[inline] def jumpTarget (word : UInt64) (pc : Nat) : UInt64 :=
  (pc + 1).toUInt64 + Sbpf.sext16 (word >>> 16)

/-- Where jumps and calls go: for each instruction, 1 if one of the program's jumps or calls names it.
A run stops before such an instruction (unless it begins there), so that what follows is translated once. -/
def starts (code syscalls calls : Array UInt64) (count : Nat) (ver : UInt64) : ByteArray := Id.run do
  let count := min count (min code.size (min syscalls.size calls.size))
  let mut flags : Vector UInt8 (count + 1) := Vector.replicate (count + 1) 0
  for hp : pc in [0:count] do
    have : pc < count := hp.upper
    let word := code[pc]'(by omega)
    let opc := word &&& 0xFF
    if opc &&& 7 == 5 && opc != 0x95 && opc != 0x8d then
      let target := if opc == 0x85 then (if syscalls[pc]'(by omega) != 0 then count.toUInt64 else callTarget word pc (calls[pc]'(by omega)) (ver >= 3))
        else jumpTarget word pc
      if ht : target.toNat < count then
        flags := flags.set target.toNat 1
  return Fast.bytes flags

/-- How many instructions a block that begins at `pc` runs: those translated, up to and including the
first that ends a block (a two-slot constant counts once), at most `most`, and not past a place another
path jumps to (`starts`). -/
def runLength (code syscalls calls : Array UInt64) (starts : ByteArray) (count pc most : Nat) (ver : UInt64) : Nat := Id.run do
  let mut n := 0
  let mut q := pc
  while n < most do
    if hs : q != pc ∧ q < starts.size then
      if starts[q]'hs.2 != 0 then
        break
    if hq : q < count ∧ q < code.size ∧ q < syscalls.size ∧ q < calls.size then
      let word := code[q]'hq.2.1
      let k := classOf word q count (syscalls[q]'hq.2.2.1) (calls[q]'hq.2.2.2) ver
      if k >= 2 then
        break
      n := n + 1
      if k == 1 then
        break
      q := q + (if word &&& 0xFF == 0x18 then 2 else 1)
    else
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
and the instruction to return to, and moves up one frame (unless the program moves its stack pointer
itself, `own`). -/
def pushFrame (b : ByteArray) (next : UInt64) (own : Bool) : ByteArray := Id.run do
  let mut b := b
  b := (rr b 1 0xFF 0 rax)                                       -- inc rax
  b := rm b 1 0x89 rax rbp (slot cCalls)
  -- (and the deepest it has been)
  b := rm b 1 0x3B rax rbp (slot cDeepest)
  b := jumpIf b 6
  let shallow := b.size - 4
  b := rm b 1 0x89 rax rbp (slot cDeepest)
  b := aim b shallow b.size
  b := (((b.push 0x48).push 0x8D).push 0x14).push 0x40           -- lea rdx, [rax + rax*2]
  b := (rr b 1 0xC1 4 rdx).push 4                                -- shl rdx, 4: 48 bytes a frame
  let at_ := slot cFrames - 48
  for i in [0:4] do
    b := rx b 1 0x89 (hostOf (6 + i.toUInt64)) rbp rdx 0 (at_ + 8 * i.toUInt64)
  b := rm b 1 0x8B rax rbp (slot 10)
  b := rx b 1 0x89 rax rbp rdx 0 (at_ + 32)
  b := Fast.push32 (rx b 1 0xC7 0 rbp rdx 0 (at_ + 40)) next
  if own then
    return b
  b := Fast.push32 (rr b 1 0x81 0 rax) Sbpf.frameBytes.toUInt64  -- add rax, 4096
  b := rm b 1 0x89 rax rbp (slot 10)
  b := Fast.push32 (rr b 1 0x81 0 r14) Sbpf.frameBytes.toUInt64
  return b

-- ------------------------------------------------------------ the translation

/-- Where the code that looks through the spare stretches is, for each width and for reading or writing
(written with the way in, `entry`). -/
def sparesAt (log : UInt64) (write : Bool) : Nat := (2048 + 192 * (2 * log + (if write then 1 else 0))).toNat

/-- A call, emitted at the end of `b` (to be written `at_` bytes into the stretch), to `target` there. -/
def callAbs (b : ByteArray) (at_ target : Nat) : ByteArray :=
  let b := Fast.push32 (b.push 0xE8) 0
  patch b (b.size - 4) (target.toUInt64 - (at_.toUInt64 + b.size.toUInt64))

-- ------------------------------------------------------------ the translation, a run at a time

/-! A program's machine code is made a piece at a time, as the program runs (a lazy translation, as in
toly's lean-svm-jit). Each program has a stretch of addresses (`Fast.codeReserve`), laid out:

    0         the first free byte past the runs, and past the code that rarely runs (8 bytes each)
    16        the way in: keep the caller's registers, find the regions, load the program's, dispatch
    4096      for each instruction, how far past here the code that begins there is (0: none yet)
    `pendingAt` for each instruction, the last of the jumps waiting for code there (0: none)
    `startOf` the runs translated so far, one after another
    `coldOf`  what of them rarely runs: their ways out and stubs

Everything from the table on can be given back (`empty`) and is then translated again as it runs.

Dispatch goes to the code for the instruction in rax or, if none has been made yet, leaves with
`cpu[cMissing]` set: the interpreter then translates the run that begins there (`trace`) and comes back.
A run goes from where it is entered up to an unconditional jump, a call, a return, an instruction the
interpreter carries out, or `traceMost` instructions; past a conditional jump it carries on, a new block
counted from there. A run is entered only at its top, so a jump into its middle goes to a run of its own.
A jump to a run that already exists when the jump is translated goes there directly (a loop's jump back
always does). Any other goes to a stub that goes through the table, and waits: the stub, after its code,
notes where the jump is and the stub that waited before it, so that when the run it wants is made every
jump waiting for it is pointed there directly (`Sbpf.Program.extend`). -/

/-- The word of `cpu` set when the code left because nothing had been translated where it was to go. -/
def cMissing : Nat := 71
/-- The most instructions a run translates. -/
def traceMost : Nat := 512
/-- Where the way in, and the table, begin in a program's stretch. -/
def entryAt : Nat := 16
def tableAt : Nat := 4096
/-- Where translated runs begin, for a program of `count` instructions. -/
def pendingAt (count : Nat) : Nat := (tableAt.toUInt64 + 4 * (count.toUInt64 + 1)).toNat
def startOf (count : Nat) : Nat := ((tableAt.toUInt64 + 8 * (count.toUInt64 + 1) + 63) / 64 * 64).toNat
/-- Where the code that rarely runs begins (the ways out of runs, the stubs): apart, so that what runs
often lies close together. -/
def coldOf (count : Nat) : Nat := ((startOf count).toUInt64 + 32 * count.toUInt64 + 32768).toNat
/-- In a stub: where the jump waiting is, and the stub that waited before it (four bytes each). -/
def stubNote : Nat := 10
/-- The addresses set aside for a program of `count` instructions (runs that would not fit are not made). -/
def sizeOf (count : Nat) : Nat := ((coldOf count).toUInt64 + 72 * count.toUInt64 + 32768).toNat

/-- A jump, emitted at the end of `b` (which is to be written `at_` bytes into the stretch), to the place
`target` bytes into the stretch. -/
def jumpAbs (b : ByteArray) (at_ target : Nat) : ByteArray :=
  let b := jump b
  patch b (b.size - 4) (target.toUInt64 - (at_.toUInt64 + b.size.toUInt64))

/-- Makes the jump whose last four bytes are at `site` in `b` (written `at_` into the stretch) go to the
place `target` bytes into the stretch. -/
def aimAbs (b : ByteArray) (at_ site target : Nat) : ByteArray :=
  patch b site (target.toUInt64 - (at_.toUInt64 + site.toUInt64 + 4))

/-- The start of a program's stretch: the first free byte (where runs begin), and the way in, with the
offsets of its dispatch and of its way out. The code is entered at `entryAt` with rdi = `cpu`, rsi = the
memory, rdx = the program's file, and returns with `cpu[cPc]` naming the instruction the interpreter is
to carry out next. -/
def entry (count : Nat) (roRegion : UInt64) : ByteArray × Nat × Nat := Id.run do
  let mut b := Fast.push64 (Fast.push64 (ByteArray.emptyWithCapacity 512) (startOf count).toUInt64) (coldOf count).toUInt64
  -- keep the caller's registers, find the regions, load the program's registers
  b := (b.push 0x53).push 0x55
  for r in [12:16] do
    b := (b.push 0x41).push (0x50 + r - 8).toUInt8
  b := rr b 1 0x89 rdi rbp
  for r in [0:5] do
    b := rm b 1 0x8B rax rbp (slot (cOffset + r))
    b := rr b 1 0x01 (if r.toUInt64 == roRegion then rdx else rsi) rax
    b := rm b 1 0x89 rax rbp (slot (cBase + r))
  for j in [0:3] do
    b := rm b 1 0x8B rax rbp (slot (winAt j + 2))
    b := rr b 1 0x01 rsi rax
    b := rm b 1 0x89 rax rbp (slot (winAt j + 1))
  b := rm b 1 0x8B r14 rbp (slot 10)
  b := loadConstant b rax Sbpf.stackStart
  b := rr b 1 0x29 rax r14
  b := rm b 1 0x03 r14 rbp (slot (cBase + 2))
  for g in [0:10] do
    b := rm b 1 0x8B (hostOf g.toUInt64) rbp (slot g)
  b := rm b 1 0x8B r15 rbp (slot cUnits)
  b := rm b 1 0x8B rax rbp (slot cPc)
  -- dispatch: to the code that begins at the instruction in rax, or out if there is none yet
  let dispatch := b.size
  b := rm b 1 0x89 rax rbp (slot cPc)
  b := Fast.push32 (((b.push 0x48).push 0x8D).push 0x15) 0      -- lea rdx, [rip + table]
  b := patch b (b.size - 4) (tableAt - b.size).toUInt64
  b := ((b.push 0x8B).push 0x04).push 0x82                      -- mov eax, [rdx + rax*4]
  b := rr b 0 0x85 rax rax
  b := jumpIf b 4
  let none := b.size - 4
  b := rr b 1 0x01 rdx rax
  b := (b.push 0xFF).push 0xE0                                  -- jmp rax
  b := aim b none b.size
  b := Fast.push32 (rm b 1 0xC7 0 rbp (slot cMissing)) 1
  -- the way out: put the program's registers back in `cpu`
  let leave := b.size
  for g in [0:10] do
    b := rm b 1 0x89 (hostOf g.toUInt64) rbp (slot g)
  b := rm b 1 0x89 r15 rbp (slot cUnits)
  for r in [0:4] do
    b := (b.push 0x41).push (0x5F - r).toUInt8
  b := ((b.push 0x5D).push 0x5B).push 0xC3
  return (b, dispatch, leave)

/-- Leaves in rax the machine address of `len` bytes (rcx, or `fixed` if not 0) at the sBPF address in rax,
having checked that they can all be read (or written) in one region (or the stretch of the input in use),
with rdx the region and `spare` used: the jumps taken when they cannot are returned (to be pointed at a way out). -/
def range (b0 : ByteArray) (spare : UInt64) (fixed : UInt64) (write : Bool) : ByteArray × Array Nat := Id.run do
  let mut b := b0
  let mut fails : Array Nat := Array.emptyWithCapacity 4
  b := rr b 1 0x89 rax rdx                                      -- mov rdx, rax
  b := (rr b 1 0xC1 5 rdx).push 32                              -- shr rdx, 32: the region
  b := (rr b 1 0x83 7 rdx).push 4
  b := jumpIf b 7
  fails := fails.push (b.size - 4)
  b := rr b 0 0x89 rax rax                                      -- the offset in the region
  b := rx b 1 0x2B rax rbp rdx 3 (slot cLow)
  b := rx b 1 0x8B spare rbp rdx 3 (slot (if write then cWrite else cRead))   -- how many bytes there are
  b := rr b 1 0x39 spare rax
  b := jumpIf b 3
  fails := fails.push (b.size - 4)
  b := rr b 1 0x29 rax spare                                    -- how many from the offset on
  if fixed != 0 then
    b := ri b 1 7 spare fixed
    b := jumpIf b 2
  else
    b := rr b 1 0x39 spare rcx
    b := jumpIf b 7
  fails := fails.push (b.size - 4)
  b := rx b 1 0x03 rax rbp rdx 3 (slot cBase)
  return (b, fails)

/-- The units a copy, fill or comparison of rcx bytes costs (at least 10, a unit per 250 bytes), added to
r15 if the budget allows: the jump taken if it does not is returned. -/
def memCharge (b0 : ByteArray) : ByteArray × Nat := Id.run do
  let mut b := rr b0 1 0x89 rcx rax
  b := loadConstant b rdx 2199023256                            -- (x * this) >> 39 is x / 250, for x < 2^32
  b := rr b 1 0x1AF rax rdx
  b := (rr b 1 0xC1 5 rax).push 39
  b := ri b 1 7 rax 10
  b := jumpIf b 3
  let enough := b.size - 4
  b := loadConstant b rax 10
  b := aim b enough b.size
  b := rx b 1 0x8D rdx r15 rax 0 0                              -- lea rdx, [r15 + rax]
  b := rm b 1 0x3B rdx rbp (slot cBudget)
  b := jumpIf b 7
  let over := b.size - 4
  b := rr b 1 0x89 rdx r15
  return (b, over)

/-- Notes the highest byte written in the stack, if the region written (kept in `cpu[cTemp]`) is it: the
byte before rdi. -/
def stackWritten (b0 : ByteArray) (last : UInt64) : ByteArray := Id.run do
  let mut b := rm b0 1 0x8B rdx rbp (slot cTemp)
  b := ri b 0 7 rdx 2
  b := jumpIf b 5
  let other := b.size - 4
  b := rm b 1 0x8D rax last (0 - 1)
  b := rm b 1 0x3B rax rbp (slot cStackTop)
  b := jumpIf b 6
  let lower := b.size - 4
  b := rm b 1 0x89 rax rbp (slot cStackTop)
  return aim (aim b other b.size) lower b.size

/-- The system calls that copy (4, 5), fill (6) and compare (7) memory, as `Sbpf` carries them out, when
everything is ordinary: some bytes, all of them where the program may read (and write), copies that do
not overlap, and the budget not about to run out. Otherwise the jumps returned (taken with r0-r3 as they
were) leave for the interpreter. -/
def memCall (b0 : ByteArray) (id : UInt64) : ByteArray × Array Nat := Id.run do
  let mut b := (((b0.push 0x53).push 0x57).push 0x56).push 0x51    -- push rbx, rdi, rsi, rcx
  let mut fails : Array Nat := Array.emptyWithCapacity 16
  let mut pushed : Array Nat := Array.emptyWithCapacity 8
  b := rr b 1 0x85 rcx rcx
  b := jumpIf b 4
  fails := fails.push (b.size - 4)
  b := Fast.push32 (rr b 1 0x81 7 rcx) 0x10000000
  b := jumpIf b 7
  fails := fails.push (b.size - 4)
  if id == 7 then
    -- where the result goes (four bytes at r4), then the two ranges compared
    b := rr b 1 0x89 (hostOf 4) rax
    let (b1, f1) := range b rdi 4 true
    b := b1
    for x in f1 do
      fails := fails.push x
    b := rr b 1 0x89 rax rbx
    b := rm b 1 0x89 rdx rbp (slot cTemp)
    b := rr b 1 0x89 rsi rax
    let (b2, f2) := range b rdi 0 false
    b := b2.push 0x50                                           -- push rax: the second range
    for x in f2 do
      fails := fails.push x
    b := rm b 1 0x8B rax 4 24                                   -- the first range's address, as it was (r1)
    let (b3, f3) := range b rdi 0 false
    b := b3
    for x in f3 do
      pushed := pushed.push x
    b := rr b 1 0x89 rax rsi
    b := b.push 0x5F                                            -- pop rdi
    let (b4, over) := memCharge b
    b := b4
    fails := fails.push over
    b := (b.push 0xF3).push 0xA6                                -- repe cmpsb
    b := jumpIf b 4
    let equal := b.size - 4
    b := rm b 0 0x1B6 rax rsi (0 - 1)
    b := rm b 0 0x1B6 rdx rdi (0 - 1)
    b := rr b 0 0x29 rdx rax
    b := jump b
    let done := b.size - 4
    b := aim b equal b.size
    b := rr b 0 0x31 rax rax
    b := aim b done b.size
    b := rm b 0 0x89 rax rbx 0
    b := rr b 1 0x89 rbx rdi
    b := Fast.push32 (rr b 1 0x81 0 rdi) 4
    b := stackWritten b rdi
  else
    -- where the bytes go (r1), and for a copy where they come from (r2)
    b := rr b 1 0x89 rdi rax
    let (b1, f1) := range b rdi 0 true
    b := b1
    for x in f1 do
      fails := fails.push x
    b := rm b 1 0x89 rdx rbp (slot cTemp)
    b := rr b 1 0x89 rax rbx
    if id != 6 then
      b := rr b 1 0x89 rsi rax
      let (b2, f2) := range b rdi 0 false
      b := b2
      for x in f2 do
        fails := fails.push x
      b := rr b 1 0x89 rax rsi
      b := rr b 1 0x89 rbx rdi
      b := rx b 1 0x8D rax rsi rcx 0 0                          -- the ranges may not overlap
      b := rr b 1 0x39 rax rdi
      b := jumpIf b 3
      let apart := b.size - 4
      b := rx b 1 0x8D rax rdi rcx 0 0
      b := rr b 1 0x39 rax rsi
      b := jumpIf b 2
      fails := fails.push (b.size - 4)
      b := aim b apart b.size
    else
      b := rr b 1 0x89 rbx rdi
    let (b2, over) := memCharge b
    b := b2
    fails := fails.push over
    if id == 6 then
      b := rm b 1 0x8B rax 4 8                                  -- the byte to fill with (r2, as it was)
      b := (b.push 0xF3).push 0xAA                              -- rep stosb
    else
      b := (b.push 0xF3).push 0xA4                              -- rep movsb
    b := stackWritten b rdi
  b := (((b.push 0x59).push 0x5E).push 0x5F).push 0x5B          -- pop rcx, rsi, rdi, rbx
  b := rr b 0 0x31 rbx rbx                                      -- r0 = 0
  b := jump b
  let finished := b.size - 4
  -- (the ways out: r0-r3 as they were)
  for site in pushed do
    b := aim b site b.size
  if pushed.size != 0 then
    b := b.push 0x58                                            -- pop rax
  for site in fails do
    b := aim b site b.size
  b := (((b.push 0x59).push 0x5E).push 0x5F).push 0x5B
  b := jump b
  let out := b.size - 4
  b := aim b finished b.size
  return (b, #[out])

/-- The way in (`entry`) followed by the code that looks through the spare stretches (`sparesAt`). An
access to the input outside the stretch in use comes there (with rax its offset past that stretch's
start, rdx = 4): on finding it in a spare, rax its machine address, rdx 4 and the carry clear;
otherwise the carry set. -/
def withSpares (head : ByteArray) : ByteArray := Id.run do
  let mut b := head
  for hk : k in [0:8] do
    let log := (k / 2).toUInt64
    let write := k % 2 == 1
    b := Fast.pushZeros b (sparesAt log write - b.size)
    b := rm b 1 0x03 rax rbp (slot (cLow + 4))
    let mut hits : Array Nat := Array.emptyWithCapacity 3
    for j in [0:3] do
      b := rr b 1 0x89 rax rdx
      b := rm b 1 0x2B rdx rbp (slot (winAt j))
      b := rm b 1 0x3B rdx rbp (slot (winAt j + 3 + (if write then 4 else 0) + log.toNat))
      b := jumpIf b 2
      hits := hits.push (b.size - 4)
    b := (b.push 0xF9).push 0xC3                                  -- stc; ret
    for hj : j in [0:hits.size] do
      b := aim b hits[j] b.size
      b := rm b 1 0x03 rdx rbp (slot (winAt j + 1))
      b := rr b 1 0x89 rdx rax
      b := loadConstant b rdx 4
      b := (b.push 0xF8).push 0xC3                                -- clc; ret
  return b

/-- The machine code for the run that begins at instruction `pc0` of a program of `count` instructions,
to be written `at_` bytes into its stretch, and its code that rarely runs, to be written at `coldAt`; the
way in has its dispatch and way out at `dispatch` and `leave` (see `entry`). Also, for each stub that
waits, the instruction it waits for and where the stub is. Runs already made, and stubs already waiting,
are looked up in the stretch at `base` (if it is not 0). -/
def trace (code syscalls calls : Array UInt64) (starts : ByteArray) (count pc0 : Nat) (ver : UInt64) (textAddr base : UInt64)
    (at_ coldAt dispatch leave : Nat) : ByteArray × ByteArray × Array UInt64 := Id.run do
  let count := min count (min code.size (min syscalls.size calls.size))
  let v3 := ver >= 3
  let v2 := ver == 2
  let mut b := ByteArray.emptyWithCapacity 4096
  -- jumps that leave the run, to fill in at the end: (site, target instruction)
  let mut exits : Array UInt64 := Array.emptyWithCapacity 64
  -- ways out for an instruction that cannot be carried out here (see `fault`)
  let mut faults : Array UInt64 := Array.emptyWithCapacity 64
  -- input accesses outside the stretch in use, to try the spares: (site, where to come back, width,
  -- writing, instruction, uncounted)
  let mut retries : Array UInt64 := Array.emptyWithCapacity 64
  let mut uncounted : UInt64 := 0   -- instructions of the current block counted and not yet translated
  let mut open_ := false
  let mut pc := pc0
  let mut n := 0
  let mut ended := false
  while !ended && n < traceMost do
    -- (another path jumps here: what follows is a run of its own)
    if hs : n != 0 ∧ pc < starts.size then
      if starts[pc]'hs.2 != 0 then
        break
    if hp : pc < count ∧ pc < code.size ∧ pc < syscalls.size ∧ pc < calls.size then
      let word := code[pc]'hp.2.1
      let call := calls[pc]'hp.2.2.2
      let k := classOf word pc count (syscalls[pc]'hp.2.2.1) call ver
      if k >= 2 then
        -- the interpreter's: say which instruction and leave
        b := Fast.push32 (rm b 1 0xC7 0 rbp (slot cPc)) pc.toUInt64
        b := jumpAbs b at_ leave
        ended := true
        break
      if !open_ then
        uncounted := (runLength code syscalls calls starts count pc (traceMost - n) ver).toUInt64
        open_ := true
        b := ri b 1 0 r15 uncounted
        b := rm b 1 0x3B r15 rbp (slot cBudget)
        b := jumpIf b 7
        faults := fault faults (b.size - 4) pc uncounted
      let following := if h1 : pc + 1 < code.size then code[pc + 1]'h1 else 0
      let opc := word &&& 0xFF
      let cls := opc &&& 7
      let op := opc &&& 0xF0
      let d := (word >>> 8) &&& 15
      let s := (word >>> 12) &&& 15
      let named := word &&& 8 != 0
      let off := Sbpf.sext16 (word >>> 16)
      let imm32 := word >>> 32
      let imm := Sbpf.sext32 imm32
      -- (a memory access: 1 load, 2 store a constant, 3 store a register; v2 has its own encodings)
      let v2mem := v2 && (cls == 4 || cls == 7) && (op == 0x20 || op == 0x30 || op == 0x80 || op == 0x90)
      let memKind : UInt64 := if v2mem then (if cls == 4 then 1 else if named then 3 else 2)
        else if !v2 && (cls == 1 || cls == 2 || cls == 3) then cls else 0
      if memKind != 0 then
        let width := word &&& 0x18
        let size : UInt64 := if v2mem then (if op == 0x20 then 1 else if op == 0x30 then 2 else if op == 0x80 then 4 else 8)
          else if width == 0x00 then 4 else if width == 0x08 then 2 else if width == 0x10 then 1 else 8
        let log : UInt64 := if size == 1 then 0 else if size == 2 then 1 else if size == 4 then 2 else 3
        let base := if memKind == 1 then s else d
        -- inside the current frame: no check needed (in v2 the program moves r10 itself: always checked)
        let framed := !v2 && base == 10 && off + 4096 <= 4096 - size
        let at_ := if framed then r14 else rax
        let disp := if framed then off else 0
        if !framed then
          b := address b base off log (memKind != 1)
          faults := fault faults (b.size - faultA) pc uncounted
          retries := (((((retries.push (b.size - faultB).toUInt64).push b.size.toUInt64).push log).push
            (if memKind != 1 then 1 else 0)).push pc.toUInt64).push uncounted
          if memKind != 1 then
            -- a store into the stack (region 2, in rdx) outside the frame: the highest address is noted
            b := ri b 0 7 rdx 2
            b := jumpIf b 5
            let other := b.size - 4
            b := rm b 1 0x3B rax rbp (slot cStackTop)
            b := jumpIf b 6
            let lower := b.size - 4
            b := rm b 1 0x89 rax rbp (slot cStackTop)
            b := aim (aim b other b.size) lower b.size
        if memKind == 1 then
          let dh := hostOf d
          b := if size == 8 then rm b 1 0x8B dh at_ disp else if size == 4 then rm b 0 0x8B dh at_ disp
            else if size == 2 then rm b 0 0x1B7 dh at_ disp else rm b 0 0x1B6 dh at_ disp
        else if memKind == 3 then
          let sh := hostOf s
          b := if size == 8 then rm b 1 0x89 sh at_ disp else if size == 4 then rm b 0 0x89 sh at_ disp
            else if size == 2 then rm b 2 0x89 sh at_ disp else rm b 3 0x88 sh at_ disp
        else
          b := if size == 8 then Fast.push32 (rm b 1 0xC7 0 at_ disp) imm
            else if size == 4 then Fast.push32 (rm b 0 0xC7 0 at_ disp) imm
            else if size == 2 then Fast.push16 (rm b 2 0xC7 0 at_ disp) imm
            else (rm b 3 0xC6 0 at_ disp).push imm.toUInt8
      else if v2 && opc == 0xf7 then
        -- v2: the upper half of a register from the constant
        b := loadConstant b rax (imm32 <<< 32)
        b := rr b 1 0x09 rax (hostOf d)                           -- or r, rax
      else if v2 && cls == 6 then
        -- v2: products, the high half of the 128-bit product, unsigned quotients and remainders
        let kind := opc &&& 0xe0
        let w : UInt64 := if opc &&& 0x10 != 0 then 1 else 0
        let dh := hostOf d
        let sh := hostOf s
        if kind == 0x80 then
          b := if named then rr b w 0x1AF dh sh else Fast.push32 (rr b w 0x69 dh dh) imm
        else if kind == 0x20 || kind == 0xa0 then
          b := rr b 1 0x89 dh rax                                 -- mov rax, r
          if named then
            b := rr b 1 0xF7 (if kind == 0x20 then 4 else 5) sh   -- mul / imul: rdx the high half
          else
            b := loadConstant b rdx (if kind == 0x20 then imm32 else imm)
            b := rr b 1 0xF7 (if kind == 0x20 then 4 else 5) rdx
          b := rr b 1 0x89 rdx dh
        else
          -- quotients and remainders: unsigned (the constant zero-extended) or signed (the most negative
          -- number divided by −1 does not fit: the interpreter's)
          let signed := kind == 0xc0 || kind == 0xe0
          if named then
            b := rr b w 0x85 sh sh
            b := jumpIf b 4
            faults := fault faults (b.size - 4) pc uncounted
          else
            b := loadConstant b rdx (if signed then imm else imm32)
            b := rm b 1 0x89 rdx rbp (slot cTemp)
          if signed && (named || (if w == 1 then imm else imm32) == (if w == 1 then 0xFFFFFFFFFFFFFFFF else 0xFFFFFFFF)) then
            let mut skip := 0
            if named then
              b := ri b w 7 sh (if w == 1 then 0xFFFFFFFFFFFFFFFF else 0xFFFFFFFF)
              b := jumpIf b 5
              skip := b.size - 4
            if w == 1 then
              b := loadConstant b rax 0x8000000000000000
              b := rr b 1 0x39 rax dh
            else
              b := ri b 0 7 dh 0x80000000
            b := jumpIf b 4
            faults := fault faults (b.size - 4) pc uncounted
            if named then
              b := aim b skip b.size
          b := rr b w 0x89 dh rax
          if signed then
            b := if w == 1 then (b.push 0x48).push 0x99 else b.push 0x99   -- cqo / cdq
          else
            b := rr b 0 0x31 rdx rdx
          b := if named then rr b w 0xF7 (if signed then 7 else 6) sh else rm b w 0xF7 (if signed then 7 else 6) rbp (slot cTemp)
          b := rr b w 0x89 (if kind == 0x40 || kind == 0xc0 then rax else rdx) dh
      else if cls == 7 || cls == 4 then
        let w : UInt64 := if cls == 7 then 1 else 0
        let dh := hostOf d
        -- the second operand, if it is a register: r10 is fetched into rax
        if named && s == 10 then
          b := rm b 1 0x8B rax rbp (slot 10)
        let sh := if s == 10 then rax else hostOf s
        if v2 && d == 10 then
          -- v2: a function moves its stack pointer (`classOf` lets through only `add r10, imm`)
          b := Fast.push32 (rm b 1 0x81 0 rbp (slot 10)) imm
        else if v2 && op == 0x10 && !named then
          -- v2: subtracting from a constant is constant minus register
          b := loadConstant b rax (if w == 1 then imm else imm32)
          b := rr b w 0x29 dh rax
          b := rr b w 0x89 rax dh
        else if op == 0x00 || op == 0x10 || op == 0x40 || op == 0x50 || op == 0xa0 then
          let ext : UInt64 := if op == 0x00 then 0 else if op == 0x10 then 5 else if op == 0x40 then 1 else if op == 0x50 then 4 else 6
          b := if named then rr b w (ext * 8 + 1) sh dh else ri b w ext dh imm
          if w == 0 && !v2 && (op == 0x00 || op == 0x10) then
            b := rr b 1 0x63 dh dh                                -- the 32-bit sum, sign-extended (before v2)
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
            let amount := imm &&& (if w == 1 then 63 else 31)
            if amount == 0 then
              b := if w == 0 then rr b 0 0x89 dh dh else b
            else
              b := (rr b w 0xC1 (if which == 0 then 4 else if which == 1 then 5 else 7) dh).push amount.toUInt8
        else if op == 0x80 then
          b := rr b w 0xF7 3 dh
        else if op == 0xb0 then
          if named then
            -- (from v2 a 32-bit move between registers sign-extends)
            b := if v2 && w == 0 then rr b 1 0x63 dh sh else rr b w 0x89 sh dh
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
      else if cls == 5 then
        if opc == 0x05 then
          let target := jumpTarget word pc
          b := jump b
          exits := (exits.push (b.size - 4).toUInt64).push target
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
          if !v2 then
            b := Fast.push32 (rr b 1 0x81 5 r14) Sbpf.frameBytes.toUInt64
          b := rx b 1 0x8B rax rbp rdx 0 (slot cFrames + 40)
          b := jumpAbs b at_ dispatch
        else if opc == 0x85 && (syscalls[pc]'hp.2.2.1) >= 4 && (syscalls[pc]'hp.2.2.1) <= 7 then
          let (b1, outs) := memCall b (syscalls[pc]'hp.2.2.1)
          b := b1
          for site in outs do
            faults := fault faults site pc uncounted
        else if opc == 0x85 || opc == 0x8d then
          if opc == 0x8d then
            -- through a register: the instruction it points at, which must exist
            b := rr b 1 0x89 (hostOf (if v3 then d else if v2 then s else imm32 &&& 15)) rax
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
          b := pushFrame b (pc + 1).toUInt64 v2
          if opc == 0x8d then
            b := rm b 1 0x8B rax rbp (slot cTemp)
            b := jumpAbs b at_ dispatch
          else
            let target := callTarget word pc call v3
            b := jump b
            exits := (exits.push (b.size - 4).toUInt64).push target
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
          exits := (exits.push (b.size - 4).toUInt64).push target
      else
        -- a 64-bit constant, in two slots (`classOf` saw that the second is there)
        b := loadConstant b (hostOf d) (imm32 ||| ((following >>> 32) <<< 32))
      uncounted := uncounted - 1
      n := n + 1
      if k == 1 then
        open_ := false
        let opc := word &&& 0xFF
        ended := opc == 0x05 || opc == 0x95 || opc == 0x85 || opc == 0x8d
      pc := pc + (if word &&& 0xFF == 0x18 then 2 else 1)
    else
      break
  if !ended then
    -- the run stops here (at its length, or past the last instruction): on to the next instruction
    b := jump b
    exits := (exits.push (b.size - 4).toUInt64).push pc.toUInt64
  -- A jump goes back to the top of this run, or to a run already made, directly; otherwise to a stub that
  -- goes through the table and waits (to an instruction past the program: the interpreter's, to name and
  -- leave).
  let mut waiting : Array UInt64 := Array.emptyWithCapacity 16
  let mut cold := ByteArray.emptyWithCapacity 1024
  for hi : i in [0:exits.size / 2] do
    have : i < exits.size / 2 := hi.upper
    let site := (exits[2 * i]'(by omega)).toNat
    let target := exits[2 * i + 1]'(by omega)
    let known := if base == 0 || target > count.toUInt64 then 0
      else Fast.codeRead (base + (tableAt + 4 * target.toNat).toUInt64) &&& 0xFFFFFFFF
    if target == pc0.toUInt64 then
      b := aim b site 0
    else if known != 0 then
      b := aimAbs b at_ site (tableAt + known.toNat)
    else
      b := aimAbs b at_ site (coldAt.toUInt64 + cold.size.toUInt64).toNat
      if target < count.toUInt64 then
        -- the stub that waited before this one: in this run, or as the stretch has it
        let mut before := if base == 0 then 0
          else Fast.codeRead (base + ((pendingAt count).toUInt64 + 4 * target)) &&& 0xFFFFFFFF
        for hw : w in [0:waiting.size / 2] do
          have : w < waiting.size / 2 := hw.upper
          if waiting[2 * w]'(by omega) == target then
            before := waiting[2 * w + 1]'(by omega)
        waiting := (waiting.push target).push (coldAt.toUInt64 + cold.size.toUInt64)
        cold := Fast.push32 (cold.push 0xB8) target              -- mov eax, target
        cold := jumpAbs cold coldAt dispatch
        cold := Fast.push32 (Fast.push32 cold (at_.toUInt64 + site.toUInt64)) before
      else
        cold := jumpAbs (Fast.push32 (rm cold 1 0xC7 0 rbp (slot cPc)) target) coldAt leave
  -- The ways out: uncount what was not run, name the instruction, leave. (The two jumps of one memory
  -- access come one after the other and share theirs.)
  let mut place := 0
  for hi : i in [0:faults.size / 3] do
    have : i < faults.size / 3 := hi.upper
    let site := (faults[3 * i]'(by omega)).toNat
    let at_pc := faults[3 * i + 1]'(by omega)
    let unrun := faults[3 * i + 2]'(by omega)
    if i == 0 || at_pc != faults[3 * i - 2]'(by omega) || unrun != faults[3 * i - 1]'(by omega) then
      place := (coldAt.toUInt64 + cold.size.toUInt64).toNat
      cold := ri cold 1 5 r15 unrun
      cold := Fast.push32 (rm cold 1 0xC7 0 rbp (slot cPc)) at_pc
      cold := jumpAbs cold coldAt leave
    b := aimAbs b at_ site place
  -- An input access outside the stretch in use tries the spares, and comes back with the address, or leaves.
  for hi : i in [0:retries.size / 6] do
    have : i < retries.size / 6 := hi.upper
    let site := (retries[6 * i]'(by omega)).toNat
    let back := (retries[6 * i + 1]'(by omega)).toNat
    let log := retries[6 * i + 2]'(by omega)
    let write := retries[6 * i + 3]'(by omega) == 1
    let at_pc := retries[6 * i + 4]'(by omega)
    let unrun := retries[6 * i + 5]'(by omega)
    b := aimAbs b at_ site (coldAt.toUInt64 + cold.size.toUInt64).toNat
    cold := (ri cold 0 7 rdx 4)
    cold := jumpIf cold 5
    let other := cold.size - 4
    cold := callAbs cold coldAt (sparesAt log write)
    cold := jumpIf cold 2
    let missed := cold.size - 4
    cold := jumpAbs cold coldAt (at_.toUInt64 + back.toUInt64).toNat
    cold := aim (aim cold other cold.size) missed cold.size
    cold := ri cold 1 5 r15 unrun
    cold := Fast.push32 (rm cold 1 0xC7 0 rbp (slot cPc)) at_pc
    cold := jumpAbs cold coldAt leave
  return (b, cold, waiting)

/-- How many bytes of translated runs the stretch at `base` (of a program of `count` instructions) holds. -/
def held (base : UInt64) (count : Nat) : UInt64 :=
  Fast.codeRead base - (startOf count).toUInt64 + (Fast.codeRead (base + 8) - (coldOf count).toUInt64)

/-- Gives back the memory of a program's translated runs and table, leaving the way in: the program is
translated again as it runs. True if that was done. -/
def empty (base : UInt64) (count : Nat) : Bool :=
  Fast.codeDiscard (base + tableAt.toUInt64) (sizeOf count - tableAt) != 0
    && Fast.codeWrite base (Fast.push64 (Fast.push64 ByteArray.empty (startOf count).toUInt64) (coldOf count).toUInt64) != 0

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
which knows where each account's data ends, and then moves the stretch. The spares are emptied: they may
no longer be right (a program called may have changed the accounts). -/
def window (cpu0 : Vector UInt64 cpuWords) (heap : Nat) (stretch : Nat × Nat × Bool) : Vector UInt64 cpuWords := Id.run do
  let (low, size, writable) := stretch
  let mut cpu := reaches ((cpu0.set (cLow + 4) low.toUInt64 (by decide)).set (cOffset + 4)
    ((Sbpf.stackBytes + heap).toUInt64 + low.toUInt64) (by decide)) 4 size writable (by decide)
  for hj : j in [0:3] do
    for hk : k in [3:11] do
      have : j < 3 := hj.upper
      have : k < 11 := hk.upper
      cpu := cpu.set (winAt j + k) 0 (by unfold winAt cWin cpuWords; omega)
  return cpu

/-- `window`, keeping the stretch in use and the spare before as the first two spares (the last is
dropped): a program going back and forth between a few accounts finds them there. -/
def moveTo (cpu0 : Vector UInt64 cpuWords) (heap : Nat) (stretch : Nat × Nat × Bool) : Vector UInt64 cpuWords := Id.run do
  let mut cpu := cpu0
  for hk : k in [0:11] do
    have : k < 11 := hk.upper
    cpu := cpu.set (winAt 2 + k) (cpu[winAt 1 + k]'(by unfold winAt cWin cpuWords; omega)) (by unfold winAt cWin cpuWords; omega)
    cpu := cpu.set (winAt 1 + k) (cpu[winAt 0 + k]'(by unfold winAt cWin cpuWords; omega)) (by unfold winAt cWin cpuWords; omega)
  cpu := cpu.set (winAt 0) (cpu[cLow + 4]'(by decide)) (by decide)
  cpu := cpu.set (winAt 0 + 2) (cpu[cOffset + 4]'(by decide)) (by decide)
  for hw : w in [0:4] do
    have : w < 4 := hw.upper
    cpu := cpu.set (winAt 0 + 3 + w) (cpu[cRead + 5 * w + 4]'(by unfold cRead cpuWords; omega)) (by unfold winAt cWin cpuWords; omega)
    cpu := cpu.set (winAt 0 + 7 + w) (cpu[cWrite + 5 * w + 4]'(by unfold cWrite cpuWords; omega)) (by unfold winAt cWin cpuWords; omega)
  let (low, size, writable) := stretch
  return reaches ((cpu.set (cLow + 4) low.toUInt64 (by decide)).set (cOffset + 4)
    ((Sbpf.stackBytes + heap).toUInt64 + low.toUInt64) (by decide)) 4 size writable (by decide)

end Jit
