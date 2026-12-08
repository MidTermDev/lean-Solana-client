import Solana.Native
import Solana.BlsCalls
import Solana.Features
import Crypto.BigModExp

/-!
# An sBPF virtual machine

Solana's on-chain programs are sBPF bytecode. This file loads such programs
from their ELF files and executes instructions against a set of accounts:
the interpreter, the loader with its relocations, the memory map, the
compute-unit meter, the account serialization programs expect, the system
calls, and **cross-program invocation**: a program calling another program,
with the runtime's rules about who may sign for and modify which account.

It runs **sBPF versions 0 to 3**: v0, which nearly everything deployed today
uses, and the newer encodings up to v3. That covers programs
built by the standard Rust toolchain (the SPL Token programs run here
unmodified) and the default output of
[lean-svm](https://github.com/aeyakovenko/lean-svm), toly's Lean 4 → sBPF
compiler. A program written in Lean and compiled by lean-svm runs here,
inside a virtual machine that is itself written in Lean and compiled by
leanc, and can call the real token programs from it.

Semantics follow the reference implementation (`anza-xyz/sbpf` and Agave's
program runtime) closely enough that compute-unit totals come out the same;
the test suite holds it to the numbers Agave reports for lean-svm's
examples.

Both calling conventions for cross-program calls are provided: the C one
(`sol_invoke_signed_c`, used by lean-svm and Pinocchio programs) and the Rust
one (`sol_invoke_signed_rust`, used by Anchor and `solana-program`).

-/


namespace Sbpf

-- ---------------------------------------------------------------- execution

/-- Replaces bytes that are not printable ASCII, so program output can become a `String`. -/
def printable (b : ByteArray) : String := Id.run do
  let mut out := ByteArray.emptyWithCapacity b.size
  for c in b do
    out := out.push (if c >= 32 && c < 127 then c else 63)
  return String.fromUTF8! out

def hex64 (v : UInt64) : String := Id.run do
  let mut s := "0x"
  let mut started := false
  for i in [0:16] do
    let d := (v >>> (60 - 4 * i).toUInt64) &&& 15
    if d != 0 || started || i == 15 then
      started := true
      s := s.push (Char.ofNat (if d < 10 then 48 + d.toNat else 87 + d.toNat))
  return s

/-- Cost of a memory operation over `n` bytes: Solana charges per 250 bytes, at least 10. -/
def memCost (n : UInt64) : UInt64 := if n / 250 > 10 then n / 250 else 10

def clockBytes (c : Clock) : ByteArray :=
  Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (ByteArray.emptyWithCapacity 40) c.slot)
    c.epochStartTimestamp) c.epoch) c.leaderScheduleEpoch) c.unixTimestamp

/-- A sysvar's serialized form, by its address; empty if it is not one a program can ask for by address. -/
def sysvarBytes (m : Machine) (name : ByteArray) : ByteArray :=
  if name == clockSysvar then clockBytes m.clock
  else if name == rentSysvar then m.sysvars.rent
  else if name == epochScheduleSysvar then m.sysvars.epochSchedule
  else if name == epochRewardsSysvar then m.sysvars.epochRewards
  -- these two are lists in a buffer of fixed size, and a program may ask for any part of the buffer
  else if name == slotHashesSysvar then zeros m.sysvars.slotHashes (20488 - m.sysvars.slotHashes.size)
  else if name == stakeHistorySysvar then zeros m.sysvars.stakeHistory (16392 - m.sysvars.stakeHistory.size)
  else if name == lastRestartSlotSysvar then Wire.putU64 (ByteArray.emptyWithCapacity 8) m.sysvars.lastRestartSlot
  else ByteArray.empty

/-- A sysvar's place in `Sysvars.missing`: the number of its own system call, or (for the two that have none) 50 and 51. -/
def sysvarBit (name : ByteArray) : UInt64 :=
  if name == clockSysvar then sysClock else if name == rentSysvar then sysRent
  else if name == epochScheduleSysvar then sysEpochSchedule else if name == epochRewardsSysvar then sysEpochRewards
  else if name == lastRestartSlotSysvar then sysLastRestart else if name == slotHashesSysvar then 50
  else if name == stakeHistorySysvar then 51 else 63

def Machine.lacks (m : Machine) (bit : UInt64) : Bool := (m.sysvars.missing >>> bit) &&& 1 == 1

/-- A sysvar as a Rust program holds it in memory, which is what the
dedicated system calls copy out. It differs from the serialized form only by
alignment padding. -/
def sysvarInMemory (m : Machine) (id : UInt64) : ByteArray :=
  if id == sysClock then clockBytes m.clock
  else if id == sysRent then zeros m.sysvars.rent 7
  else if id == sysEpochSchedule then
    let s := m.sysvars.epochSchedule
    zeros (s.extract 0 17) 7 ++ s.extract 17 33
  else if id == sysEpochRewards then zeros m.sysvars.epochRewards 15
  else Wire.putU64 (ByteArray.emptyWithCapacity 8) m.sysvars.lastRestartSlot

/-- How a refused access of `len` bytes at `addr` ends the program: its status, error code and detail.
In an account's space the validators say what was wrong (the account may not be changed, or has less
data than the program reached for); anywhere else it is a plain access violation. -/
def refusal (input : Input) (addr : UInt64) (len : Nat) (write : Bool) : UInt64 × UInt64 × String :=
  let why := if addr >>> 32 == 4 then input.why (addr &&& 0xFFFFFFFF).toNat len write else 0
  if why == 1 then (accountRule, 0, ruleReadOnly)
  else if why == 2 then (accountRule, 0, ruleData)
  else if why != 0 then (programFailed, why <<< 32, "")
  else (accessViolation, 0, s!"at address {hex64 addr}")

/-- How far into the stack (a program's memory starts with it) a write of `len` bytes at index `idx`
reaches: 0 if it begins past it. -/
@[inline] def stackReach (idx len : Nat) : Nat :=
  if idx < stackBytes then (if len < stackBytes then idx + len else stackBytes) else 0

mutual

/-- One program calling another (`sol_invoke_signed_c`, or `sol_invoke_signed_rust`
when `rust` is set: the same call with differently laid out arguments). `st` and `mem` are
the caller's; the result is the state after the callee ran (at `depth`) and the caller's
memory with the callee's changes written back.

The steps mirror Agave's: charge for the call; read the instruction, the
caller's account views and its signer seeds; check that every right the
callee is given is one the caller has (or that a seed-derived address
provides); copy the caller's pending changes into the account store; run the
callee; copy what the callee changed back into the caller's memory. -/
partial def invoke (m : Machine) (st0 : State) (callerId : ByteArray) (callerMetas : Array Meta)
    (entry : Array Account) (p : Program) (mem0 : ByteArray) (input0 : Input)
    (callAddr infosAddr infosLen seedsAddr seedsLen : UInt64) (depth : Nat) (rust : Bool) : State × ByteArray × Input := Id.run do
  let mut st := st0.charge 946
  let mut mem := mem0
  let mut input := input0
  -- (the accounts' own bytes are read and written as the runtime does it, whatever of them the program may reach)
  let plain := input0.plain
  match readCall p mem input callAddr rust, readInfos p mem input infosAddr infosLen rust with
  | some call, some infos =>
    st := st.charge (call.data.size.toUInt64 / 250 + call.refs.size.toUInt64 * 34 / 250 + infos.size.toUInt64 * 80 / 250)
    -- addresses the caller can sign for because it derived them from seeds
    let mut derived : Array ByteArray := Array.emptyWithCapacity 2
    if seedsLen > 16 then
      return (st.stop invalidSeeds "too many signers", mem, input)
    for i in [0:seedsLen.toNat] do
      match readBytes p mem input (seedsAddr + 16 * i.toUInt64) 16 with
      | none => return (st.stop accessViolation "signer seeds are not readable", mem, input)
      | some pair =>
        match readSlices p mem input (Wire.u64 pair 0) (Wire.u64 pair 8) with
        | none => return (st.stop accessViolation "signer seeds are not readable", mem, input)
        | some seeds =>
          match createProgramAddress seeds callerId with
          | none => return (st.stop invalidSeeds "", mem, input)
          | some address => derived := derived.push address
    -- the callee's account references, each checked against what the caller holds
    let mut metas : Array Meta := Array.emptyWithCapacity call.refs.size
    for ref in call.refs do
      let (key, flags) := ref
      let index := findAccount st.accounts key
      if index == notFound then
        return (st.stop missingAccount (Base58.encode key), mem, input)
      let held := rights callerMetas index
      let mut maySign := held &&& 2 != 0
      for d in derived do
        if d == key then
          maySign := true
      let wantSign := flags &&& 2 != 0
      let wantWrite := flags &&& 4 != 0
      if held == 0 then
        return (st.stop missingAccount (Base58.encode key), mem, input)
      if (wantSign && !maySign) || (wantWrite && held &&& 4 == 0) then
        return (st.stop privilegeEscalation (Base58.encode key), mem, input)
      metas := metas.push ⟨index, wantSign, wantWrite⟩
    -- the program called must itself be among the transaction's accounts
    if findAccount st.accounts call.programId == notFound then
      return (st.stop unknownProgram (Base58.encode call.programId), mem, input)
    -- a reference repeated with different rights gets the union of them
    let asked := metas
    metas := Array.emptyWithCapacity asked.size
    for mt in asked do
      let r := rights asked mt.index
      metas := metas.push ⟨mt.index, r &&& 2 != 0, r &&& 4 != 0⟩
    -- the caller may have changed accounts since it started: bring the store up to date
    for hi : i in [0:metas.size] do
      let index := (metas[i]'(hi.upper)).index
      if ha : !(isRepeat metas i) ∧ index < st.accounts.size then
        let account := st.accounts[index]'(ha.2)
        if account.executable then
          st := st.charge (account.data.size.toUInt64 / 250)
        else
          match findInfo infos account.key with
          | none => return (st.stop missingAccount (Base58.encode account.key), mem, input)
          | some info =>
            st := { st with units := st.units + info.dataLen / 250 }
            -- Usually the caller has changed nothing since the account was last brought up to date, and
            -- its view holds exactly what the account does: seen by comparing in place, nothing copied.
            if info.dataLen == account.data.size.toUInt64 && account.owner.size == 32
                && holds p mem plain info.lamportsAddr (Wire.putU64 (ByteArray.emptyWithCapacity 8) account.lamports)
                && holds p mem plain info.ownerAddr account.owner && holds p mem plain info.dataAddr account.data then
              if account.data.size > (accountOf entry index).data.size + maxGrowth then
                return (st.stop invalidRealloc "", mem, input)
            else match readBytes p mem plain info.lamportsAddr 8, readBytes p mem plain info.ownerAddr 32,
                readBytes p mem plain info.dataAddr info.dataLen with
            | some balance, some owner, some data =>
              let lamports := Wire.u64 balance 0
              let why := changeError callerId (rights callerMetas index &&& 4 != 0) account lamports owner data
              if why != "" then
                return (st.stop accountRule why, mem, input)
              if data.size > (accountOf entry index).data.size + maxGrowth then
                return (st.stop invalidRealloc "", mem, input)
              st := { st with accounts := st.accounts.set index { account with lamports := lamports, owner := owner, data := data } ha.2 }
            | _, _, _ => return (st.stop accessViolation "an account view points outside the caller's memory", mem, input)
    if st.units > m.budget then
      return ({ st with units := m.budget, status := meterExceeded }, mem, input)
    -- run the callee
    let handed := st.accounts
    st := execute m st call.programId metas call.data depth
    if st.status != finished then
      return (st, mem, input)
    -- what the callee changed becomes visible in the caller's memory
    for hi : i in [0:metas.size] do
      let mt := metas[i]'(hi.upper)
      let index := mt.index
      let account := accountOf st.accounts index
      if !(isRepeat metas i) && mt.writable && !account.executable then
        match findInfo infos account.key with
        | none => return (st.stop missingAccount (Base58.encode account.key), mem, input)
        | some info =>
          let size := account.data.size.toUInt64
          if account.data.size > (accountOf entry index).data.size + maxGrowth then
            return (st.stop invalidRealloc "", mem, input)
          let balanceAt := writable p plain info.lamportsAddr 8
          let ownerAt := writable p plain info.ownerAddr 32
          -- (as far as the account's data, its view's length or what of its room the caller can reach goes:
          -- the data is copied there and the rest cleared below. Where all three are 0, nothing is.)
          let start := if info.dataAddr >>> 32 == 4 then (info.dataAddr &&& 0xFFFFFFFF).toNat else 0
          let reached := input.present start
          let span := max (max size info.dataLen) reached.toUInt64
          let dataAt := writable p plain info.dataAddr span
          if !(Wire.ok balanceAt) || !(Wire.ok ownerAt) || !(Wire.ok dataAt) then
            return (st.stop accessViolation "an account view points outside the caller's memory", mem, input)
          -- (an account the callee left as it was handed over is in the caller's memory already)
          let was := accountOf handed index
          if account.lamports != was.lamports || account.owner != was.owner || account.data != was.data then
            mem := storeAt mem balanceAt 8 account.lamports
            mem := account.owner.copySlice 0 mem ownerAt 32
            mem := account.data.copySlice 0 mem dataAt account.data.size
          -- what of the account's room the caller can reach is now exactly its data: the rest is cleared
          input := input.resized start account.data.size (if rights callerMetas index &&& 4 == 0 then 1 else if account.owner != callerId then 2 else 0)
          mem := fill mem dataAt account.data.size (if reached > info.dataLen.toNat then reached else info.dataLen.toNat) 0
          if size != info.dataLen then
            -- the account was resized: update both places its length is kept
            let lenInView := writable p plain info.lenAddr 8
            let lenInInput := writable p plain (info.dataAddr - 8) 8
            if !(Wire.ok lenInView) || !(Wire.ok lenInInput) then
              return (st.stop accessViolation "an account view points outside the caller's memory", mem, input)
            mem := storeAt mem lenInView 8 size
            mem := storeAt mem lenInInput 8 size
    return (st, mem, input)
  | _, _ => return (st.stop accessViolation "the arguments of the call are not readable", mem, input)

/-- Processes one instruction: `programId` is run on the accounts `metas`
refers to, with `data`. Returns the state afterwards; if `status` is not
`finished` the instruction failed and the caller discards the changes. -/
partial def execute (m : Machine) (st0 : State) (programId : ByteArray) (metas : Array Meta)
    (data : ByteArray) (depth : Nat) : State := Id.run do
  -- (a transaction may run 64 instructions, counting those its programs call)
  if st0.trace.size >= 64 then
    return refused st0 "MaxInstructionTraceLengthExceeded"
  if depth > maxInstructionDepth + (if Features.has m.features Features.cpiNesting8 then 4 else 0) then
    return st0.stop callDepthExceeded "programs called one another more levels deep than allowed"
  let frame := st0.trace.size
  -- every instruction, called or not, starts with no return data: what an earlier one set is gone, so a
  -- caller that asks after a call to a program that set none finds none (Agave clears it before each)
  let st0 := { st0 with trace := st0.trace.push ⟨depth, programId, metas, data, 0⟩, returnData := ByteArray.empty }
  if programId == systemProgram || programId == computeBudgetProgram || programId == loaderId || programId == loaderV1
      || programId == loaderV2 || programId == voteProgram || programId == zkProofProgram
      || (programId == Features.zkTokenProgram && Features.has m.features Features.zkToken) then
    -- built into the runtime. The compute budget program's work is done before the transaction runs, and the
    -- two older loaders no longer accept instructions.
    let after := if programId == systemProgram then systemInstruction m st0 metas data
      else if programId == loaderId then loaderInstruction m st0 metas data
      else if programId == voteProgram then voteInstruction m st0 metas data
      else if programId == zkProofProgram then zkInstruction st0 metas data
      else if programId == computeBudgetProgram then st0.charge 150
      else if programId == Features.zkTokenProgram then st0
      else refused (st0.charge (if programId == loaderV2 then 570 else 1140)) "UnsupportedProgramId"
    if after.units > m.budget then
      return { after with units := m.budget, status := meterExceeded }.spent frame st0.units
    return after.spent frame st0.units
  let which := m.find programId
  if h : which < m.programs.size then
    return (runProgram m st0 (m.programs[which]'h) programId metas data depth).spent frame st0.units
  else
    return st0.stop unknownProgram (Base58.encode programId)

/-- `execute` for a program that is deployed: `loaded`, the one registered under `programId`. -/
partial def runProgram (m : Machine) (st0 : State) (loaded : Program) (programId : ByteArray) (metas : Array Meta)
    (data : ByteArray) (depth : Nat) : State := Id.run do
  let entry := st0.accounts
  -- which of the instruction's accounts repeat an earlier one
  let repeated := repeats metas
  let mut entrySum : UInt64 := 0
  for hi : i in [0:metas.size] do
    if !(if h : i < repeated.size then repeated[i] else false) then
      entrySum := entrySum + (accountOf entry (metas[i]'(hi.upper)).index).lamports
  if loaded.error != "" then
    return st0.stop unsupportedInstruction loaded.error
  if m.clock.slot < loaded.since then
    return refused st0 "UnsupportedProgramId"
  -- (the bank lets a transaction ask for at most 256 KiB)
  if m.heap > 262144 then
    return refused st0 "InvalidInstructionData"
  let p : Program := { loaded with heap := m.heap }
  let ⟨accounts0, units0, logs0, returnData0, _, _, _, trace0, _⟩ := st0
  let mut accounts := accounts0
  -- a heap beyond the first 32 KiB costs 8 units per further 32 KiB
  let mut units := Fast.hot (units0 + ((p.heap + 32767) / 32768 - 1).toUInt64 * 8)
  let mut logs := logs0
  let mut returnData := returnData0
  let mut trace := trace0
  let budget := m.budget

  -- The program's memory: stack, heap, then its input. The stack and the heap start as zeros, and the
  -- input is written straight after them.
  let packedInput := if p.packed then serializePacked accounts metas data programId else ByteArray.empty
  -- (and, once the chain gives programs their accounts' addresses, those after its own address)
  let tail := if !p.packed && Features.has m.features Features.accountPointers then pointers accounts metas data else ByteArray.empty
  let inputSize := if p.packed then packedInput.size.toUInt64 else serializedSize accounts metas repeated data + tail.size.toUInt64
  -- (the array the last run at this depth left, zeroed where it may not be zeros: see the end)
  let mut mem := Fast.scratch (stackBytes + p.heap) ((stackBytes + p.heap).toUInt64 + inputSize + 64).toNat depth stackBytes
  -- how far into the stack this run writes: the stores and system calls noted, the frames its calls
  -- reach, and all of it if it calls another program (which writes back into this one's memory)
  let mut stackHigh : Nat := 0
  let mut deepest : UInt64 := 0
  let mut invoked := false
  mem := if p.packed then mem ++ packedInput else serializeOnto mem accounts metas data programId ++ tail
  let mut input : Input := ⟨mem.size - (stackBytes + p.heap), zonesOf accounts metas repeated programId p.packed⟩
  -- The registers, and after them what the program's translation into machine code keeps (`Jit`: the
  -- layout of `cpu`), which includes the saved registers of every call in progress inside the program.
  let mut regs := Vector.replicate Jit.cpuWords (0 : UInt64)
  regs := regs.set 1 inputStart (by decide)
  -- the second register points at the instruction's data in the input (its length sits just before it)
  regs := regs.set 2 (inputStart + (input.len - tail.size - 32 - data.size).toUInt64) (by decide)
  -- What the versions of sBPF change. In 1 and 2 a function moves the stack pointer itself. 2 re-encodes
  -- arithmetic and memory instructions. 3 goes back to version 0's instructions and adds 32-bit conditional
  -- jumps, calls that are either relative or name a system call by hash, and the stricter file format.
  let ownStack := p.version == 1 || p.version == 2
  let v2 := p.version == 2
  let v3 := p.version >= 3
  regs := regs.set 10 (stackStart + (if ownStack then stackBytes else frameBytes).toUInt64) (by decide)
  -- how much of the heap the old allocation call has handed out
  let mut allocated : UInt64 := 0
  -- (saved r6..r9, frame pointer and return address of every active call are in `regs`, at `Jit.frame`)
  let mut calls : UInt64 := 0
  let mut pc := Fast.hotNat p.entry
  let code := p.code
  -- (as long as `p.count`: a word, a system call and a callee for each instruction)
  let count := min code.size (min p.syscalls.size p.calls.size)
  let heapSize := p.heap
  let mut status := finished
  let mut r0 : UInt64 := 0
  let mut detail := ""
  -- The program's translation into machine code, if it has one and may be used. It does what the loop
  -- below does, for as long as nothing unusual comes up, and comes back naming the instruction that it
  -- left undone; the loop carries that one out and hands back. Reads of the program's file are limited
  -- to what the file really holds: the loop reads zeros beyond it, the translation must not go there.
  let mut native := if m.interpret then 0 else p.native
  -- (the instruction a run was last translated for: the code must not come back missing it again)
  let mut translatedAt := count
  if native != 0 then
    let held := if p.elf.size > p.roFile then p.roLow + (p.elf.size - p.roFile) else p.roLow
    regs := Jit.prepare regs budget heapSize input.len p.roRegion p.roLow (if p.roHigh < held then p.roHigh else held) p.roFile
    -- (of the input, the translation is given one stretch at a time: the one last used)
    regs := Jit.window regs heapSize (input.stretch 0)
  repeat
    -- The machine code is entered at any instruction it can carry out; it comes back at one it cannot,
    -- or at one where nothing has been translated yet: then the run that begins there is translated and
    -- the code entered again.
    if hn : native != 0 ∧ pc < count then
      have hpc : pc < code.size ∧ pc < p.syscalls.size ∧ pc < p.calls.size := by omega
      if Jit.classOf (code[pc]'hpc.1) pc count (p.syscalls[pc]'hpc.2.1) (p.calls[pc]'hpc.2.2) p.version.toUInt64 < 2 then
        regs := ((((regs.set Jit.cPc pc.toUInt64 (by decide)).set Jit.cUnits units (by decide)).set Jit.cCalls calls (by decide))
          ).set Jit.cMissing 0 (by decide)
        let (cpu, memory) := Fast.run native regs.toArray mem p.elf
        mem := memory
        -- (the translation changes words of `cpu`, never how many there are)
        if hc : cpu.size = Jit.cpuWords then
          regs := ⟨cpu, hc⟩
        else
          status := runtimeError
          break
        pc := (regs[Jit.cPc]'(by decide)).toNat
        units := regs[Jit.cUnits]'(by decide)
        calls := regs[Jit.cCalls]'(by decide)
        -- (what the machine code wrote in the stack: the frames its calls reached, and its other stores,
        -- by address while this array is where it is)
        deepest := max deepest (regs[Jit.cDeepest]'(by decide))
        let top := regs[Jit.cStackTop]'(by decide)
        let stackBase := regs[Jit.cBase + 2]'(by decide)
        -- (a program that moves its own stack pointer may have written anywhere in it)
        if ownStack then
          stackHigh := stackBytes
        if top != 0 then
          stackHigh := max stackHigh (if top >= stackBase && top - stackBase < stackBytes.toUInt64 then (top - stackBase).toNat + 8 else stackBytes)
          regs := regs.set Jit.cStackTop 0 (by decide)
        if regs[Jit.cMissing]'(by decide) != 0 then
          if hq : pc < count then
            have hqc : pc < code.size ∧ pc < p.syscalls.size ∧ pc < p.calls.size := by omega
            if Jit.classOf (code[pc]'hqc.1) pc count (p.syscalls[pc]'hqc.2.1) (p.calls[pc]'hqc.2.2) p.version.toUInt64 < 2 then
              if pc != translatedAt && p.extend pc then
                translatedAt := pc
                continue
              -- (no room, or refused: the rest of this run is the interpreter's)
              native := 0
    if units >= budget then
      status := budgetExceeded
      break
    if hp : pc >= count then
      status := executionOverrun
      break
    else
      have hpc : pc < code.size ∧ pc < p.syscalls.size ∧ pc < p.calls.size := by omega
      units := units + 1
      let word := Fast.hot (code[pc]'(hpc.1))
      -- the instruction: opcode, two registers, a 16-bit offset, a 32-bit constant
      let opc := word &&& 0xFF
      let dst := ((word >>> 8) &&& 15).toNat
      let src := ((word >>> 12) &&& 15).toNat
      let off := sext16 ((word >>> 16) &&& 0xFFFF)
      let imm32 := word >>> 32
      let imm := sext32 imm32
      have hd : dst < Jit.cpuWords := Jit.mask_lt _
      have hs : src < Jit.cpuWords := Jit.mask_lt _
      if dst > 10 || src > 10 then
        status := unsupportedInstruction
        break
      let cls := opc &&& 7
      let op := opc &&& 0xf0
      let mut next := pc + 1
      if v2 && (cls == 4 || cls == 7) && (op == 0x20 || op == 0x30 || op == 0x80 || op == 0x90) then
        -- from v2 the memory instructions use the encodings multiply, divide, negate and modulo had:
        -- loads in the 32-bit class, stores in the 64-bit class, 1, 2, 4 or 8 bytes
        let size := if op == 0x90 then 8 else if op == 0x80 then 4 else if op == 0x30 then 2 else 1
        if cls == 4 && opc &&& 8 == 0 then
          status := unsupportedInstruction
          break
        let addr := (if cls == 4 then regs[src] else regs[dst]) + off
        let inInput := addr >>> 32 == 4
        let mut idx := locate p input addr size (cls == 7)
        if !(Wire.ok idx) && cls == 7 && inInput then
          input := input.grown (addr &&& 0xFFFFFFFF).toNat size
          idx := locate p input addr size true
        if !(Wire.ok idx) then
          let (how, code, what) := refusal input addr size (cls == 7)
          status := how
          r0 := code
          detail := if how == accessViolation then s!"{what}, instruction {pc}" else what
          -- (a fault in the program's own instructions costs it all it had left)
          units := budget
          break
        if inInput && native != 0 then
          regs := Jit.moveTo regs heapSize (input.stretch (addr &&& 0xFFFFFFFF).toNat)
        if cls == 4 then
          regs := regs.set dst (loadAt p mem idx size)
        else
          mem := storeAt mem idx size (if opc &&& 8 == 0 then imm else regs[src])
          stackHigh := max stackHigh (stackReach idx size)
      else if v2 && opc == 0xf7 then
        -- sets the upper half of a register: with a 32-bit move, this replaces the two-slot constant load
        regs := regs.set dst (regs[dst] ||| (imm32 <<< 32))
      else if v3 && cls == 6 then
        -- conditional jumps comparing the low 32 bits
        let signed := op == 0x60 || op == 0x70 || op == 0xc0 || op == 0xd0
        if op == 0 || op == 0x80 || op == 0x90 || op > 0xd0 then
          status := unsupportedInstruction
          break
        let b := if opc &&& 8 != 0 then regs[src] else imm
        let x := if signed then sext32 regs[dst] else regs[dst] &&& 0xFFFFFFFF
        let y := if signed then sext32 b else b &&& 0xFFFFFFFF
        if jumpTaken op x y then
          next := (next.toUInt64 + off).toNat
      else if v2 && cls == 6 then
        -- products, quotients and remainders, signed and unsigned, 32 and 64 bits
        let wide := opc &&& 0x10 != 0
        let kind := opc &&& 0xe0
        let signed := kind == 0xa0 || kind == 0xc0 || kind == 0xe0
        let a := regs[dst]
        let b := if opc &&& 8 != 0 then regs[src] else if signed || kind == 0x80 then imm else imm32
        if kind == 0x00 || ((kind == 0x20 || kind == 0xa0) && !wide) then
          status := unsupportedInstruction
          break
        else if kind == 0x80 then
          regs := regs.set dst (if wide then a * b else (a * b) &&& 0xFFFFFFFF)
        else if kind == 0x20 then
          regs := regs.set dst (umulh a b)
        else if kind == 0xa0 then
          regs := regs.set dst (smulh a b)
        else
          let x := if wide then a else if signed then sext32 a else a &&& 0xFFFFFFFF
          let y := if wide then b else if signed then sext32 b else b &&& 0xFFFFFFFF
          if y == 0 then
            status := divideByZero
            break
          if signed && y == 0xFFFFFFFFFFFFFFFF && x == (if wide then 0x8000000000000000 else 0xFFFFFFFF80000000) then
            status := divideByZero
            detail := "the quotient does not fit"
            break
          let r := if kind == 0x40 then x / y else if kind == 0x60 then x % y else if kind == 0xc0 then sdiv x y else srem x y
          regs := regs.set dst (if wide then r else r &&& 0xFFFFFFFF)
      else if cls == 7 || cls == 4 then
        -- arithmetic: 64-bit (class 7) and 32-bit (class 4), operand from a register or the immediate
        let b := if opc &&& 8 != 0 then regs[src] else imm
        let a := regs[dst]
        if opc == 0xdc || (opc == 0xd4 && !v2) then
          -- byte order: `le` truncates, `be` also swaps
          let bytes := if imm32 == 64 then 8 else if imm32 == 32 then 4 else if imm32 == 16 then 2 else 0
          if bytes == 0 then
            status := unsupportedInstruction
            break
          let low := if bytes == 8 then a else a &&& (((1 : UInt64) <<< (8 * bytes).toUInt64) - 1)
          regs := regs.set dst (if opc == 0xdc then bswap low bytes else low)
        else if op > 0xc0 then
          status := unsupportedInstruction
          break
        else if (op == 0x30 || op == 0x90) && (if cls == 7 then b == 0 else b &&& 0xFFFFFFFF == 0) then
          status := divideByZero
          break
        else if v2 then
          -- from v2: subtracting from an immediate computes immediate − register; 32-bit add and subtract
          -- zero-extend their result; a 32-bit move between registers sign-extends
          let swap := op == 0x10 && opc &&& 8 == 0
          let r := if cls == 7 then alu64 op (if swap then b else a) (if swap then a else b)
            else alu32 op (if swap then b else a) (if swap then a else b)
          regs := regs.set dst (if cls == 4 && (op == 0x00 || op == 0x10) then r &&& 0xFFFFFFFF
            else if opc == 0xbc then sext32 r else r)
        else
          regs := regs.set dst (if cls == 7 then alu64 op a b else alu32 op a b)
      else if cls == 5 then
        if opc == 0x05 then
          next := (next.toUInt64 + off).toNat
        else if opc == 0x95 then
          if calls == 0 then
            -- the end of the program: anything but 0 in r0 is the error it returns
            if regs[0]'(by decide) != 0 then
              status := programFailed
              r0 := regs[0]'(by decide)
            break
          -- return from a call inside the program
          calls := calls - 1
          let saved := Jit.frame calls
          have hf : 16 ≤ saved ∧ saved + 5 < Jit.cpuWords := Jit.frame_lt calls
          for hk : k in [0:4] do
            have : k < 4 := hk.upper
            regs := regs.set (6 + k) (regs[saved + k]'(by omega)) (by omega)
          regs := regs.set 10 (regs[saved + 4]'(by omega)) (by omega)
          next := (regs[saved + 5]'(by omega)).toNat
        else if opc == 0x8d || (opc == 0x85 && p.syscalls[pc]'(hpc.2.1) == 0) then
          -- call a function of the program: by symbol, by relative offset, or (callx) through a register,
          -- which the instruction names in a different field in each version
          let through := ((if v2 then word >>> 12 else if v3 then word >>> 8 else imm32) &&& 15).toNat
          have ht : through < Jit.cpuWords := Jit.mask_lt _
          if (opc == 0x8d && through > 10) || (v3 && opc == 0x85 && src != 1) then
            status := unsupportedInstruction
            break
          let target := if opc == 0x8d then (regs[through] - p.textAddr) / 8
            else if !v3 && p.calls[pc]'(hpc.2.2) != 0 then p.calls[pc]'(hpc.2.2) - 1
            else next.toUInt64 + imm
          let saved := Jit.frame calls
          have hf : 16 ≤ saved ∧ saved + 5 < Jit.cpuWords := Jit.frame_lt calls
          for hk : k in [0:4] do
            have : k < 4 := hk.upper
            regs := regs.set (saved + k) (regs[6 + k]'(by omega)) (by omega)
          regs := regs.set (saved + 4) (regs[10]'(by decide)) (by omega)
          regs := regs.set (saved + 5) next.toUInt64 (by omega)
          calls := calls + 1
          deepest := max deepest calls
          if calls == maxDepth.toUInt64 then
            status := callDepthExceeded
            break
          if !ownStack then
            regs := regs.set 10 (regs[10]'(by decide) + frameBytes.toUInt64) (by decide)
          if target >= count.toUInt64 then
            status := executionOverrun
            break
          next := target.toNat
        else if opc == 0x85 then
          -- a system call; arguments in r1..r5, result in r0
          let id := if Features.offered m.features (p.syscalls[pc]'(hpc.2.1)) then p.syscalls[pc]'(hpc.2.1) else sysUnknown
          let a1 := regs[1]'(by decide)
          let a2 := regs[2]'(by decide)
          let a3 := regs[3]'(by decide)
          let a4 := regs[4]'(by decide)
          let a5 := regs[5]'(by decide)
          let mut result : UInt64 := 0
          if id == sysLog then
            units := units + (if a2 > 100 then a2 else 100)
            match readBytes p mem input a1 a2 with
            | none => status := accessViolation
            | some text => logs := logs.push (printable text)
          else if id == sysLog64 then
            units := units + 100
            logs := logs.push s!"{hex64 a1}, {hex64 a2}, {hex64 a3}, {hex64 a4}, {hex64 a5}"
          else if id == sysLogPubkey then
            units := units + 100
            match readBytes p mem input a1 32 with
            | none => status := accessViolation
            | some key => logs := logs.push (Base58.encode key)
          else if id == sysLogUnits then
            units := units + 100
            logs := logs.push s!"consumption: {budget - units} units remaining"
          else if id == sysMemcpy || id == sysMemmove then
            units := units + memCost a3
            input := grownFor input a1 a3
            let dest := writable p input a1 a3
            stackHigh := max stackHigh (stackReach dest (a3).toNat)
            if !(Wire.ok dest) then
              let (how, code, what) := refusal input a1 a3.toNat true
              status := how
              r0 := code
              detail := what
            else match readBytes p mem input a2 a3 with
            | none =>
              let (how, code, what) := refusal input a2 a3.toNat false
              status := how
              r0 := code
              detail := what
            | some bytes => mem := bytes.copySlice 0 mem dest bytes.size
          else if id == sysMemset then
            units := units + memCost a3
            input := grownFor input a1 a3
            let dest := writable p input a1 a3
            stackHigh := max stackHigh (stackReach dest (a3).toNat)
            if Wire.ok dest then
              mem := fill mem dest 0 a3.toNat a2.toUInt8
            else
              let (how, code, what) := refusal input a1 a3.toNat true
              status := how
              r0 := code
              detail := what
          else if id == sysMemcmp then
            -- compares two ranges and stores the difference of the first unequal bytes as an i32
            units := units + memCost a3
            let dest := writable p input a4 4
            stackHigh := max stackHigh (stackReach dest 4)
            match readBytes p mem input a1 a3, readBytes p mem input a2 a3 with
            | some x, some y =>
              if Wire.ok dest then
                let mut diff : UInt64 := 0
                for hi : i in [0:min x.size y.size] do
                  have : i < min x.size y.size := hi.upper
                  let a := x[i]'(by omega)
                  let b := y[i]'(by omega)
                  if a != b then
                    diff := (a.toUInt64 - b.toUInt64) &&& 0xFFFFFFFF
                    break
                mem := storeAt mem dest 4 diff
              else
                status := accessViolation
            | _, _ => status := accessViolation
          else if id == sysSha256 || id == sysKeccak || id == sysBlake3 || id == sysSha512 then
            -- hashes a list of byte ranges: a1 points at (address, length) pairs, a2 counts them
            units := units + 85
            if a2 > 20000 then
              status := accessViolation
            else
              let mut message := ByteArray.empty
              for i in [0:a2.toNat] do
                match readBytes p mem input (a1 + 16 * i.toUInt64) 16 with
                | none => status := accessViolation
                | some pair =>
                  let len := Wire.u64 pair 8
                  units := units + (if len / 2 > 10 then len / 2 else 10)
                  match readBytes p mem input (Wire.u64 pair 0) len with
                  | none => status := accessViolation
                  | some part => message := message ++ part
              let size := if id == sysSha512 then 64 else 32
              let dest := writable p input a3 size.toUInt64
              stackHigh := max stackHigh (stackReach dest (size.toUInt64).toNat)
              if status == finished && Wire.ok dest then
                let digest := if id == sysKeccak then Keccak.hash message else if id == sysBlake3 then Blake3.hash message
                  else if id == sysSha512 then Sha512.hash message else Sha256.hash message
                mem := digest.copySlice 0 mem dest size
              else
                status := accessViolation
          else if id == sysCurveDecompress || id == sysCurvePairing || ((id == sysCurveValidate || id == sysCurveOp) && BlsCalls.group a1 != 0) then
            -- BLS12-381 (`Solana.BlsCalls` says what a call costs, reads and makes); a curve id or an operation
            -- that Agave refuses ends the program
            let kind := if id == sysCurveValidate then 0 else if id == sysCurveOp then 1 else if id == sysCurveDecompress then 2 else 3
            let call := BlsCalls.Call.of kind a1 a2 a3 a4 a5
            units := units + call.units
            if call.units == 0 then
              status := runtimeError
              detail := "ProgramFailedToComplete"
            else if units <= budget then
              let x1 := readBytes p mem input call.src1 call.len1
              let y1 := readBytes p mem input call.src2 call.len2
              match x1, y1 with
              | some x, some y =>
                let (answer, out) := BlsCalls.Call.run kind a1 a2 x y
                result := answer
                let dest := writable p input call.target out.size.toUInt64
                stackHigh := max stackHigh (stackReach dest (out.size.toUInt64).toNat)
                if Wire.ok dest then
                  mem := out.copySlice 0 mem dest out.size
                else
                  let (how, code, what) := refusal input call.target out.size true
                  status := how
                  r0 := code
                  detail := what
              | _, _ =>
                let (how, code, what) := if x1.isNone then refusal input call.src1 call.len1.toNat false
                  else refusal input call.src2 call.len2.toNat false
                status := how
                r0 := code
                detail := what
          else if id == sysCurveValidate then
            -- is this a point of the curve? (a1 = how it is written: 0 Edwards, 1 Ristretto; a2 = the point)
            if a1 <= 1 then
              units := units + (if a1 == 0 then 159 else 169)
              match readBytes p mem input a2 32 with
              | none => status := accessViolation
              | some point => result := if (curvePoint a1 point).isSome then 0 else 1
            else
              status := unsupportedSyscall
              detail := s!"curve {a1} of sol_curve_validate_point is not provided"
          else if id == sysCurveOp then
            -- add, subtract or multiply on the curve: a2 = which, a3 and r4 the operands, r5 where the result goes
            if a1 <= 1 && a2 <= 2 then
              units := units + (if a1 == 0 then (if a2 == 0 then 473 else if a2 == 1 then 475 else 2177) else if a2 == 0 then 521 else if a2 == 1 then 519 else 2208)
              let dest := writable p input a5 32
              stackHigh := max stackHigh (stackReach dest 32)
              -- (one operand at a time: leanc reads an arm written after a nested match as that match's own)
              match readBytes p mem input a3 32 with
              | none => status := accessViolation
              | some left =>
                match readBytes p mem input a4 32 with
                | none => status := accessViolation
                | some right =>
                  if !(Wire.ok dest) then
                    status := accessViolation
                  else if a2 == 2 then
                    -- a scalar (which must be reduced) times a point
                    match curvePoint a1 right with
                    | none => result := 1
                    | some point =>
                      if !(Ed25519.scIsCanonical left) then
                        result := 1
                      else
                        let zero := zeros ByteArray.empty 32
                        let product := Ed25519.doubleScalarMul left (Ed25519.Point.table point) zero (Ed25519.Point.table point)
                        mem := (curveBytes a1 product).copySlice 0 mem dest 32
                  else
                    match curvePoint a1 left, curvePoint a1 right with
                    | some x, some y =>
                      let sum := Ed25519.Point.add x (if a2 == 1 then Ed25519.Point.neg y else y)
                      mem := (curveBytes a1 sum).copySlice 0 mem dest 32
                    | _, _ => result := 1
            else
              status := unsupportedSyscall
              detail := s!"curve {a1}, operation {a2} of sol_curve_group_op is not provided"
          else if id == sysCurveMsm then
            -- a sum of scalars times points on the curve: a2 the scalars, a3 the points, r4 how many, r5 the result
            let count := a4
            if a1 <= 1 && count <= 512 then
              units := units + (if a1 == 0 then 2273 else 2303) + (if a1 == 0 then 758 else 788) * (if count == 0 then 0 else count - 1)
              let dest := writable p input a5 32
              stackHigh := max stackHigh (stackReach dest 32)
              match readBytes p mem input a2 (32 * count), readBytes p mem input a3 (32 * count) with
              | some scalars, some points =>
                if !(Wire.ok dest) then
                  status := accessViolation
                else
                  let zero := zeros ByteArray.empty 32
                  let mut sum := Ed25519.Point.identity
                  let mut valid := true
                  for i in [0:count.toNat] do
                    let scalar := scalars.extract (32 * i) (32 * i + 32)
                    match curvePoint a1 (points.extract (32 * i) (32 * i + 32)) with
                    | none => valid := false
                    | some point =>
                      if !(Ed25519.scIsCanonical scalar) then
                        valid := false
                      else
                        sum := Ed25519.Point.add sum (Ed25519.doubleScalarMul scalar (Ed25519.Point.table point) zero (Ed25519.Point.table point))
                  if valid then
                    mem := (curveBytes a1 sum).copySlice 0 mem dest 32
                  else
                    result := 1
              | _, _ => status := accessViolation
            else
              status := unsupportedSyscall
              detail := s!"curve {a1} of sol_curve_multiscalar_mul is not provided"
          else if id == sysAllocFree then
            -- the allocator older programs call: hands out the heap from its start, never takes anything back
            if a2 == 0 then
              let aligned := if p.packed then allocated else (allocated + 7) / 8 * 8
              if a1 <= p.heap.toUInt64 && aligned + a1 <= p.heap.toUInt64 then
                result := 0x300000000 + aligned
                allocated := aligned + a1
          else if id == sysBn128 then
            -- the alt_bn128 curve: a1 = add (0), multiply (2) or check pairings (3) in the first group, add (4) or
            -- multiply (6) in the second; with 0x80, numbers are least significant byte first. a2, a3 the input; r4 the result
            let op := a1 &&& 0x7F
            let big := a1 < 0x80
            if a1 < 0x100 && (op == 0 || op == 2 || op == 3 || op == 4 || op == 6) then
              let pairs := a3 / 192
              units := units + (if op == 0 then 334 else if op == 2 then 3840 else if op == 4 then 535 else if op == 6 then 15670
                else 36364 + 12121 * (if pairs == 0 then 0 else pairs - 1) + 85 + a3 + 32)
              let outSize : UInt64 := if op == 3 then 32 else if op >= 4 then 128 else 64
              let dest := writable p input a4 outSize
              stackHigh := max stackHigh (stackReach dest (outSize).toNat)
              match readBytes p mem input a2 a3 with
              | none => status := accessViolation
              | some raw =>
                -- the input's size: exact, except that most significant first the first group's may be short
                let size := if op == 0 then 128 else if op == 2 then 96 else if op == 4 then 256 else 160
                if !(Wire.ok dest) then
                  status := accessViolation
                else if units > budget then
                  -- (nothing is computed that the budget cannot pay for)
                  pure ()
                else if op == 3 then
                  if raw.size % 192 != 0 then
                    result := 1
                  else
                    let answer := Bn254.pairingCheck raw big
                    if answer == 2 then
                      result := 1
                    else
                      -- (the answer, 0 or 1, as a 32-byte number)
                      let number := if big then (zeros ByteArray.empty 31).push answer.toUInt8 else zeros (ByteArray.empty.push answer.toUInt8) 31
                      mem := number.copySlice 0 mem dest 32
                else if raw.size > size || ((op >= 4 || !big) && raw.size != size) then
                  result := 1
                else if op >= 4 then
                  match Bn254.g2OfBytes raw 0 big (op == 6) with
                  | none => result := 1
                  | some first =>
                    if op == 6 then
                      mem := (Bn254.g2ToBytes (Bn254.g2Scale (Mont.ofBytes raw 128 big) first) big).copySlice 0 mem dest 128
                    else
                      match Bn254.g2OfBytes raw 128 big false with
                      | none => result := 1
                      | some second => mem := (Bn254.g2ToBytes (Bn254.g2Add first second) big).copySlice 0 mem dest 128
                else
                  let padded := zeros raw (size - raw.size)
                  match Bn254.g1OfBytes padded 0 big with
                  | none => result := 1
                  | some first =>
                    if op == 2 then
                      let product := Bn254.g1Scale (Mont.ofBytes padded 64 big) first
                      mem := (Bn254.g1ToBytes product big).copySlice 0 mem dest 64
                    else
                      match Bn254.g1OfBytes padded 64 big with
                      | none => result := 1
                      | some second => mem := (Bn254.g1ToBytes (Bn254.g1Add first second) big).copySlice 0 mem dest 64
            else
              status := unsupportedSyscall
              detail := s!"operation {a1} of sol_alt_bn128_group_op is not provided"
          else if id == sysBn128Convert then
            -- points of alt_bn128 to half their size and back: a1 = which conversion (with 0x80, numbers least
            -- significant byte first), a2, a3 the input, r4 the result
            let op := a1 &&& 0x7F
            if op > 3 || (a1 > 3 && a1 < 0x80) || a1 > 0x83 then
              status := unsupportedSyscall
              detail := s!"conversion {a1} of sol_alt_bn128_compression is not provided"
            else
              units := units + 100 + (if op == 0 then 30 else if op == 1 then 398 else if op == 2 then 86 else 13610)
              let outSize : UInt64 := if op == 0 then 32 else if op == 3 then 128 else 64
              let dest := writable p input a4 outSize
              stackHigh := max stackHigh (stackReach dest (outSize).toNat)
              match readBytes p mem input a2 a3 with
              | none => status := accessViolation
              | some raw =>
                if !(Wire.ok dest) then
                  status := accessViolation
                else if units > budget then
                  pure ()
                else
                  let converted := if a1 >= 0x80 then Bn254.convertLittle op.toNat raw else Bn254.convert op.toNat raw
                  if converted.size == 0 then
                    result := 1
                  else
                    mem := converted.copySlice 0 mem dest converted.size
          else if id == sysBigModExp then
            -- base ^ exponent mod modulus (SIMD-0529): a1 points at six numbers (the base's address and length,
            -- the exponent's, the modulus's), a2 at where the result goes, as long as the modulus; all little-endian
            units := units + 422
            match readBytes p mem input a1 48 with
            | none => status := accessViolation
            | some params =>
              let baseLen := Wire.u64 params 8
              let expLen := Wire.u64 params 24
              let modLen := Wire.u64 params 40
              if baseLen > 512 || expLen > 512 || modLen > 512 then
                status := runtimeError
                detail := "ProgramFailedToComplete"
              else
                match readBytes p mem input (Wire.u64 params 16) expLen with
                | none => status := accessViolation
                | some exponent =>
                  units := units + (BigModExp.cost baseLen modLen exponent + 188) / 189
                  if units <= budget then
                    let base0 := readBytes p mem input (Wire.u64 params 0) baseLen
                    let modulus0 := readBytes p mem input (Wire.u64 params 32) modLen
                    match base0 with
                    | none => status := accessViolation
                    | some base =>
                      match modulus0 with
                      | none => status := accessViolation
                      | some modulus =>
                        match BigModExp.run base exponent modulus with
                        | none =>
                          -- (an even modulus, or one of 0 or 1)
                          status := runtimeError
                          detail := "ProgramFailedToComplete"
                        | some out =>
                          let dest := writable p input a2 modLen
                          stackHigh := max stackHigh (stackReach dest modLen.toNat)
                          if Wire.ok dest then
                            mem := out.copySlice 0 mem dest out.size
                          else
                            status := accessViolation
          else if id == sysPoseidon then
            -- the Poseidon hash of up to 12 numbers: a1 = which parameters (0), a2 = byte order, a3 the inputs
            -- (address and length pairs), r4 how many, r5 where the 32-byte result goes
            let count := a4
            if a1 != 0 || a2 > 1 || count > 12 then
              status := runtimeError
              detail := "ProgramFailedToComplete"
            else
              units := units + 61 * count * count + 542
              let dest := writable p input a5 32
              stackHigh := max stackHigh (stackReach dest 32)
              match readSlices p mem input a3 count with
              | none => status := accessViolation
              | some inputs =>
                if !(Wire.ok dest) then
                  status := accessViolation
                else
                  let digest := Poseidon.hash inputs (a2 == 0)
                  if digest.size != 32 then
                    result := 1
                  else
                    mem := digest.copySlice 0 mem dest 32
          else if id == sysSecpRecover then
            -- the public key behind an Ethereum-style signature: a1 the hash, a2 which candidate, a3 the signature, r4 where to put the key
            units := units + 25000
            let dest := writable p input a4 64
            stackHigh := max stackHigh (stackReach dest 64)
            match readBytes p mem input a1 32, readBytes p mem input a3 64 with
            | some hash, some signature =>
              if !(Wire.ok dest) then
                status := accessViolation
              else if a2 > 3 then
                result := 2
              else
                let key := Secp256k1.recover hash a2.toNat signature
                if key.size != 64 then
                  result := 3
                else
                  mem := key.copySlice 0 mem dest 64
            | _, _ => status := accessViolation
          else if id == sysClock || id == sysRent || id == sysEpochSchedule || id == sysEpochRewards || id == sysLastRestart then
            -- a sysvar, copied out the way a Rust program holds it in memory
            let bytes := sysvarInMemory m id
            units := units + 100 + bytes.size.toUInt64
            let dest := writable p input a1 bytes.size.toUInt64
            stackHigh := max stackHigh (stackReach dest (bytes.size.toUInt64).toNat)
            -- (aligned as Rust lays the sysvar out: EpochRewards holds a 128-bit number)
            let align : UInt64 := if id == sysEpochRewards then 16 else 8
            if units <= budget && (p.packed || a1 >= inputStart || a1 % align != 0) then
              -- (paid for, then refused: to a program of the first loader, whose memory is not aligned, into the
              -- accounts' memory, or at an address not aligned for the sysvar, as Agave's `get_sysvar`)
              status := runtimeError
              detail := "ProgramFailedToComplete"
            else if Wire.ok dest && m.lacks id then
              status := runtimeError
              detail := "UnsupportedSysvar"
            else if Wire.ok dest then
              mem := bytes.copySlice 0 mem dest bytes.size
            else
              status := accessViolation
          else if id == sysGetSysvar then
            -- part of a sysvar's serialized form: a1 names it, a2 is where to put it, a3 and r4 give offset and length
            let length := a4
            units := units + 100 + (if length / 250 > 10 then length / 250 else 10)
            let dest := writable p input a2 length
            stackHigh := max stackHigh (stackReach dest (length).toNat)
            if units <= budget && (p.packed || a2 >= inputStart) then
              -- (paid for, then refused, as the other sysvar calls)
              status := runtimeError
              detail := "ProgramFailedToComplete"
            else
              match readBytes p mem input a1 32 with
              | none => status := accessViolation
              | some name =>
                let whole := if m.lacks (sysvarBit name) then ByteArray.empty else sysvarBytes m name
                if !(Wire.ok dest) || a3 + length < a3 then
                  status := accessViolation
                else if whole.size == 0 then
                  result := 2
                else if a3 + length > whole.size.toUInt64 then
                  result := 1
                else
                  mem := (whole.extract a3.toNat (a3 + length).toNat).copySlice 0 mem dest length.toNat
          else if id == sysEpochStake then
            -- the stake active in this epoch: the whole cluster's (a1 = 0), or what is delegated to one vote account
            if a1 == 0 then
              units := units + 100
              result := if m.stakes.size >= 8 then Wire.u64 m.stakes 0 else 0
            else
              units := units + 110
              match readBytes p mem input a1 32 with
              | none => status := accessViolation
              | some vote =>
                for k in [0:m.stakes.size / 40] do
                  if Wire.eqAt m.stakes (8 + 40 * k) vote 0 32 then
                    result := Wire.u64 m.stakes (40 + 40 * k)
          else if id == sysSetReturn then
            units := units + 100 + a2 / 250
            match readBytes p mem input a1 a2 with
            | none => status := accessViolation
            | some bytes =>
              if bytes.size > 1024 then
                status := accessViolation
              else
                returnData := programId ++ bytes
          else if id == sysGetReturn then
            -- copies up to a2 bytes of the last return data to a1 and its program to a3; returns its length
            -- (asked for none of it, it writes nothing, not even the program)
            units := units + 100
            if returnData.size > 32 && a2 == 0 then
              result := (returnData.size - 32).toUInt64
            else if returnData.size > 32 then
              let payload := returnData.extract 32 returnData.size
              let n := if a2 < payload.size.toUInt64 then a2 else payload.size.toUInt64
              units := units + (n + 32) / 250
              let dest := writable p input a1 n
              stackHigh := max stackHigh (stackReach dest (n).toNat)
              let idDest := writable p input a3 32
              stackHigh := max stackHigh (stackReach idDest 32)
              if Wire.ok dest && Wire.ok idDest then
                mem := (payload.extract 0 n.toNat).copySlice 0 mem dest n.toNat
                mem := (returnData.extract 0 32).copySlice 0 mem idDest 32
                result := payload.size.toUInt64
              else
                status := accessViolation
          else if id == sysLogData then
            -- binary data for whoever reads the logs (Anchor's events): a1 points at (address, length) pairs
            units := units + 100 + 100 * a2
            match readSlices p mem input a1 a2 with
            | none => status := accessViolation
            | some fields =>
              let mut line := "data:"
              for field in fields do
                units := units + field.size.toUInt64
                line := line ++ " " ++ Base64.encode field
              logs := logs.push line
          else if id == sysRemaining then
            units := units + 100
            result := budget - units
          else if id == sysStackHeight then
            units := units + 100
            result := depth.toUInt64
          else if id == sysSibling then
            -- an earlier instruction at this depth: a1 = how far back (0 = the one before this). A program
            -- calls this twice: first to learn the sizes (written to the header at a2), then with buffers.
            units := units + 100
            let mut found := notFound
            let mut seen : UInt64 := 0
            -- (from the newest back, as far as the instruction that called this one)
            for hj : j in [0:trace.size] do
              have : j < trace.size := hj.upper
              let k := trace.size - 1 - j
              let d := (trace[k]'(by omega)).depth
              if d < depth then
                break
              if d == depth then
                if a1 + 1 == seen then
                  found := k
                  break
                seen := seen + 1
            if hfound : found < trace.size then
              let frame := trace[found]'hfound
              let header := writable p input a2 16
              stackHigh := max stackHigh (stackReach header 16)
              if header > mem.size then
                status := accessViolation
              else if Wire.u64 mem header == frame.data.size.toUInt64 && Wire.u64 mem (header + 8) == frame.metas.size.toUInt64 then
                let idAt := writable p input a3 32
                stackHigh := max stackHigh (stackReach idAt 32)
                let dataAt := writable p input a4 frame.data.size.toUInt64
                stackHigh := max stackHigh (stackReach dataAt (frame.data.size.toUInt64).toNat)
                let metasAt := writable p input a5 (34 * frame.metas.size).toUInt64
                stackHigh := max stackHigh (stackReach metasAt ((34 * frame.metas.size).toUInt64).toNat)
                if Wire.ok idAt && Wire.ok dataAt && Wire.ok metasAt then
                  mem := frame.program.copySlice 0 mem idAt 32
                  mem := frame.data.copySlice 0 mem dataAt frame.data.size
                  -- each account: its address, whether it signs, whether it is writable
                  let mut list := ByteArray.emptyWithCapacity (34 * frame.metas.size)
                  for mt in frame.metas do
                    list := ((list ++ (accountOf accounts mt.index).key).push (if mt.signer then 1 else 0)).push (if mt.writable then 1 else 0)
                  mem := list.copySlice 0 mem metasAt list.size
                else
                  status := accessViolation
              else
                mem := storeAt mem header 8 frame.data.size.toUInt64
                mem := storeAt mem (header + 8) 8 frame.metas.size.toUInt64
              result := 1
          else if id == sysFindAddress || id == sysCreateAddress then
            -- seeds at a1 (a2 of them), program address at a3; results to r4 (and the bump to r5)
            units := units + 1500
            match readSlices p mem input a1 a2, readBytes p mem input a3 32 with
            | some seeds, some owner =>
              let mut address := ByteArray.empty
              let mut bump : UInt64 := 0
              if id == sysCreateAddress then
                match createProgramAddress seeds owner with
                | some found => address := found
                | none => result := 1
              else
                result := 1
                for i in [0:256] do
                  if result == 1 then
                    match createProgramAddress (seeds.push (ByteArray.empty.push (255 - i).toUInt8)) owner with
                    | some found =>
                      address := found
                      bump := (255 - i).toUInt64
                      result := 0
                    | none => units := units + 1500
              if result == 0 then
                let dest := writable p input a4 32
                stackHigh := max stackHigh (stackReach dest 32)
                let bumpDest := if id == sysFindAddress then writable p input a5 1 else 0
                stackHigh := max stackHigh (if id == sysFindAddress then stackReach bumpDest 1 else 0)
                if Wire.ok dest && Wire.ok bumpDest then
                  mem := address.copySlice 0 mem dest 32
                  if id == sysFindAddress then
                    mem := storeAt mem bumpDest 1 bump
                else
                  status := accessViolation
            | _, _ => status := accessViolation
          else if id == sysInvoke || id == sysInvokeRust then
            invoked := true
            let (after, memAfter, inputAfter) := invoke m ⟨accounts, units, logs, returnData, finished, 0, "", trace, ByteArray.empty⟩ programId metas entry
              p mem input a1 a2 a3 a4 a5 (depth + 1) (id == sysInvokeRust)
            mem := memAfter
            input := inputAfter
            if native != 0 then
              regs := Jit.window regs heapSize (input.stretch 0)
            let ⟨accounts1, units1, logs1, returnData1, status1, r01, detail1, trace1, _⟩ := after
            trace := trace1
            accounts := accounts1
            units := units1
            logs := logs1
            returnData := returnData1
            status := status1
            r0 := r01
            detail := detail1
          else if id == sysAbort || id == sysPanic then
            status := aborted
            if id == sysPanic then
              match readBytes p mem input a1 a2 with
              | none => pure ()
              | some file => detail := s!"panicked at {printable file}:{a3}"
          else
            status := unsupportedSyscall
            let mut wanted := if id >= 0x100000000 then s!"with hash {id - 0x100000000}" else "(named in the program's symbols)"
            for name in allSyscallNames do
              if id >= 0x100000000 && murmur3 name.toUTF8 == id - 0x100000000 then
                wanted := name
            detail := s!"the program makes a system call this machine does not provide: {wanted}"
          if status != finished then
            break
          if units > budget then
            -- a system call that the budget cannot pay for uses up whatever was left
            units := budget
            status := meterExceeded
            break
          regs := regs.set 0 result (by decide)
        else if op == 0 || op == 0x80 || op == 0x90 || op > 0xd0 then
          status := unsupportedInstruction
          break
        else
          let b := if opc &&& 8 != 0 then regs[src] else imm
          if jumpTaken op regs[dst] b then
            next := (next.toUInt64 + off).toNat
      else if opc == 0x18 && !v2 then
        -- load a 64-bit constant: two instruction slots
        let upper := if h1 : pc + 1 < count then (code[pc + 1]'(by omega)) >>> 32 else Wire.u32 p.elf (p.textOff + pc * 8 + 12)
        regs := regs.set dst (imm32 ||| (upper <<< 32))
        next := pc + 2
      else if !v2 && (cls == 1 || cls == 2 || cls == 3) then
        -- memory: load (1), store immediate (2), store register (3); width in bits 3-4
        let width := opc &&& 0x18
        let size := if width == 0x18 then 8 else if width == 0x00 then 4 else if width == 0x08 then 2 else 1
        if opc &&& 0xe0 != 0x60 then
          status := unsupportedInstruction
          break
        let addr := (if cls == 1 then regs[src] else regs[dst]) + off
        let inInput := addr >>> 32 == 4
        let mut idx := locate p input addr size (cls != 1)
        if !(Wire.ok idx) && cls != 1 && inInput then
          input := input.grown (addr &&& 0xFFFFFFFF).toNat size
          idx := locate p input addr size true
        if !(Wire.ok idx) then
          let (how, code, what) := refusal input addr size (cls != 1)
          status := how
          r0 := code
          detail := if how == accessViolation then s!"{what}, instruction {pc}" else what
          -- (a fault in the program's own instructions costs it all it had left)
          units := budget
          break
        if inInput && native != 0 then
          regs := Jit.moveTo regs heapSize (input.stretch (addr &&& 0xFFFFFFFF).toNat)
        if cls == 1 then
          regs := regs.set dst (loadAt p mem idx size)
        else
          mem := storeAt mem idx size (if cls == 2 then imm else regs[src])
          stackHigh := max stackHigh (stackReach idx size)
      else
        status := unsupportedInstruction
        break
      pc := next
  if status == unsupportedInstruction && detail == "" then
    detail := s!"at instruction {pc}"
  if status == finished then
    -- the program is done: take its changes to the accounts, if the rules allow them
    let mut o := stackBytes + p.heap + 8
    let mut sum : UInt64 := 0
    for hi : i in [0:metas.size] do
      let mt := metas[i]'(hi.upper)
      let index := mt.index
      if status == finished then
        if ha : o > mem.size ∨ index >= accounts.size ∨ index >= entry.size then
          -- (never: the input was laid out from these accounts, in this memory)
          status := missingAccount
        else if (if h : i < repeated.size then repeated[i] else false) then
          o := o + (if p.packed then 1 else 8)
        else if p.packed then
          -- the first loader's layout: balance and data can change, size and owner cannot
          let account := accounts[index]'(by omega)
          let was := (entry[index]'(by omega)).data.size
          if Wire.u64 mem (o + 43) != was.toUInt64 then
            status := invalidRealloc
          else
            let lamports := Wire.u64 mem (o + 35)
            let contents := mem.extract (o + 51) (o + 51 + was)
            let why := changeError programId mt.writable account lamports account.owner contents
            if why != "" then
              status := accountRule
              detail := why
            else
              accounts := accounts.set index { account with lamports := lamports, data := contents } (by omega)
              sum := sum + lamports
          o := o + was + 92
        else
          let account := accounts[index]'(by omega)
          let was := (entry[index]'(by omega)).data.size
          let len := Wire.u64 mem (o + 80)
          if len > (was + maxGrowth).toUInt64 then
            status := invalidRealloc
          else
            let lamports := Wire.u64 mem (o + 72)
            if lamports == account.lamports && len.toNat == account.data.size && account.owner.size == 32
                && Fast.sameAt mem (o + 40) account.owner 0 32 && Fast.sameAt mem (o + 88) account.data 0 account.data.size then
              -- nothing about it changed (seen where it lies): the account stays the very one it was
              sum := sum + lamports
            else
              let owner := mem.extract (o + 40) (o + 72)
              let contents := mem.extract (o + 88) (o + 88 + len.toNat)
              let why := changeError programId mt.writable account lamports owner contents
              if why != "" then
                status := accountRule
                detail := why
              else
                accounts := accounts.set index { account with lamports := lamports, owner := owner, data := contents } (by omega)
                sum := sum + lamports
          o := o + accountSpan was
    if status == finished && sum != entrySum then
      status := unbalanced
  -- the memory goes back to be used again (`Fast.release`), zeroed next time as far as this run wrote
  let dirty := if invoked || deepest >= maxDepth.toUInt64 then stackBytes
    else min stackBytes (max stackHigh ((deepest.toNat + 1) * frameBytes))
  let image := if m.keepImage && depth == 1 then mem.extract (stackBytes + p.heap) ((stackBytes + p.heap).toUInt64 + inputSize).toNat else ByteArray.empty
  let released := Fast.release mem depth dirty
  return ⟨accounts, units + released, logs, returnData, status, r0, detail, trace, image⟩

end

/-- Processes a top-level instruction. A failed instruction leaves the accounts as they were. -/
def process (m : Machine) (accounts : Array Account) (programId : ByteArray) (metas : Array Meta)
    (data : ByteArray) : State :=
  let st := execute m ⟨accounts, 0, Array.emptyWithCapacity 4, ByteArray.empty, finished, 0, "", Array.emptyWithCapacity 4, ByteArray.empty⟩ programId metas data 1
  if st.status == finished then st else { st with accounts := accounts }

/-- Names for the standard program errors a program returns in `r0`. -/
def errorName (r0 : UInt64) : String :=
  let code := r0 >>> 32
  if r0 == 0 then "success"
  else if r0 &&& 0xFFFFFFFF != 0 && code == 0 then s!"custom error {r0}"
  else if code == 1 then "custom error 0"
  else if code == 2 then "InvalidArgument"
  else if code == 3 then "InvalidInstructionData"
  else if code == 4 then "InvalidAccountData"
  else if code == 5 then "AccountDataTooSmall"
  else if code == 6 then "InsufficientFunds"
  else if code == 7 then "IncorrectProgramId"
  else if code == 8 then "MissingRequiredSignature"
  else if code == 9 then "AccountAlreadyInitialized"
  else if code == 10 then "UninitializedAccount"
  else if code == 11 then "NotEnoughAccountKeys"
  else if code == 18 then "IllegalOwner"
  else if code == 24 then "ArithmeticOverflow"
  else s!"program error {hex64 r0}"

/-- One line describing how an instruction ended. -/
def outcome (st : State) : String :=
  if st.status == finished then "success"
  else if st.status == programFailed then errorName st.r0
  else if st.detail == "" then statusName st.status
  else s!"{statusName st.status}: {st.detail}"

end Sbpf
