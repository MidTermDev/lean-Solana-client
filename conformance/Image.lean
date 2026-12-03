import Solana.Bank
import Encoding.Protobuf
import Encoding.Hex
import RunProgram

/-!
# A program's input, before and after, as the execution model runs it
`build/image PROGRAM.so CASE.fix BEFORE AFTER` runs `PROGRAM.so` (in place of the program the case names) on
the instruction of `CASE.fix` (an InstrFixture of firedancer-io/test-vectors, its input only), through
`Sbpf.execute`, the code that replays mainnet, and writes the program's input region as it was given
(BEFORE) and as the program left it (AFTER); it prints whether the program finished and its r0. The other
half of comparing a compiled program with its source: the source runs on BEFORE, and must leave AFTER.
-/

open Protobuf

def account (b : ByteArray) : Sbpf.Account :=
  let fs := fields b
  ⟨Protobuf.bytes fs 1, Protobuf.bytes fs 6, int fs 2, Protobuf.bytes fs 9, int fs 4 != 0⟩

def part (xs : Array String) (i : Nat) : String := if h : i < xs.size then xs[i] else ""

def main : IO Unit := do
  let mut argv : Array String := Array.emptyWithCapacity 6
  for i in [0:(← Sys.argc)] do
    argv := argv.push (← Sys.arg i)
  if argv.size < 5 then
    IO.println "usage: image PROGRAM.so CASE.fix BEFORE AFTER"
    return
  let elf ← Sys.readFile (part argv 1) 0x1000000
  let input := fields (Protobuf.bytes (fields (← Sys.readFile (part argv 2) 0x8000000)) 2)
  let programId := Protobuf.bytes input 1
  -- the case's accounts, the program's replaced by this code (an executable of the second loader)
  let mut accounts : Array Sbpf.Account := Array.emptyWithCapacity 16
  for b in all input 3 do
    let a := account b
    if a.key != programId then
      accounts := accounts.push a
  accounts := accounts.push ⟨programId, Sbpf.loaderV2, 1, elf, true⟩
  let mut metas : Array Sbpf.Meta := Array.emptyWithCapacity 16
  for m in all input 4 do
    let fs := fields m
    -- (its index among the case's accounts, which are these with the program moved to the end)
    let index := (int fs 1).toNat
    let key := if h : index < (all input 3).size then (account ((all input 3)[index]'h)).key else ByteArray.empty
    metas := metas.push ⟨Bank.find accounts key, int fs 3 != 0, int fs 2 != 0⟩
  let data := Protobuf.bytes input 5
  -- (a slot well after any program of the case was deployed: one may not run in the slot it was deployed in)
  let mut bank := Bank.create ⟨1000000000, 0, 0, 0, 0⟩
  for a in accounts do
    bank := bank.set a
  let mut keys : Array ByteArray := Array.emptyWithCapacity accounts.size
  for a in accounts do
    keys := keys.push a.key
  bank := bank.withPrograms keys true
  let machine := { bank.machine with budget := int input 6, keepImage := true }
  let before := Sbpf.serialize accounts metas data programId
  let st := Sbpf.execute machine ⟨accounts, 0, Array.emptyWithCapacity 8, ByteArray.empty, Sbpf.finished, 0, "", Array.emptyWithCapacity 8, ByteArray.empty⟩
    programId metas data 1
  let _ ← Sys.writeFileAtomic (part argv 3) before
  let _ ← Sys.writeFileAtomic (part argv 4) st.image
  IO.println s!"status {st.status} r0 {st.r0} units {st.units} detail {st.detail}"
