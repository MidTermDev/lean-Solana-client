import Parallel

/-! What a worker makes of the accounts the executor sends it (`Parallel.Worker.request`, then
`Parallel.accountsOf`) must be the accounts the executor meant, whatever each was sent as: whole, by address
as a program account of the first two loaders the worker keeps, or by address as an account it holds for
the block. A program account sent as held for the block after the worker was told to forget its programs
was once noted as kept although the worker never kept it; the next transaction then lost that account
(mainnet block 477172274). -/

def key (n : Nat) : ByteArray := (Sbpf.zeros ByteArray.empty 31).push n.toUInt8

def payer : Sbpf.Account := ⟨key 1, Sbpf.systemProgram, 1000000000, ByteArray.empty, false⟩
def program : Sbpf.Account := ⟨key 2, Bank.loaderV2, 3388612899, "code".toUTF8, true⟩

/-- The worker's side: what it keeps of the older loaders' programs, and what it holds for the block. -/
structure Side where
  keys : Array ByteArray
  kept : Array Sbpf.Account
  slots : Array Nat
  holding : Array Sbpf.Account

/-- Sends `accounts` (with `holds` as `Parallel.holdsOf` gives it) from the executor's `w` to the worker `s`,
which then holds them for the block as the transaction leaves them (`after`). Prints whether the worker got
what was meant. -/
def deliver (name : String) (w : Parallel.Worker) (s : Side) (accounts after : Array Sbpf.Account) (holds : Array Bool) :
    IO (Parallel.Worker × Side) := do
  let (w2, b) := w.request (Sbpf.Machine.create ⟨0, 0, 0, 0, 0⟩ 200000) "tx".toUTF8 (Sbpf.zeros ByteArray.empty 32)
    accounts accounts.size (Array.emptyWithCapacity 0) holds
  -- (kind, whether to forget, the transaction, the blockhash: then the accounts)
  let forget := Wire.u8 b 1 == 1
  let (_, o1) := Parallel.bytesAt b 2
  let (_, o2) := Parallel.bytesAt b o1
  let (got, keys, kept, _, missing) := Parallel.accountsOf b o2 (if forget then #[] else s.keys) (if forget then #[] else s.kept) s.slots s.holding
  let mut same := got.size == accounts.size && !missing
  for h : k in [0:got.size] do
    if !(if h2 : k < accounts.size then Parallel.same got[k] accounts[k] && got[k].key == accounts[k].key else false) then
      same := false
  IO.println s!"{name}: {if same then "as meant" else s!"NOT as meant ({got.size} of {accounts.size}, missing {missing})"}"
  let mut slots := s.slots
  let mut holding := s.holding
  for a in after do
    let (s2, h2) := Parallel.cachePut slots holding a
    slots := s2
    holding := h2
  return (w2, ⟨keys, kept, slots, holding⟩)

def main : IO Unit := do
  -- (no rings: nothing is sent)
  let mut w : Parallel.Worker := ⟨⟨0, 0, 0, ⟨0⟩⟩, ⟨0, 0, 0, ⟨0⟩⟩, #[], Parallel.indexOf #[], #[], #[], false⟩
  let mut s : Side := ⟨#[], #[], Array.replicate 64 0, #[]⟩
  let r ← deliver "sent whole" w s #[payer, program] #[payer, program] #[false, false]
  w := r.1
  s := r.2
  let r ← deliver "kept by the worker" w s #[payer, program] #[payer, program] #[false, false]
  w := r.1
  s := r.2
  -- another transaction changed a program of the older loaders: every worker forgets them
  w := { w.withPrograms #[] with held := #[], forget := true }
  let r ← deliver "held for the block after a forget" w s #[payer, program] #[payer, program] #[false, true]
  w := r.1
  s := r.2
  let r ← deliver "the next transaction" w s #[payer, program] #[payer, program] #[false, false]
  w := r.1
  s := r.2
  -- a transaction the worker has in hand sent the program account lamports: it holds that for the block
  let richer := { program with lamports := program.lamports + 1100000 }
  let (_, holding) := Parallel.cachePut s.slots s.holding richer
  s := { s with holding := holding }
  let _ ← deliver "held for the block, newer than kept" w s #[payer, richer] #[payer, richer] #[false, true]
