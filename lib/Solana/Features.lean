import Solana.SbpfBase
import Encoding.Base58
import Double

/-!
# Features: the rules the chain has turned on

The chain's rules change by feature: a new rule ships switched off, and it is switched on for everyone in
the first block of an epoch once its feature account (owned by the Feature program, `00` then nothing)
has been created; that block rewrites the account to say when (`01` and the slot). This client follows
the chain the same way: it reads which features the accounts say are on, turns on the waiting ones where
Agave does, and asks the set whenever a rule depends on one.

`ids` lists every feature Agave 4.4.1 knows that mainnet had not turned on by 2026-11-30 (checked against
the chain): the other 255 it knows were on, and this client simply has their rules. Only features Agave
knows are ever turned on, so the list is part of what makes a bank hash. A set of features is a word:
bit `i` stands for the `i`-th of `ids`.
-/

namespace Features

def ids : Array String := #[
  "DT4n6ABDqs6w4bnfwrXT9rsprcPf6cdDga1egctaPkLC",   --  0 full inflation (devnet and testnet)
  "HTW2pSyErTj4BV6KBM9NZ9VBUJVxt7sacNWcf76wtzb3",   --  1 the sol_blake3 system call
  "zk1snxsc6Fh3wsGNbbHAJNHiJoYgF29mMnTSusGx5EJ",    --  2 the zk token proof program (a no-op)
  "8aXvSuopd1PUj7UhehfXJRg6619RHp8ZvwTyyJHdUYsj",   --  3 (nothing reads it)
  "9onWzzvCzNC2jfhxxeqRgs5q7nFAAKpCUvkj6T6GJK9i",   --  4 (nothing reads it)
  "9LZdXeKGeBV6hRLdxS1rHbHoEUsKqesCC2ZAPTPKJAbK",   --  5 128 accounts a transaction (a rule for blocks, not execution)
  "expH2ppKPW2ANEdEmAjfhSEcnBQJfmoX4FjuNpe9ttg",    --  6 the sol_big_mod_exp system call
  "EaQpmC6GtRssaZ3PCUM5YksGqUdMLeZ46BQXYtHYakDS",   --  7 (nothing reads it)
  "5TuppMutoyzhUSfuYdhgzD47F92GL1g89KpCZQKqedxP",   --  8 the sol_remaining_compute_units system call
  "LoaderV4WasAbandoned11111111111111111111111",    --  9 (no key exists for it)
  "zkNLP7EQALfC1TYeB3biDU7akDckj8iPkvh9y2Mt2K3",    -- 10 (nothing reads it)
  "zkiTNuzBKxrCLMKehzuQeKZyLtX2yvFcEKMML8nExU8",    -- 11 (nothing reads it)
  "chaie9S2zVfuxJKNRGkyTDokLwWxx6kD2ZLsqQHaDD8",    -- 12 (nothing reads it)
  "51VCKU5eV6mcTc9q9ArfWELU2CqDoi13hdAjr6fHMdtv",   -- 13 retransmitters' signatures checked (shreds only)
  "RfEcA95xnhuwooVAhUUksEJLZBF7xKCLuqrJoqk4Zph",    -- 14 (nothing reads it)
  "depVvnQ2UysGrhwdiwU42tCadZL8GcBb1i2GYhMopQv",    -- 15 legacy vote instructions (already refused under Alpenglow)
  "TestFeature11111111111111111111111111111111",    -- 16 (no key exists for it)
  "TestFeature21111111111111111111111111111111",    -- 17 (no key exists for it)
  "B8JJXCy5amZyWG9r7EnUYLwzXSXTxG7GZ1qZ1qggo83g",   -- 18 only sBPF v3 programs deployed
  "ExtendProgCheckedWi11BeDe1eted11111111111111",   -- 19 (no key exists for it)
  "6TkHkRmP7JZy1fdM6fg5uXn76wChQBWGokHBJzrLB3mj",   -- 20 programs call one another 8 deep, not 4
  "turbzzBJLGMJJikLvgCCJu9e1hTmfxwarrbLndYAsK5",    -- 21 Merkle proof sizes checked (shreds only)
  "rntCigrTppP5JdZz7K8TyN9sMzLdAcXp8SejYpVpX6D",    -- 22 rent: 2,575 lamports a byte
  "rntD7invRBswCAdKtRsh1G4psKjrPdS3BKqtnA78C7N",    -- 23 rent: 1,322
  "rntTjNZ9boq8owDxjGVFHPfWNQPDaKiM5JcjxmDGg47",    -- 24 rent: 696
  "Crbnc267wkJvFhYakqwWWX57sx5bkrftJLekzy6yWKLT",   -- 25 block revenue shared with stakers
  "VoteAccount1nitia1izeV211111111111111111111",    -- 26 (no key exists for it)
  "ptr9umikaeAS7ZBBp2fsfRhie16F1V2jCKA2y6gXNAK",    -- 27 accounts' addresses in a program's input
  "s512oDwgx8hjMnaQjXfqqrZroVj4HvC6TkN3iSSWXCh",    -- 28 the sol_sha512 system call
  "rnt8ZQpz2HYhX3DkYBDGjJS1a36mYq69oXka7JrhEdi",    -- 29 rent: back to 6,960
  "FastLeaderHandover11111111111111111111111111",   -- 30 (no key exists for it)
  "FEEXbxUuKobtrt1qNK5pjtzbPQhsppBTrNNG74xu4mai",   -- 31 a fee payer that cannot pay makes a transaction a no-op
  "ddibiks7RHZR69QXYMCmk4EZNt6WckspTqEEWv6cS38",    -- 32 inflation falls twice as fast
  "RMsTKfD6hZnBhhNvgGBeKNrqCNkeoP3DYYxNtcuWtRg",    -- 33 stake that is neither active nor activating earns no reward
  "EhisBfVtGvEA8bVCVN5VMaYEaX6iTfoUrmcDi8LY7Kxy"]   -- 34 an upgrade sizes the program's data to its code

def fullInflation : Nat := 0
def blake3 : Nat := 1
def zkToken : Nat := 2
def bigModExp : Nat := 6
def remainingUnits : Nat := 8
def onlyV3Deployed : Nat := 18
def cpiNesting8 : Nat := 20
def rent2575 : Nat := 22
def rent1322 : Nat := 23
def rent696 : Nat := 24
def revenueSharing : Nat := 25
def accountPointers : Nat := 27
def sha512 : Nat := 28
def rent6960 : Nat := 29
def doubleDisinflation : Nat := 32
def inertStakes : Nat := 33
def programDataLength : Nat := 34

/-- In `Machine.withheld`: the vote program's custom commission collector (SIMD-0232), on mainnet, off. Then a
new identity also collects the block revenue, and the collector cannot be set. -/
def withheldCollector : Nat := 0

def bit (i : Nat) : UInt64 := (1 : UInt64) <<< i.toUInt64
def has (set : UInt64) (i : Nat) : Bool := (set >>> i.toUInt64) &&& 1 == 1

/-- Rules this client does not have yet. Should the chain turn one of them on, the executor stops and says
which, rather than go on to a bank hash that differs. (The ones no key exists for cannot be turned on.) -/
def missing : UInt64 :=
  bit revenueSharing
    ||| bit 26 ||| bit 30 ||| bit 16

def program : ByteArray := Base58.decode "Feature111111111111111111111111111111111111"
def zkTokenProgram : ByteArray := Base58.decode "ZkTokenProof1111111111111111111111111111111"
def nativeLoader : ByteArray := Base58.decode "NativeLoader1111111111111111111111111111111"

/-- The features' addresses, in the order of `ids`. -/
def keys : Array ByteArray := Id.run do
  let mut out : Array ByteArray := Array.emptyWithCapacity ids.size
  for id in ids do
    out := out.push (Base58.decode id)
  return out

/-- When each feature was turned on, as its account (one for each of `keys`, as it was at `slot`) says:
the slot, or 0 if it is off or waiting. -/
def slots (accounts : Array Sbpf.Account) (slot : UInt64) : Array UInt64 := Id.run do
  let mut out : Array UInt64 := Array.emptyWithCapacity accounts.size
  for a in accounts do
    let on := a.owner == program && a.lamports != 0 && a.data.size >= 9 && Wire.u8 a.data 0 == 1
    out := out.push (if on && Wire.u64 a.data 1 <= slot then Wire.u64 a.data 1 else 0)
  return out

/-- The set of the features on, from `slots`. -/
def setOf (slots : Array UInt64) : UInt64 := Id.run do
  let mut set : UInt64 := 0
  for hi : i in [0:slots.size] do
    if slots[i]'hi.upper != 0 && i < 64 then
      set := set ||| bit i
  return set

/-- The first block of an epoch (at `slot`) turns on every feature whose account is waiting: the slots
after, and each such account rewritten to say so (nothing else about it changes). -/
def activate (slots0 : Array UInt64) (accounts : Array Sbpf.Account) (slot : UInt64) : Array UInt64 × Array Sbpf.Account := Id.run do
  let mut slots := slots0
  let mut writes : Array Sbpf.Account := Array.emptyWithCapacity 2
  for hi : i in [0:accounts.size] do
    let a := accounts[i]'hi.upper
    let off := if hs : i < slots.size then slots[i]'hs == 0 else false
    if off && a.owner == program && a.lamports != 0 && a.data.size >= 9 && Wire.u8 a.data 0 == 0 then
      writes := writes.push { a with data := (Wire.putU64 (ByteArray.empty.push 1) slot).copySlice 0 a.data 0 9 }
      slots := if hs : i < slots.size then slots.set i slot hs else slots
  return (slots, writes)

/-- The features of `set`, by address. -/
def names (set : UInt64) : String := Id.run do
  let mut out := ""
  for hi : i in [0:ids.size] do
    if has set i then
      out := out ++ (if out == "" then "" else ", ") ++ ids[i]'hi.upper
  return out

/-- Rent's lamports per byte once the features in `newly` are turned on together, or 0 if none of them
changes it: the lowest of the steps down, unless the return to 6,960 is among them. -/
def perByte (newly : UInt64) : UInt64 :=
  if has newly rent6960 then 6960 else if has newly rent696 then 696 else if has newly rent1322 then 1322
  else if has newly rent2575 then 2575 else 0

/-- The Rent sysvar at `perByte` lamports a byte: its data (the rate, the exemption threshold 1.0 and the
share burned, 50%), and at least the balance that exempts it. -/
def rentAt (old : Sbpf.Account) (perByte : UInt64) : Sbpf.Account :=
  let least := 145 * perByte
  { old with data := (Wire.putU64 (Wire.putU64 ByteArray.empty perByte) 0x3FF0000000000000).push 50,
             lamports := if old.lamports > least then old.lamports else least }

/-- Inflation (initial rate, terminal rate, taper, the foundation's share and its term, all doubles) as
the features leave it: full inflation sets the first three to 8%, 1.5% and 15% and the foundation's to
nothing; the doubled disinflation sets the taper to 30% and moves the initial rate so that the rate where
it was turned on is unchanged. Each applies as of when it was turned on, the later last (in the same epoch,
full inflation first). `year` is the time from inflation's start to the start of the epoch in which the
doubled disinflation was turned on, in years (a double). -/
def inflation (base : ByteArray) (slots : Array UInt64) (year : UInt64) : ByteArray := Id.run do
  let fullAt := if h : fullInflation < slots.size then slots[fullInflation] else 0
  let doubleAt := if h : doubleDisinflation < slots.size then slots[doubleDisinflation] else 0
  let full := Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 ByteArray.empty
    0x3FB47AE147AE147B) 0x3F8EB851EB851EB8) 0x3FC3333333333333) 0) 0
  let mut out := base
  if fullAt != 0 && (doubleAt == 0 || fullAt <= doubleAt) then
    out := full
  if doubleAt != 0 then
    let tapered := Double.mul (Wire.u64 out 0) (Double.pow (Double.sub 0x3FF0000000000000 (Wire.u64 out 16)) year)
    let anchor := if tapered > Wire.u64 out 8 then tapered else Wire.u64 out 8
    let initial := Double.div anchor (Double.pow (Double.sub 0x3FF0000000000000 0x3FD3333333333333) year)
    out := (Wire.putU64 (Wire.putU64 (Wire.putU64 ByteArray.empty initial) (Wire.u64 out 8)) 0x3FD3333333333333) ++ out.extract 24 40
  if fullAt != 0 && doubleAt != 0 && fullAt > doubleAt then
    out := full
  return out

/-- Whether a system call is offered under `set`: three wait for their features. -/
def offered (set : UInt64) (id : UInt64) : Bool :=
  if id == Sbpf.sysBlake3 then has set blake3
  else if id == Sbpf.sysRemaining then has set remainingUnits
  else if id == Sbpf.sysSha512 then has set sha512
  else if id == Sbpf.sysBigModExp then has set bigModExp
  else true

end Features
