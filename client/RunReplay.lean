import Sys
import Fmt
import Encoding.Base58
import Encoding.Hex
import Encoding.Json
import Solana.Bank
import Solana.Block
import Solana.Accounts
import Solana.Snapshot
import Solana.LtHash
import Solana.LeaderSchedule
import Solana.Alpenglow
import Solana.Epoch
import Solana.Turbine
import Solana.Leader
import Solana.Table
import Ipc
import Parallel
import RunBlock

/-!
# `leansol replay`

Executes blocks against the state a snapshot left, and checks the result
the only way that settles it: the bank hash. After a block, the lattice hash
of all accounts is the parent's with every account the block changed taken
out as it was and put back as it is; hashed with the parent's bank hash, the
number of signatures and the blockhash, it must be the hash in the block's
footer, which the leader computed and signed its shreds over.

The state is the snapshot's store, never written, and an *overlay*: one more
shard of the same kind, holding every account as the replayed blocks left it.
-/

namespace RunReplay

def usage : String :=
  "usage: leansol replay --state DIR --blocks DIR [--count N] [options]\n" ++
  "       leansol replay --state DIR --blocks DIR --live [options]\n" ++
  "\n" ++
  "  --state DIR    the store loaded by `leansol snapshot`\n" ++
  "  --blocks DIR   blocks saved by `leansol block SLOT --save DIR/SLOT.block`, or by a node run with --spool DIR\n" ++
  "  --count N      how many blocks (default 1; with --live, no limit)\n" ++
  "  --live         follow the chain: execute each block in DIR as soon as its parent has been, and take it\n" ++
  "                 as final once a later block's footer proves it is (a certificate signed by enough of the\n" ++
  "                 stake, which is checked); wait for more, fetch the ones that are missing, and save the\n" ++
  "                 state as of the last final block in STATE/live every few minutes, where the next run\n" ++
  "                 with --live goes on from. Blocks are deleted once the state past them is saved. A block\n" ++
  "                 whose bank hash differs is not built on; one the chain makes final stops it.\n" ++
  "  --votes PORT   tell a vote service on 127.0.0.1:PORT (UDP) of each block executed, each block made\n" ++
  "                 final, and the validators of each epoch (written to STATE/replay/signers-EPOCH.bin)\n" ++
  "  --identity FILE with --live: the node's identity key (32 bytes). In the slots the schedule gives it, it\n" ++
  "                 leads: once the vote service finds a window of its ready to be built on (STATE/replay/ready.bin),\n" ++
  "                 it makes each block, executes it, and sends its shreds out; each slot at most once, ever\n" ++
  "                 (the last led is on disk, STATE/replay/led.bin, before its first shred goes)\n" ++
  "  --shadow N     with --live: for every Nth window of four slots, make the block this node would make as\n" ++
  "                 its leader, execute and check it, and say so; nothing is sent or kept. Without --live:\n" ++
  "                 make every Nth block again from its own transactions as this node would lead it, and say\n" ++
  "                 whether all went in and left the accounts as the block did\n" ++
  "  --transactions FILE  with --live: take the transactions the node's TPU passes on in the ring kept in FILE\n" ++
  "                 (the node's --transactions), and put those that may go in the blocks this node leads\n" ++
  "  --until SLOT   with --live: save the state and stop once this slot is reached\n" ++
  "  --resume       without --live: start from the state --live last saved instead of the snapshot's,\n" ++
  "                 leaving it as it is (not while a run with --live is going)\n" ++
  "  --compact      first write the log of changes in STATE/live again with only the latest record of each\n" ++
  "                 account (no executor may be using it); without --blocks, only that\n" ++
  "  --node A:P     with --live: the running node that says where the chain is and whom to ask for blocks\n" ++
  "                 (default 127.0.0.1:9184)\n" ++
  "  --fetchers N   with --live: processes fetching missing blocks (default 24)\n" ++
  "  --workers N    run the transactions of each block on N processes, each as soon as those it depends on\n" ++
  "                 are kept (default 0: here, one after another)\n" ++
  "  --lines        print one line per transaction: its outcome, fee, compute units and balances\n" ++
  "  --results      print each transaction's outcome, fee and compute units (with --workers, in the order\n" ++
  "                 kept)\n" ++
  "  --follow       after a block whose hash differs, continue from the block's own hash\n" ++
  "  --timing       say where each block's time went\n" ++
  "  --interpret    run every program with the interpreter, none as machine code\n" ++
  "  --signatures N check every transaction's signatures, in N other processes, and every footer's\n" ++
  "                 certificate (default 3; 0 = not at all). Not with --live, whose blocks were verified\n" ++
  "                 by whoever saved them and whose certificates are checked as they are relied on\n" ++
  "  --trace N      print the log of transaction N of the first block\n"

def fail (message : String) : IO Unit := do
  IO.eprintln s!"leansol replay: {message}"
  Sys.exit 1

/-- Stops at `slot` for `why`, first saying so in `file` (the status the node publishes, which the site shows
and a watchdog can alert on; "" for none). -/
def stopAt (file : String) (slot : UInt64) (why : String) : IO Unit := do
  if file != "" then
    let _ ← Sys.writeFileAtomic file s!"\{\"slot\": {slot}, \"stopped\": true, \"why\": {Json.quote why}, \"at\": {← Sys.nowMs}}".toUTF8
  fail why

/-- Accounts held in memory as they are now, found by address (`Sbpf.accountAt`). -/
structure Held where
  slots : Array UInt64
  accounts : Array Sbpf.Account
  /-- the bytes of data they hold -/
  bytes : UInt64
  /-- For each account: what it adds to the lattice hash as it is now, where that has been worked out
  (empty where it has not, or the account has changed since). -/
  hashes : Array ByteArray
  /-- For each account: 1 if it has changed since it was last written to a log. -/
  unsaved : Array UInt64
  /-- stake accounts that transactions changed (32 bytes each; see `World.stakeKeys`) -/
  stakes : ByteArray
  /-- how many of them were held, unchanged, when they were last written to a log (`World.save` keeps them,
  so that the blocks after a save do not read them all again) -/
  kept : Nat

def Held.empty (size : Nat) : Held :=
  ⟨Array.replicate size 0, Array.emptyWithCapacity 1024, 0, Array.emptyWithCapacity 1024, Array.emptyWithCapacity 1024, ByteArray.empty, 0⟩

/-- Where the account at `key` is among those held, or `Sbpf.notFound`. -/
def Held.find (l : Held) (key : ByteArray) : Nat := Sbpf.accountAt l.slots l.accounts key

def Held.hashAt (l : Held) (at_ : Nat) : ByteArray := if h : at_ < l.hashes.size then l.hashes[at_] else ByteArray.empty

/-- A table for `accounts` twice the size of `slots`. -/
def relinked (slots : Array UInt64) (accounts : Array Sbpf.Account) : Array UInt64 := Id.run do
  let mut t : Array UInt64 := Array.replicate (slots.size + slots.size + 1024) 0
  for h : k in [0:accounts.size] do
    t := Sbpf.accountLink t accounts (accounts[k]'h.upper).key k
  return t

/-- Holds an account as it is now, with what it adds to the lattice hash (empty if not known); `changed`
says it differs from what the logs and the snapshot have. -/
def Held.keep (l : Held) (a : Sbpf.Account) (changed : Bool) (hash : ByteArray) : Held :=
  let ⟨slots, accounts, bytes, hashes, unsaved, stakes, kept⟩ := l
  let at_ := Sbpf.accountAt slots accounts a.key
  -- (what is held of each account lies side by side: an account held has all of it)
  if h : at_ < accounts.size ∧ at_ < hashes.size ∧ at_ < unsaved.size then
    let before := (accounts[at_]'h.left).data.size.toUInt64
    ⟨slots, accounts.set at_ a h.left, bytes + a.data.size.toUInt64 - before, hashes.set at_ hash h.right.left,
      (if changed then unsaved.set at_ 1 h.right.right else unsaved), stakes, kept⟩
  else
    -- (the table is kept at most half full)
    let room := if accounts.size >= slots.size / 2 then relinked slots accounts else slots
    ⟨Sbpf.accountLink room accounts a.key accounts.size, accounts.push a, bytes + a.data.size.toUInt64, hashes.push hash,
      unsaved.push (if changed then 1 else 0), stakes, kept⟩

def Held.noteHash (l : Held) (key c : ByteArray) : Held :=
  let ⟨slots, accounts, bytes, hashes, unsaved, stakes, kept⟩ := l
  let at_ := Sbpf.accountAt slots accounts key
  ⟨slots, accounts, bytes, (if h : at_ < hashes.size then hashes.set at_ c h else hashes), unsaved, stakes, kept⟩

def Held.staked (l : Held) (key : ByteArray) : Held :=
  let ⟨slots, accounts, bytes, hashes, unsaved, stakes, kept⟩ := l
  ⟨slots, accounts, bytes, hashes, unsaved, stakes ++ key, kept⟩

/-- The store a snapshot left, and what has changed since. Changes stay in memory until `save` writes
them to a log: an account rewritten by every block is then written once. What a block changes is held
apart (`top`) until it is final (`settle`), so that it can be dropped. -/
structure World where
  shards : Array Accounts.Shard
  /-- logs of what has changed since the snapshot, the newest first; `save` writes to the first -/
  overlays : Array Accounts.Shard
  /-- accounts as final blocks left them since the last `save`, and accounts read lately: most of what a
  block touches was touched by the block before it -/
  held : Held
  /-- what each block not yet final under the one being executed changed, the oldest first (`Chain.layers`) -/
  below : Array Held
  /-- what the block being executed changed, and the accounts it read -/
  top : Held
  /-- stake accounts that transactions in final blocks changed since the snapshot (32 bytes each) -/
  stakeKeys : ByteArray

def absent (key : ByteArray) : Sbpf.Account := ⟨key, Sbpf.systemProgram, 0, ByteArray.empty, false⟩

def ofRecord (r : ByteArray) : Sbpf.Account :=
  if r.size < Accounts.headerSize || Accounts.recLamports r == 0 then absent (r.extract 0 32)
  else ⟨r.extract 0 32, r.extract 32 64, Accounts.recLamports r, Accounts.recData r, Accounts.recExecutable r⟩

/-- The account at `key` as it is held, if it is. -/
def World.recent (w : World) (key : ByteArray) : Option Sbpf.Account := Id.run do
  let at_ := w.top.find key
  if h : at_ < w.top.accounts.size then
    return some w.top.accounts[at_]
  for hk : k in [0:w.below.size] do
    have : k < w.below.size := hk.upper
    let l := w.below[w.below.size - 1 - k]'(by omega)
    let at_ := l.find key
    if h : at_ < l.accounts.size then
      return some l.accounts[at_]
  let at_ := w.held.find key
  if h : at_ < w.held.accounts.size then
    return some w.held.accounts[at_]
  return none

/-- The account at `key` as a log has it, or else as the snapshot does. -/
def World.stored (w : World) (key : ByteArray) : IO Sbpf.Account := do
  for overlay in w.overlays do
    let (_, loc) ← overlay.locate ByteArray.empty key 0
    if loc != Accounts.none_ then
      return ofRecord (← overlay.recordAt ByteArray.empty loc)
  let id := Accounts.shardOf key 0 w.shards.size
  if h : id < w.shards.size then
    let shard := w.shards[id]
    let (_, found) ← shard.locate ByteArray.empty key 0
    if found == Accounts.none_ then
      return absent key
    return ofRecord (← shard.recordAt ByteArray.empty found)
  else
    return absent key

/-- The account at `key` as of now: as held, or as a log has it, or else as the snapshot does. -/
def World.get (w : World) (key : ByteArray) : IO Sbpf.Account := do
  match w.recent key with
  | some a => return a
  | none => w.stored key

def heldSlots : Nat := 2097152

/-- How long the log that `save` writes to is. -/
def World.logged (w : World) : UInt64 := if h : 0 < w.overlays.size then w.overlays[0].flushed else 0

/-- With this much held, it is time to `save`. -/
def World.full (w : World) : Bool := w.held.accounts.size >= w.held.kept + 400000 || w.held.bytes > 5000000000

/-- Holds an account as the block being executed leaves it; `changed` says it differs from what the logs and the snapshot have. -/
def World.keep (w : World) (a : Sbpf.Account) (changed : Bool) : World :=
  let ⟨shards, overlays, held, below, top, keys⟩ := w
  ⟨shards, overlays, held, below, top.keep a changed ByteArray.empty, keys⟩

/-- What the account at `key` adds to the lattice hash, if that is known for its present state (else empty). -/
def World.hashOf (w : World) (key : ByteArray) : ByteArray := Id.run do
  let at_ := w.top.find key
  if at_ < w.top.accounts.size then
    return w.top.hashAt at_
  for hk : k in [0:w.below.size] do
    have : k < w.below.size := hk.upper
    let l := w.below[w.below.size - 1 - k]'(by omega)
    let at_ := l.find key
    if at_ < l.accounts.size then
      return l.hashAt at_
  return w.held.hashAt (w.held.find key)

/-- Notes what the account at `key`, as the block being executed leaves it, adds to the lattice hash. -/
def World.noteHash (w : World) (key : ByteArray) (c : ByteArray) : World :=
  let ⟨shards, overlays, held, below, top, keys⟩ := w
  ⟨shards, overlays, held, below, top.noteHash key c, keys⟩

/-- Notes that a transaction changed the stake account at `key`. -/
def World.staked (w : World) (key : ByteArray) : World :=
  let ⟨shards, overlays, held, below, top, keys⟩ := w
  ⟨shards, overlays, held, below, top.staked key, keys⟩

/-- `get`, remembering what was read. -/
def World.fetch (w : World) (key : ByteArray) : IO (World × Sbpf.Account) := do
  match w.recent key with
  | some a => return (w, a)
  | none =>
    let a ← w.stored key
    return (w.keep a false, a)

/-- What one block changed (a `top`, or the oldest of a chain's layers) is final: it is held as final blocks' changes are. -/
def World.settle (w : World) (l : Held) : World := Id.run do
  let ⟨shards, overlays, held0, below, top, keys⟩ := w
  let mut held := held0
  for h : k in [0:l.accounts.size] do
    if h2 : k < l.unsaved.size ∧ k < l.hashes.size then
      held := held.keep (l.accounts[k]'h.upper) (l.unsaved[k]'h2.left == 1) (l.hashes[k]'h2.right)
  return ⟨shards, overlays, held, below, top, keys ++ l.stakes⟩

/-- Every stake account that may be delegated (some more than once): those the snapshot lists and those
transactions changed since. -/
def World.allStakeKeys (w : World) (m : Snapshot.Manifest) : ByteArray := Id.run do
  let mut keys := m.stakeKeys ++ w.stakeKeys
  for l in w.below do
    keys := keys ++ l.stakes
  return keys ++ w.top.stakes

/-- Writes every account that has changed since the last time to the first log, and holds nothing any more. -/
def World.save (w : World) (slot : UInt64) : IO World := do
  if h : w.overlays.size = 0 then
    return w
  else
    let mut overlay := w.overlays[0]'(by omega)
    let mut pending := ByteArray.emptyWithCapacity 4300000
    let held := w.held
    for h2 : k in [0:held.accounts.size] do
      if h3 : k < held.unsaved.size then
        if held.unsaved[k] != 0 then
          let a := held.accounts[k]'h2.upper
          let r := Accounts.recordFrom (a.key ++ a.owner) 0 32 a.lamports Accounts.noRent slot a.executable a.data 0 a.data.size
          let (entry, loc) ← overlay.locate pending a.key 0
          overlay ← overlay.point entry (loc == Accounts.none_) (Accounts.Shard.keyOf r 0) (overlay.flushed + pending.size.toUInt64)
          pending := pending ++ r
          if pending.size >= 4194304 then
            overlay ← overlay.flush pending
            pending := ByteArray.emptyWithCapacity 4300000
    overlay ← overlay.flush pending
    -- (what was held stays held, now as the log has it, while there is room)
    let next := if held.accounts.size < 1000000 && held.bytes < 2000000000 then
        { held with unsaved := Array.replicate held.unsaved.size 0, stakes := ByteArray.empty, kept := held.accounts.size }
      else Held.empty heldSlots
    return ⟨w.shards, w.overlays.set 0 overlay (by omega), next, w.below, w.top, w.stakeKeys⟩

/-- The system calls a program file names that the machine does not provide (for diagnosis). -/
def missingCalls (elf : ByteArray) (found0 : String) : String := Id.run do
  let mut found := found0
  let mut i := 1
  while i < elf.size do
    -- "sol_" after a zero
    if i + 5 < elf.size && Wire.u32 elf i == 0x5F6C6F73 && Wire.u8 elf (i - 1) == 0 then
      let mut j := i
      for h : k in [i:elf.size] do
        if elf[k]'h.upper == 0 || k - i >= 48 then
          break
        j := k + 1
      let name := String.fromUTF8! (elf.extract i j)
      let mut known := false
      for n in Sbpf.syscallNames do
        if n == name then
          known := true
      if !known && RunBlock.findAt found.toUTF8 name.toUTF8 0 == found.toUTF8.size then
        found := found ++ " " ++ name
      i := j
    else
      i := i + 1
  return found

def same (a b : Sbpf.Account) : Bool :=
  a.lamports == b.lamports && a.executable == b.executable && a.owner == b.owner && a.data == b.data

def u64 (v : UInt64) : ByteArray := Wire.putU64 (ByteArray.emptyWithCapacity 8) v

/-- The `SlotHashes` sysvar with one more slot at its front: a count, then (slot, hash) pairs, at most 512, in a buffer of fixed size. -/
def slotHashesWith (old : ByteArray) (slot : UInt64) (hash : ByteArray) : ByteArray := Id.run do
  let count := (Wire.u64 old 0).toNat
  let kept := if count >= 512 then 511 else count
  let mut b := u64 (kept + 1).toUInt64 ++ u64 slot ++ hash
  b := old.copySlice 8 b b.size (40 * kept)
  return Sbpf.zeros b (20488 - b.size)

def clockData (slot epochStart epoch leaderEpoch unix : UInt64) : ByteArray :=
  u64 slot ++ u64 epochStart ++ u64 epoch ++ u64 leaderEpoch ++ u64 unix

/-- The (deprecated, still maintained) `RecentBlockhashes` sysvar with a new blockhash at its front: a count, then up to 150 (hash, lamports per signature) pairs, newest first, in a buffer of 6008 bytes. -/
def recentBlockhashesWith (old blockhash : ByteArray) (lamportsPerSignature : UInt64) : ByteArray := Id.run do
  let count := (Wire.u64 old 0).toNat
  let kept := if count >= 150 then 149 else count
  let mut b := u64 (kept + 1).toUInt64 ++ blockhash ++ u64 lamportsPerSignature
  b := old.copySlice 8 b b.size (40 * kept)
  return Sbpf.zeros b (6008 - b.size)

/-- The `SlotHistory` sysvar with one more slot marked as having a block: a
bit for each of the last 1,048,576 slots, and the next slot expected. Slots
skipped since the last block are cleared. Layout: a presence byte, the
number of 64-bit words (16,384), the words, the number of bits, the next slot. -/
def slotHistoryWith (old : ByteArray) (slot : UInt64) : ByteArray := Id.run do
  if old.size < 131097 then
    return old
  let mut b := old
  let next := Wire.u64 old 131089
  if slot > next && slot - next >= 1048576 then
    -- (every bit cleared)
    b := (Sbpf.zeros ByteArray.empty 131072).copySlice 0 b 9 131072
  else
    let mut skipped := next
    while skipped < slot do
      let at_ := 9 + 8 * ((skipped % 1048576) / 64).toNat
      let word := Wire.u64 b at_ &&& ~~~((1 : UInt64) <<< ((skipped % 1048576) % 64))
      b := Sbpf.storeAt b at_ 8 word
      skipped := skipped + 1
  let at_ := 9 + 8 * ((slot % 1048576) / 64).toNat
  b := Sbpf.storeAt b at_ 8 (Wire.u64 b at_ ||| ((1 : UInt64) <<< ((slot % 1048576) % 64)))
  return Sbpf.storeAt b 131089 8 (slot + 1)

def tokenProgram : ByteArray := Base58.decode "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"
def token2022Program : ByteArray := Base58.decode "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb"
def recentBlockhashesSysvar : ByteArray := Base58.decode "SysvarRecentB1ockHashes11111111111111111111"
def slotHistorySysvar : ByteArray := Base58.decode "SysvarS1otHistory11111111111111111111111111"
def incinerator : ByteArray := Bank.incinerator
def alpenglowFeature : ByteArray := Base58.decode "A1pengvuM6JEcyNuTnMqepBKhwHE3N6PmUrdATGawhJS"

/-- The account holding the rewards an epoch can pay, and the one recording when Alpenglow took over. -/
def voteRewardAccount : ByteArray := (Sbpf.findProgramAddress #["vote_reward_account".toUTF8] alpenglowFeature).1
def genesisCertificate : ByteArray := (Sbpf.findProgramAddress #["carlgration".toUTF8] alpenglowFeature).1

/-- Position of `key` among `keys`, or `Sbpf.notFound`. -/
def keyIndex (keys : Array ByteArray) (key : ByteArray) : Nat := Id.run do
  for h : i in [0:keys.size] do
    if keys[i] == key then
      return i
  return Sbpf.notFound

/-- The stakes recorded for an epoch, or none. -/
def stakesOf (m : Snapshot.Manifest) (epoch : UInt64) : Snapshot.EpochStakes := Id.run do
  for e in m.epochStakes do
    if e.epoch == epoch then
      return e
  return ⟨epoch, 0, Array.emptyWithCapacity 0⟩

/-- Where the chain keeps its clock to the nanosecond: an address derived from the Alpenglow feature's. -/
def nanosecondClock : ByteArray := (Sbpf.findProgramAddress #["alpenclock".toUTF8] alpenglowFeature).1

/-- A block read from the directory. -/
structure Waiting where
  slot : UInt64
  /-- the slot of the block it is built on -/
  parent : UInt64
  /-- its id, by which votes name it -/
  id : ByteArray
  /-- the shred version its leader sent it under -/
  version : UInt64
  /-- what its footer says of an earlier block being final (the slot is 0 if it says nothing, or once
  its certificate has proved bad), and whether the certificate has been checked -/
  final : Alpenglow.Certs
  proven : Bool
  block : Block.Contents
  /-- whether it has been executed ahead of being final (see `Chain`) -/
  executed : Bool
  deriving Inhabited

/-- The block saved for `slot`, or one whose `error` says why not. -/
def savedBlock (blocksDir : String) (slot : UInt64) : IO Waiting := do
  let file ← Sys.readFile s!"{blocksDir}/{slot}.block" 0x8000000
  if file.size < 104 + Shred.dataPayload || (file.size - 104) % Shred.dataPayload != 0 then
    return ⟨slot, 0, ByteArray.empty, 0, Alpenglow.parse ByteArray.empty, false,
      { Block.contents (Array.emptyWithCapacity 0) with error := s!"{blocksDir}/{slot}.block is not a saved block" }, false⟩
  let mut shreds : Array ByteArray := Array.emptyWithCapacity ((file.size - 104) / Shred.dataPayload)
  for k in [0:(file.size - 104) / Shred.dataPayload] do
    shreds := shreds.push (file.extract (104 + Shred.dataPayload * k) (104 + Shred.dataPayload * (k + 1)))
  let block := Block.contents shreds
  let first := Shred.parse (file.extract 104 (104 + Shred.dataPayload))
  let parent := slot - first.parentOffset
  return ⟨slot, parent, Block.id shreds parent block.parentId, first.version, Alpenglow.parse block.certificates, false, block, false⟩

/-- Position in `waiting` of the block for `slot`, or `Sbpf.notFound`. -/
def waitingAt (waiting : Array Waiting) (slot : UInt64) : Nat := Id.run do
  for h : k in [0:waiting.size] do
    if waiting[k].slot == slot then
      return k
  return Sbpf.notFound

/-- Is `slot` between a waiting block and the block that one is built on, so that the chain passed it by? -/
def skipped (waiting : Array Waiting) (slot : UInt64) : Bool := Id.run do
  for w in waiting do
    if w.parent < slot && slot < w.slot then
      return true
  return false

/-- Which block is final after `slot`'s: the one built on it that leads to a block some footer calls
final. Only footers whose certificates are `proven`
(or only those not checked yet) are listened to, the latest first, and the blocks are followed back by
their ids, down to `id`, that of `slot`'s block (empty if not known). Returns the block's position in
`waiting` and that of the footer, or `Sbpf.notFound`; the latest footer that wants, for some slot, another
block than the one held there; and the slot of a block that is needed to tell, or of one held there that
is not the one wanted (0 if none is known to be). -/
def next (waiting : Array Waiting) (slot : UInt64) (id : ByteArray) (proven : Bool) : Nat × Nat × Nat × UInt64 := Id.run do
  let mut found := Sbpf.notFound
  let mut via := Sbpf.notFound
  let mut missing : UInt64 := 0
  let mut against := Sbpf.notFound
  for h : j in [0:waiting.size] do
    let w := waiting[j]
    if w.proven == proven && (if h2 : via < waiting.size then w.slot > waiting[via].slot else true) then
      -- from the block the footer calls final, back from parent to parent
      let mut s := w.final.finalSlot
      let mut wanted := w.final.finalBlock
      for _ in [0:waiting.size] do
        if s > slot then
          let k := waitingAt waiting s
          if h2 : k < waiting.size then
            if waiting[k].id != wanted then
              if missing == 0 || s < missing then
                missing := s
              if (if h3 : against < waiting.size then w.slot > waiting[against].slot else true) then
                against := j
              s := 0
            else if waiting[k].parent == slot then
              if id.size == 0 || waiting[k].block.parentId == id then
                found := k
                via := j
              s := 0
            else
              wanted := waiting[k].block.parentId
              s := waiting[k].parent
          else
            if missing == 0 || s < missing then
              missing := s
            s := 0
  return (found, via, against, missing)

/-- The validators who can certify `slot`: those of its epoch, worked out anew only when the epoch changes. -/
def signersFor (m : Snapshot.Manifest) (known : Alpenglow.Signers) (slot : UInt64) : Alpenglow.Signers :=
  let epoch := if m.slotsPerEpoch == 0 then 0 else slot / m.slotsPerEpoch
  if known.epoch == epoch && known.keys.size != 0 then known else Alpenglow.signers epoch (stakesOf m epoch).voters

/-- A process that fetches blocks. For every slot number it is sent it asks validators for that slot's
block, verifies it (its leader's signature, its proof of history, every transaction signature) and
saves it in the directory, unless it is there already. -/
def fetcher (blocksDir node : String) (leaders : ByteArray) (requests : UInt64) : IO Unit := do
  let seed ← IO.getRandomBytes 32
  let pubkey := Ed25519.publicKey seed
  let port ← Udp.bind 0 0 20
  Sys.setRecvBuffer port.sock 8388608
  let unknown := Sbpf.zeros ByteArray.empty 32
  let mut candidates := ByteArray.empty
  let mut peers : Array RunBlock.Peer := Array.emptyWithCapacity 0
  let mut learned : UInt64 := 0
  repeat
    let request ← Sys.read requests 8
    if request.size != 8 then
      break
    let slot := Wire.u64 request 0
    let path := s!"{blocksDir}/{slot}.block"
    if (← Sys.readFile path 8).size == 0 then
      -- whom to ask: a new sample of the validators every ten minutes
      let now ← Sys.nowMs
      if now - learned > 600000 || peers.size == 0 then
        let (_, keys, sample, _) ← RunBlock.learn node 24
        candidates := keys
        peers := sample
        learned := now
      let (got, asked) ← RunBlock.fetch port seed pubkey peers slot 0 4000
      peers := asked
      let shreds := got.block
      if shreds.size != 0 then
        let leader := LeaderSchedule.leaderAt leaders slot
        let r := if leader.size == 32 then Block.verify shreds leader 0 ByteArray.empty ByteArray.empty
          else Block.verify shreds candidates Wire.bad ByteArray.empty ByteArray.empty
        if r.error != "" then
          IO.eprintln s!"leansol replay: slot {slot} as fetched does not verify: {r.error}"
        else if !(← Sys.writeFileMode path (RunBlock.pack r unknown unknown shreds) 0x1a4) then
          IO.eprintln s!"leansol replay: cannot write {path}"

/-- A process that checks signatures. For every slot number it is sent it reads that block and checks the
signatures of its share of the transactions (every `workers`-th), and answers with how many did not
verify. Executing a block does not depend on its signatures, so this is done beside it, on other cores. -/
def signatureWorker (blocksDir : String) (share workers : Nat) (requests answers : UInt64) : IO Unit := do
  repeat
    let request ← Sys.read requests 8
    if request.size != 8 then
      break
    let block := (← savedBlock blocksDir (Wire.u64 request 0)).block
    let mut bad : UInt64 := if block.error != "" then 0xFFFFFFFF else 0
    for h : t in [0:block.transactions.size] do
      if t % workers == share && !(block.transactions[t].verify) then
        bad := bad + 1
    if !(← Sys.writeFully answers (u64 bad)) then
      break

def delegatedStakesAccount : ByteArray := (Sbpf.findProgramAddress #["reward_epoch_delegated_stakes".toUTF8] alpenglowFeature).1

/-- A validator's commission as the stakes of `epoch` recorded it, or all ones if they do not record the validator. -/
def commissionIn (m : Snapshot.Manifest) (epoch : UInt64) (vote : ByteArray) : UInt64 := Id.run do
  for v in (stakesOf m epoch).voters do
    if v.vote == vote then
      return v.commission
  return 0xFFFFFFFFFFFFFFFF

/-- A stake account delegated in the epoch that ended, as `turn` finds it: its address, its delegation,
its balance and the least it must hold, what it was worth in that epoch and whether it was active or
activating, and the place of its validator among those met. -/
structure Staked where
  key : ByteArray
  delegation : Epoch.Delegation
  balance : UInt64
  minimum : UInt64
  effective : UInt64
  active : Bool
  validator : Nat

/-- What the first block of `epoch` does before its transactions (`Solana.Epoch` has the arithmetic).
`keys` are the addresses of all stake accounts that may be delegated, `supply` and `height` the lamports
in existence and the number of blocks before this one, `blockhash` the parent block's. Returns the
accounts as it leaves them; the supply; the stake rewards that the following blocks pay (56 bytes each:
the stake account, its reward, and the stake and credits it then has), grouped by block, and where each
block's begin; and the stakes of the epoch after this one. -/
def turn (world : World) (machine : Sbpf.Machine) (manifest : Snapshot.Manifest) (keys : ByteArray) (epoch supply height : UInt64)
    (blockhash : ByteArray) : IO (Array Sbpf.Account × UInt64 × ByteArray × Array UInt64 × Snapshot.EpochStakes) := do
  let ended := epoch - 1
  let oldHistory ← world.get Sbpf.stakeHistorySysvar
  -- ---- every delegated stake account, and the validators they are delegated to, as each is first met
  let count := keys.size / 32
  let mut stakes : Array Staked := Array.emptyWithCapacity count
  let mut validators : Array Sbpf.Account := Array.emptyWithCapacity 8192
  let mut validatorSlots : Array UInt64 := Array.replicate 262144 0
  let mut effective : UInt64 := 0
  let mut activating : UInt64 := 0
  let mut deactivating : UInt64 := 0
  for k in [0:count] do
    let a ← world.get (keys.extract (32 * k) (32 * k + 32))
    if a.owner == Bank.stakeProgram && a.lamports != 0 && Epoch.delegated a.data then
      let d := Epoch.delegation a.data
      let (e, warming, cooling) := Epoch.status d ended oldHistory.data
      effective := Alpenglow.saturating effective e
      activating := Alpenglow.saturating activating warming
      deactivating := Alpenglow.saturating deactivating cooling
      let mut v := Sbpf.accountAt validatorSlots validators d.voter
      if v == Sbpf.notFound then
        v := validators.size
        validatorSlots := Sbpf.accountLink validatorSlots validators d.voter v
        validators := validators.push (← world.get d.voter)
      stakes := stakes.push ⟨a.key, d, a.lamports, machine.rentMinimum a.data.size, e, e != 0 || warming != 0, v⟩
  -- the history gains the epoch that ended, and with it each validator's stake in the new epoch is known:
  -- the stake delegated to each validator in the epoch that ended, and in the new one
  let history := Epoch.historyWith oldHistory.data ended effective activating deactivating
  let mut before : Vector UInt64 validators.size := Vector.replicate validators.size 0
  let mut after : Vector UInt64 validators.size := Vector.replicate validators.size 0
  for s in stakes do
    let v := s.validator
    if h : v < validators.size then
      let (e, _, _) := Epoch.status s.delegation epoch history
      before := before.set v (before[v] + s.effective)
      after := after.set v (after[v] + e)
  -- ---- the validators admitted to the epoch after this one: a vote account in today's layout with a BLS
  -- key, stake, and enough lamports to pay its admission and still hold its account
  let admission : UInt64 := 800000000
  let mut admitted : Array Nat := Array.emptyWithCapacity 1024
  let mut isAdmitted : Vector Bool validators.size := Vector.replicate validators.size false
  for h : v in [0:validators.size] do
    have hv : v < validators.size := h.upper
    let a := validators[v]
    if a.owner == Bank.voteProgram && a.data.size == 3762 && Wire.u32 a.data 0 == 3 && Wire.u8 a.data 144 == 1 && after[v] != 0
        && a.lamports >= machine.rentMinimum 3762 + admission then
      -- (kept in order of address, as one of the accounts below lists them: moved down past those after it)
      let mut at_ := admitted.size
      admitted := admitted.push v
      while at_ > 0 do
        if h2 : at_ < admitted.size then
          let u := admitted[at_ - 1]'(by omega)
          if h3 : u < validators.size then
            if Alpenglow.keyBefore a.key validators[u].key then
              admitted := (admitted.set at_ u).set (at_ - 1) v (by simp only [Array.size_set]; omega)
              at_ := at_ - 1
              continue
        break
      isAdmitted := isAdmitted.set v true
  -- ---- every stake account's reward, and what its validator keeps of it
  let mut rows := ByteArray.emptyWithCapacity (56 * stakes.size)
  let mut stakeRewards : UInt64 := 0
  let mut kept : Vector UInt64 validators.size := Vector.replicate validators.size 0
  -- (each admitted validator's commission, as it stood an epoch or two ago, and its last entry of credits)
  let mut terms : Vector UInt64 (4 * validators.size) := Vector.replicate (4 * validators.size) 0
  for v in admitted do
    if h : v < validators.size then
      let a := validators[v]
      let earlier := commissionIn manifest ended a.key
      let later := if earlier != 0xFFFFFFFFFFFFFFFF then earlier else commissionIn manifest epoch a.key
      terms := terms.set (4 * v) (if later != 0xFFFFFFFFFFFFFFFF then later else Wire.u16 a.data 132) (by omega)
      let credits := (Alpenglow.VoteState.parse a.data).credits
      if h2 : credits.size >= 3 then
        for h3 : i in [0:3] do
          have : i < 3 := h3.upper
          terms := terms.set (4 * v + 1 + i) (credits[credits.size - 3 + i]'(by omega)) (by omega)
  for s in stakes do
    let v := s.validator
    if h : v < validators.size then
      let r := Epoch.reward s.delegation ended s.effective s.active s.balance s.minimum isAdmitted[v]
        (terms[4 * v + 1]'(by omega)) (terms[4 * v + 2]'(by omega)) (terms[4 * v + 3]'(by omega)) before[v] (terms[4 * v]'(by omega))
        (Features.has machine.features Features.inertStakes)
      if r.due then
        rows := Wire.putU64 (Wire.putU64 (Wire.putU64 (s.key.copySlice 0 rows rows.size 32) r.staker) r.stake) r.credits
        stakeRewards := stakeRewards + r.staker
        kept := kept.set v (kept[v] + r.commission)
  -- ---- the accounts written: the admitted validators' stakes of the epoch that ended, on record
  let mut listing := Wire.putU64 (Wire.putU64 (ByteArray.emptyWithCapacity (16 + 40 * admitted.size)) ended) admitted.size.toUInt64
  for v in admitted do
    if h : v < validators.size then
      listing := Wire.putU64 (listing ++ validators[v].key) before[v]
  let mut writes : Array Sbpf.Account := Array.emptyWithCapacity (admitted.size + 16)
  writes := writes.push ⟨delegatedStakesAccount, Sbpf.systemProgram, machine.rentMinimum 80016, listing, false⟩
  -- each admitted validator pays its admission, which is burned, and collects its commission, unless it names
  -- another address to collect it: a system account that the commission leaves able to hold itself, or
  -- the incinerator; anything else, and the commission is not paid
  let mut ashes ← world.get Bank.incinerator
  ashes := { ashes with lamports := ashes.lamports + admission * admitted.size.toUInt64 }
  let mut paid : UInt64 := 0
  let mut burned : UInt64 := 0
  -- (the other addresses, and what is owed to each)
  let mut owed : Array (ByteArray × UInt64) := Array.emptyWithCapacity 8
  for v in admitted do
    if h : v < validators.size then
      let a := validators[v]
      let collector := a.data.extract 68 100
      writes := writes.push { a with lamports := a.lamports - admission + (if collector == a.key then kept[v] else 0) }
      if collector == a.key then
        paid := paid + kept[v]
      else if kept[v] != 0 then
        let mut fresh := true
        for j in [0:owed.size] do
          if h2 : j < owed.size then
            if owed[j].1 == collector then
              owed := owed.set j (collector, owed[j].2 + kept[v])
              fresh := false
        if fresh then
          owed := owed.push (collector, kept[v])
  for entry in owed do
    let (collector, due) := entry
    let mut at_ := writes.size
    for h : w in [0:writes.size] do
      if (writes[w]'h.upper).key == collector then
        at_ := w
    let account ← if h : at_ < writes.size then pure writes[at_] else world.get collector
    if collector == Bank.incinerator then
      ashes := { ashes with lamports := ashes.lamports + due }
    else if account.owner != Sbpf.systemProgram || Bank.reserved collector
        || (account.lamports == 0 && due < machine.rentMinimum account.data.size) then
      burned := burned + due
    else
      paid := paid + due
      let richer := { account with lamports := account.lamports + due }
      writes := if h : at_ < writes.size then writes.set at_ richer else writes.push richer
  let incinerated := ashes.lamports - (← world.get Bank.incinerator).lamports - admission * admitted.size.toUInt64
  writes := writes.push ashes
  -- the rewards about to be paid, on record: from which block on, over how many, and how much of the
  -- budget of the epoch that ended has gone out
  -- (2048 rewards to a block, in one block at least and in no more than a tenth of the epoch's)
  let partitions := min (max ((rows.size / 56 + 2047) / 2048) 1) (manifest.slotsPerEpoch / 10).toNat
  let oldRewards ← world.get Sbpf.epochRewardsSysvar
  let oldBudget ← world.get voteRewardAccount
  let mut record := Wire.putU64 (Wire.putU64 (ByteArray.emptyWithCapacity 81) (height + 1)) partitions.toUInt64 ++ blockhash
  record := Wire.putU64 (Wire.putU64 (Sbpf.zeros record 16) (Wire.u64 oldBudget.data 0)) (paid + incinerated + burned)
  writes := writes.push { oldRewards with data := record.push 1 }
  -- the new epoch's budget, from the supply as these rewards will leave it; the old one stays beside it
  let budget := Epoch.budget manifest.inflation epoch manifest.slotsPerEpoch (supply + paid + stakeRewards)
  let mut state := Wire.putU64 (Wire.putU64 (Wire.putU64 (ByteArray.emptyWithCapacity 49) budget) manifest.slotsPerEpoch) epoch
  state := if oldBudget.data.size >= 24 then state.push 1 ++ oldBudget.data.extract 0 24 else state.push 0
  writes := writes.push ⟨voteRewardAccount, Sbpf.systemProgram, machine.rentMinimum state.size, state, false⟩
  writes := writes.push { oldHistory with data := history }
  -- (the two accounts made here hold what their size requires: the supply moves if that has changed)
  let oldListing ← world.get delegatedStakesAccount
  let supplyNow := supply + paid + incinerated + (machine.rentMinimum 80016 - oldListing.lamports) + (machine.rentMinimum state.size - oldBudget.lamports)
  -- ---- the stake rewards, grouped by the block that pays each (every reward falls to one of the blocks)
  let mut which : Array Nat := Array.emptyWithCapacity (rows.size / 56)
  let mut starts : Vector UInt64 (partitions + 1) := Vector.replicate (partitions + 1) 0
  for k in [0:rows.size / 56] do
    let p := (Epoch.partition blockhash (rows.extract (56 * k) (56 * k + 32)) partitions.toUInt64).toNat
    which := which.push p
    if h : p < partitions then
      starts := starts.set (p + 1) (starts[p + 1]'(by omega) + 1) (by omega)
  for h : p in [0:partitions] do
    have : p < partitions := h.upper
    starts := starts.set (p + 1) (starts[p + 1]'(by omega) + starts[p]'(by omega)) (by omega)
  let mut place := starts
  let mut grouped := Sbpf.zeros (ByteArray.emptyWithCapacity rows.size) rows.size
  for h : k in [0:which.size] do
    let p := which[k]'h.upper
    if h2 : p < place.size then
      grouped := rows.copySlice (56 * k) grouped (56 * place[p]).toNat 56
      place := place.set p (place[p] + 1)
  -- ---- the stakes of the epoch after this one: the admitted validators, with their stake in this one
  let mut voters : Array Snapshot.Voter := Array.emptyWithCapacity admitted.size
  let mut total : UInt64 := 0
  for v in admitted do
    if h : v < validators.size then
      let a := validators[v]
      voters := voters.push ⟨a.key, a.data.extract 4 36, after[v], a.data.extract 145 193, a.data.extract 100 132, Wire.u16 a.data 132⟩
      total := total + after[v]
  IO.println s!"epoch {epoch}: {stakes.size} stake accounts, {admitted.size} validators admitted; {Fmt.thousands (paid + incinerated + burned)} lamports of commission and {Fmt.thousands stakeRewards} of stake rewards, the latter to {rows.size / 56} accounts over {partitions} blocks; the epoch's budget is {Fmt.thousands budget}"
  return (writes, supplyNow, grouped, starts.toArray, ⟨epoch + 1, total, voters⟩)

/-- Pays the stake rewards `rows[from_, to)` of the epoch `ended` (see `turn`): each stake account gains
its reward and takes on the stake and credits worked out for it, the stake no more than its balance can
back. Returns the accounts as it leaves them, among them the record of what has been paid, which `last`
closes; and the lamports created. -/
def pay (world : World) (machine : Sbpf.Machine) (rows : ByteArray) (from_ to : Nat) (ended : UInt64) (last : Bool)
    : IO (Array Sbpf.Account × UInt64) := do
  -- (no further than the rows there are)
  let stop := min to (rows.size / 56)
  let mut writes : Array Sbpf.Account := Array.emptyWithCapacity (stop - from_ + 1)
  let mut created : UInt64 := 0
  let mut owed : UInt64 := 0
  for k in [from_:stop] do
    let a ← world.get (rows.extract (56 * k) (56 * k + 32))
    let reward := Wire.u64 rows (56 * k + 32)
    owed := owed + reward
    -- (a stake account closed since the epoch ended has lost its reward; a delegated one is 200 bytes)
    if a.owner == Bank.stakeProgram && a.lamports != 0 && Epoch.delegated a.data && a.data.size >= 196 then
      let minimum := machine.rentMinimum a.data.size
      let backed := if a.lamports + reward < minimum then 0 else a.lamports + reward - minimum
      let stake := if Wire.u64 rows (56 * k + 40) < backed then Wire.u64 rows (56 * k + 40) else backed
      let mut data := Sbpf.storeAt (Sbpf.storeAt a.data 156 8 stake) 188 8 (Wire.u64 rows (56 * k + 48))
      if stake == 0 && Wire.u64 rows (56 * k + 40) != 0 then
        data := Sbpf.storeAt data 172 8 ended
      writes := writes.push { a with lamports := a.lamports + reward, data := data }
      created := created + reward
  -- (the record: what has been paid at 72, and whether payments go on at 80)
  let record ← world.get Sbpf.epochRewardsSysvar
  let mut data := if record.data.size >= 80 then Sbpf.storeAt record.data 72 8 (Wire.u64 record.data 72 + owed) else record.data
  if h : last ∧ data.size > 80 then
    data := data.set 80 0 h.right
  return (writes.push { record with data := data }, created)

def bankMagic : ByteArray := "LSBANK01".toUTF8

/-- The chain as of one block: what the bank carries from block to block, the accounts aside. Executing a
block (`step`) makes a new one from its parent's and changes nothing else, so that the chain of a block
not yet final can be dropped. Its accounts are those of the final world, under what each block since the
final one changed (`layers`). -/
structure Chain where
  slot : UInt64
  /-- the block's id (empty for the state a run starts from), and the slot and id of its parent -/
  id : ByteArray
  parent : UInt64
  parentId : ByteArray
  bankHash : ByteArray
  /-- the lattice hash of all accounts -/
  sum : Array UInt64
  /-- the block's blockhash; and the recent ones with it, newest last: a transaction must name one of the last 150 -/
  latest : ByteArray
  recent : ByteArray
  /-- the lamports in existence and the number of blocks so far -/
  supply : UInt64
  height : UInt64
  /-- the programs loaded, and the sysvars as of the block -/
  machine : Sbpf.Machine
  /-- the stakes of the epochs known (the snapshot's, and those worked out at each turn of an epoch since),
  and from them who leads each slot: its vote account, and who collects its fees -/
  manifest : Snapshot.Manifest
  leaderVotes : ByteArray
  leaderCollectors : ByteArray
  /-- the validators of `rankedEpoch` in the order certificates name them -/
  ranked : Array Snapshot.Voter
  rankedEpoch : UInt64
  /-- the stake rewards of the epoch that ended, while they are being paid (see `turn`) -/
  owing : ByteArray
  owingFrom : Array UInt64
  /-- what each block after the final one, up to this one, changed: the oldest first; none if this is final -/
  layers : Array Held
  /-- (with `Options.cache`) the status cache: of each of the last 151 blocks, oldest first, the transactions
  processed that named a recent blockhash, by `Leader.key` -/
  processed : Array (Array UInt64)

def epochOf (m : Snapshot.Manifest) (slot : UInt64) : UInt64 :=
  if m.slotsPerEpoch == 0 then 0 else m.firstNormalEpoch + (slot - m.firstNormalSlot) / m.slotsPerEpoch

/-- Saves the state as of the final chain `c` for a later run to go on from: the changed accounts to the
log, then `bank.bin` beside it (a tag, the slot, the length of the log, the bank hash, the blockhash, the
lattice hash, the supply, the block height, the recent blockhashes), which is what makes the log's new end
count; before it `stake-keys.bin`, the stake accounts met since the snapshot. (An epoch's turn leaves two
more files there: the stakes it worked out, and the rewards being paid.) The blocks executed since `from_`
are no longer needed. This survives the process being killed at any moment. -/
def checkpoint (w : World) (dir blocksDir : String) (from_ : UInt64) (c : Chain) : IO World := do
  let saved ← w.save c.slot
  if h : saved.overlays.size = 0 then
    fail s!"cannot save the state in {dir}"
  else
    let log := saved.overlays[0]'(by omega)
    let synced ← Sys.sync log.fd
    let _ ← Sys.writeFileAtomic s!"{dir}/stake-keys.bin" saved.stakeKeys
    let bank := bankMagic ++ u64 c.slot ++ u64 log.flushed ++ c.bankHash ++ c.latest ++ LtHash.bytes c.sum ++ u64 c.supply ++ u64 c.height ++ c.recent
    if log.failed || !synced || !(← Sys.writeFileDurable s!"{dir}/bank.bin" dir bank) then
      fail s!"cannot save the state in {dir}"
  let mut s := from_ + 1
  while s <= c.slot do
    Sys.unlink s!"{blocksDir}/{s}.block"
    s := s + 1
  return saved

/-- Completes or forgets a compaction (`compactLive`) of the log in `dir` that was stopped: once the new log
has its name, the new `bank.bin` beside it (which gives its length) goes in place too; before, both new
files go. -/
def finishCompaction (dir : String) : IO Unit := do
  let bank ← Sys.readFile s!"{dir}/bank.bin.compact" 16384
  let fd ← Sys.openFile s!"{dir}/accounts-00.bin" 0
  let size ← if Sys.isErr fd then pure (0 : UInt64) else Sys.fileSize fd
  Sys.close fd
  if bank.size >= 2152 && Wire.u64 bank 16 == size then
    if !(← Sys.rename s!"{dir}/bank.bin.compact" s!"{dir}/bank.bin" dir) then
      fail s!"cannot finish the compaction of {dir}"
  Sys.unlink s!"{dir}/bank.bin.compact"
  Sys.unlink s!"{dir}/accounts-00.bin.compact"

/-- `--compact`: the log of changes `--live` keeps in `STATE/live` written again with only the latest record of
each account, as of the state last saved. No executor may be using it. Safe to stop at any moment: the new
log and `bank.bin` are written beside the old and made durable, then renamed into place, the log first
(`finishCompaction`, at every start, completes or forgets the work of one that was stopped). Restore points
(`bank-SLOT.bin`) do not survive it. -/
def compactLive (stateDir : String) : IO Unit := do
  let dir := s!"{stateDir}/live"
  finishCompaction dir
  let saved ← Sys.readFile s!"{dir}/bank.bin" 16384
  let seed := Hex.decode (RunBlock.jsonField (← Sys.readFile s!"{stateDir}/state.json" 65536) "seed" 0)
  if saved.size < 2152 || saved.extract 0 8 != bankMagic || seed.size != 8 then
    fail s!"{dir} holds no saved state"
  let length := Wire.u64 saved 16
  let log ← Accounts.Shard.reopen dir 0 (Wire.u64 seed 0) length false
  if log.failed then
    fail s!"cannot read the log in {dir}"
  let (now, records, kept) ← log.compact length s!"{dir}/accounts-00.bin.compact"
  if now == Accounts.none_ || !(← Sys.writeFileDurable s!"{dir}/bank.bin.compact" dir (saved.extract 0 16 ++ u64 now ++ saved.extract 24 saved.size))
      || !(← Sys.rename s!"{dir}/accounts-00.bin.compact" s!"{dir}/accounts-00.bin" dir) then
    fail s!"cannot compact the log in {dir}"
  finishCompaction dir
  IO.println s!"compacted {dir}: {records} records, {kept} kept; {length} bytes, {now} now"

/-- How blocks are executed and what is said of them (see `usage`). -/
structure Options where
  live : Bool
  lines : Bool
  timing : Bool
  follow : Bool
  /-- the transaction traced, in the block of `traceSlot` (0: the first block), and its cap of units -/
  trace : Nat
  traceSlot : UInt64
  cap : UInt64
  /-- keep the status cache (`Chain.processed`), for leading; and, as a leader, choose which of the block's
  transactions go in (`Leader`), passing over the others -/
  cache : Bool
  choose : Bool
  /-- where a stop is said, with its reason (`stopAt`; "" for nowhere) -/
  stopFile : String
  /-- print each transaction's outcome (in the order they are kept, which with workers is not the block's) -/
  results : Bool

def addressOf (book : Array (ByteArray × UInt64)) (id : ByteArray) : UInt64 := Id.run do
  for x in book do
    if x.1 == id then
      return x.2
  return 0

/-- Sends a block's shreds as its leader (`key`, at position `me` of the epoch's `nodes` in turbine order):
each to the root of its tree, and to `next` (the leader four slots on; 0 for none). Returns how many shreds
had a root with an address. -/
def broadcast (sock : UInt64) (shreds : Array ByteArray) (nodes : Array Snapshot.Voter) (me : Nat) (key : ByteArray)
    (book : Array (ByteArray × UInt64)) (next : UInt64) : IO Nat := do
  let mut sent := 0
  for p in shreds do
    let h := Shred.parse p
    let order := Turbine.tree nodes me (Turbine.rng key h.slot h.isData h.index true) 1
    let root := if hr : 0 < order.size then (if hn : order[0] < nodes.size then nodes[order[0]].vote else ByteArray.empty) else ByteArray.empty
    let addr := addressOf book root
    if addr != 0 then
      let _ ← Sys.sendTo sock (addr >>> 16).toUInt32 (addr &&& 0xFFFF).toUInt16 p
      sent := sent + 1
    if next != 0 && next != addr then
      let _ ← Sys.sendTo sock (next >>> 16).toUInt32 (next &&& 0xFFFF).toUInt16 p
  return sent

/-- The certificates of the footer of this node's block for `slot`: none that it is final, and the reward
certificates the vote service wrote for the slot eight before (in `path`: each slot, the length, the
footer's bytes) if they hold for the slot's validators `s`, waited for until `till` (ms); empty for none. -/
def rewardsFor (path : String) (slot version : UInt64) (s : Alpenglow.Signers) (till : UInt64) : IO ByteArray := do
  repeat
    let f ← Sys.readFile path 0x100000
    let mut o := 0
    while o + 12 <= f.size do
      let len := (Wire.u32 f (o + 8)).toNat
      if Wire.u64 f o + 8 == slot && o + 12 + len <= f.size then
        let certs := (ByteArray.empty.push 0) ++ f.extract (o + 12) (o + 12 + len)
        let c := Alpenglow.parse certs
        return if c.error == "" && c.rewardSlot + 8 == slot && Alpenglow.rewardsProven c s version then certs else ByteArray.empty
      o := o + 12 + len
    if (← Sys.nowMs) >= till then
      break
    IO.sleep 5
  return ByteArray.empty

/-- A block being made by this node as the slot's leader, sent as it is made (`lead`): who makes it, for
which slot; where its shreds go (`live`: sent at all; the epoch's `nodes` in turbine order, this node's
place `me` among them, where each takes shreds `book`, and the leader four slots on, `next`); how far it has
got (the next shred's index, the root of the last set, the hash of the last entry, the data shreds made and
how many shreds in all, and the entries not yet sent with their bytes); the transactions offered, as sent
and when each came (ms); where more come from (`intake`) and until when (ms; 0: only those offered); and the
time it is made at (nanoseconds; 0 for when it ends) and the bounds on it; where the vote service writes the
reward certificates (`rewardsFor`; "" for none), the validators who must have signed them, and the footer's
certificates as made. An empty `seed`: none. -/
structure Stream where
  seed : ByteArray
  key : ByteArray
  slot : UInt64
  parent : UInt64
  version : UInt64
  live : Bool
  sock : UInt64
  nodes : Array Snapshot.Voter
  me : Nat
  book : Array (ByteArray × UInt64)
  next : UInt64
  index : UInt64
  root : ByteArray
  hash : ByteArray
  data : Array ByteArray
  count : UInt64
  groups : Array (Array ByteArray)
  bytes : UInt64
  offered : Array ByteArray
  times : Array UInt64
  intake : Ipc.Ring
  deadline : UInt64
  time : UInt64
  low : UInt64
  high : UInt64
  rewards : String
  signers : Alpenglow.Signers
  certs : ByteArray
  deriving Inhabited

def noStream : Stream :=
  ⟨ByteArray.empty, ByteArray.empty, 0, 0, 0, false, 0, Array.emptyWithCapacity 0, 0, Array.emptyWithCapacity 0, 0, 0,
    ByteArray.empty, ByteArray.empty, Array.emptyWithCapacity 0, 0, Array.emptyWithCapacity 0, 0, Array.emptyWithCapacity 0,
    Array.emptyWithCapacity 0, ⟨0, 0, 0, ⟨0⟩⟩, 0, 0, 0, 0, "", Alpenglow.signers 0 (Array.emptyWithCapacity 0), ByteArray.empty⟩

/-- The block of `slot` on `parent` that `seed` (public key `key`) makes from the transactions `offered`
(which came at `times`), sent nowhere, waiting for nothing more. -/
def Stream.start (seed key : ByteArray) (slot parent version : UInt64) (offered : Array ByteArray) (times : Array UInt64) : Stream :=
  { noStream with
    seed := seed, key := key, slot := slot, parent := parent, version := version, offered := offered, times := times,
    data := Array.emptyWithCapacity 1024, groups := Array.emptyWithCapacity 16 }

/-- `piece` cut into shreds (`Shred.make`: whole sets, chained on; with `ticks` of the slot passed; the slot's
last if `last`), and sent at once if the stream is live. -/
def Stream.cut (s : Stream) (piece : ByteArray) (ticks : UInt64) (last : Bool) : IO Stream := do
  let (shreds, root) := Shred.make s.seed s.key s.slot s.parent s.version ticks s.index last s.root piece
  let mut data := s.data
  for p in shreds do
    if (Shred.parse p).isData then
      data := data.push p
  if s.live then
    let _ ← broadcast s.sock shreds s.nodes s.me s.key s.book s.next
  return { s with root := root, index := s.index + (shreds.size / 2).toUInt64, data := data, count := s.count + shreds.size.toUInt64 }

/-- The entries waiting, as one batch, chained on from the last entry, and sent. -/
def Stream.flush (s : Stream) : IO Stream := do
  if s.groups.size == 0 then
    return s
  let (batch, last) := Block.entries s.hash s.groups
  { s with hash := last, groups := Array.emptyWithCapacity 16, bytes := 0 }.cut batch 0 false

/-- `tx` (as sent) in the entries waiting: in the last, or a new one when that holds 64. -/
def Stream.add (s : Stream) (tx : ByteArray) : Stream :=
  let last : Array ByteArray := if h : 0 < s.groups.size then s.groups[s.groups.size - 1] else Array.emptyWithCapacity 0
  if h : 0 < s.groups.size ∧ last.size < 64 then
    { s with groups := s.groups.set (s.groups.size - 1) (last.push tx) (by omega), bytes := s.bytes + tx.size.toUInt64 }
  else
    { s with groups := s.groups.push ((Array.emptyWithCapacity 64 : Array ByteArray).push tx), bytes := s.bytes + 48 + tx.size.toUInt64 }

/-- The bytes past which a batch of entries is sent: two sets' worth, less one transaction. -/
def batchBytes : UInt64 := 2 * 30816 - 1232

/-- Transactions arriving at the stream's `intake` (as sent): those that come within 10 ms of the first, or
none if none comes before `till` (ms). -/
def Stream.take (s : Stream) (till : UInt64) : IO (Array ByteArray) := do
  let mut got : Array ByteArray := Array.emptyWithCapacity 64
  let mut stop := till
  repeat
    let now ← Sys.nowMs
    if now >= stop || got.size >= 4096 then
      break
    match ← s.intake.recv (stop - now) with
    | none => pure ()
    | some m =>
      if got.size == 0 then
        stop := min till (now + 10)
      got := got.push m.data
  return got

/-- A block executed: the chain it leaves; why it cannot be a block (empty if it can: its bank hash is
another matter); its signatures, and how many of them did not verify; the positions of the transactions
that were charged (as a leader: that were chosen, of `stream.offered`); and as a leader, its block as made. -/
structure Executed where
  chain : Chain
  error : String
  signatures : UInt64
  bad : UInt64
  kept : Array Nat
  stream : Stream
  /-- the workers that ran its transactions, as they are now (`Parallel`) -/
  workers : Array Parallel.Worker
  /-- why the block, as received, must not be voted for, though the chain may still take it (empty if it may):
  a transaction that cannot be committed, one processed already, or the block past its cost limits, each a
  block Agave marks dead (`Options.cache`, not leading) -/
  invalid : String

/-- Inflation as the features turned on after slot `since` leave it (`Features.inflation`). -/
def inflationAfter (m : Snapshot.Manifest) (slots0 : Array UInt64) (since : UInt64) : ByteArray := Id.run do
  let mut slots : Array UInt64 := Array.emptyWithCapacity slots0.size
  for s in slots0 do
    slots := slots.push (if s <= since then 0 else s)
  let at_ := if h : Features.doubleDisinflation < slots.size then slots[Features.doubleDisinflation] else 0
  return Features.inflation m.inflation slots (Epoch.years 64368000 (epochOf m at_ * m.slotsPerEpoch))

/-- The features' accounts, in the order of `Features.keys`. -/
def featureAccounts (w : World) : IO (Array Sbpf.Account) := do
  let mut out : Array Sbpf.Account := Array.emptyWithCapacity Features.keys.size
  for key in Features.keys do
    out := out.push (← w.get key)
  return out

/-- Whether `blockhash` is among the `recent` ones (32 bytes each). -/
def knownIn (recent blockhash : ByteArray) : Bool := Id.run do
  for k in [0:recent.size / 32] do
    if Wire.eqAt recent (32 * k) blockhash 0 32 then
      return true
  return false

/-- A transaction's accounts as it runs: those it names, those it takes from address tables (and the tables
first), and the code of its programs, if the machine has not registered them (`all`: in any case). Returns
the accounts read from the logs or the snapshot (for the caller to keep with the world: changing the
world here would copy what it holds), the addresses, the accounts, how many tables come first, and
whether the transaction names a recent blockhash (else it must be a nonce's). -/
def gather (world : World) (machine : Sbpf.Machine) (latest recent : ByteArray) (tx : Tx.Transaction) (all : Bool) :
    IO (Array Sbpf.Account × Array ByteArray × Array Sbpf.Account × Nat × Bool) := do
  let msg := tx.message
  let mut fresh : Array Sbpf.Account := Array.emptyWithCapacity 4
  let mut keys := msg.keys
  let mut accounts : Array Sbpf.Account := Array.emptyWithCapacity (keys.size + 16)
  for pass in [0:2] do
    for l in msg.lookups do
      let table ← world.get l.table
      if pass == 0 then
        accounts := accounts.push table
      for index in (if pass == 0 then l.writable else l.readonly) do
        let at_ := 56 + 32 * index.toNat
        if at_ + 32 <= table.data.size then
          keys := keys.push (table.data.extract at_ (at_ + 32))
  let named := accounts.size
  for key in keys do
    match world.recent key with
    | some a => accounts := accounts.push a
    | none =>
      let a ← world.stored key
      fresh := fresh.push a
      accounts := accounts.push a
  let fetched := accounts
  for hk : k in [named:fetched.size] do
    let a := fetched[k]'hk.upper
    -- (unless the transaction names that account itself, as one closing the program does)
    if a.owner == Sbpf.loaderId && Sbpf.loaderKind a == 2 && (all || !(Bank.hasProgram ⟨machine, #[], latest, 5000⟩ a.key))
        && keyIndex keys (a.data.extract 4 36) == Sbpf.notFound then
      accounts := accounts.push (← world.get (a.data.extract 4 36))
  return (fresh, keys, accounts, named, knownIn recent msg.blockhash)

/-- The accounts a transaction uses, and whether it may write each, as far as which transactions must wait
for which (`Parallel.plan`): its addresses, those of its tables' that it takes and the tables themselves,
writable as the message says less what the runtime makes read-only (the programs it calls, unless it names
the upgradeable loader, and reserved addresses). -/
def usesOf (world : World) (tx : Tx.Transaction) : IO (Array ByteArray × Array (ByteArray × Bool)) := do
  let msg := tx.message
  let mut keys := msg.keys
  let mut writable : Array Bool := Array.emptyWithCapacity (keys.size + 8)
  for i in [0:keys.size] do
    writable := writable.push (if i < msg.signers then i < msg.signers - msg.readonlySigned else i < keys.size - msg.readonlyUnsigned)
  let mut uses : Array (ByteArray × Bool) := Array.emptyWithCapacity (keys.size + 8)
  for pass in [0:2] do
    for l in msg.lookups do
      let table ← world.get l.table
      if pass == 0 then
        uses := uses.push (l.table, false)
      for index in (if pass == 0 then l.writable else l.readonly) do
        let at_ := 56 + 32 * index.toNat
        if at_ + 32 <= table.data.size then
          keys := keys.push (table.data.extract at_ (at_ + 32))
          writable := writable.push (pass == 0)
  let mut loaderPresent := false
  for key in keys do
    if key == Sbpf.loaderId then
      loaderPresent := true
  for ix in msg.instructions do
    if h : !loaderPresent ∧ ix.program < writable.size then
      writable := writable.set ix.program false h.2
  for hk : k in [0:keys.size] do
    uses := uses.push (keys[k], Bank.writableAt writable k && !(Bank.reserved keys[k]))
  return (keys, uses)

/-- `usesOf` for each of `txs`: their addresses, and their uses. -/
def usesAll (world : World) (txs : Array Tx.Transaction) : IO (Array (Array ByteArray) × Array (Array (ByteArray × Bool))) := do
  let mut keys : Array (Array ByteArray) := Array.emptyWithCapacity txs.size
  let mut uses : Array (Array (ByteArray × Bool)) := Array.emptyWithCapacity txs.size
  for tx in txs do
    let (k, u) ← usesOf world tx
    keys := keys.push k
    uses := uses.push u
  return (keys, uses)

/-- How many address tables each of `txs` uses. -/
def lookupCounts (txs : Array Tx.Transaction) : Array Nat := Id.run do
  let mut out : Array Nat := Array.emptyWithCapacity txs.size
  for tx in txs do
    out := out.push tx.message.lookups.size
  return out

def sameKeys (a b : Array ByteArray) : Bool := Id.run do
  if a.size != b.size then
    return false
  for hk : k in [0:a.size] do
    if a[k] != (if h : k < b.size then b[k] else ByteArray.empty) then
      return false
  return true

/-- Does a change to this account change a program (its code, or whether it is one)? -/
def changesProgram (a : Sbpf.Account) : Bool :=
  (a.owner == Sbpf.loaderId && (Sbpf.loaderKind a == 2 || Sbpf.loaderKind a == 3)) || a.owner == Bank.loaderV1
    || a.owner == Bank.loaderV2 || a.owner == Bank.loaderV4

/-- How many bytes of programs' translated machine code are kept. -/
def codeBudget : Nat := 268435456

/-- Accounts hashed aside while a block runs, on the last worker (`step`): the batches sent and not yet
answered (from `next` on: each account's place in the block's `touched`, and the account as hashed), and
those answered (the place, the account, its hash). -/
structure Aside where
  sentIdx : Array (Array Nat)
  sentAcc : Array (Array Sbpf.Account)
  next : Nat
  doneIdx : Array Nat
  doneAcc : Array Sbpf.Account
  doneHash : Array ByteArray

def Aside.empty : Aside := ⟨Array.emptyWithCapacity 64, Array.emptyWithCapacity 64, 0, Array.emptyWithCapacity 2048,
  Array.emptyWithCapacity 2048, Array.emptyWithCapacity 2048⟩

/-- `a` with the answer to its next batch. -/
def Aside.took (a : Aside) (data : ByteArray) : Aside := Id.run do
  -- (taken apart, so that what is added to does not copy: each array is in `a` alone)
  let ⟨sentIdx, sentAcc, next, doneIdx0, doneAcc0, doneHash0⟩ := a
  let idx := if h : next < sentIdx.size then sentIdx[next] else Array.emptyWithCapacity 0
  let acc := if h : next < sentAcc.size then sentAcc[next] else Array.emptyWithCapacity 0
  let mut doneIdx := doneIdx0
  let mut doneAcc := doneAcc0
  let mut doneHash := doneHash0
  for hk : k in [0:min idx.size acc.size] do
    have : k < min idx.size acc.size := hk.upper
    doneIdx := doneIdx.push (idx[k]'(by omega))
    doneAcc := doneAcc.push (acc[k]'(by omega))
    doneHash := doneHash.push (data.extract (2048 * k) (2048 * k + 2048))
  return ⟨sentIdx, sentAcc, (next.toUInt64 + 1).toNat, doneIdx, doneAcc, doneHash⟩

/-- Sends these accounts (with their places) to be hashed, if there is room. -/
def Aside.send (a : Aside) (pool : Array Parallel.Worker) (idx : Array Nat) (accounts : Array Sbpf.Account) : IO Aside := do
  let mut inputs : Array ByteArray := Array.emptyWithCapacity accounts.size
  for x in accounts do
    inputs := inputs.push (LtHash.accountInput x.lamports x.data x.executable x.owner x.key)
  let message := Parallel.hashMessage inputs 0 inputs.size
  if h : 0 < pool.size then
    if message.size.toUInt64 + 64 < Parallel.messageMost then
      if ← pool[pool.size - 1].ask.push 0 message then
        let ⟨sentIdx, sentAcc, next, doneIdx, doneAcc, doneHash⟩ := a
        return ⟨sentIdx.push idx, sentAcc.push accounts, next, doneIdx, doneAcc, doneHash⟩
  return a

/-- Takes an answer if one has come. -/
def Aside.poll (a : Aside) (pool : Array Parallel.Worker) : IO Aside := do
  if h : a.next < a.sentIdx.size ∧ 0 < pool.size then
    match ← pool[pool.size - 1].hear.pop with
    | none => return a
    | some m => return a.took m.data
  return a

/-- Waits for every answer. -/
def Aside.drain (a0 : Aside) (pool : Array Parallel.Worker) : IO Aside := do
  let mut a := a0
  if h : 0 < pool.size then
    let hear := pool[pool.size - 1].hear
    while a.next < a.sentIdx.size do
      let mut got ← Parallel.spinPop hear 20000
      while got.isNone do
        got ← hear.recv 1000
      a := a.took (match got with | some x => x.data | none => ByteArray.empty)
  return a

/-- For each place `plan` gives, one more than the last transaction that may write it (0: none). -/
def lastWriters (uses : Array (Array (ByteArray × Bool))) (places : Array (Array Nat)) (size : Nat) : Array UInt64 := Id.run do
  let mut last : Array UInt64 := Array.replicate size 0
  for hi : i in [0:uses.size] do
    let mine := if h : i < places.size then places[i] else Array.emptyWithCapacity 0
    for hj : j in [0:uses[i].size] do
      if uses[i][j].2 then
        let p := if h : j < mine.size then mine[j] else last.size
        if h : p < last.size then
          last := last.set p (i.toUInt64 + 1) h
  return last

/-- Whether transaction `t` is the last of its block that may write `key`. -/
def writesLast (last : Array UInt64) (uses : Array (Array (ByteArray × Bool))) (places : Array (Array Nat)) (t : Nat) (key : ByteArray) : Bool := Id.run do
  let mine := if h : t < places.size then places[t] else Array.emptyWithCapacity 0
  let use := if h : t < uses.size then uses[t] else Array.emptyWithCapacity 0
  for hj : j in [0:use.size] do
    if use[j].1 == key then
      let p := if h : j < mine.size then mine[j] else last.size
      if h : p < last.size then
        if last[p] == t.toUInt64 + 1 then
          return true
  return false

/-- The lattice hash moved by what a block changed (`touched`, each as it was, with what it added to the
hash before if that is on record): each account's present state hashed (by the workers of `pool`), unless it
is still exactly as it was hashed while the block went (`aside`); each account's new hash noted in the world. -/
def latticeMoved (world0 : World) (pool : Array Parallel.Worker) (sum0 : Array UInt64) (touched : Array Sbpf.Account)
    (touchedHashes : Array ByteArray) (aside : Aside) : IO (World × Array UInt64) := do
  let doneIdx := aside.doneIdx
  let doneAcc := aside.doneAcc
  let doneHash := aside.doneHash
  let mut world := world0
  let mut earlyAt : Array Nat := Array.replicate touched.size Sbpf.notFound
  for hk : k in [0:doneIdx.size] do
    let i := doneIdx[k]
    if h : i < earlyAt.size then
      earlyAt := earlyAt.set i k h
  -- (the accounts as they are now are hashed together: sixteen chunks at a time, whoever's they are)
  let mut nows : Array Sbpf.Account := Array.emptyWithCapacity touched.size
  let mut inputs : Array ByteArray := Array.emptyWithCapacity touched.size
  for hk : k in [0:touched.size] do
    let was := touched[k]
    let now ← world.get was.key
    let e := if h : k < earlyAt.size then earlyAt[k] else Sbpf.notFound
    let early := if h : e < doneAcc.size then (doneAcc[e]).key == now.key && same doneAcc[e] now
      && (if h2 : e < doneHash.size then doneHash[e].size == 2048 else false) else false
    if !early && e != Sbpf.notFound then
      if h : k < earlyAt.size then
        earlyAt := earlyAt.set k Sbpf.notFound h
    nows := nows.push now
    if now.lamports != 0 && !early then
      inputs := inputs.push (LtHash.accountInput now.lamports now.data now.executable now.owner now.key)
  -- (and what accounts added before, where that is not on record: worked out with the rest)
  let afters := inputs.size
  for hk : k in [0:min touched.size touchedHashes.size] do
    have : k < min touched.size touchedHashes.size := hk.upper
    let was := touched[k]'(by omega)
    if (touchedHashes[k]'(by omega)).size != 2048 && was.lamports != 0 then
      inputs := inputs.push (LtHash.accountInput was.lamports was.data was.executable was.owner was.key)
  let outs ← Parallel.hashAll pool inputs
  let mut beforeAt : UInt64 := afters.toUInt64
  let mut hashed : UInt64 := 0
  let mut sumFile := LtHash.toFile sum0
  -- (each account touched has its hash beside it, and each that holds lamports its root)
  for hk : k in [0:min touched.size (min nows.size touchedHashes.size)] do
    have : k < min touched.size (min nows.size touchedHashes.size) := hk.upper
    let was := touched[k]'(by omega)
    let now := nows[k]'(by omega)
    let noted := touchedHashes[k]'(by omega)
    let mut before := noted
    if noted.size != 2048 && was.lamports != 0 then
      before := outs.extract (2048 * beforeAt).toNat (2048 * beforeAt + 2048).toNat
      beforeAt := beforeAt + 1
    let mut after := ByteArray.empty
    let e := if h : k < earlyAt.size then earlyAt[k] else Sbpf.notFound
    if now.lamports != 0 then
      if h : e < doneHash.size then
        after := doneHash[e]
      else
        after := outs.extract (2048 * hashed).toNat (2048 * hashed + 2048).toNat
        hashed := hashed + 1
    sumFile := LtHash.addToFile (LtHash.addToFile sumFile before true Fast.quick) after false Fast.quick
    world := world.noteHash now.key after
  return (world, LtHash.ofFile sumFile)

-- (the official compiler needs more than its default time for a function this long)
set_option maxHeartbeats 400000 in
/-- Executes block `w` on its parent's chain `c`, over the final world, which it only reads. The chain it
leaves has one layer more: what the block changed. The signature checkers, if any, check the block's
signatures meanwhile. As a leader (`Options.choose`, and `stream0`), the block's transactions are those of
`stream0.offered` that may go in, and more as they come until the stream's deadline; they go out in batches
as they are chosen, and the block's blockhash and time are the stream's. With workers (`pool0`), the
transactions run on them (`Parallel`). -/
def step (base : World) (c : Chain) (w : Waiting) (o : Options) (firstBlock : Bool) (askChecker hearChecker : Array UInt64)
    (stream0 : Stream) (pool0 : Array Parallel.Worker) : IO Executed := do
  let slot := w.slot
  let parent := c.slot
  let block := w.block
  let latest := c.latest
  let mut world : World := { base with below := c.layers, top := Held.empty 16384 }
  let mut machine := c.machine
  let mut manifest := c.manifest
  let mut leaderVotes := c.leaderVotes
  let mut leaderCollectors := c.leaderCollectors
  let mut owing := c.owing
  let mut owingFrom := c.owingFrom
  let mut supply := c.supply
  let mut height := c.height
  let mut rankedOrder := c.ranked
  let mut rankedEpoch := c.rankedEpoch
  let mut pool := pool0
  -- (the signature checkers start on the block at once, each reading it for itself)
  for fd in askChecker do
    let _ ← Sys.writeFully fd (u64 slot)
  let started ← Sys.nowMs
  let mut mark ← Sys.nowUs
  let mut usLoad : UInt64 := 0
  let mut usRun : UInt64 := 0
  let mut usKeep : UInt64 := 0
  -- every account this block changes, as it was before the block
  let mut touched : Array Sbpf.Account := Array.emptyWithCapacity 4096
  let mut touchedSlots : Array UInt64 := Array.replicate 65536 0
  -- what each of them added to the lattice hash, where the last block to change it left that on record
  let mut touchedHashes : Array ByteArray := Array.emptyWithCapacity 4096
  -- ---- a new bank: the parent's hash joins the recent slot hashes, and the clock moves to this slot
  let oldHashes ← world.get Sbpf.slotHashesSysvar
  let newHashes := { oldHashes with data := slotHashesWith oldHashes.data parent c.bankHash }
  let oldClock ← world.get Sbpf.clockSysvar
  let epoch := epochOf manifest slot
  -- the first block of an epoch settles the one that ended, and starts its own clock
  let turning := Wire.u64 oldClock.data 16 != epoch
  let newClock := { oldClock with data := clockData slot (Wire.u64 oldClock.data (if turning then 32 else 8)) epoch (epoch + 1) (Wire.u64 oldClock.data 32) }
  height := height + 1
  -- The first block of an epoch turns on the features waiting, before anything else (`Features.activate`):
  -- their accounts say so, and rent and inflation change with some of them. One this client does not have
  -- the rules of stops it here.
  if turning then
    let accounts ← featureAccounts world
    let before := Features.slots accounts slot
    let (after, writes) := Features.activate before accounts slot
    let newly := Features.setOf after &&& ~~~(Features.setOf before)
    if newly != 0 then
      if newly &&& Features.missing != 0 then
        stopAt o.stopFile slot s!"slot {slot} turns on features this client does not have the rules of yet: {Features.names (newly &&& Features.missing)}"
      let mut changes := writes
      if Features.perByte newly != 0 then
        changes := changes.push (Features.rentAt (← world.get Sbpf.rentSysvar) (Features.perByte newly))
      if Features.has newly Features.zkToken then
        let old ← world.get Features.zkTokenProgram
        if old.owner != Features.nativeLoader then
          supply := supply - old.lamports + 1
          changes := changes.push ⟨Features.zkTokenProgram, Features.nativeLoader, 1, "zk_token_proof_program".toUTF8, true⟩
      for a in changes do
        let was ← world.get a.key
        touchedSlots := Sbpf.accountLink touchedSlots touched was.key touched.size
        touched := touched.push was
        touchedHashes := touchedHashes.push (world.hashOf was.key)
        world := world.keep a true
      machine := { machine with features := Features.setOf after }
      manifest := { manifest with inflation := inflationAfter manifest after (slot - 1) }
      IO.println s!"slot {slot}: turned on {Features.names newly}"
  -- (what an account must hold is asked of the machine below: it needs the chain's rent from the start)
  let rent ← world.get Sbpf.rentSysvar
  machine := { machine with sysvars := { machine.sysvars with rent := rent.data } }
  let mut opening : Array Sbpf.Account := Array.emptyWithCapacity 2
  if turning then
    let (writes, supplyNow, rows, starts, nextStakes) ← turn world machine manifest (Epoch.distinct (world.allStakeKeys manifest)) epoch supply height latest
    opening := writes
    supply := supplyNow
    owing := rows
    owingFrom := starts
    manifest := { manifest with epochStakes := manifest.epochStakes.push nextStakes }
    leaderVotes := LeaderSchedule.table manifest 1
    leaderCollectors := LeaderSchedule.table manifest 2
  else if owing.size != 0 then
    -- the blocks after it each pay a share of the stake rewards
    let first := Wire.u64 (← world.get Sbpf.epochRewardsSysvar).data 0
    let share := (height - first).toNat
    if hs : height >= first ∧ share < owingFrom.size ∧ share + 1 < owingFrom.size then
      let (writes, created) ← pay world machine owing (owingFrom[share]'(by omega)).toNat (owingFrom[share + 1]'(by omega)).toNat (epoch - 1) (share + 2 == owingFrom.size)
      opening := writes
      supply := supply + created
      if share + 2 == owingFrom.size then
        owing := ByteArray.empty
  for a in (opening.push newHashes).push newClock do
    let was ← world.get a.key
    touchedSlots := Sbpf.accountLink touchedSlots touched was.key touched.size
    touched := touched.push was
    touchedHashes := touchedHashes.push (world.hashOf was.key)
    world := world.keep a true
  let schedule ← world.get Sbpf.epochScheduleSysvar
  let rewards ← world.get Sbpf.epochRewardsSysvar
  let history ← world.get Sbpf.stakeHistorySysvar
  let restart ← world.get Sbpf.lastRestartSlotSysvar
  let clock : Sbpf.Clock := ⟨slot, Wire.u64 newClock.data 8, epoch, epoch + 1, Wire.u64 newClock.data 32⟩
  let sysvars : Sbpf.Sysvars := ⟨rent.data, schedule.data, rewards.data, newHashes.data, history.data, Wire.u64 restart.data 0, 0⟩
  -- (programs may ask for the stake active in this epoch: it was settled when the epoch began, as the next one's stakes)
  if machine.stakes.size == 0 || turning then
    let current := stakesOf manifest (epoch + 1)
    let mut packed := u64 current.total
    for v in current.voters do
      packed := Wire.putU64 (packed ++ v.vote) v.stake
    machine := { machine with stakes := packed }
  machine := { machine with clock := clock, blockhash := latest, lamportsPerSignature := 5000, sysvars := sysvars }
  -- (with workers: each is told of the block, and which transaction waits for which is planned now)
  let parallel := pool.size != 0 && !o.choose && !o.lines && o.trace == Sbpf.notFound
  if parallel then
    let message := Parallel.blockMessage machine
    for x in pool do
      let _ ← x.ask.push 0 message
  -- (with workers: the accounts each transaction uses, which earlier ones it waits for, the place of each of
  -- its accounts and the address first entered at each place (`Parallel.plan`), which may change an address
  -- table, and whom each frees once kept)
  let (planned, planUses) ← if parallel then usesAll world block.transactions
    else pure (Array.emptyWithCapacity 0, Array.emptyWithCapacity 0)
  let (deps, places, firsts) := Parallel.plan planUses
  let writesTable := Parallel.tableWriters planUses places (lookupCounts block.transactions) firsts.size
  let (waits, unlocks, free) := Parallel.order deps
  -- (with workers, the last of them runs no transactions: it hashes, as the block goes, each account that
  -- no later transaction may change (`lastWriter`, one more than the last that may write at each place);
  -- what it sent back is used at the end if the account is then still as it was hashed)
  let txWorkers := if parallel && pool.size >= 2 then pool.size - 1 else pool.size
  let hashing := parallel && pool.size >= 2
  let lastWriter := if hashing then lastWriters planUses places firsts.size else Array.emptyWithCapacity 0
  let mut aside := Aside.empty
  -- (how many each waits for still, those free to go (in order), those whose answer came, and those too large
  -- to send; which workers hold each account as the last sent that may change it leaves it (a bit each), where
  -- each went (`Parallel.idle`, ...), and for each worker those that may follow what it has in hand)
  let mut waitsFor := waits
  let mut ready := free
  let mut arrived : Array Nat := Array.emptyWithCapacity 16
  let mut tooLarge : Array Nat := Array.emptyWithCapacity 0
  let n := if parallel then block.transactions.size else 0
  let mut answers : Array ByteArray := Array.replicate n ByteArray.empty
  let mut holders : Array UInt64 := Array.replicate firsts.size 0
  let mut onWorker : Array Nat := Array.replicate n Parallel.idle
  let mut chained : Array (Array Nat) := Array.replicate pool.size (Array.emptyWithCapacity 0)
  -- ---- the transactions, in order
  let mut signatures : UInt64 := 0
  let mut fees : UInt64 := 0
  -- of the fees: what was paid per signature (half of it is burned), the rest being priority fees
  let mut signatureFees : UInt64 := 0
  let mut failedCount : UInt64 := 0
  let mut units : UInt64 := 0
  -- the transactions charged (as a leader: chosen), and those of them the status cache keeps; as a leader,
  -- what the chain has processed already, the block's costs, and its entries' bytes
  let mut kept : Array Nat := Array.emptyWithCapacity block.transactions.size
  let mut cached : Array UInt64 := Array.emptyWithCapacity (if o.cache || o.choose then block.transactions.size else 0)
  -- (a block received is judged as Agave replays it: each transaction committed, none processed already, the
  -- block within its cost limits)
  let judge := o.cache && !o.choose
  let mut invalid := ""
  let mut done := Set64.create (if o.choose || judge then 524288 else 1)
  if o.choose || judge then
    for keys in c.processed do
      for k in keys do
        if done.count < 262144 then
          done := done.insert k
  let mut costs := Leader.Costs.empty
  let mut entryBytes : UInt64 := 0
  let streaming := o.choose && stream0.seed.size != 0
  let mut stream := stream0
  let mut candidates := block.transactions
  let mut upto := 0
  while upto < candidates.size || streaming do
    if upto >= candidates.size then
      -- (a leader: what was chosen goes out, and more is waited for, until the slot's time is up; those that
      -- come are tried most fee for the block first)
      stream ← stream.flush
      let now ← Sys.nowMs
      if now >= stream.deadline || stream.intake.base == 0 then
        break
      let got ← stream.take (min (now + 50) stream.deadline)
      let mut parsed : Array Tx.Transaction := Array.emptyWithCapacity got.size
      let mut keys : Array UInt64 := Array.emptyWithCapacity got.size
      for b in got do
        let p := (Tx.parseAt b 0).1
        parsed := parsed.push p
        keys := keys.push (Leader.priority p)
      let came ← Sys.nowMs
      for k in Leader.order keys do
        if h : k < parsed.size ∧ k < got.size then
          candidates := candidates.push (parsed[k]'h.1)
          stream := { stream with offered := stream.offered.push (got[k]'h.2), times := stream.times.push came }
      continue
    -- (which one now: the next in order; with workers, whichever answer comes first, each going out as soon
    -- as all it waits for are kept, to a free worker, or before, to the worker all it still waits for went to;
    -- one too large to send runs here)
    let mut t := upto
    upto := upto + 1
    let mut answered := ByteArray.empty
    let mut here := false
    if parallel then
      repeat
        if hl : 0 < tooLarge.size then
          t := tooLarge[0]
          tooLarge := Parallel.removeAt tooLarge 0
          here := true
          break
        if ha : 0 < arrived.size then
          -- (the earliest that came)
          let mut best := 0
          for hk : k in [0:arrived.size] do
            if arrived[k] < (if hb : best < arrived.size then arrived[best] else 0) then
              best := k
          t := if hb : best < arrived.size then arrived[best] else arrived[0]
          answered := if hs : t < answers.size then answers[t] else ByteArray.empty
          arrived := Parallel.removeAt arrived best
          answers := if hs : t < answers.size then answers.set t ByteArray.empty hs else answers
          break
        -- to each worker: one that may follow what it has in hand (`Parallel.follows`), while it has fewer than
        -- `Parallel.depth`; or, when it has none, the earliest free to go
        for wi in [0:txWorkers] do
          let mut more := true
          while more do
            more := false
            let inHand := if hw : wi < pool.size then pool[wi].queue.size else Parallel.depth
            let mut u := Parallel.idle
            if inHand < Parallel.depth then
              let mut list := if hc : wi < chained.size then chained[wi] else Array.emptyWithCapacity 0
              while u == Parallel.idle && list.size != 0 do
                let x := if hl : 0 < list.size then list[0] else 0
                list := Parallel.removeAt list 0
                if (if ho : x < onWorker.size then onWorker[x] else 0) == Parallel.idle then
                  u := x
              if hc : wi < chained.size then
                chained := chained.set wi list hc
              while u == Parallel.idle && inHand == 0 && ready.size != 0 do
                let x := if hr : 0 < ready.size then ready[0] else 0
                ready := Parallel.removeAt ready 0
                if (if ho : x < onWorker.size then onWorker[x] else 0) == Parallel.idle then
                  u := x
            if hw : wi < pool.size ∧ u != Parallel.idle then
              more := true
              -- (sent ahead of what it waits for being kept)
              let early := (if hv : u < waitsFor.size then waitsFor[u] else 0) != 0
              let other := if hu : u < candidates.size then candidates[u] else Tx.failed ""
              let (fresh2, keys2, accounts2, named2, known2) ← gather world machine latest c.recent other false
              for a in fresh2 do
                world := world.keep a false
              -- (the programs whose code was read are registered here too, which versions the code workers hold)
              machine := ((⟨machine, accounts2, latest, 5000⟩ : Bank.Bank).withPrograms keys2 false).machine
              -- the code of the programs this worker lacks goes with it (kept in memory once read: the other
              -- workers will want it too)
              let (lacking, codes) := pool[wi].lacks machine accounts2
              let mut sending := accounts2
              for h in codes do
                if Bank.find sending h == Sbpf.notFound then
                  let (remembering, code) ← world.fetch h
                  world := remembering
                  sending := sending.push code
              -- which of its accounts the worker holds as the last sent that may change them leaves them (each
              -- account as planned, and alone at its place)
              let mine := if hp : u < places.size then places[u] else Array.emptyWithCapacity 0
              let uses := if hp : u < planUses.size then planUses[u] else Array.emptyWithCapacity 0
              let aligned := wi < 64 && sameKeys (if hp : u < planned.size then planned[u] else Array.emptyWithCapacity 0) keys2
                && mine.size.toUInt64 == named2.toUInt64 + keys2.size.toUInt64
              let (owns, holds) := Parallel.holdsOf mine firsts holders accounts2 aligned wi
              let mut placed := true
              for x in owns do
                if !x then
                  placed := false
              -- (one sent ahead only with every account placed, and no code to go with it)
              if !early || (placed && lacking.size == 0) then
                let (worker, message) := pool[wi].request machine other.serialize (if known2 then other.message.blockhash else latest)
                  sending (named2.toUInt64 + keys2.size.toUInt64).toNat lacking holds
                let pushed ← if message.size.toUInt64 + 64 < Parallel.messageMost then worker.ask.push 0 message else pure false
                if pushed then
                  pool := pool.set wi { worker with queue := worker.queue.push u } hw.1
                  if ho : u < onWorker.size then
                    onWorker := onWorker.set u wi ho
                  holders := Parallel.noteHolders holders mine owns uses aligned wi
                  -- (those that wait for it may follow it there)
                  chained := Parallel.offer chained (if hu : u < unlocks.size then unlocks[u] else Array.emptyWithCapacity 0) deps onWorker writesTable
                else if !early then
                  tooLarge := tooLarge.push u
                  if ho : u < onWorker.size then
                    onWorker := onWorker.set u Parallel.here ho
                  holders := Array.replicate holders.size 0
        let mut heard := false
        for wi in [0:pool.size] do
          if hw : wi < pool.size then
            let x := pool[wi]
            if hq : 0 < x.queue.size then
              match ← x.hear.pop with
              | none => pure ()
              | some m =>
                let v := x.queue[0]
                answers := if ha : v < answers.size then answers.set v m.data ha else answers
                arrived := arrived.push v
                pool := if hp : wi < pool.size then pool.set wi { x with queue := Parallel.removeAt x.queue 0 } hp else pool
                heard := true
        -- (the hashes of a batch that came back)
        if hashing then
          aside ← aside.poll pool
        -- (an answer is looked for a while before sleeping: waking takes longer than a transaction often does)
        if !heard && tooLarge.size == 0 then
          for _ in [0:20000] do
            if !heard then
              for x in pool do
                if x.queue.size != 0 && !(← x.hear.isEmpty) then
                  heard := true
        if !heard && tooLarge.size == 0 then
          -- (every answer ring wakes the same waiter)
          if hp : 0 < pool.size then
            let waiter := pool[0].hear.waiter
            let seq ← waiter.prepare
            let mut quiet := true
            for x in pool do
              if x.queue.size != 0 && !(← x.hear.isEmpty) then
                quiet := false
            if quiet then
              waiter.commit seq 5
            else
              waiter.cancel
    let tx := if h : t < candidates.size then candidates[t] else Tx.failed ""
    let raw := if h : t < stream.offered.size then stream.offered[t] else ByteArray.empty
    let msg := tx.message
    -- its accounts: those it names, those it takes from address tables, the tables, and the code of its programs
    -- (none for one a worker ran: what it changed is read against the accounts as they are now)
    let fromWorker := answered.size != 0
    let (fresh, keys, accounts, named, known) ← if fromWorker then
        pure ((Array.emptyWithCapacity 0 : Array Sbpf.Account), msg.keys, (Array.emptyWithCapacity 0 : Array Sbpf.Account), 0, knownIn c.recent msg.blockhash)
      else gather world machine latest c.recent tx false
    for a in fresh do
      world := world.keep a false
    if o.lines then
      IO.println s!"begin {t}"
    if o.timing then
      let now ← Sys.nowUs
      usLoad := usLoad + (now - mark)
      mark := now
    let traced := t == o.trace && (if o.traceSlot == 0 then firstBlock else slot == o.traceSlot)
    let capped := if traced then o.cap else 0
    let bank : Bank.Bank := ⟨{ machine with cap := capped }, accounts, (if known then msg.blockhash else latest), 5000⟩
    -- (as a leader: at most 64 accounts, not processed before, and room for its entry)
    let key := if o.cache || o.choose then Leader.key tx else 0
    let size := if o.choose then raw.size.toUInt64 + 56 else 0
    if o.choose && (keys.size > 64 || done.contains key || entryBytes + size > Leader.entryBytesMost) then
      continue
    if answered.size != 0 && Wire.u8 answered 0 == 2 then
      -- (what the workers still have in hand is waited for, so that the next block starts with nothing left)
      let mut drained : Array Parallel.Worker := Array.emptyWithCapacity pool.size
      if hashing then
        aside ← aside.drain pool
      for x in pool do
        for _ in x.queue do
          let mut got : Option Ipc.Msg := none
          while got.isNone do
            got ← x.hear.recv 1000
        drained := drained.push { x with queue := Array.emptyWithCapacity 4 }
      return ⟨c, s!"transaction {t}: a worker did not hold an account it was to hold", 0, 0, Array.emptyWithCapacity 0, noStream, drained, ""⟩
    -- (the machine as it is now: programs were registered while others were sent out)
    let receipt := if answered.size != 0 then Parallel.receiptOf answered { bank with machine := machine } else bank.process tx false
    if o.results then
      IO.println s!"result {slot} {t} {receipt.charged} {receipt.fee} {receipt.units} {if receipt.error == "" then "-" else receipt.error}"
    if judge && invalid == "" then
      if !receipt.charged then
        invalid := s!"transaction {t} cannot be committed ({receipt.error})"
      else if done.contains key then
        invalid := s!"transaction {t} was processed already"
      else
        -- (its actual cost, as Agave's replay counts it)
        let cost := Leader.cost tx (min receipt.units receipt.limit) receipt.loaded
        let allocated := Leader.allocatedExact tx
        let writes := Leader.writableLocked tx keys
        if !costs.fits cost allocated writes then
          invalid := s!"transaction {t} takes the block past its cost limits"
        else
          costs := costs.add cost allocated writes
          done := done.insert key
    -- (as a leader: only what is charged, and fits in what is left of the block's limits; its estimated cost
    -- counts until it has run, its actual cost after)
    if o.choose then
      let cost := Leader.cost tx receipt.limit (Bank.budget msg keys).loadedLimit
      let allocated := Leader.allocated tx
      let writes := Leader.writable tx keys
      if !receipt.charged || !costs.fits cost allocated writes then
        continue
      costs := costs.add (Leader.cost tx (min receipt.units receipt.limit) receipt.loaded) allocated writes
      done := done.insert key
      entryBytes := entryBytes + size
      stream := stream.add raw
      if stream.bytes >= batchBytes then
        stream ← stream.flush
    if receipt.charged then
      kept := kept.push t
      if (o.cache || o.choose) && known then
        cached := cached.push key
    if o.timing then
      let now ← Sys.nowUs
      usRun := usRun + (now - mark)
      mark := now
    machine := { receipt.bank.machine with clock := clock }
    signatures := signatures + tx.signatures.size.toUInt64
    units := units + receipt.units
    if receipt.error != "" then
      failedCount := failedCount + 1
    if receipt.charged then
      fees := fees + receipt.fee
      let mut paidFor := tx.signatures.size.toUInt64
      for ix in msg.instructions do
        if hp : ix.program < keys.size then
          let program := keys[ix.program]'hp
          if program == Bank.ed25519Program || program == Bank.secp256k1Program || program == Bank.secp256r1Program then
            paidFor := paidFor + Wire.u8 ix.data 0
      signatureFees := signatureFees + 5000 * paidFor
    -- what it changed is kept (each as it was, and as it is now)
    let mut balances := ""
    let mut changes : Array (Sbpf.Account × Sbpf.Account) := Array.emptyWithCapacity 8
    if fromWorker then
      for now in receipt.bank.accounts do
        if Bank.find receipt.bank.accounts now.key == changes.size then
          changes := changes.push ((← world.get now.key), now)
    else
      -- (the accounts it names follow the tables)
      for hk : k in [0:min keys.size (accounts.size - named)] do
        have : k < min keys.size (accounts.size - named) := hk.upper
        let key := keys[k]'(by omega)
        let found := Bank.find receipt.bank.accounts key
        let now := if hf : found < receipt.bank.accounts.size then receipt.bank.accounts[found]'hf else absent key
        if o.lines then
          balances := if k == 0 then toString now.lamports else s!"{balances},{now.lamports}"
        changes := changes.push (accounts[named + k]'(by omega), now)
    let mut again := false
    let mut forget := false
    let mut batchIdx : Array Nat := Array.emptyWithCapacity 8
    let mut batchAcc : Array Sbpf.Account := Array.emptyWithCapacity 8
    for change in changes do
      let was := change.1
      let now := change.2
      if !(same was now) then
        if Sbpf.accountAt touchedSlots touched was.key == Sbpf.notFound then
          touchedSlots := Sbpf.accountLink touchedSlots touched was.key touched.size
          touched := touched.push was
          touchedHashes := touchedHashes.push (world.hashOf was.key)
        world := world.keep now true
        if hashing && now.lamports != 0 && writesLast lastWriter planUses places t now.key then
          batchIdx := batchIdx.push (Sbpf.accountAt touchedSlots touched now.key)
          batchAcc := batchAcc.push now
        if now.owner == Bank.stakeProgram then
          world := world.staked now.key
        if parallel && (changesProgram was || changesProgram now) then
          if was.owner == Sbpf.loaderId || now.owner == Sbpf.loaderId then
            again := true
          else
            forget := true
    if hashing && batchIdx.size != 0 then
      aside ← aside.send pool batchIdx batchAcc
    -- (a program of the upgradeable loader changed: it is registered again from what the transaction left, as
    -- `Bank.process` does, and every worker is sent it again before it next runs it. One of the older loaders'
    -- changed: every worker forgets every program before its next transaction, and is sent them again. What a
    -- worker is running does not use it, or it would have waited for this one.)
    if again then
      let (_, keysNow, accountsNow, _, _) ← gather world machine latest c.recent tx false
      machine := ((⟨machine, accountsNow, latest, 5000⟩ : Bank.Bank).withPrograms keysNow true).machine
      for wi in [0:pool.size] do
        if hw : wi < pool.size then
          let mut others : Array ByteArray := Array.emptyWithCapacity 64
          for p in pool[wi].programs do
            let mut named := false
            for key in keysNow do
              if p.extract 0 32 == key then
                named := true
            if !named then
              others := others.push p
          pool := pool.set wi (pool[wi].withPrograms others) hw
    if forget then
      machine := Parallel.forgetPrograms machine
      for wi in [0:pool.size] do
        if hw : wi < pool.size then
          pool := pool.set wi { pool[wi].withPrograms (Array.emptyWithCapacity 64) with held := Array.emptyWithCapacity 64, forget := true } hw
    if o.timing then
      let now ← Sys.nowUs
      usKeep := usKeep + (now - mark)
      mark := now
    if o.lines then
      IO.println s!"tx {t} {Base58.encode (if hs : tx.signatures.size ≠ 0 then tx.signatures[0]'(by omega) else ByteArray.empty)} err={if receipt.error == "" then "-" else receipt.error} charged={receipt.charged} fee={receipt.fee} cu={receipt.units} bal={balances}"
      for line in receipt.logs do
        IO.println s!"log {t} {line}"
      -- token accounts among its accounts, and what they hold afterwards (the amount is 8 bytes at offset 64)
      let mut tokens := ""
      for hk : k in [0:keys.size] do
        let found := Bank.find receipt.bank.accounts (keys[k]'hk.upper)
        if hf : found < receipt.bank.accounts.size then
          let a := receipt.bank.accounts[found]'hf
          if a.data.size >= 165 && (a.owner == tokenProgram || a.owner == token2022Program) && a.data.size != 82 && Wire.u8 a.data 108 != 0 then
            tokens := tokens ++ s!" {k}:{Wire.u64 a.data 64}"
      IO.println s!"tokens {t}{tokens}"
      let mut calls := ""
      for f in receipt.frames do
        calls := calls ++ s!" {f.depth}:{Base58.encode f.program}"
      IO.println s!"calls {t}{calls}"
      if receipt.why != "" then
        let mut missing := ""
        if RunBlock.findAt receipt.why.toUTF8 "status 6,".toUTF8 0 == 0 then
          for a in accounts do
            if a.data.size > 4 && Wire.u32 a.data 0 == 0x464c457f then
              missing := missingCalls a.data missing
            else if a.data.size > 49 && Wire.u32 a.data 45 == 0x464c457f then
              missing := missingCalls a.data missing
          for id in machine.ids do
            let code ← world.get id
            if code.owner == Sbpf.loaderId && code.data.size >= 36 then
              let holder ← world.get (code.data.extract 4 36)
              let mut used := false
              for key in keys do
                if key == id then
                  used := true
              if used then
                missing := missingCalls holder.data missing
        IO.println s!"why {t} {receipt.why}{if missing != "" then s!" · lacks:{missing}" else ""}"
    if traced then
      IO.println s!"    [{receipt.error}] [{receipt.why}] {receipt.units} units"
      for line in receipt.logs do
        IO.println s!"    {line}"
      for f in receipt.frames do
        let mut refs := ""
        for mt in f.metas do
          refs := refs ++ s!" {mt.index}{if mt.signer then "s" else ""}{if mt.writable then "w" else ""}"
        IO.println s!"    depth {f.depth} {Base58.encode f.program}:{refs} · {Hex.encode (f.data.extract 0 16)}"
      for hk : k in [0:min keys.size (accounts.size - named)] do
        have : k < min keys.size (accounts.size - named) := hk.upper
        let key := keys[k]'(by omega)
        let was := accounts[named + k]'(by omega)
        let found := Bank.find receipt.bank.accounts key
        let now := if hf : found < receipt.bank.accounts.size then receipt.bank.accounts[found]'hf else absent key
        IO.println s!"    account {k} {Base58.encode key} {was.lamports} -> {if found < receipt.bank.accounts.size then now.lamports else 0}"
        if found < receipt.bank.accounts.size && now.data != was.data && now.data.size <= 200 then
          IO.println s!"      data was {Hex.encode was.data}"
          IO.println s!"      data now {Hex.encode now.data}"
      Sys.exit 0
    -- (with workers: those that waited for this one may go once they wait for nothing more)
    -- (or may follow on the worker all those it still waits for went to)
    if parallel then
      if ho : t < onWorker.size then
        onWorker := onWorker.set t Parallel.kept ho
      let freed := if hu : t < unlocks.size then unlocks[t] else Array.emptyWithCapacity 0
      for v in freed do
        if hv : v < waitsFor.size then
          let left := waitsFor[v] - 1
          waitsFor := waitsFor.set v left hv
          if left == 0 && (if ho : v < onWorker.size then onWorker[v] else 0) == Parallel.idle then
            ready := Parallel.insertSorted ready v
      chained := Parallel.offer chained freed deps onWorker writesTable
  -- (the hashes still to come back)
  if hashing then
    aside ← aside.drain pool
  -- ---- the block's end
  -- (a leader's block: its blockhash is that of the entries sent, and it is made now, within the bounds)
  let nowUs ← Sys.nowUs
  let time := if block.producedAt != 0 then block.producedAt else max stream.low (min (nowUs * 1000) stream.high)
  -- (and its footer rewards those who voted eight slots before, as the vote service found them by now)
  let found ← if streaming && stream.rewards != "" then rewardsFor stream.rewards slot stream.version stream.signers stream.deadline
    else pure ByteArray.empty
  let block := if streaming then { block with
      blockhash := Sha256.hash stream.hash, producedAt := time, certificates := if found.size != 0 then found else block.certificates }
    else block
  stream := { stream with time := time, certs := block.certificates }
  let mut closing : Array Sbpf.Account := Array.emptyWithCapacity 8
  -- the footer says when the block was produced: the clock takes the second, and an account keeps the nanoseconds
  let clockNow ← world.get Sbpf.clockSysvar
  closing := closing.push { clockNow with data := clockData slot (if turning then block.producedAt / 1000000000 else Wire.u64 clockNow.data 8) epoch (epoch + 1) (block.producedAt / 1000000000) }
  closing := closing.push ⟨nanosecondClock, Sbpf.systemProgram, 946560, u64 block.producedAt, false⟩
  -- the footer's certificates: who voted on the slot eight back (they are credited, and the leader with
  -- them), and who made the previous block final (their roots advance)
  let certs := Alpenglow.parse block.certificates
  if certs.error != "" then
    return ⟨c, certs.error, 0, 0, Array.emptyWithCapacity 0, noStream, pool, ""⟩
  if certs.rewardSlot != 0 && certs.rewardSlot + 8 != slot then
    return ⟨c, s!"its footer rewards slot {certs.rewardSlot}, which is not eight slots back", 0, 0, Array.emptyWithCapacity 0, noStream, pool, ""⟩
  -- (the vote accounts it credits, and for each the account and its state as the footer leaves it)
  let mut voteKeys : Array ByteArray := Array.emptyWithCapacity 1024
  let mut voteSlots : Array UInt64 := Array.replicate 4096 0
  let mut votes : Array (Sbpf.Account × Alpenglow.VoteState) := Array.emptyWithCapacity 1024
  let mut leaderReward : UInt64 := 0
  let mut leaderCredited := "nobody"
  let genesis ← world.get genesisCertificate
  let migrationEpoch := if genesis.data.size >= 8 && manifest.slotsPerEpoch != 0 then Wire.u64 genesis.data 0 / manifest.slotsPerEpoch else 0xFFFFFFFFFFFFFFFE
  for pass in [0:2] do
    let about := if pass == 0 then certs.rewardSlot else certs.finalSlot
    if about != 0 then
      let stakes := stakesOf manifest (if manifest.slotsPerEpoch == 0 then 0 else about / manifest.slotsPerEpoch)
      -- (the validators in order: the same for every block of an epoch)
      if stakes.epoch != rankedEpoch || rankedOrder.size == 0 then
        rankedOrder := Alpenglow.ranks stakes.voters
        rankedEpoch := stakes.epoch
      let ranked := rankedOrder
      -- when the slot in question ended, counted back from when this block was produced (slots are 200 ms)
      let nanos := block.producedAt - 200000000 * (slot - about)
      let inflation ← world.get voteRewardAccount
      let mut possible : UInt64 := 0
      let mut perEpoch : UInt64 := 0
      if Wire.u64 inflation.data 16 == epoch then
        possible := Wire.u64 inflation.data 0
        perEpoch := Wire.u64 inflation.data 8
      else if inflation.data.size >= 49 && Wire.u8 inflation.data 24 == 1 && Wire.u64 inflation.data 41 == epoch then
        possible := Wire.u64 inflation.data 25
        perEpoch := Wire.u64 inflation.data 33
      for hr : rank in [0:ranked.size] do
        if Alpenglow.namedByAny (if pass == 0 then certs.rewardBits else certs.finalBits) rank then
          let v := ranked[rank]'hr.upper
          let mut at_ := Sbpf.keyAt voteSlots voteKeys v.vote
          if at_ == Sbpf.notFound then
            let account ← world.get v.vote
            let parsed := Alpenglow.VoteState.parse account.data
            if account.owner == Bank.voteProgram && parsed.ok then
              at_ := votes.size
              voteSlots := Sbpf.keyLink voteSlots voteKeys v.vote votes.size
              voteKeys := voteKeys.push v.vote
              votes := votes.push (account, parsed)
          if hv : at_ < votes.size then
            let (account, was) := votes[at_]'hv
            let mut st := was
            if pass == 0 then
              st := st.voted about nanos
              let reward := Alpenglow.ratio possible v.stake perEpoch stakes.total
              leaderReward := Alpenglow.saturating leaderReward (reward - reward / 2)
              if reward / 2 != 0 then
                st := st.credit migrationEpoch epoch (reward / 2)
            else
              st := (st.rooted about).voted about nanos
            votes := votes.set at_ (account, st) hv
  -- the leader is credited the other half of every reward
  if certs.rewardSlot != 0 && leaderReward != 0 then
    let leaderVote := LeaderSchedule.leaderAt leaderVotes slot
    let mut at_ := Sbpf.keyAt voteSlots voteKeys leaderVote
    if at_ == Sbpf.notFound && leaderVote.size == 32 then
      let account ← world.get leaderVote
      let parsed := Alpenglow.VoteState.parse account.data
      if account.owner == Bank.voteProgram && parsed.ok then
        at_ := votes.size
        voteKeys := voteKeys.push leaderVote
        votes := votes.push (account, parsed)
    if hv : at_ < votes.size then
      let (account, st) := votes[at_]'hv
      votes := votes.set at_ (account, st.credit migrationEpoch epoch leaderReward) hv
      leaderCredited := Base58.encode leaderVote
  for vote in votes do
    let (account, st) := vote
    let data := st.bytes
    if data.size != 0 then
      closing := closing.push { account with data := data }
  -- the block's hash joins the recent blockhashes
  let oldRecent ← world.get recentBlockhashesSysvar
  closing := closing.push { oldRecent with data := recentBlockhashesWith oldRecent.data block.blockhash 5000 }
  -- the fees: half of what was paid per signature is burned, the rest goes to whoever collects for the leader
  let burned := signatureFees * 50 / 100
  let deposit := (fees - signatureFees) + (signatureFees - burned)
  let leader := LeaderSchedule.leaderAt leaderCollectors slot
  -- (what is burned, and what cannot be delivered, leaves the supply)
  supply := supply - burned - deposit
  if deposit != 0 && leader.size == 32 then
    -- (the footer may just have rewritten this very account: a leader's vote account can collect its fees)
    let mut collector ← world.get leader
    let mut rewritten := Sbpf.notFound
    for hk : k in [0:closing.size] do
      let c := closing[k]'hk.upper
      if c.key == leader then
        collector := c
        rewritten := k
    -- the collector is the leader's vote account (no questions asked), or a system account that this
    -- leaves exempt from rent; anything else, and the fees are burned
    let isVote := leader == LeaderSchedule.leaderAt leaderVotes slot
    let after := collector.lamports + deposit
    let rentOk := after >= machine.rentMinimum collector.data.size
      || (collector.lamports != 0 && collector.lamports < machine.rentMinimum collector.data.size)
    if isVote || (collector.owner == Sbpf.systemProgram && !(Bank.reserved leader) && (leader == incinerator || rentOk)) then
      if hr : rewritten < closing.size then
        closing := closing.set rewritten { collector with lamports := after } hr
      else
        closing := closing.push { collector with lamports := after }
      supply := supply + deposit
      if o.lines then
        IO.println s!"reward {Base58.encode leader} {deposit} {after}"
  -- this slot had a block
  let oldHistory ← world.get slotHistorySysvar
  closing := closing.push { oldHistory with data := slotHistoryWith oldHistory.data slot }
  -- what was sent to the incinerator in this slot is gone
  let ashes ← world.get incinerator
  for was in touched do
    if was.key == incinerator && ashes.lamports != 0 then
      closing := closing.push (absent incinerator)
      supply := supply - ashes.lamports
  for a in closing do
    let was ← world.get a.key
    if Sbpf.accountAt touchedSlots touched a.key == Sbpf.notFound then
      touchedSlots := Sbpf.accountLink touchedSlots touched a.key touched.size
      touched := touched.push was
      touchedHashes := touchedHashes.push (world.hashOf a.key)
    world := world.keep a true
  let mut recent := c.recent ++ block.blockhash
  if recent.size > 32 * 151 then
    recent := recent.extract (recent.size - 32 * 151) recent.size
  let mut processed := c.processed
  if o.cache || o.choose then
    processed := Array.emptyWithCapacity 152
    for hk : k in [(if c.processed.size >= 151 then c.processed.size - 150 else 0):c.processed.size] do
      processed := processed.push c.processed[k]
    processed := processed.push cached
  let usFooter := (← Sys.nowUs) - mark
  mark ← Sys.nowUs
  -- ---- the lattice hash moves by exactly what changed (`latticeMoved`)
  let (moved, sum) ← latticeMoved world (if parallel then pool else Array.emptyWithCapacity 0) c.sum touched touchedHashes aside
  world := moved
  if o.lines then
    for was in touched do
      let now ← world.get was.key
      IO.println s!"changed {Base58.encode was.key} {now.lamports} {Base58.encode now.owner} {now.data.size} {Hex.encode ((Sha256.hash now.data).extract 0 8)} was {was.lamports} {was.data.size} {Hex.encode ((Sha256.hash was.data).extract 0 8)}"
  let usHash := (← Sys.nowUs) - mark
  if o.timing then
    IO.println s!"timing: accounts read {usLoad / 1000} ms, transactions run {usRun / 1000} ms, changes kept {usKeep / 1000} ms, footer and closing {usFooter / 1000} ms, lattice hash {usHash / 1000} ms"
  let inner := Sha256.hash (c.bankHash ++ u64 signatures ++ block.blockhash)
  let mut bankHash := Sha256.hash (inner ++ LtHash.bytes sum)
  -- what the signature checkers found
  let waited ← Sys.nowUs
  let mut bad : UInt64 := 0
  for fd in hearChecker do
    let answer ← Sys.read fd 8
    bad := bad + (if answer.size == 8 then Wire.u64 answer 0 else 0xFFFFFFFF)
  if o.timing && hearChecker.size != 0 then
    IO.println s!"timing: waited {((← Sys.nowUs) - waited) / 1000} ms for the signature checks"
  let took := (← Sys.nowMs) - started
  if !o.live || (block.bankHash.size == 32 && bankHash != block.bankHash) then
    IO.println s!"slot {slot}: {block.transactions.size} transactions ({failedCount} failed), {signatures} signatures, {Fmt.thousands units} compute units, {touched.size} accounts changed ({votes.size} vote accounts by the footer), fees {fees} · {took} ms"
    if o.lines then
      IO.println s!"footer: final slot {certs.finalSlot} ({certs.finalBits.size} bitmaps), reward slot {certs.rewardSlot} ({certs.rewardBits.size} bitmaps), leader reward {leaderReward} to {leaderCredited}, migration epoch {migrationEpoch}"
    IO.println s!"  bank hash  {Base58.encode bankHash}"
    IO.println s!"  the block's {Base58.encode block.bankHash}  {if bankHash == block.bankHash then "MATCH" else "(differs)"}{if hearChecker.size == 0 then "" else if bad == 0 then " · signatures valid" else s!" · {bad} SIGNATURES DO NOT VERIFY"}"
  if o.follow && block.bankHash.size == 32 then
    bankHash := block.bankHash
  -- the programs' machine code, kept within its budget (`Sbpf.Machine.trim`)
  machine := machine.trim codeBudget slot
  let next : Chain := ⟨slot, w.id, w.parent, block.parentId, bankHash, sum, block.blockhash, recent, supply, height, machine, manifest,
    leaderVotes, leaderCollectors, rankedOrder, rankedEpoch, owing, owingFrom, c.layers.push world.top, processed⟩
  if invalid != "" then
    IO.println s!"slot {slot}: not to be voted for: {invalid}"
  return ⟨next, "", signatures, bad, kept, stream, pool, invalid⟩

/-- Position in `tree` of the chain of block `id` of `slot`, or `Sbpf.notFound`. -/
def chainAt (tree : Array Chain) (slot : UInt64) (id : ByteArray) : Nat := Id.run do
  for h : k in [0:tree.size] do
    if tree[k].slot == slot && tree[k].id == id then
      return k
  return Sbpf.notFound

/-- The chains of `tree` built on `c`, once `c` is final: each without the layer of `c`'s block, which the
final world now holds. The others are dropped. -/
def descendants (tree : Array Chain) (c : Chain) : Array Chain := Id.run do
  let mut kept : Array Chain := Array.emptyWithCapacity tree.size
  for d in tree do
    -- (a chain comes after the one it is built on)
    if (d.parent == c.slot && d.parentId == c.id) || chainAt kept d.parent d.parentId != Sbpf.notFound then
      let mut layers : Array Held := Array.emptyWithCapacity d.layers.size
      for h : i in [1:d.layers.size] do
        layers := layers.push (d.layers[i]'h.upper)
      kept := kept.push { d with layers := layers }
  return kept

/-- How many blocks a chain may run ahead of the final one. -/
def aheadMost : Nat := 32

/-! ## Leading

When the schedule names this node to lead the slots of a window, it makes their blocks: each built on the
one before, the first on the block that ended the window before, as soon as that block has been executed
here. A block holds the transactions received (`--transactions`) that may go in (`Leader`), the most fee
for the block they take first. It is made as it is executed (`step`, choosing, with a `Stream`): the header
goes out at once, the transactions in batches as they are chosen, more taken as they come until the slot's
time is up; then the footer with the bank hash and the tick that ends the slot. -/

/-- The name this client gives in its blocks' footers. -/
def producer : ByteArray := "lean-client".toUTF8

/-- This node's block for `stream.slot` on chain `c`, whose block's last set of shreds has root `chained`:
made from what of `stream.offered` may go in (and, with an intake, what comes before the stream's deadline),
at `at_` (nanoseconds; 0 for when it is done), with the footer's certificates `certs` (empty for none),
executed, and sent as it is made if the stream is live. Returns the block, as one waiting that has been
executed, and what executing it gave (`kept`: which of `stream.offered` went in; `stream`: the block as made,
its data shreds in `data`). -/
def lead (world : World) (c : Chain) (o0 : Options) (stream0 : Stream) (chained : ByteArray) (at_ : UInt64)
    (certs0 : ByteArray) : IO (Waiting × Executed) := do
  -- (nothing said of each block made)
  let o := { o0 with live := true, choose := true }
  -- its time: within what validators allow, after the parent's and at most 400 ms a slot later
  let parentClock ← ({ world with below := c.layers, top := Held.empty 16 } : World).get nanosecondClock
  let parentNs := if parentClock.lamports != 0 then Wire.u64 parentClock.data 0
    else c.machine.clock.unixTimestamp * 1000000000
  -- (no certificates: three absent ones)
  let certs := if certs0.size != 0 then certs0 else ((ByteArray.emptyWithCapacity 3).push 0 |>.push 0).push 0
  -- the transactions offered, the most fee for the block first
  let mut parsed : Array Tx.Transaction := Array.emptyWithCapacity stream0.offered.size
  let mut keys : Array UInt64 := Array.emptyWithCapacity stream0.offered.size
  for b in stream0.offered do
    let p := (Tx.parseAt b 0).1
    parsed := parsed.push p
    keys := keys.push (Leader.priority p)
  let mut offered : Array Tx.Transaction := Array.emptyWithCapacity parsed.size
  let mut raws : Array ByteArray := Array.emptyWithCapacity parsed.size
  let mut times : Array UInt64 := Array.emptyWithCapacity parsed.size
  for k in Leader.order keys do
    if h : k < parsed.size ∧ k < stream0.offered.size then
      offered := offered.push (parsed[k]'h.1)
      raws := raws.push (stream0.offered[k]'h.2)
      times := times.push (if ht : k < stream0.times.size then stream0.times[k] else 0)
  -- the header goes out first, chained to the parent's last set
  let s0 := { stream0 with
    parent := c.slot, root := chained, hash := c.latest, index := 0, offered := raws, times := times,
    low := parentNs + 1, high := parentNs + 400000000 * (stream0.slot - c.slot) }
  let s1 ← s0.cut (Block.header c.slot c.id) 0 false
  let block : Block.Contents := ⟨"", offered, Sha256.hash c.latest, ByteArray.empty, (if at_ != 0 then max s0.low (min at_ s0.high) else 0),
    certs, c.id⟩
  let w0 : Waiting := ⟨stream0.slot, c.slot, ByteArray.empty, stream0.version, Alpenglow.parse certs, true, block, true⟩
  let r ← step world c w0 o false (Array.emptyWithCapacity 0) (Array.emptyWithCapacity 0) s1 (Array.emptyWithCapacity 0)
  -- then the footer, with the bank hash, and the tick that ends the slot
  let s2 ← r.stream.cut (Block.footer r.chain.bankHash r.stream.time producer r.stream.certs) 64 false
  let (tick, _) := Block.entries s2.hash #[#[]]
  let s3 ← s2.cut tick 64 true
  let id := Block.id s3.data c.slot c.id
  let mut taken : Array Tx.Transaction := Array.emptyWithCapacity r.kept.size
  for k in r.kept do
    -- (those that came during the slot are not among `offered`; the block holds them by their bytes)
    if h : k < s3.offered.size then
      taken := taken.push (Tx.parseAt s3.offered[k] 0).1
  let made := { block with
    transactions := taken, blockhash := Sha256.hash r.stream.hash, bankHash := r.chain.bankHash, producedAt := r.stream.time }
  return ({ w0 with id := id, block := { made with certificates := r.stream.certs }, final := Alpenglow.parse r.stream.certs },
    { r with chain := { r.chain with id := id }, stream := s3 })

/-- Where each validator takes shreds, by identity, as the node's directory says: the address packed as
`ip <<< 16 ||| port`. -/
def shredBook (nodeIp : UInt32) (nodePort : UInt16) : IO (Array (ByteArray × UInt64)) := do
  let b ← RunBlock.httpGet nodeIp nodePort "/nodes.json"
  let mut out : Array (ByteArray × UInt64) := Array.emptyWithCapacity 4096
  let key := "\"identity\": ".toUTF8
  let mut at_ := RunBlock.findAt b key 0
  while at_ < b.size do
    let id := Base58.decode (RunBlock.jsonField b "identity" at_)
    let (ip, port) := RunBlock.parseAddr (RunBlock.jsonField b "shreds" at_)
    if id.size == 32 && ip != 0 && port != 0 then
      out := out.push (id, (ip.toUInt64 <<< 16) ||| port.toUInt64)
    at_ := RunBlock.findAt b key (at_ + 1)
  return out

/-- Position of `key` among `nodes` (their `vote` holds the identity), or `nodes.size`. -/
def positionOf (nodes : Array Snapshot.Voter) (key : ByteArray) : Nat := Id.run do
  for h : k in [0:nodes.size] do
    if nodes[k].vote == key then
      return k
  return nodes.size

def bytes32 (b : ByteArray) : ByteArray := if b.size == 32 then b else Sbpf.zeros ByteArray.empty 32

/-- Tells the vote service listening on `port` of something (see `--votes`); 0 is no vote service. -/
def tell (sock : UInt64) (port : UInt16) (event : ByteArray) : IO Unit := do
  if port != 0 then
    let _ ← Sys.sendTo sock 0x7F000001 port event

/-- That block `w` was executed, and whether its bank hash is the one its footer states. -/
def executedEvent (w : Waiting) (valid : Bool) : ByteArray :=
  ((ByteArray.emptyWithCapacity 82).push 1 ++ u64 w.slot ++ bytes32 w.id ++ u64 w.parent ++ bytes32 w.block.parentId).push (if valid then 1 else 0)

def finalEvent (c : Chain) : ByteArray := (ByteArray.emptyWithCapacity 41).push 2 ++ u64 c.slot ++ bytes32 c.id

def signersEvent (epoch : UInt64) : ByteArray := (ByteArray.emptyWithCapacity 9).push 3 ++ u64 epoch

/-- What a footer's reward certificates name: how many votes, of which slot. -/
def rewarding (c : Alpenglow.Certs) : String :=
  if c.rewardBits.size == 0 then "no rewards" else s!"rewards for {Alpenglow.namedTotal c} votes of slot {c.rewardSlot}"

/-- That this node is to lead the window from `slot` (the vote service then keeps the reward certificates of
its footers written: `rewardsFor`). -/
def leadEvent (slot : UInt64) : ByteArray := (ByteArray.emptyWithCapacity 9).push 4 ++ u64 slot


/-- The validators whose votes count in an epoch, in the order certificates name them (rank 0 first):
each one's vote account, identity, BLS key and stake (120 bytes). -/
def signersBytes (e : Snapshot.EpochStakes) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (120 * e.voters.size)
  for v in Alpenglow.ranks e.voters do
    b := b ++ v.vote ++ v.node ++ v.bls ++ u64 v.stake
  return b

/-- Writes the validators of `epoch` where the vote service reads them, and tells it. -/
def announce (sock : UInt64) (port : UInt16) (stateDir : String) (m : Snapshot.Manifest) (epoch : UInt64) : IO Unit := do
  if !(← Sys.writeFileAtomic s!"{stateDir}/replay/signers-{epoch}.bin" (signersBytes (stakesOf m epoch))) then
    fail s!"cannot write to {stateDir}/replay"
  tell sock port (signersEvent epoch)

/-- How the executor is going, for the node to show (see `Export.json`). -/
def status (slot executed early certified tip savedSlot : UInt64) (stopped : Bool) (recent : Array Bool) (recentAt : UInt64) : IO ByteArray := do
  -- of the last 1,000 blocks made final while this node was at the tip (not catching up), how many it had executed first
  let mut recentEarly := 0
  for b in recent do
    if b then recentEarly := recentEarly + 1
  return s!"\{\"slot\": {slot}, \"executed\": {executed}, \"early\": {early}, \"recentFinal\": {min recentAt recent.size.toUInt64}, \"recentEarly\": {recentEarly}, \"certificates\": {certified}, \"behind\": {if tip > slot then tip - slot else 0}, \"savedSlot\": {savedSlot}, \"at\": {← Sys.nowMs}, \"stopped\": {stopped}}".toUTF8

def main : IO Unit := do
  let args ← RunProgram.args
  let mut stateDir := ""
  let mut blocksDir := ""
  let mut count : UInt64 := 0
  let mut live := false
  let mut resume := false
  let mut until_ : UInt64 := 0
  let mut node := "127.0.0.1:9184"
  let mut fetchers := 24
  let mut votes : UInt16 := 0
  let mut lines := false
  -- for looking into a block that does not match: carry on from the block's own bank hash, so that what
  -- later blocks read of it (the slot hashes) is right and their transactions can still be compared
  let mut follow := false
  -- say where each block's time went
  let mut timing := false
  let mut interpret := false
  let mut checkers := 3
  let mut workerCount := 0
  let mut trace := Sbpf.notFound
  let mut cap : UInt64 := 0
  let mut traceSlot : UInt64 := 0
  let mut identityFile := ""
  let mut shadow : UInt64 := 0
  let mut transactions := ""
  let mut compact := false
  let mut results := false
  let mut i := 2
  while i < args.size do
    let a := RunProgram.part args i
    if a == "--lines" then
      lines := true
      i := i + 1
    else if a == "--follow" then
      follow := true
      i := i + 1
    else if a == "--timing" then
      timing := true
      i := i + 1
    else if a == "--interpret" then
      interpret := true
      i := i + 1
    else if a == "--live" then
      live := true
      i := i + 1
    else if a == "--resume" then
      resume := true
      i := i + 1
    else if a == "--compact" then
      compact := true
      i := i + 1
    else if a == "--results" then
      results := true
      i := i + 1
    else if a == "--help" then
      IO.print usage
      return
    else if i + 1 >= args.size then
      fail s!"{a} needs a value\n{usage}"
      return
    else
      let v := RunProgram.part args (i + 1)
      if a == "--state" then
        stateDir := v
      else if a == "--blocks" then
        blocksDir := v
      else if a == "--until" then
        until_ := RunBlock.number v
      else if a == "--node" then
        node := v
      else if a == "--fetchers" then
        fetchers := (RunBlock.number v).toNat
      else if a == "--votes" then
        votes := (RunBlock.number v).toUInt16
      else if a == "--workers" then
        workerCount := (RunBlock.number v).toNat
      else if a == "--signatures" then
        checkers := (RunBlock.number v).toNat
      else if a == "--count" then
        count := RunBlock.number v
      else if a == "--trace" then
        trace := (RunBlock.number v).toNat
      else if a == "--cap" then
        cap := RunBlock.number v
      else if a == "--at" then
        traceSlot := RunBlock.number v
      else if a == "--identity" then
        identityFile := v
      else if a == "--shadow" then
        shadow := RunBlock.number v
      else if a == "--transactions" then
        transactions := v
      else
        fail s!"unknown option {a}\n{usage}"
      i := i + 2
  if compact && stateDir != "" then
    compactLive stateDir
    if blocksDir == "" then
      return
  if stateDir == "" || blocksDir == "" then
    fail usage
  if live then
    finishCompaction s!"{stateDir}/live"
    checkers := 0
  else if count == 0 then
    count := 1
  -- (with --live, a stop is said where the node finds the executor's status, with its reason)
  let stopFile := if live then s!"{blocksDir}/replay.json" else ""
  -- ---- the processes that check signatures, started before there is much to copy
  let mut askChecker : Array UInt64 := Array.emptyWithCapacity checkers
  let mut hearChecker : Array UInt64 := Array.emptyWithCapacity checkers
  if checkers > 16 then
    checkers := 16
  if checkers != 0 then
    Sys.ignoreBrokenPipes
    for w in [0:checkers] do
      let (requests, ask) ← Sys.pipe
      let (hear, answers) ← Sys.pipe
      let pid ← Sys.fork
      if pid == 0 then
        Sys.dieWithParent
        Sys.close ask
        Sys.close hear
        for fd in askChecker do
          Sys.close fd
        signatureWorker blocksDir w checkers requests answers
        Sys.exit 0
      if Sys.isErr pid then
        fail "cannot start a process to check signatures"
      Sys.close requests
      Sys.close answers
      askChecker := askChecker.push ask
      hearChecker := hearChecker.push hear
  -- ---- the processes that run transactions (`Parallel`), started before there is much to copy
  let mut workers : Array Parallel.Worker := Array.emptyWithCapacity 32
  if workerCount > 32 then
    workerCount := 32
  if workerCount != 0 then
    -- (every answer ring wakes the one waiter the executor sleeps on)
    let waiter ← Ipc.Waiter.create
    -- (and one more, which hashes accounts as each block goes: see `step`)
    for wi in [0:workerCount + 1] do
      let ask ← Ipc.Ring.createLazy 4 (Parallel.messageMost + 4096) (← Ipc.Waiter.create)
      let hear ← Ipc.Ring.createLazy 4 (Parallel.messageMost + 4096) waiter
      let pid ← Sys.fork
      if pid == 0 then
        Sys.dieWithParent
        for fd in askChecker do
          Sys.close fd
        for fd in hearChecker do
          Sys.close fd
        Parallel.worker ask hear s!"{stateDir}/replay/programs-{wi}.bin"
        Sys.exit 0
      if Sys.isErr pid then
        fail "cannot start a process to run transactions"
      workers := workers.push ⟨ask, hear, Array.emptyWithCapacity 64, Parallel.indexOf (Array.emptyWithCapacity 0), Array.emptyWithCapacity 64,
        Array.emptyWithCapacity 4, false⟩
  let mut signaturesChecked : UInt64 := 0
  let mut signaturesBad : UInt64 := 0
  -- ---- the state
  let state ← Sys.readFile s!"{stateDir}/state.json" 65536
  let shardCount := (RunBlock.number (RunBlock.jsonField state "shards" 0)).toNat
  let seedBytes := Hex.decode (RunBlock.jsonField state "seed" 0)
  if shardCount == 0 || seedBytes.size != 8 || RunBlock.jsonField state "format" 0 != "2" then
    fail s!"{stateDir} holds no store this version can read"
  let seed := Wire.u64 seedBytes 0
  let mut shards : Array Accounts.Shard := Array.emptyWithCapacity shardCount
  for id in [0:shardCount] do
    let shard ← Accounts.Shard.openRead stateDir id seed
    if shard.failed then
      fail s!"cannot open shard {id} of {stateDir}"
    shards := shards.push shard
  let mfd ← Sys.openFile s!"{stateDir}/manifest.bin" 0
  let mut manifest := Snapshot.parse (← Sys.readAt mfd 0 (← Sys.fileSize mfd).toNat)
  Sys.close mfd
  if manifest.error != "" then
    fail s!"{stateDir}/manifest.bin: {manifest.error}"
  if manifest.ltHash.size < 2048 then
    fail s!"{stateDir}/manifest.bin records no lattice hash"
    return
  -- ---- the chain as the snapshot left it, or with --live as an earlier run saved it (see `checkpoint`)
  let mut slot := manifest.slot
  let mut bankHash := manifest.hash
  let mut sum := LtHash.ofBytes manifest.ltHash
  let mut latest := manifest.blockhash
  let mut supply := manifest.capitalization
  let mut height := manifest.blockHeight
  -- (the manifest keeps the recent blockhashes in no order, each with its number)
  let mut recent := ByteArray.emptyWithCapacity (40 * 512)
  for back in [0:151] do
    for k in [0:manifest.queue.size / 56] do
      if Wire.u64 manifest.queue (56 * k + 40) + 150 == manifest.lastHashIndex + back.toUInt64 then
        recent := recent ++ manifest.queue.extract (56 * k) (56 * k + 32)
  let dir := s!"{stateDir}/{if live then "live" else "replay"}"
  Sys.mkdir dir
  let saved ← Sys.readFile s!"{stateDir}/live/bank.bin" 16384
  let resumed := (live || resume) && saved.size >= 2152 && saved.extract 0 8 == bankMagic
  if resume && !resumed then
    fail s!"{stateDir}/live holds no saved state"
  -- (the log of changes: the one --live keeps, or a new one, over that one if resuming)
  let written ← if live && resumed then Accounts.Shard.reopen s!"{stateDir}/live" 0 seed (Wire.u64 saved 16) live
    else Accounts.Shard.create dir 0 seed
  let mut logs : Array Accounts.Shard := #[written]
  if resumed && !live then
    logs := logs.push (← Accounts.Shard.reopen s!"{stateDir}/live" 0 seed (Wire.u64 saved 16) live)
  for log in logs do
    if log.failed then
      fail s!"cannot open the log of changes in {dir}"
  if resumed then
    slot := Wire.u64 saved 8
    bankHash := saved.extract 24 56
    latest := saved.extract 56 88
    sum := LtHash.ofBytes (saved.extract 88 2136)
    supply := Wire.u64 saved 2136
    height := Wire.u64 saved 2144
    recent := saved.extract 2152 saved.size
  let mut world : World := ⟨shards, logs, Held.empty heldSlots, Array.emptyWithCapacity 0, Held.empty 1024, ByteArray.empty⟩
  -- the stake rewards of the epoch that ended, while they are being paid (see `turn`)
  let mut owing := ByteArray.empty
  let mut owingFrom : Array UInt64 := Array.emptyWithCapacity 0
  if resumed then
    let keys ← Sys.readFile s!"{stateDir}/live/stake-keys.bin" 0x10000000
    world := { world with stakeKeys := keys }
    -- the stakes of epochs the snapshot did not know (every one an epoch's turn has written since), and rewards
    -- still being paid
    let mut known := manifest.epochStakes
    let mut newest : UInt64 := 0
    for e in known do
      if e.epoch > newest then
        newest := e.epoch
    let mut more ← Sys.readFile s!"{stateDir}/live/stakes-{newest + 1}.bin" 0x1000000
    while more.size >= 16 do
      known := known.push (Snapshot.EpochStakes.ofBytes more)
      newest := newest + 1
      more ← Sys.readFile s!"{stateDir}/live/stakes-{newest + 1}.bin" 0x1000000
    manifest := { manifest with epochStakes := known }
    -- (a block asks for those of its epoch and of the next: programs see the next one's as this epoch's stake)
    if newest <= epochOf manifest slot then
      fail s!"{stateDir}/live holds no stakes for epoch {epochOf manifest slot + 1}"
    if Wire.u8 (← world.get Sbpf.epochRewardsSysvar).data 80 == 1 then
      let file ← Sys.readFile s!"{stateDir}/live/rewards.bin" 0x10000000
      let shares := (Wire.u64 file 0).toNat
      for k in [0:shares] do
        owingFrom := owingFrom.push (Wire.u64 file (8 + 8 * k))
      owing := file.extract (8 + 8 * shares) file.size
  -- the features the accounts say are on (`Features`): whatever has turned on since the snapshot changes
  -- inflation as it did then, and one whose rules this client does not have yet stops it
  let featureSlots := Features.slots (← featureAccounts world) slot
  let features := Features.setOf featureSlots
  if features &&& Features.missing != 0 then
    stopAt stopFile slot s!"the chain has turned on features this client does not have the rules of yet: {Features.names (features &&& Features.missing)}"
  manifest := { manifest with inflation := inflationAfter manifest featureSlots manifest.slot }
  let machine := { Sbpf.Machine.create ⟨0, 0, 0, 0, 0⟩ 200000 with interpret := interpret, features := features }
  -- the last block known to be final, and the blocks executed since that are not yet known to be
  let mut final : Chain := ⟨slot, ByteArray.empty, 0, ByteArray.empty, bankHash, sum, latest, recent, supply, height, machine, manifest,
    LeaderSchedule.table manifest 1, LeaderSchedule.table manifest 2, Array.emptyWithCapacity 0, 0, owing, owingFrom, Array.emptyWithCapacity 0,
    Array.emptyWithCapacity 151⟩
  let mut tree : Array Chain := Array.emptyWithCapacity 16
  IO.println s!"state        slot {slot}, bank hash {Base58.encode bankHash}"
  -- ---- with --live: the processes that fetch missing blocks
  let mut askFetcher : Array UInt64 := Array.emptyWithCapacity fetchers
  if live then
    Sys.ignoreBrokenPipes
    let leaders := LeaderSchedule.table manifest 0
    for _ in [0:fetchers] do
      let (requests, ask) ← Sys.pipe
      let pid ← Sys.fork
      if pid == 0 then
        Sys.dieWithParent
        Sys.close ask
        for fd in askFetcher do
          Sys.close fd
        fetcher blocksDir node leaders requests
        Sys.exit 0
      if Sys.isErr pid then
        fail "cannot start a process to fetch blocks"
      Sys.close requests
      askFetcher := askFetcher.push ask
  -- ---- with --votes: the vote service is told who the validators are, of this epoch and of those after
  -- it whose stakes are known
  let sock ← if votes != 0 then Sys.udpSocket else pure 0
  let mut announced : Array UInt64 := Array.emptyWithCapacity 4
  if votes != 0 then
    Sys.mkdir s!"{stateDir}/replay"
    for e in manifest.epochStakes do
      if e.epoch >= epochOf manifest slot then
        announce sock votes stateDir manifest e.epoch
        announced := announced.push e.epoch
  let mut announcedAt ← Sys.nowMs
  let usageSince ← Sys.nowMs
  let mut usageWritten := usageSince
  let (nodeIp, nodePort) := RunBlock.parseAddr node
  -- the cluster's newest slot, as the node last said; when each slot's block was last asked for
  let mut tip : UInt64 := 0
  let mut asked : Vector UInt64 4096 := Vector.replicate 4096 0
  let mut looked : UInt64 := 0
  -- the slot whose state is saved, and when it was
  let mut savedSlot := slot
  let mut savedAt ← Sys.nowMs
  let mut reported ← Sys.nowMs
  let mut reportedAt : UInt64 := 0
  let mut waiting : Array Waiting := Array.emptyWithCapacity 256
  -- blocks made final; of them, those executed before they were known to be; blocks found not to be valid
  let mut n : UInt64 := 0
  let mut early : UInt64 := 0
  -- the last 1,000 blocks made final while at the tip: whether each was executed before it was final
  let mut finals : Array Bool := Array.replicate 1000 false
  let mut finalsAt : UInt64 := 0
  let mut invalid : UInt64 := 0
  let mut signers : Alpenglow.Signers := Alpenglow.signers 0 (Array.emptyWithCapacity 0)
  let mut certified : UInt64 := 0
  let o : Options := ⟨live, lines, timing, follow, trace, traceSlot, cap, shadow != 0 || identityFile != "", false, stopFile, results⟩
  -- ---- leading: the key, the schedule (who leads each slot), the epoch's nodes in turbine order and
  -- where they take shreds; the next block to make, on which chain, after which set of shreds, and when
  let leadSeed ← if identityFile != "" then Sys.readFile identityFile 64 else pure (Sha256.hash "a shadow leader".toUTF8)
  if leadSeed.size != 32 then
    fail s!"{identityFile} does not hold a 32-byte key"
    return
  let leadKey := Ed25519.publicKey leadSeed
  let leading := identityFile != ""
  let shredSock ← if leading then Sys.udpSocket else pure 0
  let mut leaders := LeaderSchedule.table final.manifest 0
  let mut nodes : Array Snapshot.Voter := Array.emptyWithCapacity 0
  let mut nodesEpoch : UInt64 := 0
  let mut book : Array (ByteArray × UInt64) := Array.emptyWithCapacity 0
  let mut bookAt : UInt64 := 0
  let mut leadNext : UInt64 := 0
  let mut leadChain := final
  let mut leadRoot := ByteArray.empty
  let mut leadAt : UInt64 := 0
  let mut leadVersion : UInt64 := 0
  let mut leadReal := false
  let mut leadWindow : UInt64 := 0
  let mut made : UInt64 := 0
  -- (the last slot led, as on disk: no slot is ever led twice, which would be two blocks for it; the window
  -- the vote service last said was ready, and when that was looked for)
  let ledFile := s!"{stateDir}/replay/led.bin"
  let (ledReadable, ledBytes) ← Sys.readFileStrict ledFile 8
  -- (a record that is there but cannot be read, or is not one, is not "nothing led": then nothing is led again,
  -- every slot counting as led already, while blocks are still followed and executed)
  let ledKnown := ledReadable && (ledBytes.size == 0 || ledBytes.size == 8)
  if !ledKnown then
    IO.eprintln s!"leansol replay: {ledFile} is there but cannot be read: not leading without it"
  let mut led : UInt64 := if !ledKnown then 0xFFFFFFFFFFFFFFFF else if ledBytes.size == 8 then Wire.u64 ledBytes 0 else 0
  let mut readySeen : UInt64 := 0
  let mut readyAt : UInt64 := 0
  -- ---- with --transactions: those received for the blocks it leads, and when each came (ms)
  let opened : Option Ipc.Ring ← if transactions == "" then pure none else Ipc.Ring.openFile transactions 8192 4112
  if transactions != "" && opened.isNone then
    fail s!"cannot take transactions from {transactions}"
    return
  let intake : Ipc.Ring := match opened with
    | some r => r
    | none => noStream.intake
  let mut pool : Array ByteArray := Array.emptyWithCapacity 10000
  let mut poolAt : Array UInt64 := Array.emptyWithCapacity 10000
  -- (without --live, with --shadow: the transactions of the block led again last)
  let mut previous : Array Tx.Transaction := Array.emptyWithCapacity 0
  repeat
    if intake.base != 0 then
      let now ← Sys.nowMs
      repeat
        match ← intake.pop with
        | none => break
        | some m =>
          if pool.size < 10000 then
            pool := pool.push m.data
            poolAt := poolAt.push now
      -- (a transaction's blockhash is good for about a minute: one held for two is dropped)
      if hp : 0 < poolAt.size then
        if now - poolAt[0] > 120000 then
          let mut p : Array ByteArray := Array.emptyWithCapacity 10000
          let mut pa : Array UInt64 := Array.emptyWithCapacity 10000
          for hk : k in [0:pool.size] do
            let at_ := if h : k < poolAt.size then poolAt[k] else 0
            if now - at_ <= 120000 then
              p := p.push pool[k]
              pa := pa.push at_
          pool := p
          poolAt := pa
    -- ---- a window of this node's that the vote service found ready to be built on (Agave leads from that,
    -- on its least parent, if that block was executed here)
    if leading && leadNext == 0 && (← Sys.nowMs) - readyAt >= 10 then
      readyAt ← Sys.nowMs
      let rb ← Sys.readFile s!"{stateDir}/replay/ready.bin" 48
      let s := if rb.size == 48 then Wire.u64 rb 0 else 0
      if s > readySeen && s > led && s > final.slot && LeaderSchedule.leaderAt leaders s == leadKey then
        let at_ := chainAt tree (Wire.u64 rb 8) (rb.extract 16 48)
        let parent := if h : at_ < tree.size then some tree[at_] else if final.slot == Wire.u64 rb 8 && final.id == rb.extract 16 48 then some final else none
        match parent with
        | none => pure ()  -- (not executed yet: looked for again)
        | some c =>
          let file ← Sys.readFile s!"{blocksDir}/{c.slot}.block" 0x8000000
          readySeen := s
          if file.size >= 104 + Shred.dataPayload then
            leadNext := s
            leadChain := c
            leadRoot := Block.rootOf (file.extract (file.size - Shred.dataPayload) file.size)
            leadAt := 0
            leadReal := true
      if s > readySeen && s + 4 <= final.slot then
        readySeen := s
    -- ---- a block to make as the slot's leader (or as if this node were)
    if leadNext != 0 && (← Sys.nowMs) >= leadAt && (!leadReal || leadNext > led) then
      let started ← Sys.nowMs
      let target := leadNext
      leadNext := 0
      let epoch := epochOf final.manifest target
      if nodes.size == 0 || nodesEpoch != epoch then
        nodes := Turbine.nodes (stakesOf final.manifest epoch).voters
        nodesEpoch := epoch
      if started - bookAt >= 60000 || book.size == 0 then
        book ← shredBook nodeIp nodePort
        bookAt := started
      -- (transactions only once the status cache holds the last 151 blocks: before, one already processed
      -- would not be known as such)
      let ready := leadChain.processed.size >= 151
      let offered := if ready then pool else Array.emptyWithCapacity 0
      let me := positionOf nodes leadKey
      -- (as the leader, the block goes out as it is made, and takes what comes until its slot's time is up: a
      -- window's slots each end 200 ms after the one before, from when its first began, less 56 ms for the end of
      -- the block to go out)
      if target % 4 == 0 then
        leadWindow := started
      let start := Stream.start leadSeed leadKey target leadChain.slot leadVersion offered (if ready then poolAt else Array.emptyWithCapacity 0)
      let stream := if !leadReal then start
        else { start with
          live := true, sock := shredSock, nodes := nodes, me := me, book := book,
          next := addressOf book (LeaderSchedule.leaderAt leaders (target + 4)), intake := (if ready then intake else noStream.intake),
          deadline := leadWindow + 200 * (target % 4 + 1) - 56 }
      -- (the footer rewards those who voted eight slots before, as the vote service finds them by the end of
      -- the slot; in shadow, waited for 100 ms at most)
      signers := signersFor final.manifest signers (target - 8)
      let rewarded := { stream with
        rewards := (if votes != 0 then s!"{stateDir}/replay/rewards.bin" else ""), signers := signers,
        deadline := (if leadReal then stream.deadline else started + 100) }
      if leadReal then
        -- (on disk before the first shred goes)
        led := target
        if !(← Sys.writeFileDurable ledFile s!"{stateDir}/replay" (u64 target)) then
          fail s!"cannot write {ledFile}: not leading without it"
          return
      let (w, r) ← lead world leadChain o rewarded leadRoot 0 ByteArray.empty
      let data := r.stream.data
      let check := Block.verify data leadKey 0 leadChain.latest leadRoot
      let ok := r.error == "" && check.error == ""
      let took := (← Sys.nowMs) - started
      if leadReal && ok then
        -- kept like a block received: saved, held as executed, built on, and told of
        let _ ← Sys.writeFileMode s!"{blocksDir}/{target}.block" (RunBlock.pack { Block.failed "" with leader := leadKey } leadChain.latest leadRoot data) 0x1a4
        waiting := waiting.push w
        tree := tree.push r.chain
        tell sock votes (executedEvent w true)
        made := made + 1
        IO.println s!"slot {target}: led, block {Base58.encode w.id} on slot {leadChain.slot}, {r.kept.size} of {r.stream.offered.size} transactions, {rewarding w.final}, {r.stream.count} shreds, bank hash {Base58.encode r.chain.bankHash} · {took} ms"
        -- (the pool: what was offered and did not go in)
        if ready then
          let mut p : Array ByteArray := Array.emptyWithCapacity 10000
          let mut pa : Array UInt64 := Array.emptyWithCapacity 10000
          let mut j := 0
          for hk : k in [0:r.stream.offered.size] do
            if hj : j < r.kept.size then
              if r.kept[j] == k then
                j := j + 1
                continue
            p := p.push r.stream.offered[k]
            pa := pa.push (if h : k < r.stream.times.size then r.stream.times[k] else 0)
          pool := p
          poolAt := pa
        if (target + 1) % 4 != 0 then
          leadNext := target + 1
          leadChain := r.chain
          leadRoot := if hd : 0 < data.size then Block.rootOf data[data.size - 1] else ByteArray.empty
          leadAt := 0
      else if leadReal then
        IO.println s!"slot {target}: as its leader, made and sent a block that is not valid: {if r.error != "" then r.error else check.error}"
      else
        let order := Turbine.tree nodes me (Turbine.rng leadKey target true 0 true) 1
        let root := if hr : 0 < order.size then (if hn : order[0] < nodes.size then nodes[order[0]].vote else ByteArray.empty) else ByteArray.empty
        let addr := addressOf book root
        IO.println s!"slot {target}: as its leader this node would make block {Base58.encode w.id} on slot {leadChain.slot}: {r.kept.size} of {offered.size} transactions, {rewarding w.final}, {r.stream.count} shreds, bank hash {Base58.encode r.chain.bankHash}, {if ok then "valid" else s!"NOT VALID ({if r.error != "" then r.error else check.error})"}, in {took} ms; its first shred to {Base58.encode root} at {if addr == 0 then "no known address" else s!"{Ip.toString (addr >>> 16).toUInt32}:{addr &&& 0xFFFF}"}"
    if (count != 0 && n == count) || (until_ != 0 && final.slot >= until_) then
      break
    -- (the vote service is told again every ten seconds, in case it started since)
    if votes != 0 && (← Sys.nowMs) - announcedAt >= 10000 then
      announcedAt ← Sys.nowMs
      for e in announced do
        if e >= epochOf final.manifest final.slot then
          tell sock votes (signersEvent e)
    -- (where the workers' time went, by program, each minute: the node serves it at /programs.json)
    if workerCount != 0 && (← Sys.nowMs) - usageWritten >= 60000 then
      usageWritten ← Sys.nowMs
      let mut files : Array String := Array.emptyWithCapacity workerCount
      for wi in [0:workerCount] do
        files := files.push s!"{stateDir}/replay/programs-{wi}.bin"
      let _ ← Sys.writeFileAtomic s!"{stateDir}/replay/programs.json" (← Parallel.usageJson files usageSince usageWritten 300).toUTF8
    -- ---- the next final block
    let mut chosen := Sbpf.notFound
    if live then
      -- what has arrived in the directory since
      for s in [1:257] do
        if waitingAt waiting (final.slot + s.toUInt64) == Sbpf.notFound then
          let w ← savedBlock blocksDir (final.slot + s.toUInt64)
          if w.block.error == "" then
            waiting := waiting.push w
      let (found, _, _, known) := next waiting final.slot final.id true
      if found == Sbpf.notFound && waitingAt waiting known != Sbpf.notFound then
        -- (the block held for that slot is not the one the chain made final: it goes, to be fetched again)
        IO.println s!"slot {known}: the block held is not the one the chain made final (their ids differ), and is fetched again"
        Sys.unlink s!"{blocksDir}/{known}.block"
        let mut kept : Array Waiting := Array.emptyWithCapacity waiting.size
        for w in waiting do
          if w.slot != known then
            kept := kept.push w
        waiting := kept
        continue
      chosen := found
      let mut missing := known
      if chosen == Sbpf.notFound then
        -- no footer already checked leads on: the latest that would is checked (or else the latest that wants
        -- another block than one held), and dropped if it does not hold
        let (unproven, leads, against, more) := next waiting final.slot final.id false
        if missing == 0 then
          missing := more
        let via := if leads < waiting.size then leads else against
        if hv : via < waiting.size then
          let w := waiting[via]'hv
          signers := signersFor final.manifest signers w.final.finalSlot
          if Alpenglow.finalProven w.final signers w.version then
            waiting := waiting.set via { w with proven := true } hv
            chosen := unproven
            certified := certified + 1
          else
            IO.println s!"slot {w.slot}: its certificate that slot {w.final.finalSlot} is final does not hold, and is ignored"
            waiting := waiting.set via { w with final := Alpenglow.parse ByteArray.empty } hv
            continue
      -- blocks that are not here are asked for: those the chain is known to need, and those old enough
      -- that the node should have delivered them by now
      let now ← Sys.nowMs
      if now - looked >= 500 then
        looked := now
        tip := RunBlock.number (RunBlock.jsonField (← RunBlock.httpGet nodeIp nodePort "/summary.json") "tipSlot" 0)
        if ha : askFetcher.size ≠ 0 then
          for s in [1:257] do
            let want := final.slot + s.toUInt64
            if (want == missing || (want + 16 <= tip && !(skipped waiting want))) && waitingAt waiting want == Sbpf.notFound
                && now - asked[want.toNat % 4096]'(by omega) > (if want == missing then 8000 else 30000) then
              asked := asked.set (want.toNat % 4096) now (by omega)
              let fd := askFetcher[want.toNat % askFetcher.size]'(Nat.mod_lt _ (Nat.pos_of_ne_zero ha))
              let _ ← Sys.writeFully fd (u64 want)
    else
      -- of the blocks saved for the slots after this one: the one built on it that leads to a block some
      -- footer calls final (a leader's blocks can be passed over by the next leader), or, where the saved
      -- blocks end and no footer says, the first one built on it
      for s in [1:65] do
        if waitingAt waiting (final.slot + s.toUInt64) == Sbpf.notFound then
          let w ← savedBlock blocksDir (final.slot + s.toUInt64)
          if w.block.error == "" then
            waiting := waiting.push w
      if hw : waiting.size = 0 then
        fail s!"no block is saved for the slots after {final.slot}"
        return
      else
        let (found, _, _, _) := next waiting final.slot final.id false
        chosen := found
        let mut first := waiting[0]'(by omega)
        for hk : k in [0:waiting.size] do
          let w := waiting[k]'hk.upper
          if w.slot < first.slot then
            first := w
          if found == Sbpf.notFound && w.parent == final.slot && (if hc : chosen < waiting.size then w.slot < (waiting[chosen]'hc).slot else true) then
            chosen := k
        if hc : chosen < waiting.size then
          -- (a block whose certificate does not hold is no block; checked with the signatures)
          let w := waiting[chosen]'hc
          if checkers != 0 && w.final.finalSlot != 0 then
            signers := signersFor final.manifest signers w.final.finalSlot
            if !(Alpenglow.finalProven w.final signers w.version) then
              stopAt stopFile w.slot s!"slot {w.slot}: its certificate that slot {w.final.finalSlot} is final does not hold"
        else
          fail s!"the block saved for slot {first.slot} is built on slot {first.parent}, and the state is that of slot {final.slot}"
          return
    if hc : chosen < waiting.size then
      -- its chain: the one it was executed into ahead of now, or executed now
      let w := waiting[chosen]'hc
      let at_ := chainAt tree w.slot w.id
      let mut c := final
      if tip != 0 && tip <= w.slot + 32 then
        let place := (finalsAt % 1000).toNat
        if hr : place < finals.size then
          finals := finals.set place (at_ < tree.size) hr
        finalsAt := finalsAt + 1
      if ht : at_ < tree.size then
        c := tree[at_]
        early := early + 1
      else if w.executed then
        stopAt stopFile w.slot s!"slot {w.slot}: the chain made final a block whose bank hash differs from the one worked out here. The state saved is that of slot {savedSlot}, and the blocks since are in {blocksDir}"
      else
        -- (without --live, --shadow N: every Nth block is made again from its own transactions, at its own time,
        -- as this node would lead it, offered with the previous block's again: none of those may go in, and the
        -- block made, executed as a validator would execute it, must give the bank hash in its footer. With
        -- --transactions, half its own come to the intake just before, to be taken while the block is made.)
        -- (and the reward certificates the block's own leader made must hold here)
        let rewarded ← if live || shadow == 0 || n % shadow != 0 || w.final.rewardSlot == 0 then pure "" else do
          signers := signersFor final.manifest signers w.final.rewardSlot
          pure s!"; its leader's {w.final.rewardBits.size} reward certificates of slot {w.final.rewardSlot} {if Alpenglow.rewardsProven w.final signers w.version then "hold" else "DO NOT HOLD"}"
        let tried : Option (Executed × String × Executed × UInt64) ← if live || shadow == 0 || n % shadow != 0 then pure none else do
          let mut offered : Array ByteArray := Array.emptyWithCapacity (2 * w.block.transactions.size)
          let half := if intake.base != 0 then w.block.transactions.size / 2 else w.block.transactions.size
          for hk : k in [0:w.block.transactions.size] do
            if k < half then
              offered := offered.push w.block.transactions[k].serialize
            else
              let _ ← intake.push 0 w.block.transactions[k].serialize
          let mut earlier := Set64.create 8192
          for tx in previous do
            offered := offered.push tx.serialize
            earlier := earlier.insert (Leader.key tx)
          let start := Stream.start leadSeed leadKey w.slot final.slot w.version offered (Array.emptyWithCapacity 0)
          let (lw, lr) ← lead world final o { start with intake := intake, deadline := (← Sys.nowMs) + 200 }
            (Sbpf.zeros ByteArray.empty 32) w.block.producedAt w.block.certificates
          let mut again_ : UInt64 := 0
          for tx in lw.block.transactions do
            if earlier.contains (Leader.key tx) then
              again_ := again_ + 1
          let replayed ← step world final { lw with block := { lw.block with bankHash := ByteArray.empty } } { o with live := true }
            false (Array.emptyWithCapacity 0) (Array.emptyWithCapacity 0) noStream (Array.emptyWithCapacity 0)
          pure (some (lr, (Block.verify lr.stream.data leadKey 0 final.latest (Sbpf.zeros ByteArray.empty 32)).error, replayed, again_))
        let r ← step world final w o (n == 0) askChecker hearChecker noStream workers
        workers := r.workers
        match tried with
        | none => pure ()
        | some lc =>
          let lr := lc.1
          let replayed := lc.2.2.1
          let again_ := lc.2.2.2
          previous := w.block.transactions
          let same := lr.chain.bankHash == replayed.chain.bankHash && replayed.kept.size == lr.kept.size
          IO.println s!"slot {w.slot}: led again from its {w.block.transactions.size} transactions and the previous block's, most fee first: {lr.kept.size.toUInt64 - again_} of its own went in, {again_} of the others{if again_ == 0 then "" else " (ALREADY PROCESSED)"}, in {lr.stream.count} shreds; executed as made, {if same then "the bank hash it states" else "A DIFFERENT BANK HASH"}; {if lr.error != "" then lr.error else if lc.2.1 != "" then lc.2.1 else "the block is valid"}{rewarded}"
        signaturesBad := signaturesBad + r.bad
        if checkers != 0 then
          signaturesChecked := signaturesChecked + r.signatures
        if r.error != "" then
          stopAt stopFile w.slot s!"slot {w.slot}: {r.error}"
        tell sock votes (executedEvent w (r.chain.bankHash == w.block.bankHash))
        if live && r.chain.bankHash != w.block.bankHash then
          stopAt stopFile w.slot s!"slot {w.slot}: its bank hash differs from the one its footer states, on slot {final.slot}. The state saved is that of slot {savedSlot}, and the blocks since are in {blocksDir}"
        c := r.chain
      -- it is final: what it changed joins the final world, and of the chains executed ahead only those
      -- built on it stay
      let turned := c.manifest.epochStakes.size != final.manifest.epochStakes.size
      if h : 0 < c.layers.size then
        world := world.settle c.layers[0]
      let kept := descendants tree c
      for d in tree do
        if !(d.slot == c.slot && d.id == c.id) && chainAt kept d.slot d.id == Sbpf.notFound then
          IO.println s!"slot {d.slot}: executed, but not on the chain made final: dropped"
      tree := kept
      final := { c with layers := Array.emptyWithCapacity 0 }
      n := n + 1
      tell sock votes (finalEvent final)
      let mut later : Array Waiting := Array.emptyWithCapacity 256
      for x in waiting do
        if x.slot > final.slot then
          later := later.push x
      waiting := later
      -- an epoch's turn leaves what it worked out in files, for a run that goes on from a state saved after it:
      -- the stakes of the epoch after, and the stake rewards being paid
      let stakes := final.manifest.epochStakes
      if h : turned ∧ 0 < stakes.size then
        let nextStakes := stakes[stakes.size - 1]'(by omega)
        let mut shares := u64 final.owingFrom.size.toUInt64
        for from_ in final.owingFrom do
          shares := shares ++ u64 from_
        if !(← Sys.writeFileAtomic s!"{dir}/stakes-{nextStakes.epoch}.bin" (Snapshot.EpochStakes.toBytes nextStakes)) || !(← Sys.writeFileAtomic s!"{dir}/rewards.bin" (shares ++ final.owing)) then
          fail s!"cannot write to {dir}"
        if votes != 0 then
          announce sock votes stateDir final.manifest nextStakes.epoch
          announced := announced.push nextStakes.epoch
      -- ---- with enough held, or after ten minutes, the changes go to the log
      let now ← Sys.nowMs
      if live && (world.full || now - savedAt > 600000) then
        let held := world.held.accounts.size
        world ← checkpoint world dir blocksDir savedSlot final
        savedSlot := final.slot
        savedAt := now
        IO.println s!"state        saved at slot {final.slot}: {held} accounts were held, the log is {Fmt.thousands world.logged} bytes · {(← Sys.nowMs) - now} ms"
      else if world.full then
        world ← world.save final.slot
      if live && now - reported >= 5000 then
        let _ ← Sys.writeFileAtomic s!"{blocksDir}/replay.json" (← status final.slot n early certified tip savedSlot false finals finalsAt)
        IO.println s!"slot {final.slot}: {n} blocks executed, every bank hash matching, {early} of them before they were final, {certified} certificates checked{if invalid != 0 then s!", {invalid} blocks not valid" else ""} · {(now - reported) / (n - reportedAt)} ms a block · {if tip > final.slot then tip - final.slot else 0} slots behind"
        reported := now
        reportedAt := n
      continue
    -- ---- with --live, none can be made final yet: the first block that can be executed is, on its parent's
    -- chain, ahead of being known final (if its bank hash is not the one its footer states, nothing is built on it)
    let mut best := Sbpf.notFound
    for hk : k in [0:waiting.size] do
      let x := waiting[k]'hk.upper
      if !x.executed && (if hb : best < waiting.size then x.slot < (waiting[best]'hb).slot else true) then
        let p := chainAt tree x.parent x.block.parentId
        if (x.parent == final.slot && (final.id.size == 0 || x.block.parentId == final.id))
            || (if hp : p < tree.size then (tree[p]'hp).layers.size < aheadMost else false) then
          best := k
    if hb : best < waiting.size then
      let x := waiting[best]'hb
      waiting := waiting.set best { x with executed := true } hb
      let p := chainAt tree x.parent x.block.parentId
      let r ← step world (if hp : p < tree.size then tree[p]'hp else final) x o false askChecker hearChecker noStream workers
      workers := r.workers
      let valid := r.error == "" && r.chain.bankHash == x.block.bankHash
      tell sock votes (executedEvent x (valid && r.invalid == ""))
      if valid then
        tree := tree.push r.chain
        leadVersion := x.version
        -- the block that ends a window: the next window's leader builds on it
        if (x.slot + 1) % 4 == 0 then
          let s := x.slot + 1
          if LeaderSchedule.leaderAt leaders s == ByteArray.empty then
            leaders := LeaderSchedule.table final.manifest 0
          -- (the vote service is told two windows ahead, to have the footers' reward certificates ready)
          if (leading && LeaderSchedule.leaderAt leaders (s + 8) == leadKey) || (shadow != 0 && ((s + 8) / 4) % shadow == 0) then
            tell sock votes (leadEvent (s + 8))
          if shadow != 0 && (s / 4) % shadow == 0 && leadNext == 0 then
            let file ← Sys.readFile s!"{blocksDir}/{x.slot}.block" 0x8000000
            if file.size >= 104 + Shred.dataPayload then
              tell sock votes (leadEvent s)
              leadNext := s
              leadChain := r.chain
              leadRoot := Block.rootOf (file.extract (file.size - Shred.dataPayload) file.size)
              leadAt := 0
              leadVersion := x.version
              leadReal := false
      else
        invalid := invalid + 1
        IO.println s!"slot {x.slot}: {if r.error != "" then r.error else "its bank hash is not the one its footer states"}, so it is not built on"
      continue
    IO.sleep 20
  if live then
    let _ ← checkpoint world dir blocksDir savedSlot final
    IO.println s!"state        saved at slot {final.slot}, bank hash {Base58.encode final.bankHash}"
  for fd in askChecker do
    Sys.close fd
  if checkers != 0 then
    IO.println s!"signatures   {Fmt.thousands signaturesChecked} checked in {checkers} processes, {signaturesBad} did not verify"

end RunReplay
