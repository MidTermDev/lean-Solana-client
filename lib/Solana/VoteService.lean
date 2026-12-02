import Solana.Votes
import Solana.Voter

/-!
# What the voting service decides

`leansol vote` exchanges votes with the other validators over QUIC and acts on them by the rules of
`Voter`. This is what it decides that is not sockets and files:

* **with whom**: the validators of the root's epoch, and also of the next one in its last 30,000
  slots and of the one before in its first 8 (`peers`);
* **how fast**: at most 50 datagrams a second to each, which is what validators take from one
  another without dropping any (`Outbox`);
* **what to make of what arrives**. A vote counts as its connection's, whose identity the handshake
  proved; it is counted for a slot near the root, from a validator of that slot's epoch, once, and not
  if it contradicts a vote the same validator cast in the slot (`rankFor`, `Pool.vote`). When votes of
  three fifths of the stake agree, their signatures added up are a certificate, which is checked like
  any other before it is used. A certificate that arrives is checked against the slot's epoch's
  validators, and used and sent on only the first time (`Pool.certificate`).
-/

namespace VoteService

def slotsPerEpoch : UInt64 := 432000

/-- How many slots after a slot the block comes whose footer rewards those who voted in it. -/
def rewardDelay : UInt64 := 8

/-- A validator of an epoch: its vote account, its identity, its BLS key (48 bytes), its stake. -/
structure Member where
  vote : ByteArray
  node : ByteArray
  bls : ByteArray
  stake : UInt64
  deriving Inhabited

/-- An epoch's validators in rank order (most stake first), and their keys for checking certificates. -/
structure Epoch where
  members : Array Member
  signers : Alpenglow.Signers
  deriving Inhabited

/-- An epoch's validators from the file the executor writes: 120 bytes each, in rank order. -/
def Epoch.read (epoch : UInt64) (b : ByteArray) : Epoch := Id.run do
  let mut members : Array Member := Array.emptyWithCapacity (b.size / 120)
  let mut keys : Array Bls12381.Point := Array.emptyWithCapacity (b.size / 120)
  let mut stakes : Array UInt64 := Array.emptyWithCapacity (b.size / 120)
  let mut all := Bls12381.Point.infinity
  let mut total : UInt64 := 0
  for k in [0:b.size / 120] do
    let o := 120 * k
    let m : Member := ⟨b.extract o (o + 32), b.extract (o + 32) (o + 64), b.extract (o + 64) (o + 112), Wire.u64 b (o + 112)⟩
    let key := match Bls12381.Point.ofBytes m.bls with
      | some p => p
      | none => Bls12381.Point.infinity
    members := members.push m
    keys := keys.push key
    stakes := stakes.push m.stake
    all := all.add key
    total := total + m.stake
  return ⟨members, ⟨epoch, keys, stakes, all, total⟩⟩

/-- The rank of the validator with identity `node`, or the number of validators if it is not one. -/
def Epoch.rank (e : Epoch) (node : ByteArray) : Nat := Id.run do
  for h : k in [0:e.members.size] do
    if e.members[k].node == node then
      return k
  return e.members.size

/-- This validator's rank: that of its vote account, listed with its identity and its BLS key (else it
cannot vote in the epoch, spec 3.1); the number of validators if it is not among them. -/
def Epoch.own (e : Epoch) (vote node bls : ByteArray) : Nat := Id.run do
  for h : k in [0:e.members.size] do
    let m := e.members[k]
    if m.vote == vote && m.node == node && m.bls == bls then
      return k
  return e.members.size

def find (epochs : Array Epoch) (epoch : UInt64) : Option Epoch := Id.run do
  for e in epochs do
    if e.signers.epoch == epoch then
      return some e
  return none

def among (list : Array ByteArray) (x : ByteArray) : Bool := Id.run do
  for y in list do
    if y == x then
      return true
  return false

/-- The identities votes are exchanged with when the root is `root` (spec 5.4): the validators of the
root's epoch; in its first 8 slots also those of the epoch before, and in its last 30,000 those of the
next; of each epoch only if its validators are known. -/
def peers (epochs : Array Epoch) (root : UInt64) : Array ByteArray := Id.run do
  let epoch := root / slotsPerEpoch
  let into := root % slotsPerEpoch
  let mut out : Array ByteArray := Array.emptyWithCapacity 1024
  for e in epochs do
    let n := e.signers.epoch
    if n == epoch || (n + 1 == epoch && into < 8) || (n == epoch + 1 && into >= slotsPerEpoch - 30000) then
      -- (an epoch's identities are all different: only a second epoch's are compared with the first's)
      let first := out.size == 0
      for m in e.members do
        if first || !(among out m.node) then
          out := out.push m.node
  return out

/-- Whether votes and certificates go out: not in shadow, and only from a validator among the peers
(one that is not dials no one and sends nothing; spec 5.4). -/
def sending (shadow : Bool) (peers : Array ByteArray) (self : ByteArray) : Bool := !shadow && among peers self

-- ---------------------------------------------------------------------------- how fast

/-- A budget of datagrams, in thousandths of one, and when it was last counted (ms). -/
structure Bucket where
  left : UInt64
  at_ : UInt64
  deriving Inhabited

/-- Spends a datagram's worth at `now`, if there is one: the budget grows by `rate` a second, to `burst` at most. -/
def Bucket.take (b : Bucket) (rate burst now : UInt64) : Bucket × Bool :=
  let grown := b.left + (if now > b.at_ then (now - b.at_) * rate else 0)
  let left := if grown > 1000 * burst then 1000 * burst else grown
  if left >= 1000 then (⟨left - 1000, now⟩, true) else (⟨left, now⟩, false)

/-- What a validator takes from another without dropping any: 50 datagrams a second (spec 5.6). -/
def perSecond : UInt64 := 50

/-- Messages for every peer, in order: those from `next` on wait for the budget. -/
structure Outbox where
  waiting : Array ByteArray
  next : Nat
  budget : Bucket
  dropped : UInt64
  deriving Inhabited

def Outbox.empty : Outbox := ⟨Array.emptyWithCapacity 64, 0, ⟨1000 * perSecond, 0⟩, 0⟩

/-- Adds a message, unless 250 wait already (the queue validators keep is as long, and drops the same way). -/
def Outbox.add (o : Outbox) (m : ByteArray) : Outbox :=
  if o.waiting.size - o.next >= 250 then { o with dropped := o.dropped + 1 } else { o with waiting := o.waiting.push m }

/-- The messages that may go at `now`, in order, within the budget; the others wait. -/
def Outbox.due (o : Outbox) (now : UInt64) : Outbox × Array ByteArray := Id.run do
  let w := o.waiting
  let mut budget := o.budget
  let mut next := o.next
  let mut out : Array ByteArray := Array.emptyWithCapacity 4
  while h : next < w.size do
    let (b, ok) := budget.take perSecond perSecond now
    budget := b
    if !ok then
      break
    out := out.push w[next]
    next := next + 1
  if next == w.size then
    return ({ o with waiting := Array.emptyWithCapacity 64, next := 0, budget := budget }, out)
  return ({ o with next := next, budget := budget }, out)

-- ---------------------------------------------------------------------------- what arrives

/-- The epoch and rank of the validator whose connection a vote of `slot` came on (proven to be `node`),
if the vote is to be counted (spec 7.3): not this validator's own (`self`); for a slot after the root
(or less than eight before it, for the rewards of the block that many slots on), and at most 40 past
the highest slot that has been ready to be built on; from a validator of the slot's epoch. -/
def rankFor (epochs : Array Epoch) (self node : ByteArray) (slot root highest : UInt64) : Option (Epoch × Nat) := Id.run do
  if node == self || slot + rewardDelay <= root || slot > (if highest > root then highest else root) + 40 then
    return none
  match find epochs (slot / slotsPerEpoch) with
  | none => return none
  | some e =>
    let k := e.rank node
    return if k < e.members.size then some (e, k) else none

/-- The votes heard for one message (a kind, and the block it names if any) in a slot: from which
ranks (a byte each, 1 where it voted), their signatures added up, their stake, and the certificates
made of them (bits: 1 at three fifths, 2 at four fifths, 4 given up as some signature was false). -/
structure Heard where
  kind : UInt8
  block : ByteArray
  ranks : ByteArray
  signature : Bls12381.Point
  stake : UInt64
  made : UInt8
  deriving Inhabited

/-- One slot's votes: what each rank voted in it (bits: 1 for a block, 2 final, 4 skip), and the votes by message. -/
structure Tally where
  slot : UInt64
  marks : ByteArray
  heard : Array Heard
  deriving Inhabited

/-- The votes heard in the slots from the root on, and the certificates known for them (kind, slot, block). -/
structure Pool where
  root : UInt64
  tallies : Array Tally
  known : Array Voter.Act
  deriving Inhabited

def Pool.empty : Pool := ⟨0, Array.emptyWithCapacity 64, Array.emptyWithCapacity 256⟩

def Pool.knows (p : Pool) (kind : UInt8) (slot : UInt64) (block : ByteArray) : Bool := Id.run do
  for c in p.known do
    if c.kind == kind && c.slot == slot && c.id == block then
      return true
  return false

/-- Forgets what is about the slots before `root`, but the votes of those whose rewards are still to come. -/
def Pool.prune (p : Pool) (root : UInt64) : Pool := Id.run do
  let mut tallies : Array Tally := Array.emptyWithCapacity p.tallies.size
  for t in p.tallies do
    if t.slot + rewardDelay > root then
      tallies := tallies.push t
  let mut known : Array Voter.Act := Array.emptyWithCapacity p.known.size
  for c in p.known do
    if c.slot >= root then
      known := known.push c
  return ⟨root, tallies, known⟩

/-- A vote of the validator of rank `rank` in the slot's epoch `e` (found by `rankFor`). It is counted
once; not if it contradicts what that validator voted in the slot before (a block and a skip exclude
each other, and so do final and skip; spec 7.4); and the weaker second votes are not counted. Returns
the certificate the votes of its kind now make, if that is new and holds (none for a slot at or before the
root, whose votes are kept only for rewards). -/
def Pool.vote (p : Pool) (e : Epoch) (rank : Nat) (m : Votes.Message) (version : UInt64) : Pool × Option Votes.Message := Id.run do
  let bit : UInt8 := if m.kind == 1 then 1 else if m.kind == 2 then 2 else if m.kind == 3 then 4 else 0
  let excluded : UInt8 := if bit == 4 then 7 else bit ||| 4
  let count := e.members.size
  if bit == 0 || m.slot + rewardDelay <= p.root then
    return (p, none)
  if h : e.members.size ≤ rank then
    return (p, none)
  else
  let mut at_ := p.tallies.size
  for h : k in [0:p.tallies.size] do
    if p.tallies[k].slot == m.slot then
      at_ := k
  let t : Tally := if h : at_ < p.tallies.size then p.tallies[at_] else ⟨m.slot, Fast.zeroed count count, Array.emptyWithCapacity 3⟩
  let mark := (Wire.u8 t.marks rank).toUInt8
  if mark &&& excluded != 0 then
    return (p, none)
  let marks := if h : rank < t.marks.size then t.marks.set rank (mark ||| bit) h else t.marks
  let mut which := t.heard.size
  for h : k in [0:t.heard.size] do
    if t.heard[k].kind == m.kind && t.heard[k].block == m.block then
      which := k
  let was : Heard := if h : which < t.heard.size then t.heard[which] else ⟨m.kind, m.block, Fast.zeroed count count, Bls12381.Point.infinity, 0, 0⟩
  let ranks := if h : rank < was.ranks.size then was.ranks.set rank 1 h else was.ranks
  let stake := was.stake + (e.members[rank]'(by omega)).stake
  let mut heard : Heard := ⟨m.kind, m.block, ranks, was.signature.add (Votes.point m), stake, was.made⟩
  -- a certificate, if the stake is there: notarized (or final at once, at four fifths), final, skipped
  let fast := m.kind == 1 && 5 * stake >= 4 * e.signers.total
  let reached : UInt8 := if fast then 2 else if 5 * stake >= 3 * e.signers.total then 1 else 0
  let kind : UInt8 := if fast then 8 else if m.kind == 1 then 9 else if m.kind == 2 then 7 else 11
  let mut made : Option Votes.Message := none
  let mut known := p.known
  if m.slot > p.root && reached != 0 && heard.made &&& (reached ||| 4) == 0 && !(p.knows kind m.slot m.block) then
    let mut roles : Array Nat := Array.emptyWithCapacity count
    for r in ranks do
      roles := roles.push r.toNat
    let c : Votes.Message := ⟨kind, m.slot, m.block, heard.signature.toWide, Votes.bitmapOf roles⟩
    if Votes.certified c e.signers version then
      made := some c
      known := known.push ⟨kind, m.slot, m.block⟩
      heard := { heard with made := heard.made ||| reached ||| (if fast then 1 else 0) }
    else
      heard := { heard with made := heard.made ||| 4 }
  let heards := if h : which < t.heard.size then t.heard.set which heard else t.heard.push heard
  let t2 : Tally := ⟨t.slot, marks, heards⟩
  let tallies := if h : at_ < p.tallies.size then p.tallies.set at_ t2 else p.tallies.push t2
  return (⟨p.root, tallies, known⟩, made)

/-- What the stake voted in `slot`, as the fallback votes weigh it (`Voter.State.weigh`): for each block,
the stake that voted for it; and the stake that voted to skip. -/
def Pool.weights (p : Pool) (slot : UInt64) : Array (ByteArray × UInt64) × UInt64 := Id.run do
  let mut notar : Array (ByteArray × UInt64) := Array.emptyWithCapacity 2
  let mut skip : UInt64 := 0
  for t in p.tallies do
    if t.slot == slot then
      for x in t.heard do
        if x.kind == 1 then
          notar := notar.push (x.block, x.stake)
        else if x.kind == 3 then
          skip := x.stake
  return (notar, skip)

/-- How much of the votes in `slot` that rewards count (for a block, or to skip it) have been heard: their
stake, added up. -/
def Pool.rewardWeight (p : Pool) (slot : UInt64) : UInt64 := Id.run do
  let mut sum : UInt64 := 0
  for t in p.tallies do
    if t.slot == slot then
      for x in t.heard do
        if x.kind == 1 || x.kind == 3 then
          sum := sum + x.stake
  return sum

/-- The reward certificates of `slot` as a footer carries them, from the votes heard (`e`: its epoch's
validators): who voted to skip it, and who voted for the block most of the stake voted for; each only if
it holds (a false signature among the votes added up leaves it out), absent (a zero byte) if not. -/
def Pool.rewards (p : Pool) (e : Epoch) (slot version : UInt64) : ByteArray := Id.run do
  let mut skip := ByteArray.empty.push 0
  let mut notar := ByteArray.empty.push 0
  let mut best : UInt64 := 0
  for t in p.tallies do
    if t.slot == slot then
      for x in t.heard do
        if (x.kind == 3 || (x.kind == 1 && x.stake > best)) && x.stake != 0 && !x.signature.isInfinity then
          let mut roles : Array Nat := Array.emptyWithCapacity x.ranks.size
          for r in x.ranks do
            roles := roles.push r.toNat
          let bitmap := Votes.bitmapOf roles
          let signature := x.signature.toBytes true
          if Alpenglow.signedStake e.signers bitmap signature (Alpenglow.vote x.kind slot x.block version) != 0 then
            if x.kind == 3 then
              skip := Alpenglow.rewardCert 3 slot ByteArray.empty signature bitmap
            else
              notar := Alpenglow.rewardCert 1 slot x.block signature bitmap
              best := x.stake
  return skip ++ notar

/-- A certificate that arrived (spec 7.6): 1 if it is new and holds, for a slot from the root to 30,000
past it, checked against the validators of the slot's epoch; 2 if it does not hold; 0 if it is passed
over (known already, out of reach, or of an epoch whose validators are not known). -/
def Pool.certificate (p : Pool) (epochs : Array Epoch) (m : Votes.Message) (version : UInt64) : Pool × Nat :=
  if m.kind < 7 || m.slot < p.root || m.slot > p.root + 30000 || p.knows m.kind m.slot m.block then (p, 0)
  else match find epochs (m.slot / slotsPerEpoch) with
    | none => (p, 0)
    | some e => if Votes.certified m e.signers version then ({ p with known := p.known.push ⟨m.kind, m.slot, m.block⟩ }, 1) else (p, 2)

-- ---------------------------------------------------------------------------- the record

/-- The record of votes as kept on disk: the identity that cast them, then `Voter.State.record`. -/
def recordFile (identity : ByteArray) (st : Voter.State) : ByteArray := identity ++ st.record

/-- The votes a file records for `identity` (empty if there is no file); none if the file is another
identity's or damaged, when it is not safe to vote at all. -/
def recordOf (identity file : ByteArray) : Option ByteArray :=
  if file.size == 0 then some ByteArray.empty
  else if file.size < 40 || (file.size - 40) % 41 != 0 || file.extract 0 32 != identity then none
  else some (file.extract 32 file.size)

end VoteService
