import Solana.VoteService
import Encoding.Hex

/-! What the voting service decides, on four validators: whom it speaks to as the epochs turn, how fast
it sends, which votes it counts and whose they are, the certificates it makes of them and passes on,
and the record of its own votes across a restart. -/

open VoteService

def secretOf (k : Nat) : Array UInt64 := Alpenglow.blsKey (Sha256.hash s!"validator {k}".toUTF8)
def nodeOf (k : Nat) : ByteArray := Sha256.hash s!"node {k}".toUTF8

/-- An epoch's validators as the executor writes them: vote account, identity, BLS key, stake. -/
def file (ks : Array Nat) (stakes : Array UInt64) (keys : Array ByteArray) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for h : i in [0:ks.size] do
    let k := ks[i]
    b := Wire.putU64 (b ++ Sha256.hash s!"vote {k}".toUTF8 ++ nodeOf k ++ keys[k]!) stakes[i]!
  return b

/-- Which validators a list of identities names. -/
def names (ids : Array ByteArray) : String := Id.run do
  let mut s := ""
  for id in ids do
    for k in [0:6] do
      if id == nodeOf k then
        s := s ++ s!" {k}"
  return s

/-- The stake counted so far for votes of `kind` for `block` in `slot`. -/
def counted (p : Pool) (slot : UInt64) (kind : UInt8) (block : ByteArray) : UInt64 := Id.run do
  for t in p.tallies do
    if t.slot == slot then
      for x in t.heard do
        if x.kind == kind && x.block == block then
          return x.stake
  return 0

/-- Whether a vote of `slot` on validator `node`'s connection counts, to validator 3 with the root at
`root` and the highest slot ready to be built on 3 later. -/
def whose (epochs : Array Epoch) (node : ByteArray) (slot root : UInt64) : String :=
  match rankFor epochs (nodeOf 3) node slot root (root + 3) with
  | none => "not counted"
  | some (e, k) => s!"counted as rank {k} of epoch {e.signers.epoch}"

def vote (signer : Nat) (kind : UInt8) (slot : UInt64) (block : ByteArray) : Votes.Message :=
  Votes.cast (secretOf signer) kind slot block 50093

/-- The reward certificates of `slot` from the votes in `p`: whose votes each names, whether all hold. -/
def rewards (p : Pool) (e : Epoch) (slot : UInt64) : String := Id.run do
  let c := Alpenglow.parse ((ByteArray.empty.push 0) ++ p.rewards e slot 50093)
  if c.rewardBits.size == 0 then
    return "none"
  let mut s := ""
  for h : k in [0:c.rewardBits.size] do
    let mut who := ""
    for r in [0:e.members.size] do
      if Alpenglow.named c.rewardBits[k] r then
        who := who ++ s!" {r}"
    let kind := c.rewardKinds[k]!
    s := s ++ s!"{if kind == 3 then "skip" else if c.rewardBlock == Sha256.hash "A".toUTF8 then "for A" else "for B"} by ranks{who}; "
  return s ++ s!"they hold: {Alpenglow.rewardsProven c e.signers 50093}"

def say (m : Option Votes.Message) : String :=
  match m with
  | none => "no certificate"
  | some c => s!"certificate of kind {c.kind}, bitmap {Hex.encode c.bitmap}"

def main : IO Unit := do
  let version : UInt64 := 50093
  let mut keys : Array ByteArray := #[]
  for k in [0:5] do
    keys := keys.push ((Bls12381.generator.scale (secretOf k)).toBytes false)
  -- epoch 1100: validators 0 1 2 3; epoch 1101: 2 3 4
  let e0 := Epoch.read 1100 (file #[0, 1, 2, 3] #[50, 40, 30, 20] keys)
  let e1 := Epoch.read 1101 (file #[2, 3, 4] #[60, 50, 10] keys)
  IO.println s!"epoch 1100: {e0.members.size} validators, stake {e0.signers.total}; validator 2 has rank {e0.rank (nodeOf 2)}, validator 4 none ({e0.rank (nodeOf 4)})"
  let start := 1101 * slotsPerEpoch
  let whats := #["in the middle of 1100", "30,000 slots before its end", "30,001 slots before", "at the first slot of 1101",
    "at its 8th", "at its 9th", "at the end of 1101, the next epoch not known"]
  let roots := #[start - 200000, start - 30000, start - 30001, start, start + 7, start + 8, start + slotsPerEpoch - 1]
  for i in [0:whats.size] do
    IO.println s!"peers with the root {whats[i]!}:{names (peers #[e0, e1] roots[i]!)}"
  IO.println s!"sending: {sending false (peers #[e0, e1] start) (nodeOf 0)}, in shadow {sending true (peers #[e0, e1] start) (nodeOf 0)}, not admitted {sending false (peers #[e0, e1] (start + 8)) (nodeOf 0)}"

  -- how fast: 50 datagrams a second, as validators take them
  let mut o := Outbox.empty
  for i in [0:60] do
    o := o.add (ByteArray.empty.push i.toUInt8)
  for t in (#[1000, 1001, 1100, 1300, 3000] : Array UInt64) do
    let (after, now) := o.due t
    o := after
    IO.println s!"at {t} ms: {now.size} go{if now.size == 0 then "" else s!", the first {now[0]!.get! 0}"}, {o.waiting.size - o.next} wait"
  for i in [0:300] do
    o := o.add (ByteArray.empty.push i.toUInt8)
  IO.println s!"300 more: {o.waiting.size - o.next} wait, {o.dropped} dropped"

  -- whose votes count: a vote is its connection's; slot 475200100 is in epoch 1100
  let slot : UInt64 := 1100 * slotsPerEpoch + 100
  let blockA := Sha256.hash "A".toUTF8
  let blockB := Sha256.hash "B".toUTF8
  let root := slot - 5
  let es := #[e0, e1]
  IO.println s!"a vote from validator 1's connection: {whose es (nodeOf 1) slot root}"
  IO.println s!"one from this validator's own (3): {whose es (nodeOf 3) slot root}; from validator 4, not of epoch 1100: {whose es (nodeOf 4) slot root}"
  IO.println s!"for the root's slot: {whose es (nodeOf 1) root root}; 40 past the highest ready: {whose es (nodeOf 1) (root + 43) root}; 41 past: {whose es (nodeOf 1) (root + 44) root}"
  IO.println s!"for a slot of epoch 1101, from validator 4: {whose es (nodeOf 4) start (start - 1)}"
  let mut p := { Pool.empty with root := root }
  let (p1, c1) := p.vote e0 0 (vote 0 1 slot blockA) version
  p := p1
  IO.println s!"validator 0 votes for A: {say c1}; stake for A {counted p slot 1 blockA}"
  let (p2, c2) := p.vote e0 0 (vote 0 1 slot blockA) version
  p := p2
  IO.println s!"the same vote again: {say c2}; stake for A {counted p slot 1 blockA}"
  let (p3, c3) := p.vote e0 0 (vote 0 3 slot ByteArray.empty) version
  p := p3
  IO.println s!"validator 0 votes to skip, after voting for A: {say c3}; stake for skipping {counted p slot 3 ByteArray.empty}"
  let (p4, c4) := p.vote e0 1 (vote 1 3 slot ByteArray.empty) version
  let (p5, c5) := p4.vote e0 2 (vote 2 3 slot ByteArray.empty) version
  p := p5
  IO.println s!"validators 1 and 2 vote to skip: {say c4}; {say c5}; stake for skipping {counted p slot 3 ByteArray.empty}"
  let (p6, c6) := p.vote e0 2 (vote 2 1 slot blockA) version
  p := p6
  IO.println s!"validator 2 votes for A, after its skip: {say c6}; stake for A {counted p slot 1 blockA}"
  -- this validator's own votes go in too
  let (p7, c8) := p.vote e0 3 (vote 3 3 slot ByteArray.empty) version
  p := p7
  IO.println s!"this validator (3) votes to skip: {say c8}; known now: {p.knows 11 slot ByteArray.empty}"
  -- in the next slot: notarized at three fifths of the stake, final at once at four
  let (p8, c9) := p.vote e0 0 (vote 0 1 (slot + 1) blockB) version
  let (p9, c10) := p8.vote e0 1 (vote 1 1 (slot + 1) blockB) version
  let (p10, c11) := p9.vote e0 2 (vote 2 1 (slot + 1) blockB) version
  p := p10
  IO.println s!"in the next slot validators 0, 1 and 2 vote for B: {say c9}; {say c10}; {say c11}"
  -- validator 1's connection carries a vote validator 2 signed: it counts as 1's, and 1 did not sign it
  let (p11, c12) := p.vote e0 0 (vote 0 1 (slot + 2) blockA) version
  let (p12, c13) := p11.vote e0 1 (vote 2 1 (slot + 2) blockA) version
  p := p12
  IO.println s!"in the slot after: validator 0 votes for A, then validator 1's connection brings validator 2's vote for A: {say c12}; {say c13}"
  let (p13, c14) := p.vote e0 2 (vote 2 1 (slot + 2) blockA) version
  p := p13
  IO.println s!"validator 2 votes for A itself: {say c14} (a false signature is in the sum: the certificate is left to the others)"
  match c8 with
  | none => pure ()
  | some c =>
    IO.println s!"the skip certificate holds: {Votes.certified c e0.signers version}"
    -- what is sent on: a certificate the first time it is seen, whether made here or received
    IO.println s!"the same certificate received: {(p.certificate es c version).2} (known: not used or sent again)"
    let fresh := { p with known := Array.emptyWithCapacity 4 }
    let (q, v) := fresh.certificate es c version
    IO.println s!"received where it is not known: {v} (it holds: used and sent on); again: {(q.certificate es c version).2}"
    let wrong := { c with signature := (vote 0 3 slot ByteArray.empty).signature }
    IO.println s!"with another signature: {(fresh.certificate es wrong version).2} (does not hold)"
    IO.println s!"for the slot before the root: {(fresh.certificate es { c with slot := root - 1 } version).2}; 30,001 past it: {(fresh.certificate es { c with slot := root + 30001 } version).2}"
  IO.println s!"after the root moves past the first slot: {(p.prune (slot + 1)).tallies.size} slots of votes, {(p.prune (slot + 1)).known.size} certificates; past it by eight: {(p.prune (slot + 8)).tallies.size} slots of votes"

  -- the reward certificates the leader eight slots on puts in its footer, of the votes heard
  IO.println s!"the rewards of slot {slot}: {rewards p e0 slot}"
  IO.println s!"of the next slot: {rewards p e0 (slot + 1)}"
  IO.println s!"of the slot after, with a false signature among the votes for A: {rewards p e0 (slot + 2)}"
  -- votes for two blocks: the one with more stake behind it is rewarded; votes come in for a slot the root
  -- has passed, as long as the block that rewards them is still to come
  let (q1, _) := { p with root := slot + 6 }.vote e0 0 (vote 0 1 (slot + 3) blockA) version
  let (q2, _) := q1.vote e0 1 (vote 1 1 (slot + 3) blockB) version
  let (q3, made) := q2.vote e0 2 (vote 2 1 (slot + 3) blockB) version
  IO.println s!"with the root past it, validator 0 votes for A, 1 and 2 for B: {say made}; the rewards: {rewards q3 e0 (slot + 3)}"
  IO.println s!"a vote eight slots before the root: {(({ p with root := slot + 11 }.vote e0 0 (vote 0 3 (slot + 3) ByteArray.empty) version).1.tallies.size)} slots of votes, as before"

  -- the record of votes, across a restart
  let me := nodeOf 3
  let r : Voter.Block := ⟨slot - 1, Sha256.hash "R".toUTF8⟩
  let st := (Voter.start r 200 1000).block ⟨slot, blockA⟩ r 1010
  IO.println s!"before the restart, the votes: {st.acts.size} ({st.acts[0]!.kind} in slot {st.acts[0]!.slot})"
  let saved := recordFile me st
  IO.println s!"the record: {saved.size} bytes"
  match recordOf me saved with
  | none => IO.println "the record is refused"
  | some votes =>
    let again := ((Voter.start r 200 5000).recall votes).block ⟨slot, blockB⟩ r 5010
    IO.println s!"after it, block B of the same slot: {again.acts.size} votes"
    let later := ({ again with acts := Array.emptyWithCapacity 4 }).certificate 9 slot blockA 5020
    IO.println s!"a certificate that A is notarized: {later.acts.size} acts, of kinds {later.acts[0]!.kind} (final) and {later.acts[1]!.kind} (fetch A)"
  IO.println s!"the record, for another identity: {(recordOf (nodeOf 0) saved).isSome}; cut short: {(recordOf me (saved.extract 0 60)).isSome}; no file: {(recordOf me ByteArray.empty).isSome}"
