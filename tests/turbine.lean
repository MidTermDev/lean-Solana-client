import Solana.Turbine
import Solana.Shred
import Encoding.Base58

/-! Turbine's trees, checked against Agave's own test vectors and against mainnet.

`tests/blocks/stakes-1100.bin` holds epoch 1100's validators and stakes as the executor left them;
`tests/blocks/mainnet-relayed-1100.shreds` twelve shreds of that epoch as they reached a node that held
no stake, each after the key of its slot's leader and that of the node that relayed it (the shreds are
of the slot's last set, which each relaying node signs). Such a node is drawn after every staked node, so
whatever it is sent comes from the nodes the root sends to: the first 200 drawn after it. -/

def weighted (ws : Array UInt64) : Array Snapshot.Voter := Id.run do
  let mut out : Array Snapshot.Voter := Array.emptyWithCapacity ws.size
  for w in ws do
    out := out.push ⟨ByteArray.empty, ByteArray.empty, w, ByteArray.empty, ByteArray.empty, 0⟩
  return out

/-- 32 bytes, each `b`. -/
def seedOf (b : UInt8) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 32
  for _ in [0:32] do
    out := out.push b
  return out

def list (xs : Array Nat) : String := Id.run do
  let mut out := ""
  for x in xs do
    out := out ++ (if out == "" then "" else " ") ++ toString x
  return out

def main : IO Unit := do
  -- rand_chacha's ChaChaRng and Agave's UniformU64Sampler (agave-random's range.rs)
  let mut r := ChaCha.Rng.seeded (seedOf 16) 20
  let mut drawn : Array Nat := Array.emptyWithCapacity 10
  for _ in [0:10] do
    let (x, next) := Turbine.below r 294533
    r := next
    drawn := drawn.push x.toNat
  IO.println s!"draws below 294533: {list drawn}"
  -- WeightedShuffle's hard-coded test (gossip's weighted_shuffle.rs); a node left out has no weight
  let ws : Array UInt64 := #[78, 70, 38, 27, 21, 0, 82, 42, 21, 77, 77, 0, 17, 4, 50, 96, 0, 83, 33, 16, 72]
  IO.println s!"shuffle, seed 48: {list (Turbine.tree (weighted ws) ws.size (ChaCha.Rng.seeded (seedOf 48) 20) ws.size)}"
  let fewer : Array UInt64 := #[0, 70, 38, 0, 21, 0, 82, 42, 21, 77, 77, 0, 17, 4, 50, 0, 0, 83, 33, 16, 72]
  IO.println s!"  without 11, 3, 15, 0: {list (Turbine.tree (weighted fewer) ws.size (ChaCha.Rng.seeded (seedOf 48) 20) ws.size)}"
  IO.println s!"shuffle, seed 37: {list (Turbine.tree (weighted ws) ws.size (ChaCha.Rng.seeded (seedOf 37) 20) ws.size)}"
  -- mainnet
  let nodes := Turbine.nodes (Snapshot.EpochStakes.ofBytes (← IO.FS.readBinFile "tests/blocks/stakes-1100.bin")).voters
  IO.println s!"epoch 1100: {nodes.size} staked nodes"
  let file ← IO.FS.readBinFile "tests/blocks/mainnet-relayed-1100.shreds"
  let mut first := 0
  let mut same := 0
  -- 4,600 nodes without stake, as many as take shreds on mainnet
  let mut unstaked : Array ByteArray := Array.emptyWithCapacity 4600
  for i in [0:4600] do
    unstaked := unstaked.push (Sha256.hash (Wire.putU64 ByteArray.empty i.toUInt64))
  for k in [0:file.size / 1267] do
    let leader := file.extract (1267 * k) (1267 * k + 32)
    let relayer := file.extract (1267 * k + 32) (1267 * k + 64)
    let p := file.extract (1267 * k + 64) (1267 * k + 1267)
    let h := Shred.parse p
    let mut leaderAt := nodes.size
    let mut relayerAt := nodes.size
    for hk : j in [0:nodes.size] do
      if nodes[j].vote == leader then leaderAt := j
      if nodes[j].vote == relayer then relayerAt := j
    let order := Turbine.tree nodes leaderAt (Turbine.rng leader h.slot true h.index true) nodes.size
    let mut at_ := order.size
    for hk : j in [0:order.size] do
      if order[j] == relayerAt then at_ := j
    let signed := Ed25519.verify relayer (p.extract 1139 1203) (Shred.merkleRoot p h)
    if signed && at_ >= 1 && at_ <= 200 then
      first := first + 1
    let root := if h : 0 < order.size then (nodes[order[0]]!).vote else ByteArray.empty
    IO.println s!"  slot {h.slot} shred {h.index}: relayed by node {at_} of its tree (its signature valid: {signed}); root {Base58.encode root}"
    -- retransmitting: the same draws, by the Fenwick tree; and whom the relaying node and the root send to
    let (fast, _) := Turbine.weighted nodes leaderAt (Turbine.rng leader h.slot true h.index true) nodes.size
    let mut equal := fast.size == order.size
    for hj : j in [0:min fast.size order.size] do
      if fast[j]! != order[j]! then
        equal := false
    if equal then
      same := same + 1
    let kids := Turbine.children nodes leaderAt relayerAt (Turbine.rng leader h.slot true h.index true) unstaked
    let fromRoot := Turbine.children nodes leaderAt (order[0]!) (Turbine.rng leader h.slot true h.index true) unstaked
    let staked := if h2 : 200 + at_ < order.size ∧ 400 + at_ < order.size then
      kids.size >= 2 && kids[0]! == nodes[order[200 + at_]]!.vote && kids[1]! == nodes[order[400 + at_]]!.vote else false
    IO.println s!"    the relaying node sends to {kids.size} (its first two staked, every 200th after it: {staked}); the root to {fromRoot.size}, the relaying node among them where its place says: {fromRoot[at_ - 1]! == relayer}"
  IO.println s!"{first} of {file.size / 1267} relayed by one of the nodes the root sends to; the Fenwick draws equal the plain ones for {same}"
