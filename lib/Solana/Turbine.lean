import Crypto.Sha256
import Solana.LeaderSchedule

/-!
# Turbine: where a leader's shreds go

A leader sends each shred to one node, the root of that shred's tree, which sends it on to 200 more, each
of which sends it to 200 more. Every node works out the same tree for each shred: the epoch's staked
nodes, drawn one after another by stake with a generator seeded from the shred, the leader left out. The
first drawn is the root, the next 200 the nodes it sends to, and so on.
-/

namespace Turbine

/-- The epoch's staked nodes in the order turbine draws them from: each identity with the stake of all
its vote accounts, the most stake first, and among equals the greater identity first. (`vote` holds the
identity.) -/
def nodes (voters : Array Snapshot.Voter) : Array Snapshot.Voter := Id.run do
  let mut byNode : Array Snapshot.Voter := Array.emptyWithCapacity voters.size
  for v in voters do
    if v.stake != 0 && v.node.size == 32 then
      let mut at_ := byNode.size
      for h : k in [0:byNode.size] do
        if byNode[k].vote == v.node then
          at_ := k
      if h : at_ < byNode.size then
        byNode := byNode.set at_ { byNode[at_] with stake := byNode[at_].stake + v.stake }
      else
        byNode := byNode.push { v with vote := v.node }
  return LeaderSchedule.sorted byNode

/-- The generator for a shred of `leader`'s (data or coding, at `index` in `slot`): ChaCha8 or ChaCha20,
seeded with a hash of what names the shred. -/
def rng (leader : ByteArray) (slot : UInt64) (data : Bool) (index : UInt64) (chacha8 : Bool) : ChaCha.Rng :=
  ChaCha.Rng.seeded (Sha256.hash (Fast.push32 ((Fast.push64 ByteArray.empty slot).push (if data then 0xA5 else 0x5A)) index ++ leader))
    (if chacha8 then 8 else 20)

/-- A number below `range` (not 0), each equally likely, as Agave's `UniformU64Sampler` draws it: the high
half of a random number times `range`, unless the low half falls past the zone. -/
def below (r0 : ChaCha.Rng) (range : UInt64) : UInt64 × ChaCha.Rng := Id.run do
  let mut shift : UInt64 := 0
  while shift < 63 && (range <<< shift) >>> 63 == 0 do
    shift := shift + 1
  let zone := (range <<< shift) - 1
  let mut r := r0
  for _ in [0:1000] do
    let (x, next) := r.next64
    r := next
    let (high, low) := LeaderSchedule.wide x range
    if low <= zone then
      return (high, r)
  return (0, r)

/-- The first `count` nodes of a shred's tree, as positions in `nodes`: drawn by stake, each once, the
leader (position `leader`, or none if it is out of range) not at all. -/
def tree (nodes : Array Snapshot.Voter) (leader : Nat) (r0 : ChaCha.Rng) (count : Nat) : Array Nat := Id.run do
  let mut left : Array UInt64 := Array.emptyWithCapacity nodes.size
  let mut total : UInt64 := 0
  for h : k in [0:nodes.size] do
    let s := if k == leader then 0 else nodes[k].stake
    left := left.push s
    total := total + s
  let mut out : Array Nat := Array.emptyWithCapacity count
  let mut r := r0
  for _ in [0:count] do
    if total == 0 then
      break
    let (x, next) := below r total
    r := next
    let mut at_ := 0
    let mut v := x
    for h : k in [0:left.size] do
      if at_ == 0 && v < left[k] then
        at_ := k + 1
      else if at_ == 0 then
        v := v - left[k]
    if at_ == 0 then
      break
    let k := at_ - 1
    out := out.push k
    total := total - (if h : k < left.size then left[k] else 0)
    left := if h : k < left.size then left.set k 0 else left
  return out

/-- Where node `index` of a tree (0 the root) gets its shreds from, as an index in the tree; none (the
leader) for the root. With `fanout` 200, the root sends to nodes 1 to 200, node 1 to 201 to 400, and so on. -/
def parent (fanout index : Nat) : Option Nat :=
  if index == 0 then none
  else
    let offset := (index - 1) % fanout
    let up := (index - 1) / fanout
    let up := up - (up - 1) % fanout
    some (if up == 0 then 0 else up + offset)

end Turbine
