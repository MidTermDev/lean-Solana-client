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
leader) for the root. With `fanout` 200, the root sends to nodes 1 to 200, node `k` of those to 200 + k,
400 + k, and so on to 40,000 + k. -/
def parent (fanout index : Nat) : Option Nat :=
  if index == 0 then none
  else
    let offset := (index - 1) % fanout
    let up := (index - 1) / fanout
    let up := up - (up - 1) % fanout
    some (if up == 0 then 0 else up + offset)

/-! ## Retransmitting

A node passes each shred on to those its place in the shred's tree gives it: the root to the next 200,
each of those 200 to every 200th after (node `k` to 200 + k, 400 + k, ...), the rest to nobody. All nodes
draw the staked by stake (as `tree`), and after them the unstaked that take shreds, uniformly, each
removed as drawn (Agave's `WeightedShuffle`). The weighted draws use a Fenwick tree here, so that each
costs a few steps however many validators there are: every shred that arrives asks it. -/

/-- The smallest `k` whose weights up to and including it (in the Fenwick tree `fen`, of `n` weights)
add to more than `x`. -/
def fenwickFind (fen : Array UInt64) (n : Nat) (x : UInt64) : Nat := Id.run do
  let top := n.toUInt64
  let mut step : UInt64 := 1
  while step <= top / 2 do
    step := step * 2
  let mut at_ : UInt64 := 0
  let mut left := x
  while step > 0 do
    let next := at_ + step
    if h : next <= top ∧ next.toNat < fen.size then
      if fen[next.toNat] <= left then
        at_ := next
        left := left - fen[next.toNat]
    step := step / 2
  return at_.toNat

/-- Takes `w` from weight `k` (0-based) of the Fenwick tree `fen` of `n` weights. -/
def fenwickTake (fen : Array UInt64) (n k : Nat) (w : UInt64) : Array UInt64 := Id.run do
  let mut out := fen
  let mut i : UInt64 := k.toUInt64 + 1
  while i != 0 && i <= n.toUInt64 do
    out := if h : i.toNat < out.size then out.set i.toNat (out[i.toNat] - w) h else out
    -- (on to the next range that holds weight k: past the lowest bit set)
    i := i + (i &&& (0 - i))
  return out

/-- The first `count` of `nodes` (the epoch's staked, in turbine order) a shred's tree draws by stake, with
generator `r0` and leader `leader` (an index, left out; or out of range): as `tree` draws them. Also the
generator after. -/
def weighted (nodes : Array Snapshot.Voter) (leader : Nat) (r0 : ChaCha.Rng) (count : Nat) : Array Nat × ChaCha.Rng := Id.run do
  let n := nodes.size
  let mut fen : Array UInt64 := Array.replicate (n + 1) 0
  let mut total : UInt64 := 0
  for hk : k in [0:n] do
    if k != leader then
      fen := fenwickTake fen n k (0 - nodes[k].stake)
      total := total + nodes[k].stake
  let mut order : Array Nat := Array.emptyWithCapacity (min count n)
  let mut r := r0
  while total != 0 && order.size < count do
    let (x, next) := below r total
    r := next
    let k := fenwickFind fen n x
    let w := if hk : k < n then nodes[k].stake else 0
    if w == 0 then
      break
    order := order.push k
    fen := fenwickTake fen n k w
    total := total - w
  return (order, r)

/-- Whom node `me` (an index in `nodes`, the epoch's staked in turbine order) sends a shred to, as
identities: the shred's generator is `r0` and its leader `leader` (an index in `nodes`, or out of range);
`unstaked` are the identities of the nodes without stake that take shreds, in the order of Agave's list.
None unless it is among the first 201 drawn (fanout 200), which a node without stake never is while there
are 201 staked others. -/
def children (nodes : Array Snapshot.Voter) (leader me : Nat) (r0 : ChaCha.Rng) (unstaked : Array ByteArray) : Array ByteArray := Id.run do
  let (first, _) := weighted nodes leader r0 201
  let mut mine := 201
  for hi : i in [0:first.size] do
    if first[i]'hi.upper == me then
      mine := i
  if mine > 200 then
    return Array.emptyWithCapacity 0
  -- (rare: then every draw, the staked by stake and the unstaked uniformly, each removed as drawn)
  let (order, after) := weighted nodes leader r0 nodes.size
  let mut drawn : Array ByteArray := Array.emptyWithCapacity (order.size + unstaked.size)
  for k in order do
    drawn := drawn.push (if hk : k < nodes.size then nodes[k].vote else ByteArray.empty)
  let mut r := after
  let mut zeros := unstaked
  while zeros.size != 0 do
    let (j, next) := below r zeros.size.toUInt64
    r := next
    if hj : j.toNat < zeros.size then
      drawn := drawn.push zeros[j.toNat]
      let last := if hl : zeros.size - 1 < zeros.size then zeros[zeros.size - 1] else ByteArray.empty
      zeros := (zeros.set j.toNat last hj).pop
    else
      break
  let mut out : Array ByteArray := Array.emptyWithCapacity 200
  let mut at_ := if mine == 0 then 1 else 200 + mine
  while at_ < drawn.size && out.size < 200 do
    if hi : at_ < drawn.size then
      out := out.push drawn[at_]
    at_ := at_ + (if mine == 0 then 1 else 200)
  return out

end Turbine
