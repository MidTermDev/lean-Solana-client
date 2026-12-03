import Solana.Shred
import Solana.Entry

/-!
# Checking a block

Given the data shreds of one slot, this checks everything that can be
checked about the block without executing it:

1. every shred is on a Merkle path to a root, and shreds of the same set
   agree on the root;
2. each root is signed by the same key, the slot's leader;
3. each set names the root of the set before it;
4. the shreds' data, joined in order, parses as entries and block markers
   (a header naming the parent block, a footer with the leader's bank hash);
5. the entries' hashes form an unbroken proof-of-history chain;
6. every signature of every transaction verifies.
-/

namespace Block

structure Report where
  /-- empty if the block passed every check that was made -/
  error : String
  slot : UInt64
  parentSlot : UInt64
  leader : ByteArray
  shreds : Nat
  sets : Nat
  entries : Nat
  ticks : Nat
  transactions : Nat
  signatures : Nat
  /-- sha256 evaluations recomputed for the proof of history -/
  hashes : UInt64
  /-- whether the first entry could be checked against the block before -/
  linked : Bool
  /-- the hash of the last entry: the block's blockhash -/
  blockhash : ByteArray
  bytes : Nat
  /-- from the block's header marker: the Merkle root of the parent block's last set of shreds -/
  parentId : ByteArray
  /-- from the block's footer marker: the hash of all state after this block, as the leader computed it -/
  bankHash : ByteArray
  /-- from the footer: the software that produced the block -/
  producer : String
  /-- What ties the block to its parent, so that the tie can be checked later if the parent is not
  known yet: the root its first set of shreds names, and its first entry (hash count, what its
  transactions mix in, and the hash it claims). -/
  firstChained : ByteArray
  firstCount : UInt64
  firstMixin : ByteArray
  firstHash : ByteArray
  deriving Inhabited

def failed (why : String) : Report :=
  ⟨why, 0, 0, ByteArray.empty, 0, 0, 0, 0, 0, 0, 0, false, ByteArray.empty, 0, ByteArray.empty, ByteArray.empty, "", ByteArray.empty, 0, ByteArray.empty, ByteArray.empty⟩

def printable (b : ByteArray) : String := Id.run do
  let mut out := ByteArray.emptyWithCapacity b.size
  for c in b do
    out := out.push (if c >= 32 && c < 127 then c else 63)
  return String.fromUTF8! out

/-- Which of `candidates` (32-byte keys, back to back) signed `root`? Returns its offset, or `Wire.bad`.
`hint` (an offset, or `Wire.bad`) is tried first. -/
def signer (candidates : ByteArray) (hint : Nat) (signature root : ByteArray) : Nat := Id.run do
  if hint < candidates.size && hint + 32 <= candidates.size && Ed25519.verify (candidates.extract hint (hint + 32)) signature root then
    return hint
  for i in [0:candidates.size / 32] do
    if 32 * i != hint && Ed25519.verify (candidates.extract (32 * i) (32 * i + 32)) signature root then
      return 32 * i
  return Wire.bad

/-- The entry batches of the shreds `[start, stop)`: their data joined up to each "data complete" mark. -/
def batchesIn (shreds : Array ByteArray) (start stop : Nat) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := Array.emptyWithCapacity 64
  let mut current := ByteArray.emptyWithCapacity 65536
  for hi : i in [start:min stop shreds.size] do
    have : i < min stop shreds.size := hi.upper
    let p := shreds[i]'(by omega)
    let h := Shred.parse p
    current := current ++ Shred.data p h
    if h.flags &&& Shred.flagDataComplete != 0 then
      out := out.push current
      current := ByteArray.emptyWithCapacity 65536
  if current.size != 0 then
    out := out.push current
  return out

/-- The entry batches of a slot: the shreds' data joined up to each "data complete" mark. -/
def batches (shreds : Array ByteArray) : Array ByteArray := batchesIn shreds 0 shreds.size

/-- What has been checked of a block's entries, from its first data shred on: how many leading shreds
(their batches all checked), the hash the proof of history has reached, the counts, what the markers said,
and the first entry's hash and mixin (for the link to the parent); or why the block fails. -/
structure Progress where
  shreds : Nat
  hash : ByteArray
  entries : UInt64
  ticks : UInt64
  transactions : UInt64
  signatures : UInt64
  hashes : UInt64
  bytes : UInt64
  parentId : ByteArray
  bankHash : ByteArray
  producer : String
  firstCount : UInt64
  firstMixin : ByteArray
  firstHash : ByteArray
  error : String
  deriving Inhabited

def Progress.none : Progress :=
  ⟨0, ByteArray.empty, 0, 0, 0, 0, 0, 0, ByteArray.empty, ByteArray.empty, "", 0, ByteArray.empty, ByteArray.empty, ""⟩

/-- Checks the entries of the data shreds from `st.shreds` up to `upTo` (which must end a batch, or the
block): each transaction's signatures, the proof of history from `st.hash` on (from the first entry's
own hash if `st.hash` is empty), and the block's markers. `first` is the block's first shred's header. A
block's shreds can be checked this way a stretch at a time, as they arrive. -/
def entriesFrom (shreds : Array ByteArray) (upTo : Nat) (st0 : Progress) (first : Shred.Header) : Progress := Id.run do
  let mut hash := st0.hash
  let mut entries := st0.entries
  let mut ticks := st0.ticks
  let mut transactions := st0.transactions
  let mut signatures := st0.signatures
  let mut hashes := st0.hashes
  let mut bytes := st0.bytes
  let mut parentId := st0.parentId
  let mut bankHash := st0.bankHash
  let mut producer := st0.producer
  let mut firstCount := st0.firstCount
  let mut firstMixin := st0.firstMixin
  let mut firstHash := st0.firstHash
  for batch in batchesIn shreds st0.shreds upTo do
    bytes := bytes + batch.size.toUInt64
    if batch.size >= 13 && Wire.u64 batch 0 == 0 then
      -- a block marker instead of entries: version, kind, length, contents
      let length := (Wire.u16 batch 11).toNat
      if Wire.u16 batch 8 != 1 || 13 + length > batch.size then
        return { st0 with error := "a block marker is malformed" }
      let kind := Wire.u8 batch 10
      if kind == 1 && length >= 41 then
        -- header: the parent slot and the parent block's id
        if Wire.u64 batch 14 != first.slot - first.parentOffset then
          return { st0 with error := "the block's header names a different parent than its shreds" }
        parentId := batch.extract 22 54
      else if kind == 0 && length >= 42 then
        -- footer: bank hash, production time, the producer's name
        bankHash := batch.extract 14 46
        let n := (Wire.u8 batch 54).toNat
        if 55 + n <= batch.size then
          producer := printable (batch.extract 55 (55 + n))
    else
     match Entry.parseBatch batch with
     | none => return { st0 with error := s!"the entries after entry {entries} do not parse" }
     | some parsed =>
       for e in parsed do
         let mut sigs : Array ByteArray := Array.emptyWithCapacity (e.count * 2)
         let mut o := e.start
         for _ in [0:e.count] do
           let (tx, next) := Tx.parseAt batch o
           o := next
           if !tx.verify then
             return { st0 with error := s!"a transaction in entry {entries} has an invalid signature" }
           for s in tx.signatures do
             sigs := sigs.push s
           signatures := signatures + tx.signatures.size.toUInt64
         let mixin := Entry.signatureRoot sigs
         if entries == 0 then
           firstCount := e.numHashes
           firstMixin := mixin
           firstHash := e.hash
         if hash.size == 32 then
           if Entry.expectedWith hash e.numHashes mixin != e.hash then
             return { st0 with error := s!"proof of history breaks at entry {entries}" }
           hashes := hashes + e.numHashes
         hash := e.hash
         entries := entries + 1
         transactions := transactions + e.count.toUInt64
         if e.count == 0 then
           ticks := ticks + 1
  return ⟨upTo, hash, entries, ticks, transactions, signatures, hashes, bytes, parentId, bankHash, producer,
    firstCount, firstMixin, firstHash, ""⟩

/-- Checks a block. `shreds` are the data shreds of one slot, in order from
index 0, none missing. `candidates` are the keys the leader may be (back to
back) and `hint` the offset of the likeliest. `previous` is the blockhash
of the parent block, or empty if it is not known, in which case the first
entry's hash is taken on trust and the chain is checked from there.
`previousRoot` is the Merkle root of the parent block's last set of shreds,
which this block's first set must name; empty if not known. With `checked`,
every shred has already been verified against the leader's key (the first
of `candidates`) as it arrived, and only what spans shreds is checked. `pre` is what has been checked of
its entries already (`entriesFrom`, as its shreds arrived): they are checked from there on. -/
def verifyFrom (shreds : Array ByteArray) (candidates : ByteArray) (hint : Nat) (previous previousRoot : ByteArray)
    (checked : Bool) (pre : Progress) : Report := Id.run do
  if empty : shreds.size = 0 then
    return failed "no shreds"
  else
  let start := shreds[0]'(by omega)
  let first := Shred.parse start
  if !first.ok || !first.isData then
    return failed "the first shred is malformed"
  if previousRoot.size == 32 && Shred.chainedRoot start first != previousRoot then
    return failed "the block's first set does not follow the last set of its parent block"
  -- 1-3: Merkle paths, the leader's signature on each set, and the chain of sets
  let mut leaderAt := Wire.bad
  let mut sets := 0
  let mut root := ByteArray.empty
  let mut priorRoot := ByteArray.empty
  let mut setIndex : UInt64 := 0xFFFFFFFFFFFFFFFF
  for hi : i in [0:shreds.size] do
    have : i < shreds.size := hi.upper
    let p := shreds[i]
    let h := Shred.parse p
    if !h.ok || !h.isData || h.slot != first.slot || h.index != i.toUInt64 then
      return failed s!"shred {i} is malformed or out of place"
    -- (shreds checked on arrival need only one root per set, for the chain of sets)
    let r := if checked && h.fecSet == setIndex then root else Shred.merkleRoot p h
    if r.size != 32 then
      return failed s!"shred {i} has an invalid Merkle path"
    if h.fecSet != setIndex then
      -- a new set: its root must be signed by the leader, and it must name the previous set's root
      let at_ := if checked then 0 else signer candidates (if leaderAt != Wire.bad then leaderAt else hint) (p.extract 0 64) r
      if at_ == Wire.bad || (leaderAt != Wire.bad && at_ != leaderAt) then
        return failed s!"the set starting at shred {i} is not signed by {if leaderAt == Wire.bad then "any known node" else "the leader"}"
      leaderAt := at_
      if sets != 0 && Shred.chainedRoot p h != root then
        return failed s!"the set starting at shred {i} does not follow the one before it"
      priorRoot := root
      root := r
      setIndex := h.fecSet
      sets := sets + 1
    else if r != root || p.extract 0 64 != (shreds[i - 1]'(by omega)).extract 0 64 then
      return failed s!"shred {i} does not belong to its set"
  let last := Shred.parse (shreds[shreds.size - 1]'(by omega))
  if last.flags &&& Shred.flagLastInSlot != Shred.flagLastInSlot then
    return failed "the last shred does not end the slot"
  -- 4-6: entries, proof of history, transaction signatures (all of them, or what `pre` has not checked yet)
  if pre.shreds > shreds.size then
    return failed "the entries checked so far run past the block"
  let st := entriesFrom shreds shreds.size (if pre.shreds == 0 then { pre with hash := previous } else pre) first
  if st.error != "" then
    return failed st.error
  let leader := if leaderAt < candidates.size then candidates.extract leaderAt (leaderAt + 32) else ByteArray.empty
  return ⟨"", first.slot, first.slot - first.parentOffset, leader, shreds.size, sets,
    st.entries.toNat, st.ticks.toNat, st.transactions.toNat, st.signatures.toNat, st.hashes, previous.size == 32, st.hash, st.bytes.toNat,
    st.parentId, st.bankHash, st.producer, Shred.chainedRoot start first, st.firstCount, st.firstMixin, st.firstHash⟩

/-- `verifyFrom` with nothing checked yet. -/
def verifyWith (shreds : Array ByteArray) (candidates : ByteArray) (hint : Nat) (previous previousRoot : ByteArray)
    (checked : Bool) : Report :=
  verifyFrom shreds candidates hint previous previousRoot checked Progress.none

/-- Checks a block whose shreds have not been looked at yet. -/
def verify (shreds : Array ByteArray) (candidates : ByteArray) (hint : Nat) (previous previousRoot : ByteArray) : Report :=
  verifyWith shreds candidates hint previous previousRoot false

/-- The blockhash of a block, given its last shreds (from the one after the
last "data complete" mark before the end, to the end): the hash of its last entry. -/
def lastHash (tail : Array ByteArray) : ByteArray :=
  let all := batches tail
  if h : all.size = 0 then ByteArray.empty
  else
    match Entry.parseBatch all[all.size - 1] with
    | none => ByteArray.empty
    | some parsed => if h : parsed.size = 0 then ByteArray.empty else parsed[parsed.size - 1].hash

/-- Does a block follow a parent with this blockhash and this last Merkle
root? The block's first set must name the root, and its first entry's hash
must be the parent's blockhash carried forward. -/
def follows (parentHash parentRoot firstChained : ByteArray) (firstCount : UInt64) (firstMixin firstHash : ByteArray) : Bool :=
  firstChained == parentRoot && Entry.expectedWith parentHash firstCount firstMixin == firstHash

/-- What a block says, for executing it: its transactions in order, and its footer. -/
structure Contents where
  error : String
  transactions : Array Tx.Transaction
  /-- the hash of the last entry: the block's blockhash -/
  blockhash : ByteArray
  /-- from the footer: the bank hash the leader computed, when the block was produced (nanoseconds), and the certificates that follow -/
  bankHash : ByteArray
  producedAt : UInt64
  certificates : ByteArray
  /-- from the header: the id of the block this one is built on -/
  parentId : ByteArray
  deriving Inhabited

/-- Reads a block's transactions and footer out of its data shreds (all of them, in order). Nothing is verified here. -/
def contents (shreds : Array ByteArray) : Contents := Id.run do
  let mut transactions : Array Tx.Transaction := Array.emptyWithCapacity 512
  let mut blockhash := ByteArray.empty
  let mut bankHash := ByteArray.empty
  let mut producedAt : UInt64 := 0
  let mut certificates := ByteArray.empty
  let mut parentId := ByteArray.empty
  for batch in batches shreds do
    if batch.size >= 13 && Wire.u64 batch 0 == 0 then
      let length := (Wire.u16 batch 11).toNat
      if Wire.u16 batch 8 != 1 || 13 + length > batch.size then
        return ⟨"a block marker is malformed", transactions, blockhash, bankHash, 0, certificates, parentId⟩
      if Wire.u8 batch 10 == 1 && length >= 41 then
        parentId := batch.extract 22 54
      if Wire.u8 batch 10 == 0 && length >= 42 then
        bankHash := batch.extract 14 46
        producedAt := Wire.u64 batch 46
        let n := (Wire.u8 batch 54).toNat
        if 55 + n <= 13 + length then
          certificates := batch.extract (55 + n) (13 + length)
    else
      match Entry.parseBatch batch with
      | none => return ⟨"the entries do not parse", transactions, blockhash, bankHash, 0, certificates, parentId⟩
      | some parsed =>
        for e in parsed do
          let mut o := e.start
          for _ in [0:e.count] do
            let (tx, next) := Tx.parseAt batch o
            o := next
            transactions := transactions.push tx
          blockhash := e.hash
  return ⟨"", transactions, blockhash, bankHash, producedAt, certificates, parentId⟩

/-- The Merkle root of the set a shred belongs to. -/
def rootOf (shred : ByteArray) : ByteArray := Shred.merkleRoot shred (Shred.parse shred)

/-- The tree of a block's id (`id`), every level, the root last: what proofs of its parts are made from. -/
def idTree (shreds : Array ByteArray) (parent : UInt64) (parentId : ByteArray) : Array ByteArray := Id.run do
  let sets := (shreds.size + 31) / 32
  let mut leaves : Array ByteArray := Array.emptyWithCapacity (sets + 1)
  for h : k in [0:sets] do
    have : k < sets := h.upper
    leaves := leaves.push (rootOf shreds[32 * k])
  leaves := leaves.push (Sha256.hash (Fast.push32 (Fast.push64 (ByteArray.emptyWithCapacity 44) parent ++ parentId) sets.toUInt64))
  return Shred.tree leaves

/-- A block's id, which votes and certificates name it by: the root of a Merkle tree over the roots of
its sets of 32 shreds and, last, a leaf that says what it is built on (the parent's slot and id) and
how many sets there are. -/
def id (shreds : Array ByteArray) (parent : UInt64) (parentId : ByteArray) : ByteArray :=
  let nodes := idTree shreds parent parentId
  if h : 0 < nodes.size then nodes[nodes.size - 1] else ByteArray.empty

/-! ## Making a block

A leader's block is a stream of pieces, each cut into shreds on its own: a header naming the parent, the
entry batches, a footer with the bank hash, and one tick to end it. -/

/-- A block marker: an empty entry count, the marker's version, its kind and length, and its contents
after their own version. -/
def marker (kind : UInt8) (contents : ByteArray) : ByteArray :=
  Fast.push16 ((Fast.push16 (Fast.push64 (ByteArray.emptyWithCapacity 64) 0) 1).push kind) (contents.size + 1).toUInt64
    ++ (ByteArray.empty.push 1) ++ contents

/-- The header: the block's parent and the parent's id. -/
def header (parent : UInt64) (parentId : ByteArray) : ByteArray :=
  marker 1 (Fast.push64 (ByteArray.emptyWithCapacity 40) parent ++ parentId)

/-- The footer: the bank hash after the block, when it was made (nanoseconds), the producer's name, and the
certificates, as `Alpenglow.parse` reads them (three absent ones are three zero bytes). -/
def footer (bankHash : ByteArray) (time : UInt64) (producer certificates : ByteArray) : ByteArray :=
  marker 0 (Fast.push64 bankHash time ++ (ByteArray.empty.push producer.size.toUInt8) ++ producer ++ certificates)

/-- A batch of entries, one for each group of transactions (each as it is sent), chained on from the hash
`previous`; an empty group is a tick. Every entry counts one hash, as under Alpenglow. Returns the batch and
the last entry's hash. -/
def entries (previous : ByteArray) (groups : Array (Array ByteArray)) : ByteArray × ByteArray := Id.run do
  let mut out := Fast.push64 (ByteArray.emptyWithCapacity 65536) groups.size.toUInt64
  let mut hash := previous
  for g in groups do
    let mut signatures : Array ByteArray := Array.emptyWithCapacity (2 * g.size)
    for tx in g do
      for s in (Tx.parseAt tx 0).1.signatures do
        signatures := signatures.push s
    hash := Entry.expected hash 1 signatures
    out := Fast.push64 (Fast.push64 out 1 ++ hash) g.size.toUInt64
    for tx in g do
      out := out ++ tx
  return (out, hash)

/-- A block's shreds: `pieces` (made as above, the footer last), each cut by `Shred.make`, then the tick
that ends the slot after `blockhash`, the hash of the last entry. The shreds of the pieces up to the
footer say that none of the slot's 64 ticks has passed; the footer and the tick, that all have. The first
set chains to `chained`, the root of the parent's last set. Returns the shreds and the blockhash. -/
def make (seed key : ByteArray) (slot parent version : UInt64) (chained blockhash : ByteArray) (pieces : Array ByteArray) :
    Array ByteArray × ByteArray := Id.run do
  let (tick, hash) := entries blockhash #[#[]]
  let mut out : Array ByteArray := Array.emptyWithCapacity 512
  let mut root := chained
  let mut index : UInt64 := 0
  for h : k in [0:pieces.size + 1] do
    let piece := if h : k < pieces.size then pieces[k] else tick
    let (shreds, r) := Shred.make seed key slot parent version (if k + 1 >= pieces.size then 64 else 0) index
      (k == pieces.size) root piece
    for p in shreds do
      out := out.push p
    root := r
    index := index + (shreds.size / 2).toUInt64
  return (out, hash)

end Block
