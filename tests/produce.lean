import Solana.Block
import Encoding.Base58

/-! Making a block as a leader does, checked against a block of mainnet.

`tests/blocks/mainnet-474319150.block` was made by an Agave leader. Its pieces are read back (the header,
the entry batches, the footer) and made again with `Block.header`, `Block.entries` and `Block.footer`;
the whole block is then cut into shreds with `Block.make` under a key of our own. Every shred must be the
leader's, byte for byte past the signature, so every set's Merkle root must be the one the leader
signed, its signature on the real shreds verifying on ours. And the block made must pass `Block.verify`
with our key as the leader's. -/

/-- A piece of a block made again from what it says, and the hash of its last entry (`hash` if it has none). -/
def again (hash b : ByteArray) : ByteArray × ByteArray := Id.run do
  if Wire.u64 b 0 == 0 && Wire.u8 b 10 == 1 then
    return (Block.header (Wire.u64 b 14) (b.extract 22 54), hash)
  if Wire.u64 b 0 == 0 then
    let n := (Wire.u8 b 54).toNat
    return (Block.footer (b.extract 14 46) (Wire.u64 b 46) (b.extract 55 (55 + n)) (b.extract (55 + n) b.size), hash)
  let parsed := match Entry.parseBatch b with
    | some es => es
    | none => Array.emptyWithCapacity 0
  let mut groups : Array (Array ByteArray) := Array.emptyWithCapacity 64
  for e in parsed do
    let mut g : Array ByteArray := Array.emptyWithCapacity e.count
    let mut o := e.start
    for _ in [0:e.count] do
      let next := (Tx.parseAt b o).2
      g := g.push (b.extract o next)
      o := next
    groups := groups.push g
  return Block.entries hash groups

def main : IO Unit := do
  let file ← IO.FS.readBinFile "tests/blocks/mainnet-474319150.block"
  let leader := file.extract 8 40
  let previous := file.extract 40 72
  let previousRoot := file.extract 72 104
  let mut theirs : Array ByteArray := Array.emptyWithCapacity 512
  for i in [0:(file.size - 104) / Shred.dataPayload] do
    theirs := theirs.push (file.extract (104 + Shred.dataPayload * i) (104 + Shred.dataPayload * (i + 1)))
  let first := Shred.parse theirs[0]!
  -- the pieces, made again from what they say
  let batches := Block.batches theirs
  let mut pieces : Array ByteArray := Array.emptyWithCapacity 16
  let mut hash := previous
  let mut same := 0
  for k in [0:batches.size - 1] do
    let b := batches[k]!
    let (made, last) := again hash b
    hash := last
    if made == b then
      same := same + 1
    pieces := pieces.push made
  IO.println s!"{same} of {batches.size - 1} pieces made again exactly (the header, {batches.size - 3} entry batches, the footer)"
  -- the block, cut and signed with our key
  let seed := Sha256.hash "a leader of our own".toUTF8
  let key := Ed25519.publicKey seed
  let (shreds, blockhash) := Block.make seed key first.slot (first.slot - first.parentOffset) first.version previousRoot hash pieces
  let mut ours : Array ByteArray := Array.emptyWithCapacity 512
  for p in shreds do
    if (Shred.parse p).isData then
      ours := ours.push p
  let mut equal := 0
  let mut signed := 0
  let mut sets := 0
  for h : i in [0:ours.size] do
    let p := ours[i]
    let h := Shred.parse p
    let stop := if h.resigned then 1139 else Shred.dataPayload
    if i < theirs.size && p.extract 64 stop == theirs[i]!.extract 64 stop then
      equal := equal + 1
    if i % 32 == 0 then
      sets := sets + 1
      if Ed25519.verify leader (theirs[i]!.extract 0 64) (Block.rootOf p) then
        signed := signed + 1
  IO.println s!"{ours.size} data shreds and {shreds.size - ours.size} coding shreds made; {equal} of {theirs.size} data shreds the leader's past the signature"
  IO.println s!"{signed} of {sets} Merkle roots verify against the leader's signature"
  IO.println s!"blockhash {Base58.encode blockhash} (the block's: {blockhash == Block.lastHash theirs})"
  let parentId := (batches[0]!).extract 22 54
  let parent := first.slot - first.parentOffset
  IO.println s!"block id {Base58.encode (Block.id ours parent parentId)} (the block's: {Block.id ours parent parentId == Block.id theirs parent parentId})"
  let r := Block.verify ours key 0 previous previousRoot
  IO.println s!"the block made, checked with our key as the leader's: {if r.error == "" then "valid" else r.error}"
  let r := Block.verify ours leader 0 previous previousRoot
  IO.println s!"and with the real leader's: {if r.error == "" then "valid" else r.error}"
