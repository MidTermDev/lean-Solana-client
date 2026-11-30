import Layout
import RunBlock
import Solana.Repair
import Solana.Block

/-!
# The repair tile: answering others' repair requests

A validator that missed shreds asks another for them (`Solana.Repair`). This node answers from the
blocks it has verified and saved (`--spool`, one file a slot: a header, then the data shreds in order),
on the gossip port, which it names in gossip as its repair address too: the receive tile tells requests
from gossip and shreds by their kind and exact size.

As Agave does: a request must be meant for this node, recent and signed; its sender must have answered a
ping from this node, from the same address, within the last 21 minutes, or it gets a ping (and nothing
else) until it does; answers are kept within 12 MB a second; and a block asked for by its id is answered
only when the block held has that id. Coding shreds are never sent, and nothing is sent that does not
match what was asked.
-/

/-- A data shred of a saved block: the `index`-th, if the block has it. -/
def savedShred (spool : String) (slot index : UInt64) : IO ByteArray := do
  let fd ← Sys.openFile s!"{spool}/{slot}.block" 0
  if fd >= 0xFFFFFFFFFFFFF000 then
    return ByteArray.empty
  let size ← Sys.fileSize fd
  let header := RunBlock.magic.size.toUInt64 + 96
  let count := if size > header then (size - header) / Shred.dataPayload.toUInt64 else 0
  let out ← if index < count then Sys.readAt fd (header + index * Shred.dataPayload.toUInt64) Shred.dataPayload
    else pure ByteArray.empty
  Sys.close fd
  return out

/-- How many data shreds a saved block has (0 if none is saved). -/
def savedCount (spool : String) (slot : UInt64) : IO UInt64 := do
  let fd ← Sys.openFile s!"{spool}/{slot}.block" 0
  if fd >= 0xFFFFFFFFFFFFF000 then
    return 0
  let size ← Sys.fileSize fd
  Sys.close fd
  let header := RunBlock.magic.size.toUInt64 + 96
  return if size > header then (size - header) / Shred.dataPayload.toUInt64 else 0

/-- All the data shreds of a saved block. -/
def savedShreds (spool : String) (slot : UInt64) : IO (Array ByteArray) := do
  let count ← savedCount spool slot
  let mut out : Array ByteArray := Array.emptyWithCapacity count.toNat
  for i in [0:count.toNat] do
    out := out.push (← savedShred spool slot i.toUInt64)
  return out

/-- What answers request `p` (all but its pings and checks): shreds and their parts, each with the request's
nonce after it. -/
def answer (spool : String) (p : ByteArray) : IO (Array ByteArray) := do
  let kind := Wire.u32 p 0
  let nonce := p.extract 140 144
  let slot := Wire.u64 p 144
  let mut out : Array ByteArray := Array.emptyWithCapacity 1
  if kind == 8 then
    let s ← savedShred spool slot (Wire.u64 p 152)
    if s.size != 0 then
      out := out.push (s ++ nonce)
  else if kind == 9 then
    -- a saved block is whole: its last shred, which says it is the last, answers whatever index was asked
    let count ← savedCount spool slot
    if count != 0 then
      out := out.push ((← savedShred spool slot (count - 1)) ++ nonce)
  else if kind == 10 then
    -- the slot's last shred, then its parent's, and so on: eleven at most
    let mut at_ := slot
    for _ in [0:11] do
      let count ← savedCount spool at_
      if count == 0 then
        break
      let s ← savedShred spool at_ (count - 1)
      let h := Shred.parse s
      out := out.push (s ++ nonce)
      if !h.ok || h.parentOffset == 0 || h.parentOffset > at_ then
        break
      at_ := at_ - h.parentOffset
  else if kind >= 12 && kind <= 14 then
    -- a block named by its id: answered only if the block saved for the slot has that id
    let shreds ← savedShreds spool slot
    let id := if kind == 14 then p.extract 156 188 else p.extract 152 184
    if hs : 0 < shreds.size then
      let first := Shred.parse shreds[0]
      let parent := slot - first.parentOffset
      let parentId := (Block.contents shreds).parentId
      let nodes := Block.idTree shreds parent parentId
      let sets := (shreds.size + 31) / 32
      let root := if hn : 0 < nodes.size then nodes[nodes.size - 1] else ByteArray.empty
      if first.ok && parentId.size == 32 && root == id then
        if kind == 12 then
          let proof := Shred.path nodes sets (sets + 1)
          out := out.push (Wire.putU64 (Fast.push64 (Fast.push32 (Fast.push32 ByteArray.empty 0) sets.toUInt64) parent
            ++ parentId) proof.size.toUInt64 ++ proof ++ nonce)
        else if kind == 13 then
          let at_ := (Wire.u32 p 184).toNat
          if at_ % 32 == 0 && at_ / 32 < sets then
            if h : at_ < shreds.size then
              let proof := Shred.path nodes (at_ / 32) (sets + 1)
              out := out.push (Wire.putU64 (Fast.push32 ByteArray.empty 1 ++ (Block.rootOf shreds[at_]).extract 0 20)
                proof.size.toUInt64 ++ proof ++ nonce)
        else
          let at_ := (Wire.u32 p 152).toNat
          if h : at_ < shreds.size then
            out := out.push (shreds[at_] ++ nonce)
  return out

def repairTile (sh : Shared) (cfg : Config) : IO Unit := do
  Sys.dieWithParent
  -- (a block asked for by its id is read whole)
  Tile.arena "repair" 128
  Tile.lock "repair"
  -- who answered a ping, and when (ms): the sender's key, then its address
  let mut known : Array ByteArray := Array.emptyWithCapacity 1024
  let mut knownAt : Array UInt64 := Array.emptyWithCapacity 1024
  -- pings sent and not yet answered: to whom, what the pong must hold, until when it may come
  let mut asked : Array ByteArray := Array.emptyWithCapacity 1024
  let mut askedHash : Array ByteArray := Array.emptyWithCapacity 1024
  let mut askedUntil : Array UInt64 := Array.emptyWithCapacity 1024
  -- bytes that may still go out this second: 12 MB a second
  let mut allowance : UInt64 := 12000000
  let mut refilled ← Sys.nowMs
  let mut pings : UInt64 := 0
  repeat
    match ← sh.toRepair.recv 500 with
    | none => pure ()
    | some msg =>
      let p := msg.data
      let now ← Sys.nowMs
      if now > refilled then
        allowance := min 12000000 (allowance + 12000 * (now - refilled))
        refilled := now
      let kind := Wire.u32 p 0
      if !Repair.global (addrIp msg.tag) || addrPort msg.tag == 0 then
        continue
      if kind == 7 then
        -- a pong: it settles the ping it answers
        let key := p.extract 4 36 ++ Wire.putU64 ByteArray.empty msg.tag
        if Repair.pongGenuine p && p.extract 4 36 != cfg.pubkey then
          for hi : i in [0:asked.size] do
            if asked[i]'hi.upper == key && (if h : i < askedHash.size then askedHash[i] else ByteArray.empty) == p.extract 36 68 then
              known := known.push key
              knownAt := knownAt.push now
          -- (at most 4,096 remembered: past that, everyone is pinged again)
          if known.size > 4096 then
            known := Array.emptyWithCapacity 1024
            knownAt := Array.emptyWithCapacity 1024
        continue
      if !(Repair.genuine p cfg.pubkey now) || p.extract 68 100 == cfg.pubkey then
        continue
      let key := p.extract 68 100 ++ Wire.putU64 ByteArray.empty msg.tag
      let mut since : UInt64 := 0
      for hi : i in [0:known.size] do
        if known[i]'hi.upper == key then
          since := if h : i < knownAt.size then knownAt[i] else 0
      let fresh := since != 0 && now - since <= 1280000
      -- unknown, or known for more than a quarter of that: pinged, unless a ping is on its way
      if !fresh || now - since > 320000 then
        let mut waiting := false
        for hi : i in [0:asked.size] do
          if asked[i]'hi.upper == key && (if h : i < askedUntil.size then askedUntil[i] else 0) > now then
            waiting := true
        if !waiting then
          pings := pings + 1
          let token := (Sha256.hash (cfg.seed ++ Wire.putU64 (Wire.putU64 ByteArray.empty pings) now)).extract 0 8
            ++ Sbpf.zeros ByteArray.empty 24
          let _ ← sh.toNet.push msg.tag (Repair.ping kind cfg.seed cfg.pubkey token)
          sh.metrics.add M.repairPings 1
          asked := asked.push key
          askedHash := askedHash.push (Repair.pongHash token)
          askedUntil := askedUntil.push (now + 1500)
          if asked.size > 4096 then
            asked := Array.emptyWithCapacity 1024
            askedHash := Array.emptyWithCapacity 1024
            askedUntil := Array.emptyWithCapacity 1024
      if !fresh || allowance < (if kind == 10 then 11 else 1) * 1232 then
        continue
      let replies ← answer cfg.spool p
      for r in replies do
        if r.size <= 1232 && r.size.toUInt64 <= allowance then
          let _ ← sh.toNet.push msg.tag r
          sh.metrics.add M.repairsServed 1
          allowance := allowance - r.size.toUInt64
