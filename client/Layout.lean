import Ipc
import Net.Xdp
import Tally
import Solana.Shred

/-!
# What the tiles share

The client is a handful of single-purpose processes ("tiles", after
Firedancer). They share nothing but the mappings described here, all
created by the supervisor before it forks:

                       +--------+   ring    +-----------+   ring    +--------+
    UDP socket ------> | net-rx | --------> | verify x N | --------> | gossip |
                       +--------+           +-----------+           +--------+
                                                                        |  ring
    UDP socket <------------------------------------------------- +--------+
                                                                  | net-tx |
                                                                  +--------+

A `block` tile, with a socket of its own, asks validators for the shreds of
recent blocks and checks them (see `BlockTile`).

An optional `http` tile serves the same state to the outside (Prometheus
metrics and JSON) from the shared pages, without involving the other tiles.

Every arrow between tiles is an `Ipc.Ring`; every tile that waits, waits on
a futex. The metrics page is the only other shared state: plain counters the
supervisor reads to draw the dashboard.
-/

-- Slots in the shared metrics page.
namespace M

def rxPackets : Nat := 0
def rxBytes : Nat := 1
def txPackets : Nat := 2
def txBytes : Nat := 3
def sigOk : Nat := 4
def sigBad : Nat := 5
def malformed : Nat := 6
def pingsRx : Nat := 7
def pongsTx : Nat := 8
def pullsTx : Nat := 9
def pullRespRx : Nat := 10
def pushRx : Nat := 11
def pullReqRx : Nat := 12
def otherRx : Nat := 13
def valuesNew : Nat := 14
def valuesDup : Nat := 15
def nodes : Nat := 16
def tipSlot : Nat := 17
def stored : Nat := 18
def maskBits : Nat := 19
def tipReporters : Nat := 20
/-- Monotonic clock (ms) when the supervisor started. -/
def startMs : Nat := 21
/-- 14 counters, one per CRDS record type. -/
def kinds : Nat := 32
/-- 16 buckets: client ids 0..13, then "other". -/
def clients : Nat := 64
/-- 8 pairs of (packed version, node count), most common first. -/
def versions : Nat := 96
/-- Per verify tile: signatures checked. -/
def tileSigs : Nat := 128
/-- Per verify tile: microseconds spent verifying. -/
def tileBusyUs : Nat := 160
-- The block tile: blocks fetched from validators and checked.
def blocksOk : Nat := 192
def blocksBad : Nat := 193
/-- Slots for which no complete block arrived (skipped by their leader, or the fetch timed out). -/
def blocksMissed : Nat := 194
def blockSlot : Nat := 195
def blockTxs : Nat := 196
def blockShreds : Nat := 197
def blockVerifyMs : Nat := 198
def blockFetchMs : Nat := 199
def blockTxTotal : Nat := 200
def blockSigTotal : Nat := 201
def blockShredTotal : Nat := 202
def blockEntryTotal : Nat := 203
/-- 4 words: the leader of the last verified block. -/
def blockLeader : Nat := 204
/-- 4 words: its blockhash. -/
def blockHash : Nat := 208
def blockRequests : Nat := 212
-- The turbine tile: shreds that arrive unasked, relayed by validators.
def shredsRx : Nat := 216
def shredsData : Nat := 217
def shredsCode : Nat := 218
def shredsBad : Nat := 219
def shredBytes : Nat := 220
/-- Shreds the block tile could not take because it had fallen behind. -/
def shredsDropped : Nat := 221
/-- Data shreds rebuilt from coding shreds, and the sets that needed it. -/
def shredsRecovered : Nat := 222
def setsRecovered : Nat := 223
/-- Shreds refused: not on a Merkle path to a root signed by a known node. -/
def shredsRejected : Nat := 224
/-- Blocks assembled from the turbine feed, and those whose parent was in hand to link to. -/
def blocksFollowed : Nat := 225
def blocksLinked : Nat := 226
/-- Slots that began arriving but were never completed. -/
def slotsIncomplete : Nat := 227
def shredsDuplicate : Nat := 228
/-- Slots completed by asking validators for the shreds turbine did not bring. -/
def slotsRepaired : Nat := 229
/-- Blocks that turned out not to follow the block verified for their parent slot (another fork). -/
def blocksUnlinked : Nat := 230
/-- Blocks verified against the leader the schedule names for their slot (not merely a node known from gossip). -/
def blocksScheduled : Nat := 231
/-- 1 once net-rx has taken the AF_XDP program off the card (see `netRx`): net-tx then sends through the kernel. -/
def xdpOff : Nat := 232
/-- Shreds passed on down their trees (copies sent), when this node's place gives it nodes to send to. -/
def shredsRetransmitted : Nat := 233
/-- Others' repair requests answered (packets sent), and pings sent to those not yet known. -/
def repairsServed : Nat := 234
def repairPings : Nat := 235
/-- Transactions taken whole from TPU streams, and those passed on to the executor (new, and valid on their own). -/
def tpuReceived : Nat := 236
def tpuPassed : Nat := 237

end M

/-- Who we are and where the cluster is. Fixed before the tiles start. -/
structure Config where
  seed : ByteArray
  pubkey : ByteArray
  publicIp : UInt32
  port : UInt16
  shredVersion : UInt64
  /-- Entrypoint addresses, packed as `ip <<< 16 ||| port`. -/
  entrypoints : Array UInt64
  outsetUs : UInt64
  fanout : UInt32
  cluster : String
  /-- Where the HTTP endpoint listens (packed address), or 0 when it is off. -/
  httpAddr : UInt64
  /-- Seconds between the blocks the block tile fetches and checks; 0 turns it off. -/
  blockInterval : UInt64
  /-- The UDP port shreds are received on (and advertised in gossip), or 0 for none. -/
  tvuPort : UInt16
  /-- The UDP port `leansol vote` takes other validators' votes on, as advertised in gossip, or 0 for none. -/
  votePort : UInt16
  /-- How many tiles assemble and verify blocks from those shreds. -/
  followTiles : Nat
  /-- The leader schedule (`LeaderSchedule.table`), computed from the stakes in a loaded snapshot; empty without one. -/
  schedule : ByteArray
  /-- The state directory (`--state`), shared with the executor and the vote service: each epoch's stakes as it
  turns (`STATE/live/stakes-EPOCH.bin`, for the schedules of the epochs after the snapshot's) and the vote
  service's counters (`STATE/vote.json`); empty for none. -/
  stateDir : String
  /-- how the port's datagrams move (AF_XDP, io_uring or system calls), as said in the log -/
  net : String
  /-- Where every verified block is saved for `leansol replay --live` to execute; empty for nowhere. -/
  spool : String
  /-- The UDP port transactions are taken on over QUIC (advertised in gossip), or 0 for none; and the file of
  the ring they are passed on in (`Ipc.Ring.openFile`, `leansol replay --live --transactions`), or "" for none. -/
  tpuPort : UInt16
  transactions : String

/-- A tile's memory, all of it at once (`Rt.arena`): one region of `mib` MiB, mapped and touched when the
tile starts, from which everything it ever holds is allocated. What it holds cannot grow past it. -/
def Tile.arena (name : String) (mib : UInt64) : IO Unit := do
  if !(← Rt.arena (mib * 1048576)) then
    IO.eprintln s!"leansol: the {name} tile cannot have its {mib} MiB"
    Sys.exit 1

/-- And once the tile is set up (its rings and sockets mapped), the kernel refuses it any new memory from
then on (`Sys.forbidNewMemory`). -/
def Tile.lock (name : String) : IO Unit := do
  if !(← Sys.forbidNewMemory) then
    IO.eprintln s!"leansol: the {name} tile could not be locked to its memory (no seccomp?); it runs unlocked"

/-- The shared mappings and the socket, inherited by every tile across `fork`. -/
structure Shared where
  metrics : Ipc.Metrics
  sock : UInt64
  toVerify : Array Ipc.Ring
  toGossip : Array Ipc.Ring
  toNet : Ipc.Ring
  gossipWaiter : Ipc.Waiter
  /-- Base of the shared node directory (see `Directory`). -/
  directory : UInt64
  /-- Listening socket of the HTTP endpoint, or `noFd`. -/
  httpFd : UInt64
  /-- The socket shreds arrive on, or `noFd`. -/
  tvuSock : UInt64
  /-- Shreds on their way to the follow tiles: one ring per tile, a slot's shreds always on the same one. -/
  toBlocks : Array Ipc.Ring
  /-- Repair requests on their way to the repair tile (`RepairTile`), tagged with where they came from. -/
  toRepair : Ipc.Ring
  /-- A small shared table of the blocks verified so far, so that a tile can find the parent of a
  block another tile verified (see `FollowTile`). -/
  seenBase : UInt64
  /-- The port on the network card's queues (`Xdp.setUp`), or `Xdp.Port.off`. -/
  xdp : Xdp.Port
  /-- whether sockets may be served through io_uring (not with `--net socket`) -/
  ring : Bool

def noFd : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- A tally's keys and counts, the most frequent first. -/
def Tally.ranked (t : Tally) : Array (UInt64 × UInt64) := Id.run do
  let mut out : Array (UInt64 × UInt64) := Array.emptyWithCapacity t.keys.size
  for i in t.order do
    if h : i < t.keys.size ∧ i < t.counts.size then
      out := out.push (t.keys[i], t.counts[i])
  return out

/-- Message tags: the sender's address in the low 48 bits, a kind above. -/
def tagAddr (tag : UInt64) : UInt64 := tag &&& 0xFFFFFFFFFFFF

def tagKind (tag : UInt64) : UInt64 := tag >>> 48

def kindValue : UInt64 := 1
def kindPing : UInt64 := 2

def packAddr (ip : UInt32) (port : UInt16) : UInt64 := (ip.toUInt64 <<< 16) ||| port.toUInt64

def addrIp (addr : UInt64) : UInt32 := (addr >>> 16).toUInt32

def addrPort (addr : UInt64) : UInt16 := addr.toUInt16

/-- A packed `major <<< 32 ||| minor <<< 16 ||| patch` as `major.minor.patch`. -/
def versionString (key : UInt64) : String :=
  s!"{key >>> 32}.{(key >>> 16) &&& 0xffff}.{key &&& 0xffff}"

/-- Hands a shred that arrived from the network to the follow tile that
handles its slot, with the Merkle root it leads to appended (computing it
here keeps the follow tiles free for the work that cannot be shared out). -/
def routeShred (sh : Shared) (data : ByteArray) : IO Unit := do
  let m := sh.metrics
  m.add M.shredsRx 1
  m.add M.shredBytes data.size.toUInt64
  let h := Shred.parse data
  let root := Shred.merkleRoot data h
  if ok : h.ok ∧ root.size = 32 ∧ sh.toBlocks.size ≠ 0 then
    m.add (if h.isData then M.shredsData else M.shredsCode) 1
    let ring := sh.toBlocks[h.slot.toNat % sh.toBlocks.size]'(Nat.mod_lt _ (by omega))
    if !(← ring.push 0 (data ++ root)) then
      m.add M.shredsDropped 1
  else
    m.add M.shredsBad 1
