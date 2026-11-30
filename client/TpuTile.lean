import Layout
import Net.Quic
import Solana.Leader
import Solana.Table

/-!
# The TPU tile: transactions over QUIC

Wallets and RPC nodes send a transaction to the validators about to lead (their `tpu_quic` address in
gossip, kind 8): over QUIC with the protocol `solana-tpu`, each transaction alone on a stream the sender
opens and ends (`Quic.acceptWith … true`). This tile listens on that port, takes each connection's
transactions, keeps those valid on their own (`Leader.admissible`) that it has not seen lately, and passes
them to the executor (`leansol replay --live`, which leads this node's slots) in a ring the two share
through a file (`--transactions`), which holds 8,192 of them.

As Agave's server does: the sender must show a certificate, no stream is longer than 4,096 bytes, an
empty or overlong one closes the connection, more streams are granted as they end. What only protects
Agave's server (stake-weighted limits, throttling by load) is kept simple here: at most 1,024
connections, eight from one address, and a connection quiet for 30 s is dropped.
-/

structure Sender where
  conn : Quic.Conn
  ip : UInt32
  port : UInt16
  /-- when it last sent something (ms) -/
  heard : UInt64
  deriving Inhabited

/-- The ring of transactions passed on: its slots, and the bytes of each (a transaction of the largest kind). -/
def transactionSlots : UInt64 := 8192
def transactionSlot : UInt64 := 4112

def tpuTile (sh : Shared) (cfg : Config) : IO Unit := do
  Sys.dieWithParent
  Tile.arena "tpu" 256
  let sock ← Sys.udpSocket
  if Sys.isErr (← Sys.bind sock 0 cfg.tpuPort) then
    IO.eprintln s!"leansol: the TPU cannot listen on UDP port {cfg.tpuPort}"
    return
  Sys.setRecvBuffer sock 0x1000000
  -- (a receive waits at most 20 ms: acknowledgements and credit go out at least that often)
  Sys.setTimeout sock 20 20
  let ring : Option Ipc.Ring ← if cfg.transactions == "" then pure none else Ipc.Ring.openFile cfg.transactions transactionSlots transactionSlot
  if cfg.transactions != "" && ring.isNone then
    IO.eprintln s!"leansol: the TPU cannot open {cfg.transactions}"
  Tile.lock "tpu"
  let m := sh.metrics
  let mut senders : Array Sender := Array.emptyWithCapacity 1024
  -- the transactions passed on lately (eight bytes of the hash of each)
  let mut seen := Set64.create 131072
  let mut lastTick : UInt64 := 0
  repeat
    let got ← Sys.recvFrom sock 2048
    let now ← Sys.nowMs
    if now - lastTick >= 20 then
      lastTick := now
      -- acknowledgements saved up go out; quiet or closed connections are dropped
      let mut kept : Array Sender := Array.emptyWithCapacity senders.size
      for s in senders do
        let (c, answers) := s.conn.tick
        for a in answers do
          let _ ← Sys.sendTo sock s.ip s.port a
        if !c.closed && now - s.heard < 30000 then
          kept := kept.push { s with conn := c }
      senders := kept
    let d := got.data
    if d.size < 20 then
      continue
    -- whose it is: by the id it is addressed to, or, for a first packet, by where it comes from
    let long := Wire.u8 d 0 &&& 0x80 != 0
    let to := if long then d.extract 6 (6 + (Wire.u8 d 5).toNat) else d.extract 1 9
    let mut at_ := senders.size
    let mut fromThere := 0
    for h : k in [0:senders.size] do
      let s := senders[k]
      if s.conn.ours == to || (long && s.ip == got.ip && s.port == got.port && !s.conn.established) then
        at_ := k
      if s.ip == got.ip then
        fromThere := fromThere + 1
    if at_ >= senders.size then
      if senders.size >= 1024 || fromThere >= 8 then
        continue
      let fresh ← IO.getRandomBytes 72
      match Quic.acceptWith d (fresh.extract 0 32) (fresh.extract 32 64) (fresh.extract 64 72) cfg.seed cfg.pubkey "solana-tpu" true with
      | none => continue
      | some c => senders := senders.push ⟨c, got.ip, got.port, now⟩
    if h : at_ < senders.size then
      let s := senders[at_]
      let (c0, answers) := s.conn.receive d
      for a in answers do
        let _ ← Sys.sendTo sock got.ip got.port a
      let mut c := c0
      for tx in c.whole do
        m.add M.tpuReceived 1
        let key := Wire.u64 (Sha256.hash tx) 0 ||| 1
        if seen.count >= 65536 then
          seen := Set64.create 131072
        if !seen.contains key && Leader.admissible tx then
          seen := seen.insert key
          match ring with
          | some r =>
            if ← r.push 0 tx then
              m.add M.tpuPassed 1
          | none => pure ()
      c := { c with whole := Array.emptyWithCapacity 8 }
      if c.closed && c.farewell then
        let (_, bye) := c.goodbye
        let _ ← Sys.sendTo sock got.ip got.port bye
      senders := senders.set at_ { s with conn := c, heard := now }
