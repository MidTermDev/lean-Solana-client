import Layout
import Net.Udp
import Solana.Shred
import Solana.Repair

/-!
# net-rx and net-tx

Two tiles share the one UDP port. `net-rx` waits for datagrams (on the network
card's queues with AF_XDP, or through io_uring, or in `recvfrom`) and fans them
out to the verify tiles; `net-tx` sleeps on its ring's futex and sends whatever
the gossip tile queues, a batch at a time. Neither looks inside a packet.
-/

def netRx (sh : Shared) : IO Unit := do
  Tile.arena "net-rx" 64
  let n := sh.toVerify.size
  let mut port ← Udp.over sh.sock 500 64 sh.xdp sh.ring
  Tile.lock "net-rx"
  if h : n ≠ 0 then
    let mut count : UInt64 := 0
    -- waits of 500 ms in a row in which nothing came
    let mut quiet : UInt64 := 0
    repeat
      let dg ← port.recv
      if dg.data.size == 0 then
        quiet := quiet + 1
        -- Nothing at all for 5 s with AF_XDP on: the card may be dropping everything (zero-copy did, on a
        -- ConnectX-6 Lx, cutting the whole machine off), so the program comes off and the kernel takes over.
        if quiet >= 10 && port.xdp.queues.size != 0 then
          port.xdp.detach
          sh.metrics.set M.xdpOff 1
          IO.eprintln "leansol: nothing received for 5 s through AF_XDP: the program is taken off the card, the kernel's socket goes on"
          port ← Udp.over sh.sock 500 64 Xdp.Port.off sh.ring
        continue
      quiet := 0
      if sh.tvuSock == sh.sock && (dg.data.size == Shred.dataPayload || dg.data.size == Shred.codePayload)
          && Wire.u32 dg.data 0 > 5 then
        -- Gossip and shreds share this socket. A gossip message starts with its kind, a number from 0 to 5;
        -- a shred starts with a signature and has one of two exact sizes.
        routeShred sh dg.data
        continue
      if Repair.isRequest dg.data then
        -- so do others' repair requests, each kind of an exact size and numbered past gossip's
        let _ ← sh.toRepair.push (packAddr dg.ip dg.port) dg.data
        continue
      sh.metrics.add M.rxPackets 1
      sh.metrics.add M.rxBytes dg.data.size.toUInt64
      -- a full ring drops the packet (and counts it); gossip tolerates loss
      let ring := sh.toVerify[count.toNat % n]'(Nat.mod_lt _ (by omega))
      let _ ← ring.push (packAddr dg.ip dg.port) dg.data
      count := count + 1

def netTx (sh : Shared) : IO Unit := do
  -- (it only sends: no receives of its own waiting on the socket net-rx reads)
  Tile.arena "net-tx" 64
  let mut port ← Udp.over sh.sock 500 0 sh.xdp sh.ring
  Tile.lock "net-tx"
  repeat
    if port.xdp.queues.size != 0 && (← sh.metrics.get M.xdpOff) != 0 then
      port ← Udp.over sh.sock 500 0 Xdp.Port.off sh.ring
    match (← sh.toNet.recv 500) with
    | none => pure ()
    | some first =>
      -- this one and whatever else is queued already go as one batch
      let mut msg := first
      let mut more := true
      while more do
        port.send (addrIp msg.tag) (addrPort msg.tag) msg.data
        sh.metrics.add M.txPackets 1
        sh.metrics.add M.txBytes msg.data.size.toUInt64
        match ← sh.toNet.pop with
        | none => more := false
        | some m => msg := m
      port.flush
