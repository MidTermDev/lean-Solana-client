import Net.Quic
import Solana.Leader
import RunBlock

/-! `leansol quic IP:PORT [PROTOCOL]`: opens a QUIC connection to a validator, as one validator does to
another (TLS 1.3 with both sides' identity keys), says who answered, and closes it. A check of the
transport, with a throwaway identity unless `--identity FILE` gives one. -/

namespace RunQuic

def usage : String :=
  "usage: leansol quic IP:PORT [PROTOCOL] [--identity FILE]\n" ++
  "       leansol quic --listen PORT [PROTOCOL] [--seconds N] [--identity FILE]\n" ++
  "  PROTOCOL   what is spoken over the connection: solana-tpu (the default when connecting),\n" ++
  "             alpenglow-v1 (the default when listening)\n" ++
  "  --listen   take connections instead, for N seconds (10), and send back every datagram received\n" ++
  "  --renew    (listening) renew this side's keys at every fourth datagram\n" ++
  "  --streams  (listening) take a transaction on each stream the other side opens, as a TPU does, and\n" ++
  "             say what each is\n"

def fail (why : String) : IO Unit := do
  IO.eprintln s!"leansol quic: {why}"
  Sys.exit 1

/-- A connection taken, where its other end is, and whether it has been announced. -/
structure Peer where
  conn : Quic.Conn
  ip : UInt32
  port : UInt16
  said : Bool
  deriving Inhabited

/-- Takes connections on a port for some seconds, as a validator's vote port does: says who connected,
and sends every datagram received back to its sender. -/
def listen (port : UInt16) (protocol : String) (seed identity : ByteArray) (seconds : UInt64) (renew streams : Bool) : IO Unit := do
  let sock ← Sys.udpSocket
  if Sys.isErr (← Sys.bind sock 0 port) then
    fail s!"cannot listen on UDP port {port}"
  Sys.setTimeout sock 20 100
  IO.println s!"listening on port {port} as {Base58.encode identity}, speaking {protocol}"
  let mut peers : Array Peer := Array.emptyWithCapacity 8
  let mut echoed : UInt64 := 0
  let started ← Sys.nowMs
  repeat
    if (← Sys.nowMs) - started > 1000 * seconds then
      break
    let got ← Sys.recvFrom sock 2048
    let d := got.data
    if d.size < 20 then
      -- (nothing came for a tenth of a second: the acknowledgements saved up go out)
      for k in [0:peers.size] do
        if h : k < peers.size then
          let p := peers[k]
          let (c, out) := p.conn.tick
          peers := peers.set k { p with conn := c }
          for a in out do
            let _ ← Sys.sendTo sock p.ip p.port a
      continue
    -- whose it is: by the id it is addressed to, or, for a first packet, by where it comes from
    let long := Wire.u8 d 0 &&& 0x80 != 0
    let to := if long then d.extract 6 (6 + (Wire.u8 d 5).toNat) else d.extract 1 9
    let mut at_ := peers.size
    for h : k in [0:peers.size] do
      let p := peers[k]
      if p.conn.ours == to || (long && p.ip == got.ip && p.port == got.port && !p.conn.established) then
        at_ := k
    if at_ >= peers.size then
      let fresh ← IO.getRandomBytes 72
      match Quic.acceptWith d (fresh.extract 0 32) (fresh.extract 32 64) (fresh.extract 64 72) seed identity protocol streams with
      | none => continue
      | some c => peers := peers.push ⟨c, got.ip, got.port, false⟩
    -- (it was found or has just been added)
    if h : at_ < peers.size then
      let p := peers[at_]
      let (c0, answers) := p.conn.receive d
      let mut c := c0
      let mut said := p.said
      for a in answers do
        let _ ← Sys.sendTo sock got.ip got.port a
      if c.established && !said then
        IO.println s!"  {Ip.toString got.ip}:{got.port} connected; the other side is {Base58.encode c.tls.peer}"
        said := true
      for message in c.received do
        IO.println s!"  a datagram of {message.size} bytes, sent back"
        echoed := echoed + 1
        if renew && echoed % 4 == 0 then
          c := c.renew
          IO.println "  (with this side's keys renewed)"
        let (after, packet) := c.datagram message
        c := after
        let _ ← Sys.sendTo sock got.ip got.port packet
      c := { c with received := Array.emptyWithCapacity 8 }
      for tx in c.whole do
        let parsed := (Tx.parseAt tx 0).1
        let first := if h : 0 < parsed.signatures.size then Base58.encode parsed.signatures[0] else "-"
        IO.println s!"  a transaction of {tx.size} bytes, {first}: {if Leader.admissible tx then "valid on its own" else "NOT valid on its own"}"
      c := { c with whole := Array.emptyWithCapacity 8 }
      if c.closed && said then
        IO.println s!"  {c.error}"
        said := false
      peers := peers.set at_ { p with conn := c, said := said }

def main : IO Unit := do
  let args ← RunProgram.args
  let mut target := ""
  let mut protocol := "solana-tpu"
  let mut identityFile := ""
  let mut listenPort : UInt16 := 0
  let mut seconds : UInt64 := 10
  let mut renewKeys := false
  let mut streams := false
  let mut i := 2
  while i < args.size do
    let a := RunProgram.part args i
    if a == "--identity" && i + 1 < args.size then
      identityFile := RunProgram.part args (i + 1)
      i := i + 2
    else if a == "--listen" && i + 1 < args.size then
      listenPort := (RunBlock.number (RunProgram.part args (i + 1))).toUInt16
      i := i + 2
    else if a == "--renew" then
      renewKeys := true
      i := i + 1
    else if a == "--streams" then
      streams := true
      i := i + 1
    else if a == "--seconds" && i + 1 < args.size then
      seconds := RunBlock.number (RunProgram.part args (i + 1))
      i := i + 2
    else
      if target == "" then
        target := a
      else
        protocol := a
      i := i + 1
  let (ip, port) := RunBlock.parseAddr target
  if listenPort == 0 && (target == "" || ip == 0) then
    fail usage
  let mut seed ← IO.getRandomBytes 32
  if identityFile != "" then
    seed := (← Sys.readFile identityFile 64).extract 0 32
    if seed.size != 32 then
      fail s!"{identityFile} holds no identity key"
  let identity := Ed25519.publicKey seed
  if listenPort != 0 then
    listen listenPort (if target == "" then "alpenglow-v1" else target) seed identity seconds renewKeys streams
    return
  let sock ← Sys.udpSocket
  let _ ← Sys.bind sock 0 0
  Sys.setTimeout sock 20 100
  let fresh ← IO.getRandomBytes 80
  let name := s!"{Ip.toString ip}.{port}.sol"
  let (first, hello) := Quic.connect (fresh.extract 0 32) (fresh.extract 32 64) (fresh.extract 64 72) (fresh.extract 72 80) seed identity name protocol
  let mut c := first
  IO.println s!"to {target} as {Base58.encode identity}, speaking {protocol}"
  let _ ← Sys.sendTo sock ip port hello
  let started ← Sys.nowMs
  let mut last := started
  let mut said := 0
  let mut heard : UInt64 := 0
  let mut first := ByteArray.empty
  repeat
    let now ← Sys.nowMs
    if now - started > 5000 || c.closed || (c.established && now - started > 1500) then
      break
    let got ← Sys.recvFrom sock 2048
    let mut out : Array ByteArray := Array.emptyWithCapacity 0
    if got.data.size != 0 then
      heard := heard + 1
      first := if first.size == 0 then got.data else first
      let (after, answers) := c.receive got.data
      c := after
      out := answers
      last := now
    else if now - last > 300 then
      let (after, answers) := c.again
      c := after
      out := answers
      last := now
    for d in out do
      let _ ← Sys.sendTo sock ip port d
    if said == 0 && c.tls.stage >= 1 then
      IO.println s!"  {now - started} ms: keys agreed"
      said := 1
    if said == 1 && c.tls.stage == 2 then
      IO.println s!"  {now - started} ms: the handshake is complete; the other side is {Base58.encode c.tls.peer}"
      said := 2
    if said == 2 && c.established then
      IO.println s!"  {now - started} ms: and it has confirmed it"
      said := 3
  if c.closed then
    IO.println s!"  {c.error}"
  else if !c.established then
    IO.println s!"  no connection after 5 seconds: {heard} datagrams came back{if first.size == 0 then "" else s!", the first of {first.size} bytes beginning {Hex.encode (first.extract 0 (if first.size < 24 then first.size else 24))}"}"
  else
    let (_, bye) := c.goodbye
    let _ ← Sys.sendTo sock ip port bye
    IO.println "  closed"

end RunQuic
