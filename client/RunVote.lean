import Net.Quic
import Solana.VoteService
import Solana.VoteGuard
import RunBlock
import Layout

/-!
# `leansol vote`: the validator's voting side

The executor (`leansol replay --live`) reports to this process, in datagrams to 127.0.0.1, each
block it has executed (and whether it is valid), each block it has proven final, and each epoch's
validators once it has written them down. From those this process decides what to vote, by the rules
of `Voter`, and exchanges votes and certificates with the other validators of the epoch, the way
Agave's validators do with each other:

* to each of them, at the vote address its gossip record gives (the node's `/nodes.json`), one QUIC
  connection that only sends: kept alive every 2 seconds, opened again within a second whenever it
  closes, whoever closed it and why;
* from each of them, the connections it opens to this side's vote port, which only receive: a vote
  counts as the connection's validator's, whose identity its handshake proved; certificates are
  checked; anyone not among the validators is turned away (NOT_ADMITTED);
* each vote of this validator is put in the record on disk (and the disk made to hold it) before it
  is signed; then it goes to every peer, once; so does each certificate, the first time it is seen.

With `--shadow` it does all of that but send anything: it says what it would have voted, slot by
slot, beside what the network did. That is how it runs until its vote account has stake.
-/

namespace RunVote

open VoteService

def usage : String :=
  "usage: leansol vote --identity FILE --vote-account ADDRESS --state DIR [options]\n" ++
  "  --identity FILE      the node's identity key (32 bytes); the BLS key it votes with is derived from it\n" ++
  "  --vote-account ADDR  the vote account it votes for\n" ++
  "  --state DIR          the executor's state: each epoch's validators are DIR/replay/signers-EPOCH.bin\n" ++
  "  --node HOST:PORT     the node's --metrics address, for the shred version and the validators'\n" ++
  "                       vote addresses (default 127.0.0.1:9184)\n" ++
  "  --port N             the UDP port votes are taken on (default: the one the node tells gossip, else 8004)\n" ++
  "  --events N           the UDP port on 127.0.0.1 the executor reports to (default 8005)\n" ++
  "  --record FILE        the votes cast, on disk before any is sent (default DIR/vote-record.bin)\n" ++
  "  --shadow             everything but sending: says what it would vote (record: DIR/vote-record-shadow.bin)\n" ++
  "  --seconds N          stop after N seconds\n"

def fail (why : String) : IO Unit := do
  IO.eprintln s!"leansol vote: {why}"
  Sys.exit 1

/-- How long a slot is, in milliseconds: the deadlines for voting are counted in it. -/
def slotMs : UInt64 := 200

def short (id : ByteArray) : String := String.fromUTF8! ((Base58.encode id).toUTF8.extract 0 8)

-- ---------------------------------------------------------------------------- the log

/-- What is known of a slot, for its line in the log: this validator's votes in it (bits: 2 for a
block, 4 final, 8 skip), the block it voted for, the certificates seen (bit k: of kind 7 + k), and what
the network did: the block of the slot that became final, or that it passed the slot over. -/
structure Note where
  slot : UInt64
  votes : UInt64
  voted : ByteArray
  certs : UInt64
  final : ByteArray
  passed : Bool
  deriving Inhabited

/-- `slot`'s note with these added: votes, the block voted for, certificates, the network's block, being passed over. -/
def mark (notes : Array Note) (slot votes : UInt64) (voted : ByteArray) (certs : UInt64) (final : ByteArray) (passed : Bool) : Array Note := Id.run do
  for h : k in [0:notes.size] do
    let n := notes[k]
    if n.slot == slot then
      return notes.set k ⟨slot, n.votes ||| votes, if voted.size != 0 then voted else n.voted, n.certs ||| certs, if final.size != 0 then final else n.final, n.passed || passed⟩
  return notes.push ⟨slot, votes, voted, certs, final, passed⟩

def noteOf (notes : Array Note) (slot : UInt64) : Note := Id.run do
  for n in notes do
    if n.slot == slot then
      return n
  return ⟨slot, 0, ByteArray.empty, 0, ByteArray.empty, false⟩

/-- The network made `final` final: and so the blocks it is built on, and it passed over the slots
between them. Marked back through the blocks the rules hold, down to the slots already in the log. -/
def chain (notes0 : Array Note) (st : Voter.State) (final : Voter.Block) (printed : UInt64) : Array Note := Id.run do
  let mut notes := notes0
  let mut b := final
  for _ in [0:4096] do
    if b.slot <= printed then
      break
    notes := mark notes b.slot 0 ByteArray.empty 0 b.id false
    let mut parent : Voter.Block := ⟨0, ByteArray.empty⟩
    for x in (st.about b.slot).held do
      if x.block.same b then
        parent := x.parent
    if parent.id.size == 0 then
      break
    let mut s := (if parent.slot > printed then parent.slot else printed) + 1
    while s < b.slot do
      notes := mark notes s 0 ByteArray.empty 0 ByteArray.empty true
      s := s + 1
    b := parent
  return notes

/-- The certificates of a note, and (bit 5) that the executor proved the block final. -/
def certNames (bits : UInt64) : String := Id.run do
  let names := #["final", "final at once", "notarized", "notarized with second votes", "skipped", "proven final by the executor"]
  let mut s := ""
  for h : k in [0:names.size] do
    if (bits >>> k.toUInt64) &&& 1 != 0 then
      s := s ++ (if s == "" then "" else ", ") ++ names[k]
  return if s == "" then "none" else s

def Note.line (n : Note) (shadow : Bool) : String :=
  let verb := if shadow then "would vote" else "voted"
  let parts := (if n.votes &&& 2 != 0 then s!" for {short n.voted}," else "") ++ (if n.votes &&& 4 != 0 then " final," else "")
    ++ (if n.votes &&& 8 != 0 then " to skip," else "")
  let ours := if parts == "" then "no vote" else verb ++ String.fromUTF8! (parts.toUTF8.extract 0 (parts.toUTF8.size - 1))
  let net := if n.final.size != 0 then
      s!"{short n.final} final{if n.votes &&& 2 == 0 then "" else if n.voted == n.final then ", as voted" else ", NOT the block voted for"}"
    else if n.passed then "passed it over" else "not known"
  s!"slot {n.slot}: {ours} · certificates: {certNames n.certs} · the network: {net}"

-- ---------------------------------------------------------------------------- voting

/-- What does not change while the service runs. -/
structure Config where
  me : ByteArray
  account : ByteArray
  secret : Array UInt64
  bls : ByteArray
  version : UInt64
  shadow : Bool
  record : String
  recordDir : String
  deriving Inhabited

/-- The voting side of the service: the rules' state, the votes heard and certificates known, what
waits to go out, the epochs' validators, whether this validator sends, and the log. -/
structure Side where
  st : Voter.State
  pool : Pool
  outbox : Outbox
  epochs : Array Epoch
  sending : Bool
  notes : Array Note
  /-- the last slot in the log -/
  printed : UInt64
  /-- counts: votes cast, votes heard, certificates made here, received and used, received that did not hold -/
  cast : UInt64
  heard : UInt64
  made : UInt64
  received : UInt64
  bad : UInt64
  /-- slots in the log whose final block is the one voted for, is another, or was voted to be skipped -/
  agreed : UInt64
  other : UInt64
  missed : UInt64
  /-- the last epoch it was said this validator is not among the validators of -/
  outside : UInt64
  /-- the highest slot known final and when that became known; the certificates known; while nothing
  becomes final, what is sent again and where in that it is (spec 5.2) -/
  finalTop : UInt64
  finalAt : UInt64
  certs : Array Votes.Message
  again : Array ByteArray
  againAt : Nat
  /-- every vote cast from the root on: none is signed that contradicts one of them -/
  guard : VoteGuard.Guard
  /-- votes the rules asked for that the guard refused (none, unless the rules are wrong) -/
  refused : UInt64
  deriving Inhabited

/-- Is `a` before `b`, byte by byte (as blocks of one slot are ordered)? -/
def lessBytes (a b : ByteArray) : Bool := Id.run do
  for h : k in [0:a.size] do
    if h2 : k < b.size then
      if a[k] != b[k] then
        return a[k] < b[k]
    else
      return false
  return a.size < b.size

/-- A slot is known final: what was being sent again while nothing was is no longer. -/
def Side.final (s : Side) (slot now : UInt64) : Side :=
  if slot > s.finalTop then { s with finalTop := slot, finalAt := now, again := Array.emptyWithCapacity 0, againAt := 0 } else s

/-- A certificate that holds, made here or received: the rules take it, the log notes it, it is kept, and it goes to the peers. -/
def Side.use (s0 : Side) (c : Votes.Message) (cfg : Config) (now : UInt64) : Side :=
  let s := if c.kind == 7 || c.kind == 8 then s0.final c.slot now else s0
  let outbox := if s.sending then s.outbox.add (c.bytes cfg.version) else s.outbox
  let certs := if s.certs.size < 4096 then s.certs.push c else s.certs
  { s with st := s.st.certificate c.kind c.slot c.block now, notes := mark s.notes c.slot 0 ByteArray.empty (1 <<< (c.kind - 7).toUInt64) ByteArray.empty false, outbox := outbox, certs := certs }

/-- A vote of this validator's for its peers, signed, if it is one of the validators of the vote's epoch. -/
def Side.signed (s : Side) (cfg : Config) (a : Voter.Act) : Option (Epoch × Nat × Votes.Message) :=
  match find s.epochs (a.slot / slotsPerEpoch) with
  | none => none
  | some e =>
    let rank := e.own cfg.account cfg.me cfg.bls
    if rank >= e.members.size then none else some (e, rank, Votes.cast cfg.secret a.kind a.slot a.id cfg.version)

/-- Puts a vote to the guard: whether it may be signed and sent, and the side with it noted. -/
def Side.allow (s : Side) (a : Voter.Act) : Side × Bool :=
  let (g, ok) := s.guard.admit ⟨a.kind, a.slot, a.id⟩
  ({ s with guard := g, refused := if ok then s.refused else s.refused + 1 }, ok)

/-- A vote counted (this validator's or another's): the rules weigh the slot's votes for the fallbacks. -/
def Side.weighed (s : Side) (e : Epoch) (m : Votes.Message) : Side :=
  if m.kind != 1 && m.kind != 3 then s
  else
    let (notar, skip) := s.pool.weights m.slot
    { s with st := s.st.weigh m.slot notar skip e.signers.total }

/-- Nothing has become final for ten seconds: the deadlines grow, and the proof of the last final slot,
this validator's votes and the certificates known since are sent again, 20 a second at most. -/
def Side.stalled (s : Side) (cfg : Config) (now : UInt64) : Side := Id.run do
  let mut again : Array ByteArray := Array.emptyWithCapacity 64
  for c in s.certs do
    if c.slot == s.finalTop && (c.kind == 7 || c.kind == 8 || c.kind == 9) then
      again := again.push (c.bytes cfg.version)
  let mut s2 := s
  if s.sending then
    for a in s.st.cast s.finalTop do
      let (after, ok) := s2.allow a
      s2 := after
      if ok then
        match s.signed cfg a with
        | none => pure ()
        | some (_, _, m) => again := again.push (m.bytes cfg.version)
  for c in s.certs do
    if c.slot > s.finalTop then
      again := again.push (c.bytes cfg.version)
  return { s2 with st := s.st.stall s.finalTop, finalAt := now, again := again, againAt := if s.againAt < again.size then s.againAt else 0 }

/-- What is sent again this second, while nothing becomes final: the next 20, from where it was left. -/
def Side.resend (s0 : Side) : Side := Id.run do
  let mut s := s0
  if !s.sending then
    return s
  for _ in [0:(min 20 s.again.size)] do
    let k := if s.againAt < s.again.size then s.againAt else 0
    if h : k < s.again.size then
      s := { s with outbox := s.outbox.add s.again[k], againAt := k + 1 }
  return s

/-- The root moved to `root`: the slots up to it go into the log, and what is about them is forgotten. -/
def Side.rooted (s0 : Side) (cfg : Config) (root : UInt64) : IO Side := do
  let mut s := s0
  -- (a line for each slot, but not more than 10,000 at once)
  let mut k := if root - s.printed > 10000 then root - 10000 else s.printed + 1
  while k <= root do
    let n := noteOf s.notes k
    IO.println s!"{n.line cfg.shadow}{if k == root then " · root" else ""}"
    k := k + 1
    if n.final.size != 0 then
      if n.votes &&& 2 != 0 then
        s := if n.voted == n.final then { s with agreed := s.agreed + 1 } else { s with other := s.other + 1 }
      else if n.votes &&& 8 != 0 then
        s := { s with missed := s.missed + 1 }
  let mut notes : Array Note := Array.emptyWithCapacity 64
  for n in s.notes do
    if n.slot > root then
      notes := notes.push n
  let mut epochs : Array Epoch := Array.emptyWithCapacity 4
  for e in s.epochs do
    if e.signers.epoch + 1 >= root / slotsPerEpoch then
      epochs := epochs.push e
  let mut certs : Array Votes.Message := Array.emptyWithCapacity s.certs.size
  for c in s.certs do
    if c.slot >= root then
      certs := certs.push c
  return { s with notes := notes, printed := root, pool := s.pool.prune root, epochs := epochs, certs := certs, guard := s.guard.prune root }

/-- Does what the rules ask, until they ask nothing more: each vote goes into the record, the record to
the disk, and then, if this validator sends, the vote is signed, counted with the others' and queued;
a new root goes into the log. -/
def Side.act (s0 : Side) (cfg : Config) (now : UInt64) : IO Side := do
  let mut s := s0
  for _ in [0:16] do
    if s.st.acts.size == 0 then
      break
    let acts := s.st.acts
    s := { s with st := { s.st with acts := Array.emptyWithCapacity 8 } }
    let mut votes : Array Voter.Act := Array.emptyWithCapacity 4
    for a in acts do
      if a.kind <= 5 then
        votes := votes.push a
        s := { s with notes := mark s.notes a.slot (1 <<< a.kind.toUInt64) a.id 0 ByteArray.empty false }
      else if a.kind == 20 then
        s ← s.rooted cfg a.slot
    if votes.size != 0 then
      -- (each vote to the guard before the record: one that contradicts a vote cast before stops the service
      -- before it is written down, as Agave's does; a fourth fallback in a slot is only left out)
      let mut allowed : Array Voter.Act := Array.emptyWithCapacity votes.size
      for a in votes do
        let v : VoteGuard.Vote := ⟨a.kind, a.slot, a.id⟩
        if s.guard.clashes v then
          fail s!"the rules asked for a vote of kind {a.kind} in slot {a.slot} that contradicts one cast before: stopping rather than cast it"
        let (after, ok) := s.allow a
        s := after
        if ok then
          allowed := allowed.push a
        else
          IO.println s!"left out: a vote of kind {a.kind} in slot {a.slot} (a fourth fallback, or before the record)"
      if !(← Sys.writeFileDurable cfg.record cfg.recordDir (recordFile cfg.me s.st)) then
        fail s!"cannot write the record of votes to {cfg.record}: stopping rather than vote without it"
      for a in allowed do
        match s.signed cfg a with
        | none =>
          let epoch := a.slot / slotsPerEpoch
          if s.outside != epoch + 1 then
            IO.println s!"not among the validators of epoch {epoch} (vote account, identity and BLS key), or they are not known yet (the executor writes them down): votes are recorded, not sent"
            s := { s with outside := epoch + 1 }
        | some (e, rank, m) =>
          if s.sending then
            s := { s with outbox := s.outbox.add (m.bytes cfg.version), cast := s.cast + 1 }
            let (pool, made) := s.pool.vote e rank m cfg.version
            s := { s with pool := pool }.weighed e m
            match made with
            | none => pure ()
            | some c => s := { (s.use c cfg now) with made := s.made + 1 }
  return s

/-- A message on a connection taken from validator `node`; true if it was a certificate that did not hold. -/
def Side.message (s0 : Side) (cfg : Config) (node d : ByteArray) (now : UInt64) : IO (Side × Bool) := do
  match Votes.parse d cfg.version with
  | none => return (s0, false)
  | some m =>
    if m.kind <= 6 then
      match rankFor s0.epochs cfg.me node m.slot s0.st.root s0.st.highest with
      | none => return (s0, false)
      | some (e, rank) =>
        let (pool, made) := s0.pool.vote e rank m cfg.version
        let s := ({ s0 with pool := pool, heard := s0.heard + 1 }).weighed e m
        match made with
        | none =>
          if s.st.acts.size == 0 then
            return (s, false)
          let after ← s.act cfg now
          return (after, false)
        | some c =>
          let after ← ({ (s.use c cfg now) with made := s.made + 1 }).act cfg now
          return (after, false)
    else
      let (pool, verdict) := s0.pool.certificate s0.epochs m cfg.version
      let s := { s0 with pool := pool }
      if verdict == 1 then
        let after ← ({ (s.use m cfg now) with received := s.received + 1 }).act cfg now
        return (after, false)
      return ({ s with bad := s.bad + (if verdict == 2 then 1 else 0) }, verdict == 2)

-- ---------------------------------------------------------------------------- connections

/-- A connection to or from another validator. -/
structure Link where
  conn : Quic.Conn
  ip : UInt32
  port : UInt16
  /-- the validator at the other end: for a connection this side opened, the one it is meant for; for
  one taken, the one that proved to be there (empty until it has) -/
  node : ByteArray
  out : Bool
  opened : UInt64
  heard : UInt64
  sent : UInt64
  /-- (taken) the datagrams it may still deliver, and until when its certificates are passed over -/
  budget : Bucket
  banned : UInt64
  deriving Inhabited

/-- A validator to exchange votes with: its identity, its vote address (0 if not known), its link (if
that is not a link this side opened to it, it has none), and when it was last dialled. -/
structure Peer where
  node : ByteArray
  addr : UInt64
  link : Nat
  dialed : UInt64
  /-- why its connection last closed, as said in the log -/
  said : String
  /-- dials in a row that found no handshake: the next waits 2^fails seconds, at most a minute (a peer
  that does not answer is not asked again every second, each time with handshake packets to seal) -/
  fails : UInt64
  deriving Inhabited

/-- The connection ids this side gives out begin with their link's place. -/
def idAt (k : Nat) (fresh : ByteArray) : ByteArray :=
  ((ByteArray.emptyWithCapacity 8).push (k / 256).toUInt8).push (k % 256).toUInt8 ++ fresh

/-- The link a datagram is addressed to, by its connection id; `links.size` if none is. -/
def route (links : Array Link) (d : ByteArray) : Nat :=
  let long := Wire.u8 d 0 &&& 0x80 != 0
  let o := if long then 6 else 1
  let k := (Wire.u8 d o * 256 + Wire.u8 d (o + 1)).toNat
  if h : k < links.size then
    if (!long || Wire.u8 d 5 == 8) && !links[k].conn.closed && Fast.sameAt d o links[k].conn.ours 0 8 then k else links.size
  else links.size

/-- A place for a new link: the first whose connection has closed, or a new one at the end. -/
def place (links : Array Link) : Nat := Id.run do
  for h : k in [0:links.size] do
    if links[k].conn.closed then
      return k
  return links.size

/-- `links` with `l` at `k` (at the end, if `k` is past it). -/
def put (links : Array Link) (k : Nat) (l : Link) : Array Link := if h : k < links.size then links.set k l else links.push l

/-- Ends a connection with one of the validators' codes, telling the other side. -/
def shut (port : Udp.Port) (l : Link) (code : UInt64) (reason : String) : IO Link := do
  if l.conn.closed then
    return l
  let (c, packet) := if l.conn.established then l.conn.shut code reason else l.conn.goodbye
  port.send l.ip l.port packet
  return { l with conn := c }

def send (port : Udp.Port) (l : Link) (packets : Array ByteArray) : IO Unit := do
  for p in packets do
    port.send l.ip l.port p

/-- The vote address of each validator the node knows of with this shred version, from its `/nodes.json`. -/
def listing (nodeIp : UInt32) (nodePort : UInt16) (version : UInt64) : IO (Array (ByteArray × UInt64)) := do
  let b ← RunBlock.httpGet nodeIp nodePort "/nodes.json"
  let mut out : Array (ByteArray × UInt64) := Array.emptyWithCapacity 4096
  let key := "\"identity\": ".toUTF8
  let mut at_ := RunBlock.findAt b key 0
  while at_ < b.size do
    let id := Base58.decode (RunBlock.jsonField b "identity" at_)
    let (ip, port) := RunBlock.parseAddr (RunBlock.jsonField b "votes" at_)
    if id.size == 32 && ip != 0 && port != 0 && RunBlock.number (RunBlock.jsonField b "shredVersion" at_) == version then
      out := out.push (id, packAddr ip port)
    at_ := RunBlock.findAt b key (at_ + 1)
  return out

/-- The peers with their vote addresses as `book` gives them (as they were, if the node did not answer). -/
def addressed (peers : Array Peer) (book : Array (ByteArray × UInt64)) : Array Peer := Id.run do
  if book.size == 0 then
    return peers
  let mut out : Array Peer := Array.emptyWithCapacity peers.size
  for x in peers do
    let mut addr : UInt64 := 0
    for y in book do
      if y.1 == x.node then
        addr := y.2
    out := out.push { x with addr := addr }
  return out

/-- The directory a file is in. -/
def dirOf (path : String) : String := Id.run do
  let b := path.toUTF8
  let mut cut := b.size
  for h : k in [0:b.size] do
    if b[k] == 47 then
      cut := k
  return if cut == b.size then "." else if cut == 0 then "/" else String.fromUTF8! (b.extract 0 cut)

-- ---------------------------------------------------------------------------- the service

def main : IO Unit := do
  let args ← RunProgram.args
  let mut identityFile := ""
  let mut voteAccount := ""
  let mut stateDir := ""
  let mut node := "127.0.0.1:9184"
  let mut port : UInt64 := 0
  let mut eventsPort : UInt64 := 8005
  let mut recordPath := ""
  let mut shadow := false
  let mut seconds : UInt64 := 0
  let mut i := 2
  while i < args.size do
    let a := RunProgram.part args i
    let v := RunProgram.part args (i + 1)
    i := i + 2
    if a == "--shadow" then
      shadow := true
      i := i - 1
    else if a == "--identity" then
      identityFile := v
    else if a == "--vote-account" then
      voteAccount := v
    else if a == "--state" then
      stateDir := v
    else if a == "--node" then
      node := v
    else if a == "--port" then
      port := RunBlock.number v
    else if a == "--events" then
      eventsPort := RunBlock.number v
    else if a == "--record" then
      recordPath := v
    else if a == "--seconds" then
      seconds := RunBlock.number v
    else
      fail usage
  let seed ← Sys.readFile identityFile 64
  let account := Base58.decode voteAccount
  if seed.size != 32 || account.size != 32 || stateDir == "" then
    fail usage
  let me := Ed25519.publicKey seed
  let secret := Alpenglow.blsSecret seed me
  -- the node: the cluster's shred version, and the port it tells gossip validators are to send votes to
  let (nodeIp, nodePort) := RunBlock.parseAddr node
  let summary ← RunBlock.httpGet nodeIp nodePort "/summary.json"
  let version := RunBlock.number (RunBlock.jsonField summary "shredVersion" 0)
  if version == 0 then
    fail s!"no node answers at {node}: it is asked for the shred version"
  if RunBlock.jsonField summary "identity" 0 != Base58.encode me then
    IO.eprintln s!"leansol vote: the node at {node} is {RunBlock.jsonField summary "identity" 0}, not {Base58.encode me}: validators will not know this port as this identity's"
  let advertised := RunBlock.number (RunBlock.jsonField summary "votePort" 0)
  let listen := if port != 0 then port else if advertised != 0 then advertised else 8004
  if advertised == 0 then
    IO.eprintln s!"leansol vote: the node tells gossip no vote address: validators cannot send votes here until it runs with --vote-port {listen}"
  else if advertised != listen then
    IO.eprintln s!"leansol vote: the node tells gossip votes go to port {advertised}, but they are taken here on {listen}"
  -- the record of votes: put back, unless it is another identity's or damaged, when voting is not safe
  let record := if recordPath != "" then recordPath else s!"{stateDir}/vote-record{if shadow then "-shadow" else ""}.bin"
  let mut recalled := ByteArray.empty
  let (readable, recordBytes) ← Sys.readFileStrict record 0x4000000
  if !readable then
    -- (a record that is there but cannot be read is not an empty one: voting again on what it holds would be voting twice)
    fail s!"{record} is there but cannot be read: not voting without it"
  match recordOf me recordBytes with
  | none => fail s!"{record} is not a record of this identity's votes: not voting without one (move it away to start afresh)"
  | some r => recalled := r
  let cfg : Config := ⟨me, account, secret, (Bls12381.generator.scale secret).toBytes false, version, shadow, record, dirOf record⟩
  let sock ← Sys.udpSocket
  if Sys.isErr (← Sys.bind sock 0 listen.toUInt16) then
    fail s!"cannot take UDP port {listen}"
  Sys.setRecvBuffer sock 0x1000000
  let udp ← Udp.over sock 1 64 Xdp.Port.off true
  let events ← Udp.bind 0x7F000001 eventsPort.toUInt16 1
  if events.failed then
    fail s!"cannot take UDP port {eventsPort} on 127.0.0.1"
  IO.println s!"voting as {Base58.encode me} for {voteAccount}, BLS key {short cfg.bls}; votes taken on UDP port {listen}, the executor heard on 127.0.0.1:{eventsPort}; shred version {version}; record {record}{if recalled.size >= 8 then s!", from slot {Wire.u64 recalled 0}" else ", empty"}{if shadow then "; in shadow: nothing is sent" else ""}"

  let begun := (← IO.monoMsNow).toUInt64
  let mut started := false
  let mut early : Array Voter.Held := Array.emptyWithCapacity 64
  let mut side : Side := ⟨Voter.start ⟨0, ByteArray.empty⟩ slotMs 0, Pool.empty, Outbox.empty, Array.emptyWithCapacity 4, false, Array.emptyWithCapacity 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Array.emptyWithCapacity 256, Array.emptyWithCapacity 0, 0, ⟨0, Array.emptyWithCapacity 64⟩, 0⟩
  let mut links : Array Link := Array.emptyWithCapacity 1024
  let mut peers : Array Peer := Array.emptyWithCapacity 0
  let mut ids : Array ByteArray := Array.emptyWithCapacity 0
  let mut phase : UInt64 := 0
  let mut book : Array (ByteArray × UInt64) := Array.emptyWithCapacity 0
  let mut lastUpkeep : UInt64 := 0
  let mut lastDial : UInt64 := 0
  let mut lastBook : UInt64 := 0
  let mut lastSaid := begun
  let mut lastStatus := begun
  let mut handshakes : Bucket := ⟨200000, 0⟩
  -- the windows the executor is to lead, the votes their rewards had when last written, and when that was
  let mut windows : Array UInt64 := Array.emptyWithCapacity 4
  let mut rewardsWeight : UInt64 := 0
  let mut rewardsAt : UInt64 := 0
  let mut lastAgain : UInt64 := 0
  let mut readyTold : UInt64 := 0
  repeat
    let now := (← IO.monoMsNow).toUInt64
    if seconds != 0 && now - begun > 1000 * seconds then
      break
    -- ------------------------------------------------ what the executor reports
    for _ in [0:16] do
      let got ← events.recv
      let d := got.data
      if d.size == 0 then
        break
      let kind := Wire.u8 d 0
      let b : Voter.Block := ⟨Wire.u64 d 1, d.extract 9 41⟩
      if kind == 1 && d.size == 82 && Wire.u8 d 81 == 1 then
        -- a block executed and found valid
        let parent : Voter.Block := ⟨Wire.u64 d 41, d.extract 49 81⟩
        if started then
          side ← ({ side with st := side.st.block b parent now }).act cfg now
        else if early.size < 4096 then
          early := early.push ⟨b, parent⟩
      else if kind == 2 && d.size == 41 && !started then
        -- the first block known final: where the rules start, with the record put back
        let mut st := (Voter.start b slotMs now).recall recalled
        for x in early do
          if x.block.slot > b.slot then
            st := st.block x.block x.parent now
        early := Array.emptyWithCapacity 0
        -- (the guard holds every vote the record holds: what was cast before a restart is never contradicted)
        let mut cast : Array VoteGuard.Vote := Array.emptyWithCapacity 64
        for a in st.cast 0 do
          cast := cast.push ⟨a.kind, a.slot, a.id⟩
        side := { side with st := st, printed := b.slot, pool := side.pool.prune b.slot, finalTop := b.slot, finalAt := now, guard := ⟨st.since, cast⟩ }
        started := true
        IO.println s!"from the final block {short b.id} of slot {b.slot}"
        for k in [0:3] do
          let epoch := b.slot / slotsPerEpoch + k.toUInt64 - 1
          let f ← Sys.readFile s!"{stateDir}/replay/signers-{epoch}.bin" 0x1000000
          if f.size != 0 && f.size % 120 == 0 then
            side := { side with epochs := side.epochs.push (Epoch.read epoch f) }
        side ← side.act cfg now
      else if kind == 2 && d.size == 41 then
        -- a block proven final: it has a certificate that it is notarized too (one that it is final is that and more)
        side := { side.final b.slot now with notes := mark (chain side.notes side.st b side.printed) b.slot 0 ByteArray.empty 32 ByteArray.empty false }
        side ← ({ side with st := (side.st.certificate 9 b.slot b.id now).certificate 8 b.slot b.id now }).act cfg now
      else if kind == 4 && d.size == 9 && started then
        -- the executor will lead the window from this slot: its footers' reward certificates are kept written
        -- from the votes heard (below), until the window is over
        let first := Wire.u64 d 1
        let mut known := false
        for w in windows do
          if w == first then
            known := true
        if !known then
          windows := windows.push first
          IO.println s!"to lead from slot {first}: its reward certificates, of slots {first - rewardDelay} to {first - rewardDelay + 3}, are kept written"
      else if kind == 3 && d.size == 9 && started then
        let epoch := Wire.u64 d 1
        if (find side.epochs epoch).isNone && epoch + 1 >= side.st.root / slotsPerEpoch then
          let f ← Sys.readFile s!"{stateDir}/replay/signers-{epoch}.bin" 0x1000000
          if f.size != 0 && f.size % 120 == 0 then
            let e := Epoch.read epoch f
            let rank := e.own account me cfg.bls
            side := { side with epochs := side.epochs.push e }
            IO.println s!"epoch {epoch}: {e.members.size} validators, {e.signers.total} lamports staked; {if rank < e.members.size then s!"this one has rank {rank}" else "this one is not among them"}"
    if !started then
      continue
    -- ------------------------------------------------ the reward certificates of the windows to lead
    -- (STATE/replay/rewards.bin: for each slot rewarded, the length and the footer's bytes; rewritten when
    -- more votes for those slots have come, at most every 100 ms; a window is dropped once over)
    if windows.size != 0 && now - rewardsAt >= 100 then
      let mut kept : Array UInt64 := Array.emptyWithCapacity 4
      for w in windows do
        if w + 4 > side.st.root then
          kept := kept.push w
      windows := kept
      let mut weight : UInt64 := 0
      for w in windows do
        for k in [0:4] do
          weight := weight + side.pool.rewardWeight (w + k.toUInt64 - rewardDelay)
      if weight != rewardsWeight then
        let mut out := ByteArray.emptyWithCapacity 4096
        let mut said := ""
        for w in windows do
          for k in [0:4] do
            let slot := w + k.toUInt64 - rewardDelay
            match find side.epochs (slot / slotsPerEpoch) with
            | none => pure ()
            | some e =>
              let certs := side.pool.rewards e slot cfg.version
              out := Fast.push32 (Wire.putU64 out slot) certs.size.toUInt64 ++ certs
              said := said ++ s!" {slot}: {Alpenglow.namedTotal (Alpenglow.parse ((ByteArray.empty.push 0) ++ certs))}"
        let _ ← Sys.writeFileAtomic s!"{stateDir}/replay/rewards.bin" out
        rewardsWeight := weight
        rewardsAt := now
        IO.println s!"reward certificates written, votes named for slot{said}"
    side ← ({ side with st := side.st.tick now }).act cfg now
    -- ------------------------------------------------ nothing final for ten seconds: deadlines grow, and what was sent goes again
    if now - side.finalAt > 10000 then
      side := side.stalled cfg now
      IO.println s!"nothing final since slot {side.finalTop} for ten seconds: {side.again.size} messages to send again, 20 a second, and deadlines grow"
    if side.again.size != 0 && now - lastAgain >= 1000 then
      lastAgain := now
      side := side.resend
    -- ------------------------------------------------ the window ready to be built on, for the executor to lead (STATE/replay/ready.bin)
    if side.st.highest > readyTold && side.st.highest % 4 == 0 then
      let ready := (side.st.about side.st.highest).ready
      let mut best : Option Voter.Block := none
      for p in ready do
        best := match best with
          | none => some p
          | some b => if p.slot < b.slot || (p.slot == b.slot && lessBytes p.id b.id) then some p else some b
      match best with
      | none => pure ()
      | some p =>
        if ← Sys.writeFileAtomic s!"{stateDir}/replay/ready.bin" ((Wire.putU64 (Wire.putU64 (ByteArray.emptyWithCapacity 48) side.st.highest) p.slot) ++ p.id) then
          readyTold := side.st.highest
    -- ------------------------------------------------ whom to speak to
    let into := side.st.root % slotsPerEpoch
    let key := ((side.st.root / slotsPerEpoch) * 4 + (if into < 8 then 1 else 0) + (if into >= slotsPerEpoch - 30000 then 2 else 0)) * 64 + side.epochs.size.toUInt64
    if now - lastBook > 10000 then
      book ← listing nodeIp nodePort version
      peers := addressed peers book
      lastBook := now
    if key != phase then
      phase := key
      ids := VoteService.peers side.epochs side.st.root
      side := { side with sending := sending shadow ids me }
      -- the connections this side opened stay with their peers; those of validators no longer among them
      -- end, and so do this side's own if it is no longer one of them
      let ls := links
      let mut fresh : Array Peer := Array.emptyWithCapacity ids.size
      for x in ids do
        let mut link := 0x10000
        for h : k in [0:ls.size] do
          if ls[k].out && !ls[k].conn.closed && ls[k].node == x then
            link := k
        fresh := fresh.push ⟨x, 0, link, 0, "", 0⟩
      peers := addressed fresh book
      for h : k in [0:ls.size] do
        let l := ls[k]
        if !l.conn.closed && l.node.size == 32 && (!(among ids l.node) || (l.out && !side.sending)) then
          links := put links k (← shut udp l 3 "NOT_ADMITTED")
      let mut known : UInt64 := 0
      for x in peers do
        if x.addr != 0 then
          known := known + 1
      IO.println s!"{peers.size} validators to exchange votes with, {known} with a known vote address; this one {if side.sending then "sends to them" else if shadow then "would send to them (shadow)" else "is not among them: it sends nothing"}"
    -- ------------------------------------------------ datagrams from other validators
    for _ in [0:256] do
      let got ← udp.recv
      let d := got.data
      if d.size < 20 then
        break
      let long := Wire.u8 d 0 &&& 0x80 != 0
      let mut k := route links d
      if k >= links.size && long then
        -- (a client's first packets are addressed by an id it chose: they are known by where they come from)
        for h : j in [0:links.size] do
          let l := links[j]
          if !l.out && !l.conn.closed && !l.conn.established && l.ip == got.ip && l.port == got.port then
            k := j
      -- a new connection, unless too many begin at once (each handshake takes milliseconds of work)
      let j := if k >= links.size then place links else 0x10000
      if j < 0x10000 then
        let fresh ← IO.getRandomBytes 70
        match Quic.accept d (fresh.extract 0 32) (fresh.extract 32 64) (idAt j (fresh.extract 64 70)) seed me "alpenglow-v1" with
        | none => pure ()
        | some c =>
          let (begins, room) := handshakes.take 200 200 now
          handshakes := begins
          if room then
            links := put links j ⟨c, got.ip, got.port, ByteArray.empty, false, now, now, now, ⟨0, now⟩, 0⟩
            k := j
      if h : k < links.size then
        let l := links[k]
        let (c0, answers) := l.conn.receive d
        send udp l answers
        let mut lk : Link := { l with conn := c0, heard := now }
        if c0.established && !l.out && l.node.size == 0 then
          -- who has connected: one of the validators, with no more than one other connection
          let who := c0.tls.peer
          let mut theirs : UInt64 := 0
          for x in links do
            if !x.out && !x.conn.closed && x.node == who then
              theirs := theirs + 1
          if who == me || !(among ids who) then
            lk ← shut udp lk 3 "NOT_ADMITTED"
          else if theirs >= 2 then
            lk ← shut udp lk 5 "TOO_MANY_CONNECTIONS"
          else
            lk := { lk with node := who }
        if c0.established && l.out && c0.tls.peer != l.node then
          lk ← shut udp lk 2 "INVALID_IDENTITY"
        if l.out && c0.received.size != 0 then
          -- (a connection this side opened only sends)
          lk ← shut udp lk 6 "FLOODING"
        else if !l.out && lk.node.size == 32 then
          for message in c0.received do
            let (budget, ok) := lk.budget.take perSecond 100 now
            lk := { lk with budget := budget }
            if ok && (now >= lk.banned || Wire.u8 message 1 <= 6) then
              let r ← side.message cfg lk.node message now
              side := r.1
              if r.2 then
                lk := { lk with banned := now + 10000 }
        lk := { lk with conn := { lk.conn with received := Array.emptyWithCapacity 0 } }
        links := put links k lk
    -- ------------------------------------------------ what goes out
    let (outbox, due) := side.outbox.due now
    side := { side with outbox := outbox }
    if due.size != 0 then
      let ls := links
      for h : k in [0:ls.size] do
        let l := ls[k]
        if l.out && l.conn.established && !l.conn.closed then
          let mut c := l.conn
          for m in due do
            let (after, packet) := c.datagram m
            c := after
            udp.send l.ip l.port packet
          links := put links k { l with conn := c, sent := now }
    -- ------------------------------------------------ upkeep, every 20 ms
    if now - lastUpkeep >= 20 then
      lastUpkeep := now
      let ls := links
      for h : k in [0:ls.size] do
        let l := ls[k]
        if !l.conn.closed then
          let c := l.conn
          if (!c.established && now - l.opened > 2000) || (c.established && now - l.heard > 6000) then
            -- no handshake within 2 seconds, or nothing heard for longer than validators wait (5)
            links := put links k { l with conn := { c with closed := true, error := if c.established then "nothing heard for 6 seconds" else "no handshake within 2 seconds" } }
          else if l.out && !c.established && now - l.sent > max 300 (l.sent - l.opened) then
            -- (sent again after 300 ms, then each time after twice as long)
            let (after, packets) := c.again
            send udp l packets
            links := put links k { l with conn := after, sent := now }
          else if l.out && c.established && now - l.sent >= 2000 then
            let (after, packet) := c.ping
            udp.send l.ip l.port packet
            links := put links k { l with conn := after, sent := now }
          else
            let (after, packets) := c.tick
            send udp l packets
            links := put links k { l with conn := after }
    -- ------------------------------------------------ a connection to every peer, opened again about a second after it closes
    if side.sending && now - lastDial >= 250 then
      lastDial := now
      let ps := peers
      for h : j in [0:ps.size] do
        let mut x := ps[j]
        let mut live := false
        let mut failed := false
        if h2 : x.link < links.size then
          let l := links[x.link]
          if l.out && l.node == x.node then
            live := !l.conn.closed
            failed := l.conn.closed && !l.conn.established
            if l.conn.closed && l.conn.error != x.said then
              -- (why it closed is said once, until the reason changes)
              IO.println s!"to {short l.node} at {Ip.toString l.ip}:{l.port}: {l.conn.error}"
              x := { x with said := l.conn.error }
            else if live && packAddr l.ip l.port != x.addr then
              links := put links x.link (← shut udp l 1 "PEER_MOVED")
        if !live && x.node != me && x.addr != 0 && now - x.dialed >= min (60000 : UInt64) ((1000 : UInt64) <<< min x.fails 6) && place links < 0x10000 then
          let fresh ← IO.getRandomBytes 78
          let n := place links
          let ip := addrIp x.addr
          let p := addrPort x.addr
          let (c, hello) := Quic.connect (fresh.extract 0 32) (fresh.extract 32 64) (idAt n (fresh.extract 64 70)) (fresh.extract 70 78) seed me s!"{Ip.toString ip}.{p}.sol" "alpenglow-v1"
          udp.send ip p hello
          links := put links n ⟨c, ip, p, x.node, true, now, now, now, ⟨0, now⟩, 0⟩
          x := { x with link := n, dialed := now, fails := if failed then x.fails + 1 else 0 }
        if h3 : j < peers.size then
          peers := peers.set j x
    -- (what was queued to send this round goes now)
    udp.flush
    -- ------------------------------------------------ a word now and then, and every ten seconds STATE/vote.json for the node's summary
    if now - lastStatus >= 10000 then
      lastStatus := now
      let mut outward : UInt64 := 0
      let mut inward : UInt64 := 0
      for l in links do
        if !l.conn.closed && l.conn.established then
          if l.out then
            outward := outward + 1
          else if l.node.size == 32 then
            inward := inward + 1
      let _ ← Sys.writeFileAtomic s!"{stateDir}/vote.json" (s!"\{\"root\": {side.st.root}, \"sending\": {side.sending}, \"shadow\": {shadow}, \"peers\": {peers.size}, \"connected\": {outward}, \"inward\": {inward}, \"cast\": {side.cast}, \"heard\": {side.heard}, \"agreed\": {side.agreed}, \"other\": {side.other}, \"skipped\": {side.missed}, \"forMs\": {now - begun}}".toUTF8)
      if now - lastSaid >= 60000 then
        lastSaid := now
        IO.println s!"root {side.st.root}: connected to {outward} of {peers.size} validators, {inward} connected here; votes: {side.cast} cast, {side.heard} heard; certificates: {side.made} made here, {side.received} received, {side.bad} did not hold; {side.outbox.dropped} messages over the budget, not sent; {side.refused} refused by the guard; of the slots logged, final the block voted for {side.agreed}, another {side.other}, one voted to be skipped {side.missed}"

end RunVote
