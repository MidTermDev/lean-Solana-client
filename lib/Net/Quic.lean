import Net.Tls
import Crypto.Aes

/-!
# QUIC, as far as validators speak it to each other

Validators exchange their consensus votes as QUIC datagrams (RFC 9000, 9001,
9221): unreliable messages inside a connection whose two ends have proven
who they are by a TLS 1.3 handshake, each with its identity key. This file
is such a connection, without streams, which validators do not use here.

A UDP datagram holds one or more packets. A packet belongs to one of three
levels, each with its own keys and its own numbering: initial (keys anyone
can derive from the connection id; it carries the first two handshake
messages), handshake (keys from the secret just agreed; the rest of the
handshake), and application (everything after). A packet's payload is
sealed (AES-128-GCM) under a key, with the packet's number making each
sealing different; and the number itself and a few bits of the first byte
are masked with a second key and a sample of the sealed bytes. The payload
is frames: handshake bytes, acknowledgements, datagrams, and housekeeping.

A connection here is a value: a datagram goes in, the connection and the
datagrams to send in answer come out. Sockets and clocks are the caller's.
-/

namespace Quic

-- ------------------------------------------------------ numbers of variable length

/-- A number in 1, 2, 4 or 8 bytes: the first two bits say which. -/
def putVar (b : ByteArray) (v : UInt64) : ByteArray := Id.run do
  let width := if v < 64 then 1 else if v < 16384 then 2 else if v < 1073741824 then 4 else 8
  let tag : UInt64 := if width == 1 then 0 else if width == 2 then 0x40 else if width == 4 then 0x80 else 0xc0
  let mut out := b
  for i in [0:width] do
    let byte := (v >>> (8 * (width - 1 - i).toUInt64)) &&& 0xff
    out := out.push (if i == 0 then byte ||| tag else byte).toUInt8
  return out

/-- The number at `o` and where what follows it starts: past the end of `b` if it is cut short. -/
def varAt (b : ByteArray) (o : Nat) : UInt64 × Nat := Id.run do
  if h : o < b.size then
    let width := 1 <<< (b[o] >>> 6).toNat
    if h : width ≤ b.size - o then
      let mut v := (b[o] &&& 0x3f).toUInt64
      for h : i in [1:width] do
        have : i < width := h.upper
        v := (v <<< 8) ||| (b[o + i]'(by omega)).toUInt64
      return (v, o + width)
  return (0, b.size + 1)

/-- The byte at `i`, or zero past the end. -/
def byteAt (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0

/-- `b` with the byte at `i` (if there is one) xored with `x`. -/
def xorAt (b : ByteArray) (i : Nat) (x : UInt8) : ByteArray := if h : i < b.size then b.set i (b[i] ^^^ x) h else b

/-- Where the `n` bytes from `o` end: past the end of `b` if they are not all there. -/
def endOf (b : ByteArray) (o : Nat) (n : UInt64) : Nat :=
  if o > b.size || n > (b.size - o).toUInt64 then b.size + 1 else o + n.toNat

-- ------------------------------------------------------------------- keys and packets

/-- What protects one direction at one level: the cipher's round keys, the base of its nonces, and the round keys that mask headers. -/
structure Keys where
  key : ByteArray
  iv : ByteArray
  header : ByteArray
  deriving Inhabited

def noKeys : Keys := ⟨ByteArray.empty, ByteArray.empty, ByteArray.empty⟩

def keysOf (secret : ByteArray) : Keys :=
  ⟨Aes.roundKeys (Hkdf.expandLabel secret "quic key" ByteArray.empty 16), Hkdf.expandLabel secret "quic iv" ByteArray.empty 12,
    Aes.roundKeys (Hkdf.expandLabel secret "quic hp" ByteArray.empty 16)⟩

/-- The keys of the initial level, which only keep out who has not seen the first packet: from the
connection id the client first addressed the server by. -/
def initialKeys (id : ByteArray) (server : Bool) : Keys :=
  keysOf (Hkdf.expandLabel (Hkdf.extract (Hex.decode "38762cf7f55934b34d179ae6a4c80cadccbb7f0a") id)
    (if server then "server in" else "client in") ByteArray.empty 32)

def nonce (iv : ByteArray) (number : UInt64) : ByteArray := Id.run do
  if iv.size < 12 then
    return iv
  let mut n := iv
  for i in [0:8] do
    n := xorAt n (4 + i) (number >>> (56 - 8 * i).toUInt64).toUInt8
  return n

def be32 (b : ByteArray) (v : UInt64) : ByteArray :=
  (((b.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8

/-- The header of a packet of the initial (0) or handshake (1) level: the form, version 1, both
connection ids, (initial) a token the server may have asked to see again, the length of what follows,
and the packet's number in four bytes. -/
def longHeader (level : Nat) (to from_ token : ByteArray) (number : UInt64) (payload : Nat) : ByteArray :=
  let b := be32 (ByteArray.empty.push (if level == 0 then 0xc3 else 0xe3)) 1
  let ids := ((b.push to.size.toUInt8) ++ to).push from_.size.toUInt8 ++ from_
  be32 (putVar (if level == 0 then putVar ids token.size.toUInt64 ++ token else ids) (payload + 20).toUInt64) number

/-- The header of an application packet: the form, which generation of keys seals it (`turn`), the id, the number. -/
def shortHeader (to : ByteArray) (number : UInt64) (turn : Bool) : ByteArray :=
  be32 ((ByteArray.empty.push (if turn then 0x47 else 0x43)) ++ to) number

/-- The keys that follow these when either side renews them: from the secret that follows `secret`;
the key that masks headers stays. Returns that secret too. -/
def renewed (secret : ByteArray) (old : Keys) : Keys × ByteArray :=
  let next := Hkdf.expandLabel secret "quic ku" ByteArray.empty 32
  (⟨Aes.roundKeys (Hkdf.expandLabel next "quic key" ByteArray.empty 16), Hkdf.expandLabel next "quic iv" ByteArray.empty 12, old.header⟩, next)

/-- A packet: the header (ending in the four bytes of the number), the payload sealed with the header
vouched for, and then the number and the low bits of the first byte masked. -/
def protect (k : Keys) (header : ByteArray) (number : UInt64) (payload : ByteArray) : ByteArray := Id.run do
  let mut packet := header ++ Aes.shut k.key (nonce k.iv number) header payload
  let mask := Aes.encrypt k.header packet header.size
  -- (never otherwise: a header ends in the number, and a mask is a block of the cipher)
  if h : 4 ≤ header.size ∧ 5 ≤ mask.size then
    let numberAt := header.size - 4
    packet := xorAt packet 0 (mask[0]'(by omega) &&& (if header[0]'(by omega) &&& 0x80 != 0 then 0x0f else 0x1f))
    for h : i in [0:4] do
      have : i < 4 := h.upper
      packet := xorAt packet (numberAt + i) (mask[1 + i]'(by omega))
  return packet

/-- A packet taken out of a datagram. `level` is 3 for a packet that cannot be read (no keys for it,
or it does not open); `next` is where the following packet starts. -/
structure Packet where
  level : Nat
  number : UInt64
  payload : ByteArray
  next : Nat
  /-- (initial and handshake packets) the sender's connection id -/
  source : ByteArray
  /-- (application packets) it is sealed with the keys that follow those in use -/
  turned : Bool

/-- The packet at `o` in datagram `d`. `ownId` is the size of the connection id the other side addresses
this one by; `keys` and `expected` (one more than the highest number received) are per level, with a
fourth set of keys: those that follow the application's, should the sender have renewed them (it says
so in a bit of the header, which is `turn` for the keys in use). -/
def packetAt (d : ByteArray) (o ownId : Nat) (keys : Vector Keys 4) (expected : Vector UInt64 3) (turn : Bool) : Packet := Id.run do
  let unread : Packet := ⟨3, 0, ByteArray.empty, d.size, ByteArray.empty, false⟩
  if o >= d.size then
    return unread
  let first := byteAt d o
  let long := first &&& 0x80 != 0
  let mut level := 2
  let mut numberAt := o + 1 + ownId
  let mut stop := d.size
  let mut source := ByteArray.empty
  if long then
    if o + 7 > d.size then
      return unread
    let toSize := (byteAt d (o + 5)).toNat
    if o + 7 + toSize > d.size then
      return unread
    let fromSize := (byteAt d (o + 6 + toSize)).toNat
    let mut p := o + 7 + toSize + fromSize
    source := d.extract (o + 7 + toSize) p
    let kind := (first >>> 4) &&& 3
    if kind == 0 then
      let (token, after) := varAt d p
      p := endOf d after token
    let (length, after) := varAt d p
    let last := endOf d after length
    if last > d.size || kind == 3 then
      return unread
    numberAt := after
    stop := last
    level := if kind == 0 then 0 else if kind == 2 then 1 else 3
  if h : level < 3 then
    have : level < 4 := Nat.lt_succ_of_lt h
    -- (the number and the sample the mask is drawn from take 20 bytes)
    if keys[level].key.size == 0 || stop < 20 || numberAt > stop - 20 then
      return { unread with next := stop }
    let mask := Aes.encrypt keys[level].header d (numberAt + 4)
    if mask.size < 5 then
      return { unread with next := stop }
    let opened := first ^^^ (byteAt mask 0 &&& (if long then 0x0f else 0x1f))
    let turned := level == 2 && (opened &&& 4 != 0) != turn
    let k := if turned then keys[3]'(by decide) else keys[level]
    if k.key.size == 0 then
      return { unread with next := stop }
    let width := (opened &&& 3).toNat + 1
    let mut header := (ByteArray.empty.push opened) ++ d.extract (o + 1) numberAt
    let mut short : UInt64 := 0
    for i in [0:width] do
      let byte := byteAt d (numberAt + i) ^^^ byteAt mask (1 + i)
      header := header.push byte
      short := (short <<< 8) ||| byte.toUInt64
    -- the full number is the one nearest the next expected whose low bytes are those sent
    let window : UInt64 := 1 <<< (8 * width).toUInt64
    let want := expected[level]
    let near := (want &&& ~~~(window - 1)) ||| short
    let number := if near + window / 2 <= want then near + window
      else if near > want + window / 2 && near >= window then near - window else near
    match Aes.unshut k.key (nonce k.iv number) header (d.extract (numberAt + width) stop) with
    | none => return { unread with next := stop }
    | some payload => return ⟨level, number, payload, stop, source, turned⟩
  else
    return { unread with next := stop }

-- ------------------------------------------------------------------- what has arrived

/-- The numbers received, as ranges (highest, lowest), the highest range first, with `number` added. -/
def noted (seen : Array UInt64) (number : UInt64) : Array UInt64 := Id.run do
  if h : seen.size = 0 then
    return #[number, number]
  else
    have : 0 < seen.size := Nat.pos_of_ne_zero h
    if number == seen[0] + 1 then
      return seen.set 0 number
    if number > seen[0] then
      -- a gap: a new first range (and only so many are remembered)
      let mut out : Array UInt64 := #[number, number]
      for h : i in [0:min seen.size 30] do
        have : i < seen.size := Nat.lt_of_lt_of_le h.upper (Nat.min_le_left _ _)
        out := out.push seen[i]
      return out
    -- an old number: joined to the range it touches, or dropped (it is acknowledged late or not at all)
    let mut out : Vector UInt64 seen.size := ⟨seen, rfl⟩
    for h : r in [0:seen.size / 2] do
      have : 2 * r + 1 < seen.size := by have : r < seen.size / 2 := h.upper; omega
      if number + 1 == seen[2 * r + 1] then
        out := out.set (2 * r + 1) number
    return out.toArray

def hasSeen (seen : Array UInt64) (number : UInt64) : Bool := Id.run do
  for h : r in [0:seen.size / 2] do
    have : 2 * r + 1 < seen.size := by have : r < seen.size / 2 := h.upper; omega
    if number <= seen[2 * r]'(by omega) && number >= seen[2 * r + 1] then
      return true
  return false

/-- The frame that acknowledges those numbers (nothing if there are none). -/
def acknowledgement (seen : Array UInt64) : ByteArray := Id.run do
  if h : seen.size < 2 then
    return ByteArray.empty
  else
    let mut b := putVar (putVar (putVar (putVar (ByteArray.empty.push 2) (seen[0]'(by omega))) 0) (seen.size / 2 - 1).toUInt64)
      (seen[0]'(by omega) - seen[1]'(by omega))
    for h : r in [1:seen.size / 2] do
      have : 2 * r + 1 < seen.size := by have : r < seen.size / 2 := h.upper; omega
      b := putVar (putVar b (seen[2 * r - 1]'(by omega) - seen[2 * r]'(by omega) - 2)) (seen[2 * r]'(by omega) - seen[2 * r + 1])
    return b

/-- One level of a connection. -/
structure Space where
  send : Keys
  recv : Keys
  /-- the number of the next packet sent, and one more than the highest received -/
  next : UInt64
  expected : UInt64
  seen : Array UInt64
  /-- something arrived that wants acknowledging -/
  owed : Bool
  /-- the handshake's bytes received at this level, in order; how many of them TLS has had; and pieces
  that came ahead of their turn (eight bytes of offset, then the bytes) -/
  inbound : ByteArray
  taken : Nat
  ahead : Array ByteArray
  /-- the handshake's bytes this side sends at this level, and how many of them have gone out -/
  outbound : ByteArray
  gone : Nat
  deriving Inhabited

def newSpace : Space :=
  ⟨noKeys, noKeys, 0, 0, Array.emptyWithCapacity 8, false, ByteArray.empty, 0, Array.emptyWithCapacity 2, ByteArray.empty, 0⟩

/-- Handshake bytes arriving at `offset`: appended if they are next (and any waiting pieces after them), kept if early. -/
def Space.arrived (s : Space) (offset : Nat) (data : ByteArray) : Space := Id.run do
  let mut inbound := s.inbound
  let mut ahead := s.ahead
  if offset > inbound.size then
    ahead := ahead.push (Fast.push64 ByteArray.empty offset.toUInt64 ++ data)
  else if offset + data.size > inbound.size then
    inbound := inbound ++ data.extract (inbound.size - offset) data.size
  for _ in [0:ahead.size] do
    for piece in ahead do
      let at_ := (Fast.le64 piece 0).toNat
      if at_ <= inbound.size && at_ + piece.size - 8 > inbound.size then
        inbound := inbound ++ piece.extract (8 + inbound.size - at_) piece.size
  return { s with inbound := inbound, ahead := ahead }

-- ------------------------------------------------------------------- a connection

/-- A parameter of the transport, as each side tells the other in its first handshake message. -/
def parameter (id : UInt64) (value : ByteArray) : ByteArray := putVar (putVar ByteArray.empty id) value.size.toUInt64 ++ value

/-- This side's parameters: idle for 30 seconds at most, datagrams of any size taken, no streams. A
server also repeats the id the client first addressed it by (`first`; empty for a client). -/
def parameters (ownId first : ByteArray) : ByteArray :=
  (if first.size == 0 then ByteArray.empty else parameter 0x00 first)
    ++ parameter 0x01 (putVar ByteArray.empty 30000) ++ parameter 0x03 (putVar ByteArray.empty 1452)
    ++ parameter 0x04 (putVar ByteArray.empty 1048576) ++ parameter 0x0f ownId ++ parameter 0x20 (putVar ByteArray.empty 65535)

/-- This side's parameters as a server taking a transaction on each stream the client opens (Solana's
TPU): idle for 30 seconds at most, 4,096 bytes a stream, 128 streams at a time, 8 MiB in all (both raised
as streams are taken), no datagrams, and no moving to another address. -/
def streamParameters (ownId first : ByteArray) : ByteArray :=
  parameter 0x00 first ++ parameter 0x01 (putVar ByteArray.empty 30000) ++ parameter 0x03 (putVar ByteArray.empty 1452)
    ++ parameter 0x04 (putVar ByteArray.empty 8388608) ++ parameter 0x07 (putVar ByteArray.empty 4096)
    ++ parameter 0x09 (putVar ByteArray.empty 128) ++ parameter 0x0c ByteArray.empty ++ parameter 0x0f ownId

/-- A stream being received: its id, its bytes so far, the stretches of them that have come (start and
end, in order, apart), and its length once its end has come (`unknownEnd` till then). -/
structure Inbound where
  id : UInt64
  bytes : ByteArray
  ranges : Array UInt64
  final : UInt64
  deriving Inhabited

def unknownEnd : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- The longest stream taken: a transaction. -/
def streamMost : UInt64 := 4096

/-- `ranges` (as in `Inbound`) with `[a, b)` added. -/
def withRange (ranges : Array UInt64) (a b : UInt64) : Array UInt64 := Id.run do
  let mut lo := a
  let mut hi := b
  let mut out : Array UInt64 := Array.emptyWithCapacity (ranges.size + 2)
  let mut placed := false
  for k in [0:ranges.size / 2] do
    let s := if h : 2 * k < ranges.size then ranges[2 * k] else 0
    let e := if h : 2 * k + 1 < ranges.size then ranges[2 * k + 1] else 0
    if e < lo then
      out := (out.push s).push e
    else if s > hi then
      if !placed then
        out := (out.push lo).push hi
        placed := true
      out := (out.push s).push e
    else
      lo := min lo s
      hi := max hi e
  if !placed then
    out := (out.push lo).push hi
  return out

/-- One end of a connection. -/
structure Conn where
  server : Bool
  spaces : Vector Space 3
  /-- the connection ids: the one the other side is addressed by, and this side's own -/
  theirs : ByteArray
  ours : ByteArray
  tls : Tls.Session
  /-- this side's identity key: its seed and its public half -/
  seed : ByteArray
  identity : ByteArray
  /-- the handshake is complete and both sides know it; (server) the client is still to be told so -/
  established : Bool
  toConfirm : Bool
  closed : Bool
  /-- (when closed from this side) the other side is still to be told -/
  farewell : Bool
  error : String
  /-- datagrams received and not yet collected -/
  received : Array ByteArray
  /-- an answer owed to a probe of the path -/
  probe : ByteArray
  /-- packets of datagrams received since the last acknowledgement (they are acknowledged ten at a
  time, or when `tick` is called), and whether something else arrived that is acknowledged at once -/
  waiting : UInt64
  urgent : Bool
  /-- the application's keys are renewed now and then, by either side, the other following: which
  generation is in use for sending and which for receiving (as the bit in the header says it), the
  secrets of those (for sending, for receiving), and the next generation's keys for receiving -/
  turn : Bool
  heard : Bool
  secrets : Array ByteArray
  following : Keys
  /-- the sequence number of the id the other side is addressed by, and those of its ids to give up -/
  theirNumber : UInt64
  retire : Array UInt64
  /-- (client) what a server that first wants the client's address proven sent to be shown again -/
  token : ByteArray
  /-- (a server taking a transaction on each stream) whether streams are taken; those being received;
  those that came whole and have not been collected; how many have ended (whole or given up), and the ids
  of the last of them; the streams and bytes the other side may send, as granted so far; the bytes taken -/
  streams : Bool
  inbound : Array Inbound
  whole : Array ByteArray
  ended : UInt64
  endedIds : Array UInt64
  streamLimit : UInt64
  dataLimit : UInt64
  dataTaken : UInt64
  deriving Inhabited

def Conn.close (c : Conn) (why : String) : Conn :=
  if c.closed then c else { c with closed := true, farewell := true, error := why }

/-- A packet of `level` with these frames (must not be empty), numbered next. -/
def Conn.packet (c : Conn) (level : Nat) (frames : ByteArray) : Conn × ByteArray :=
  if h : level > 2 then (c, ByteArray.empty)
  else
    have : level < 3 := by omega
    let s := c.spaces[level]
    -- (enough bytes after the number for the header's mask to be drawn from)
    let payload := if frames.size < 4 then Fast.pushZeros frames (4 - frames.size) else frames
    let header := if level == 2 then shortHeader c.theirs s.next c.turn else longHeader level c.theirs c.ours c.token s.next payload.size
    ({ c with spaces := c.spaces.set level { s with next := s.next + 1 } }, protect s.send header s.next payload)

/-- The handshake bytes of `level` from `from_` on, as a frame. -/
def cryptoFrame (bytes : ByteArray) (from_ : Nat) : ByteArray :=
  putVar (putVar (ByteArray.empty.push 6) from_.toUInt64) (bytes.size - from_).toUInt64 ++ bytes.extract from_ bytes.size

/-- The first datagram a client sends: its hello in an initial packet, filled up to 1,200 bytes as the
first packets of a connection must be. -/
def Conn.opening (c : Conn) : Conn × ByteArray :=
  let hello := cryptoFrame c.spaces[0].outbound 0
  let header := longHeader 0 c.theirs c.ours c.token 0 0
  let (d, packet) := c.packet 0 (Fast.pushZeros hello (if header.size + 16 + hello.size < 1200 then 1200 - header.size - 16 - hello.size else 0))
  ({ d with spaces := d.spaces.set 0 { d.spaces[0] with gone := d.spaces[0].outbound.size } }, packet)

/-- A client's end of a new connection, and its first datagram. `random` and `secret` are 32 fresh
bytes each, `ownId` and `theirId` 8 fresh bytes each; `name` is the server's name and `protocol` what
is to be spoken over the connection. -/
def connect (random secret ownId theirId seed identity : ByteArray) (name protocol : String) : Conn × ByteArray :=
  let (tls, hello) := Tls.hello random secret name protocol (parameters ownId ByteArray.empty)
  let first := { newSpace with send := initialKeys theirId false, recv := initialKeys theirId true, outbound := hello }
  let c : Conn := ⟨false, #v[first, newSpace, newSpace], theirId, ownId, tls, seed, identity, false, false, false, false, "", Array.emptyWithCapacity 8, ByteArray.empty,
    0, false, false, false, Array.emptyWithCapacity 2, noKeys, 0, Array.emptyWithCapacity 2, ByteArray.empty,
    false, Array.emptyWithCapacity 0, Array.emptyWithCapacity 0, 0, Array.emptyWithCapacity 0, 0, 0, 0⟩
  c.opening

/-- `accept`, and with `streams` a server that takes a transaction on each stream the client opens
(`streamParameters`) and gathers them in `whole`. -/
def acceptWith (d random secret ownId seed identity : ByteArray) (protocol : String) (streams : Bool) : Option Conn :=
  if h : d.size < 1200 then none
  else if d[0] &&& 0xf0 != 0xc0 || d[5].toNat < 8 || 7 + d[5].toNat > d.size then none
  else
    let first := d.extract 6 (6 + d[5].toNat)
    let space := { newSpace with send := initialKeys first true, recv := initialKeys first false }
    some ⟨true, #v[space, newSpace, newSpace], ByteArray.empty, ownId,
      Tls.session true random secret protocol (if streams then streamParameters ownId first else parameters ownId first),
      seed, identity, false, false, false, false, "", Array.emptyWithCapacity 8, ByteArray.empty,
      0, false, false, false, Array.emptyWithCapacity 2, noKeys, 0, Array.emptyWithCapacity 2, ByteArray.empty,
      streams, Array.emptyWithCapacity 8, Array.emptyWithCapacity 8, 0, Array.emptyWithCapacity 64,
      if streams then 128 else 0, if streams then 8388608 else 0, 0⟩

/-- A server's end of a connection a client is opening with the datagram `d`, which is then to be
given to `receive`; none if `d` does not begin with a client's first packet. `random` and `secret` are
32 fresh bytes each, `ownId` 8. -/
def accept (d random secret ownId seed identity : ByteArray) (protocol : String) : Option Conn :=
  acceptWith d random secret ownId seed identity protocol false

/-- Notes that a stream has ended (come whole, or been given up by its sender). -/
def Conn.streamEnded (c : Conn) (id : UInt64) : Conn :=
  let ids : Array UInt64 := if c.endedIds.size >= 256 then Array.emptyWithCapacity 64 else c.endedIds
  { c with ended := c.ended + 1, endedIds := ids.push id }

/-- Bytes of a stream the other side opened (`fin`: they end it). A stream of the other side's that
takes them, and is not past what was granted, is gathered until every byte up to its end has come; then
it is a transaction, collected in `whole`. One that would be longer than a transaction, or ends empty,
closes the connection. -/
def Conn.stream (c0 : Conn) (id offset : UInt64) (bytes : ByteArray) (fin : Bool) : Conn := Id.run do
  let c := c0
  if id % 4 != 2 || id / 4 >= c.streamLimit then
    return c.close s!"a stream it may not open ({id})"
  if offset > streamMost || bytes.size.toUInt64 > streamMost - offset then
    return c.close "invalid_stream: longer than a transaction"
  for e in c.endedIds do
    if e == id then
      return c
  let mut at_ := c.inbound.size
  for hk : k in [0:c.inbound.size] do
    if c.inbound[k].id == id then
      at_ := k
  let s0 : Inbound := if h : at_ < c.inbound.size then c.inbound[at_] else ⟨id, ByteArray.empty, Array.emptyWithCapacity 4, unknownEnd⟩
  let stop := offset.toNat + bytes.size
  let room := if s0.bytes.size < stop then Fast.pushZeros s0.bytes (stop - s0.bytes.size) else s0.bytes
  let filled := bytes.copySlice 0 room offset.toNat bytes.size
  let ranges := if bytes.size == 0 then s0.ranges else withRange s0.ranges offset stop.toUInt64
  let s : Inbound := ⟨id, filled, ranges, if fin then stop.toUInt64 else s0.final⟩
  let taken := c.dataTaken + bytes.size.toUInt64
  -- whole: one stretch, from the start to the end
  let first := if h : 0 < s.ranges.size then s.ranges[0] else 1
  let last := if h : 1 < s.ranges.size then s.ranges[1] else 0
  let done := s.final != unknownEnd && (s.final == 0 || (s.ranges.size == 2 && first == 0 && last == s.final))
  if done then
    let mut rest : Array Inbound := Array.emptyWithCapacity c.inbound.size
    for hk : k in [0:c.inbound.size] do
      if k != at_ then
        rest := rest.push c.inbound[k]
    if s.final == 0 then
      return c.close "invalid_stream: empty"
    return { c.streamEnded id with inbound := rest, whole := c.whole.push (s.bytes.extract 0 s.final.toNat), dataTaken := taken }
  return { c with inbound := if h : at_ < c.inbound.size then c.inbound.set at_ s h else c.inbound.push s, dataTaken := taken }

/-- Takes the frames of a packet that arrived at `level`. -/
def Conn.frames (c0 : Conn) (level : Nat) (h : level < 3) (payload : ByteArray) : Conn := Id.run do
  let mut c := c0
  let mut o := 0
  let mut wantsAnswer := false
  let mut atOnce := false
  while o < payload.size && !c.closed do
    let kind := byteAt payload o
    o := o + 1
    if kind == 0 then
      continue
    if kind == 2 || kind == 3 then
      -- an acknowledgement: the highest number, a delay, how many further ranges, the first range, the ranges
      let (_, a) := varAt payload o
      let (_, b) := varAt payload a
      let (ranges, d) := varAt payload b
      let (_, e) := varAt payload d
      o := e
      for _ in [0:(if ranges > 1000 then 1000 else ranges.toNat) * 2 + (if kind == 3 then 3 else 0)] do
        let (_, after) := varAt payload o
        o := after
      continue
    if kind == 0x1c || kind == 0x1d then
      -- the other side closes: an error code, (the frame at fault,) a reason
      let (code, a) := varAt payload o
      let (_, b) := if kind == 0x1c then varAt payload a else (0, a)
      let (size, d) := varAt payload b
      let last := min (endOf payload d size) payload.size
      let mut reason := ByteArray.emptyWithCapacity (last - d)
      for h : i in [d:last] do
        have : i < payload.size := Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _)
        reason := reason.push (if payload[i] >= 32 && payload[i] < 127 then payload[i] else 63)
      c := { c with closed := true, error := s!"closed by the other side, code {code}{if kind == 0x1d then " (application)" else ""}: {String.fromUTF8! reason}" }
      continue
    wantsAnswer := true
    atOnce := atOnce || (kind != 0x30 && kind != 0x31)
    if kind == 1 then
      continue
    if kind == 6 then
      let (offset, a) := varAt payload o
      let (size, b) := varAt payload a
      o := endOf payload b size
      if o <= payload.size then
        c := { c with spaces := c.spaces.set level (c.spaces[level].arrived offset.toNat (payload.extract b o)) }
    else if kind == 7 then
      let (size, a) := varAt payload o
      o := endOf payload a size
    else if kind == 0x18 then
      -- another connection id to address them by: its sequence number, which to retire, the id, a reset token
      let (number, a) := varAt payload o
      let (upTo, b) := varAt payload a
      let size := (byteAt payload b).toNat
      o := b + 1 + size + 16
      -- (if the id in use is among those to retire, this one takes its place and the old one is given up)
      if o <= payload.size && upTo > c.theirNumber && number >= upTo then
        c := { c with theirs := payload.extract (b + 1) (b + 1 + size), retire := c.retire.push c.theirNumber, theirNumber := number }
    else if kind == 0x1a then
      c := { c with probe := payload.extract o (o + 8) }
      o := o + 8
    else if kind == 0x1b then
      o := o + 8
    else if kind == 0x1e then
      c := { c with established := true }
    else if kind == 0x30 then
      c := { c with received := c.received.push (payload.extract o payload.size) }
      o := payload.size
    else if kind == 0x31 then
      let (size, a) := varAt payload o
      o := endOf payload a size
      if o <= payload.size then
        c := { c with received := c.received.push (payload.extract a o) }
    else if kind == 0x10 || kind == 0x12 || kind == 0x13 || kind == 0x14 || kind == 0x16 || kind == 0x17 || kind == 0x19 then
      -- limits on data and streams, and ids retired: one number each
      let (_, a) := varAt payload o
      o := a
    else if kind == 0x11 || kind == 0x15 || kind == 0x05 then
      let (_, a) := varAt payload o
      let (_, b) := varAt payload a
      o := b
    else if kind == 0x04 then
      -- a stream given up by its sender: what came of it is dropped
      let (id, a) := varAt payload o
      let (_, b) := varAt payload a
      let (_, d) := varAt payload b
      o := d
      if c.streams then
        let mut rest : Array Inbound := Array.emptyWithCapacity c.inbound.size
        for s in c.inbound do
          if s.id != id then
            rest := rest.push s
        if rest.size != c.inbound.size then
          c := { c.streamEnded id with inbound := rest }
    else if kind >= 0x08 && kind <= 0x0f then
      -- a stream's bytes: taken by a server that takes streams, passed over otherwise
      let (id, a) := varAt payload o
      let (offset, b) := if kind &&& 4 != 0 then varAt payload a else (0, a)
      let (size, d) := if kind &&& 2 != 0 then varAt payload b else ((payload.size - b).toUInt64, b)
      o := endOf payload d size
      if c.streams && o <= payload.size then
        c := c.stream id offset (payload.extract d o) (kind &&& 1 != 0)
    else
      c := c.close s!"a frame of an unknown kind, {kind}"
    if o > payload.size then
      c := c.close "a frame runs past the end of its packet"
  if wantsAnswer then
    c := { c with spaces := c.spaces.set level { c.spaces[level] with owed := true }, urgent := c.urgent || atOnce || level != 2, waiting := c.waiting + 1 }
  return c

/-- Hands TLS the handshake messages that have arrived whole at `level`, and takes from it the keys of
the next levels and what is to be sent. -/
def Conn.handshake (c0 : Conn) (level : Nat) (h : level < 3) : Conn := Id.run do
  if level >= 2 then
    return c0
  -- (three levels, for the indices below)
  have : 0 < 3 := by decide
  have : 1 < 3 := by decide
  have : 2 < 3 := by decide
  let mut c := c0
  for _ in [0:16] do
    let s := c.spaces[level]
    if c.closed || s.taken + 4 > s.inbound.size then
      return c
    let size := 4 + Tls.number s.inbound (s.taken + 1) 3
    if s.taken + size > s.inbound.size then
      return c
    let stage := c.tls.stage
    let (tls, early, late) := c.tls.take (s.inbound.extract s.taken (s.taken + size)) c.seed c.identity
    c := { c with tls := tls, spaces := c.spaces.set level { s with taken := s.taken + size } }
    if tls.stage == 9 then
      return c.close tls.error
    let mine := if c.server then tls.serverHandshake else tls.clientHandshake
    let yours := if c.server then tls.clientHandshake else tls.serverHandshake
    if stage == 0 && tls.stage == 1 then
      let second := { c.spaces[1] with send := keysOf mine, recv := keysOf yours, outbound := late }
      c := { c with spaces := (c.spaces.set 0 { c.spaces[0] with outbound := early }).set 1 second }
      if c.server then
        -- (a server may speak at the last level at once, but listens there only when the client has proven itself)
        c := { c with spaces := c.spaces.set 2 { c.spaces[2] with send := keysOf tls.serverTraffic } }
    if tls.stage == 2 && c.server then
      c := { c with established := true, toConfirm := true, spaces := c.spaces.set 2 { c.spaces[2] with recv := keysOf tls.clientTraffic } }
    if tls.stage == 2 && !c.server then
      let last := { c.spaces[2] with send := keysOf tls.clientTraffic, recv := keysOf tls.serverTraffic }
      c := { c with spaces := (c.spaces.set 1 { c.spaces[1] with outbound := late }).set 2 last }
    if tls.stage == 2 then
      let theirs := if c.server then tls.clientTraffic else tls.serverTraffic
      c := { c with secrets := #[if c.server then tls.serverTraffic else tls.clientTraffic, theirs], following := (renewed theirs c.spaces[2].recv).1 }
  return c

/-- What there is to send now, as one datagram or none: at each level an acknowledgement if one is
owed and any handshake bytes not yet sent; at the last also the server's word that the handshake is
done and an answer to a probe. A server's initial packet is filled up so that the datagram has 1,200
bytes, as the first packets of a connection must. -/
def Conn.flush (c0 : Conn) (all : Bool) : Conn × Array ByteArray := Id.run do
  let mut c := c0
  let mut out := ByteArray.empty
  for step in [0:3] do
    -- (the initial level last, when it is known how much the others take)
    let level := (step + 1) % 3
    have : level < 3 := Nat.mod_lt _ (by decide)
    let s := c.spaces[level]
    let more := s.gone < s.outbound.size
    -- (a server taking streams grants more as they end: 128 open at a time, and half its 8 MiB ahead)
    let moreStreams := c.streams && c.ended + 128 >= c.streamLimit + 64
    let moreData := c.streams && c.dataTaken + 4194304 >= c.dataLimit
    if s.send.key.size != 0 && (level != 0 || (c.server && c.tls.stage == 1 && more))
        && ((s.owed && (level != 2 || all || c.urgent || c.waiting >= 10)) || more
          || (level == 2 && (c.probe.size == 8 || c.toConfirm || c.retire.size != 0 || moreStreams || moreData))) then
      let mut frames := acknowledgement s.seen
      if level == 2 && moreStreams then
        frames := putVar (frames.push 0x13) (c.ended + 128)
        c := { c with streamLimit := c.ended + 128 }
      if level == 2 && moreData then
        frames := putVar (frames.push 0x10) (c.dataTaken + 8388608)
        c := { c with dataLimit := c.dataTaken + 8388608 }
      if level == 2 then
        for number in c.retire do
          frames := putVar (frames.push 0x19) number
        c := { c with retire := Array.emptyWithCapacity 2, waiting := 0, urgent := false }
      if more then
        frames := frames ++ cryptoFrame s.outbound s.gone
      if level == 2 && c.toConfirm then
        frames := frames.push 0x1e
        c := { c with toConfirm := false }
      if level == 2 && c.probe.size == 8 then
        frames := (frames.push 0x1b) ++ c.probe
        c := { c with probe := ByteArray.empty }
      if frames.size == 0 then
        frames := frames.push 1
      if level == 0 then
        let used := (longHeader 0 c.theirs c.ours c.token 0 1200).size + frames.size + 16 + out.size
        frames := Fast.pushZeros frames (if used < 1200 then 1200 - used else 0)
      c := { c with spaces := c.spaces.set level { s with owed := false, gone := s.outbound.size } }
      let (d, packet) := c.packet level frames
      c := d
      out := if level == 0 then packet ++ out else out ++ packet
  return (c, if out.size == 0 then Array.emptyWithCapacity 0 else #[out])

/-- Renews this side's keys for sending; the other side follows when it sees a packet sealed with them. -/
def Conn.renew (c : Conn) : Conn :=
  if h : c.secrets.size ≠ 2 then c
  else
    let (sending, mine) := renewed (c.secrets[0]'(by omega)) c.spaces[2].send
    { c with turn := !c.turn, secrets := #[mine, c.secrets[1]'(by omega)], spaces := c.spaces.set 2 { c.spaces[2] with send := sending } }

/-- A datagram arrives: the connection after it, and the datagrams to send in answer. -/
def Conn.receive (c0 : Conn) (d : ByteArray) : Conn × Array ByteArray := Id.run do
  -- (three levels, for the indices below)
  have : 0 < 3 := by decide
  have : 1 < 3 := by decide
  have : 2 < 3 := by decide
  let mut c := c0
  let mut o := 0
  -- A server may answer a client's first packet by asking it to begin again with a token, to see that
  -- the client is where it says it is: a packet with the server's new id, the token, and a tag over
  -- both and the id the client first used, under a key everyone knows. The hello goes out again,
  -- addressed to the new id (from which the first keys are now derived), with the token.
  if !c.server && c.tls.stage == 0 && c.token.size == 0 && d.size > 39 && byteAt d 0 &&& 0xf0 == 0xf0 then
    let idAt := 7 + (byteAt d 5).toNat
    let tokenAt := idAt + (byteAt d (idAt - 1)).toNat
    if tokenAt + 16 < d.size then
      let key := Aes.roundKeys (Hex.decode "be0c690b9f66575a1d766b54e368c84e")
      let vouched := (ByteArray.empty.push c.theirs.size.toUInt8) ++ c.theirs ++ d.extract 0 (d.size - 16)
      if Aes.tag key (Hex.decode "461599d35d632bf2239825bb") vouched ByteArray.empty == d.extract (d.size - 16) d.size then
        let id := d.extract idAt tokenAt
        let first := { c.spaces[0] with send := initialKeys id false, recv := initialKeys id true, gone := 0 }
        let (again, packet) := ({ c with theirs := id, token := d.extract tokenAt (d.size - 16), spaces := c.spaces.set 0 first }).opening
        return (again, #[packet])
    return (c, Array.emptyWithCapacity 0)
  for _ in [0:8] do
    if o < d.size && !c.closed then
      let keys := #v[c.spaces[0].recv, c.spaces[1].recv, c.spaces[2].recv, c.following]
      let p := packetAt d o c.ours.size keys #v[c.spaces[0].expected, c.spaces[1].expected, c.spaces[2].expected] c.heard
      o := if p.next > o then p.next else d.size
      if h : p.level < 3 then
        if !(hasSeen c.spaces[p.level].seen p.number) then
          let s := c.spaces[p.level]
          c := { c with spaces := c.spaces.set p.level { s with seen := noted s.seen p.number, expected := if p.number + 1 > s.expected then p.number + 1 else s.expected } }
          -- (from its first packet on the server is addressed by the id it chose)
          if p.level < 2 && p.source.size != 0 then
            c := { c with theirs := p.source }
          if h : p.turned ∧ c.secrets.size = 2 then
            -- the other side sends with renewed keys: they are the ones to receive with from here on, the
            -- keys after them are made ready, and this side renews its own if it was not the one that began
            let (_, yours) := renewed (c.secrets[1]'(by omega)) c.following
            c := { c with heard := !c.heard, secrets := #[c.secrets[0]'(by omega), yours], following := (renewed yours c.following).1, spaces := c.spaces.set 2 { c.spaces[2] with recv := c.following } }
            if c.turn != c.heard then
              c := c.renew
          if c.server && c.established && p.level == 1 then
            c := { c with toConfirm := true }
          c := (c.frames p.level h p.payload).handshake p.level h
  if c.closed then
    -- (closed here over something the other side sent: it is told so, once, with the code for a failed handshake)
    if !c.farewell then
      return (c, Array.emptyWithCapacity 0)
    let level := if c.spaces[2].send.key.size != 0 && c.established then 2 else if c.spaces[1].send.key.size != 0 then 1 else 0
    let (after, packet) := c.packet level (putVar (ByteArray.empty.push 0x1c) 0x128 ++ (ByteArray.empty.push 0).push 0)
    return ({ after with farewell := false }, #[packet])
  return c.flush false

/-- To be called every few tens of milliseconds: sends the acknowledgements that were being saved up. -/
def Conn.tick (c : Conn) : Conn × Array ByteArray := if c.closed then (c, Array.emptyWithCapacity 0) else c.flush true

/-- When nothing has come for a while during the handshake: what was last sent is sent again, in new packets. -/
def Conn.again (c : Conn) : Conn × Array ByteArray :=
  if c.closed || c.established || (c.server && c.tls.stage != 1) then (c, Array.emptyWithCapacity 0)
  else if c.spaces[1].send.key.size == 0 then
    let (d, packet) := ({ c with spaces := c.spaces.set 0 { c.spaces[0] with gone := 0 } }).opening
    (d, #[packet])
  else ({ c with spaces := (c.spaces.set 0 { c.spaces[0] with gone := 0 }).set 1 { c.spaces[1] with gone := 0, owed := true } }).flush true

/-- A datagram to send over an established connection, carrying `payload`. -/
def Conn.datagram (c : Conn) (payload : ByteArray) : Conn × ByteArray :=
  let s := c.spaces[2]
  let d := { c with spaces := c.spaces.set 2 { s with owed := false }, waiting := 0, urgent := false }
  d.packet 2 (acknowledgement s.seen ++ putVar (ByteArray.empty.push 0x31) payload.size.toUInt64 ++ payload)

/-- A packet that keeps the connection alive, or one that ends it. -/
def Conn.ping (c : Conn) : Conn × ByteArray := c.packet 2 ((acknowledgement c.spaces[2].seen).push 1)

/-- A packet that ends an established connection with the application's code and reason (validators
close vote connections so: 3 NOT_ADMITTED, 6 FLOODING, ...). -/
def Conn.shut (c : Conn) (code : UInt64) (reason : String) : Conn × ByteArray :=
  ({ c with closed := true, error := s!"closed here: {reason}" }).packet 2
    (putVar (putVar (ByteArray.empty.push 0x1d) code) reason.toUTF8.size.toUInt64 ++ reason.toUTF8)

def Conn.goodbye (c : Conn) : Conn × ByteArray :=
  let level := if c.spaces[2].send.key.size != 0 then 2 else if c.spaces[1].send.key.size != 0 then 1 else 0
  ({ c with closed := true, error := "closed here" }).packet level ((((ByteArray.empty.push 0x1c).push 0).push 0).push 0)

end Quic
