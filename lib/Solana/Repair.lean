import Crypto.Sha256
import Crypto.Ed25519
import Solana.Wire

/-!
# Repair: asking a node for shreds

Shreds normally arrive unasked, relayed from node to node. A node that
missed some asks for them: a small signed request naming a slot and a shred
index, answered with that shred. Before answering a stranger a node sends a
ping, and expects the hash of its token signed back, as in gossip.

A request is: kind, signature, sender, recipient, time, nonce, slot, and
for the two "window" kinds a shred index. The signature covers everything
but itself. The answer is the shred with the request's nonce appended.
-/

namespace Repair

/-- A shred at exactly this index. -/
def windowIndex : UInt64 := 8
/-- The highest-indexed shred the node has at or after this index: how to learn where a block ends. -/
def highestWindowIndex : UInt64 := 9

def request (kind : UInt64) (seed pubkey recipient : ByteArray) (nowMs nonce slot index : UInt64) : ByteArray :=
  let head := Wire.putU32 (ByteArray.emptyWithCapacity 4) kind
  let body := Wire.putU64 (Wire.putU64 (Wire.putU32 (Wire.putU64 (pubkey ++ recipient) nowMs) nonce) slot) index
  head ++ Ed25519.sign seed pubkey (head ++ body) ++ body

/-- A ping is 132 bytes: kind 0, the sender, a 32-byte token, and the sender's signature of the token. -/
def isPing (p : ByteArray) : Bool :=
  p.size == 132 && Wire.u32 p 0 == 0 && Ed25519.verify (p.extract 4 36) (p.extract 68 132) (p.extract 36 68)

/-- What a pong to a ping with `token` holds: the token's hash. -/
def pongHash (token : ByteArray) : ByteArray := Sha256.hash ("SOLANA_PING_PONG".toUTF8 ++ token)

/-- The answer to a ping: the hash of its token, signed. -/
def pong (seed pubkey ping : ByteArray) : ByteArray :=
  let h := pongHash (ping.extract 36 68)
  (Wire.putU32 (ByteArray.emptyWithCapacity 132) 7 ++ pubkey ++ h) ++ Ed25519.sign seed pubkey h

/-! ## Answering

Requests come to the address a node names for them in gossip (kind 4). Each kind has an exact size; one
with a byte more or less is not a request. Besides the two window kinds: 7 is a pong; 10 asks for the
last shred of a slot and of each of its ancestors (an "orphan" has none known); 11 asks for ancestors'
hashes, which nobody answers under Alpenglow; 12, 13 and 14 name a block by its id (`Block.id`) and ask
for its parent and how many sets it has, for the root of one of its sets, or for one of its shreds. -/

/-- The size a request of this kind has, or 0 for none this node takes. -/
def sizeOf (kind : UInt64) : Nat :=
  if kind == 7 then 132 else if kind == 8 || kind == 9 then 160 else if kind == 10 || kind == 11 then 152
  else if kind == 12 then 184 else if kind == 13 || kind == 14 then 188 else 0

/-- Whether a datagram has the shape of a request (or a pong). -/
def isRequest (p : ByteArray) : Bool := p.size >= 4 && sizeOf (Wire.u32 p 0) == p.size

/-- A signed request is to be believed: it is to `me`, it was made within ten minutes of `nowMs`, and its
sender signed all of it but the signature. -/
def genuine (p me : ByteArray) (nowMs : UInt64) : Bool :=
  let t := Wire.u64 p 132
  p.size >= 144 && p.extract 100 132 == me && (if t > nowMs then t - nowMs else nowMs - t) <= 600000
    && Ed25519.verify (p.extract 68 100) (p.extract 4 68) (p.extract 0 4 ++ p.extract 68 p.size)

/-- A pong is to be believed: its sender signed the hash it holds. -/
def pongGenuine (p : ByteArray) : Bool :=
  p.size == 132 && Ed25519.verify (p.extract 4 36) (p.extract 68 132) (p.extract 36 68)

/-- A ping that a request of kind `asked` calls for (kind 0 for shreds, 1 for ancestors' hashes, 2 for a
block's parts by id): this node, a token, and the token signed. -/
def ping (asked : UInt64) (seed pubkey token : ByteArray) : ByteArray :=
  let kind : UInt64 := if asked == 11 then 1 else if asked == 12 || asked == 13 then 2 else 0
  (Wire.putU32 (ByteArray.emptyWithCapacity 132) kind ++ pubkey ++ token) ++ Ed25519.sign seed pubkey token

/-- An address requests may come from: not private, a loopback, a link's own, a multicast's or nobody's. -/
def global (ip : UInt32) : Bool :=
  let a := ip >>> 24
  let b := (ip >>> 16) &&& 0xFF
  !(a == 0 || a == 10 || a == 127 || a >= 224 || (a == 172 && b >= 16 && b < 32) || (a == 192 && b == 168)
    || (a == 169 && b == 254) || (a == 100 && b >= 64 && b < 128))

end Repair
