import Solana.WireRoundTrip
import Solana.Gossip

/-!
# Ping and pong: a decoder, and `decode (encode x) = some x`

A ping and a pong are both 132 bytes: a 4-byte kind, the sender's key (32 bytes), a 32-byte token (ping)
or its hash (pong), and a 64-byte signature. `Repair.ping`, `Repair.pong` and `Gossip.pong` (kind 5) write them, as proved below
(given 32-byte keys and hashes and 64-byte signatures, which the link theorems take as hypotheses); `Repair.isPing`
and `Repair.pongGenuine` only check them in place. Here a record is read out whole, or refused, and what
`encodePing`/`encodePong` write is read back as the same record. Signatures are carried, not checked.
Checked by Lean's kernel: no `sorry`, no extra axiom, no `native_decide`. Not imported by the client.
-/

namespace Repair

/-- A ping: kind 0, 1 or 2 (see `Repair.ping`), the sender, a token, the token signed. -/
structure PingRec where
  kind : UInt32
  sender : ByteArray
  token : ByteArray
  sig : ByteArray
  kindOk : kind < 3
  senderSz : sender.size = 32
  tokenSz : token.size = 32
  sigSz : sig.size = 64

/-- A pong: the sender, the hash of the ping's token, that hash signed. The kind is not stored:
`encodePong` writes 7 (repair), `encodeGossipPong` writes 5 (gossip). -/
structure PongRec where
  sender : ByteArray
  hash : ByteArray
  sig : ByteArray
  senderSz : sender.size = 32
  hashSz : hash.size = 32
  sigSz : sig.size = 64

/-- The 132 bytes of a ping: kind (4, little-endian), sender, token, signature. -/
def encodePing (x : PingRec) : ByteArray :=
  (Wire.putU32 (ByteArray.emptyWithCapacity 132) x.kind.toUInt64 ++ x.sender ++ x.token) ++ x.sig

/-- The 132 bytes of a repair pong: kind 7, sender, hash, signature. -/
def encodePong (x : PongRec) : ByteArray :=
  (Wire.putU32 (ByteArray.emptyWithCapacity 132) 7 ++ x.sender ++ x.hash) ++ x.sig

/-- Read a ping, or `none` if it is not exactly 132 bytes with a kind of 0, 1 or 2. -/
def decodePing (p : ByteArray) : Option PingRec :=
  if hs : p.size = 132 then
    if hk : (Wire.u32 p 0).toUInt32 < 3 then
      some { kind := (Wire.u32 p 0).toUInt32, sender := p.extract 4 36, token := p.extract 36 68,
             sig := p.extract 68 132, kindOk := hk,
             senderSz := by simp [ByteArray.size_extract, hs], tokenSz := by simp [ByteArray.size_extract, hs],
             sigSz := by simp [ByteArray.size_extract, hs] }
    else none
  else none

/-- Read a pong, or `none` if it is not exactly 132 bytes with kind 7. -/
def decodePong (p : ByteArray) : Option PongRec :=
  if hs : p.size = 132 then
    if Wire.u32 p 0 = 7 then
      some { sender := p.extract 4 36, hash := p.extract 36 68, sig := p.extract 68 132,
             senderSz := by simp [ByteArray.size_extract, hs], hashSz := by simp [ByteArray.size_extract, hs],
             sigSz := by simp [ByteArray.size_extract, hs] }
    else none
  else none

private theorem head_size : (Wire.putU32 (ByteArray.emptyWithCapacity 132) k).size = 4 := by
  simp [Wire.putU32, Fast.push32, Fast.push16, ByteArray.size_push]
  rfl

private theorem ext_self (a : ByteArray) (n : Nat) (h : a.size = n) : a.extract 0 n = a := by
  subst h; exact ByteArray.extract_zero_size

/-- Cutting a 4 + 32 + 32 + 64 byte layout apart gives the three parts back. -/
private theorem cut (h a b c : ByteArray) (hh : h.size = 4) (ha : a.size = 32) (hb : b.size = 32) (hc : c.size = 64) :
    ((h ++ a ++ b) ++ c).extract 4 36 = a ∧ ((h ++ a ++ b) ++ c).extract 36 68 = b ∧
    ((h ++ a ++ b) ++ c).extract 68 132 = c ∧ ((h ++ a ++ b) ++ c).size = 132 := by
  have e1 : ((h ++ a ++ b) ++ c).extract 68 132 = c :=
    ByteArray.extract_append_eq_right (by simp [ByteArray.size_append, hh, ha, hb]) (by simp [ByteArray.size_append, hh, ha, hb, hc])
  have e2 : ((h ++ a ++ b) ++ c).extract 36 68 = b := by
    rw [ByteArray.extract_append]
    have : (h ++ a ++ b).extract 36 68 = b := by
      apply ByteArray.extract_append_eq_right <;> simp [ByteArray.size_append, hh, ha, hb]
    have h0 : (h ++ a ++ b).size = 68 := by simp [ByteArray.size_append, hh, ha, hb]
    rw [this, h0]; simp
  have e3 : ((h ++ a ++ b) ++ c).extract 4 36 = a := by
    rw [ByteArray.extract_append]
    have h0 : (h ++ a ++ b).size = 68 := by simp [ByteArray.size_append, hh, ha, hb]
    rw [h0, ByteArray.extract_append]
    have : (h ++ a).extract 4 36 = a := by
      apply ByteArray.extract_append_eq_right <;> simp [hh, ha]
    have h1 : (h ++ a).size = 36 := by simp [ByteArray.size_append, hh, ha]
    rw [this, h1]; simp
  exact ⟨e3, e2, e1, by simp [ByteArray.size_append, hh, ha, hb, hc]⟩

/-- The kind field of the encoding reads back as the low 32 bits of the kind put there. -/
private theorem kind_read (v : UInt64) (a b c : ByteArray) :
    Wire.u32 ((Wire.putU32 (ByteArray.emptyWithCapacity 132) v ++ a ++ b) ++ c) 0 = v &&& 0xFFFFFFFF := by
  have h := Wire.u32_putU32 (ByteArray.emptyWithCapacity 132) (a ++ (b ++ c)) v
  have z : (ByteArray.emptyWithCapacity 132).size = 0 := rfl
  rw [z] at h
  rw [ByteArray.append_assoc, ByteArray.append_assoc]
  exact h

private theorem kind_id (k : UInt32) : (k.toUInt64 &&& 0xFFFFFFFF).toUInt32 = k := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]
  intro _
  have e : (4294967295#32)[i] = (BitVec.allOnes 32)[i] := by congr 1
  rw [e, BitVec.getElem_allOnes]

/-- What `encodePing` writes is read back as the same ping. -/
theorem decode_encodePing (x : PingRec) : decodePing (encodePing x) = some x := by
  obtain ⟨c1, c2, c3, c4⟩ := cut _ x.sender x.token x.sig head_size x.senderSz x.tokenSz x.sigSz
  have hk : (Wire.u32 (encodePing x) 0).toUInt32 = x.kind := by
    unfold encodePing
    rw [kind_read]
    exact kind_id _
  unfold decodePing
  rw [dite_eq_left (by unfold encodePing; exact c4)]
  rw [dite_eq_left (by rw [hk]; exact x.kindOk)]
  congr 1
  unfold encodePing at *
  cases x
  simp only [hk, c1, c2, c3]

/-- What `encodePong` writes is read back as the same pong. -/
theorem decode_encodePong (x : PongRec) : decodePong (encodePong x) = some x := by
  obtain ⟨c1, c2, c3, c4⟩ := cut _ x.sender x.hash x.sig head_size x.senderSz x.hashSz x.sigSz
  have hk : Wire.u32 (encodePong x) 0 = 7 := by
    unfold encodePong
    rw [kind_read]
    rfl
  unfold decodePong
  rw [dite_eq_left (by unfold encodePong; exact c4), ite_eq_left hk]
  congr 1
  unfold encodePong at *
  cases x
  simp only [c1, c2, c3]

/-- The existing `Repair.pong` writes exactly what `encodePong` writes for the pong it describes. -/
theorem pong_is_encodePong (seed pubkey ping : ByteArray) (hp : pubkey.size = 32)
    (hh : (pongHash (ping.extract 36 68)).size = 32) (hs : (Ed25519.sign seed pubkey (pongHash (ping.extract 36 68))).size = 64) :
    pong seed pubkey ping = encodePong ⟨pubkey, pongHash (ping.extract 36 68), Ed25519.sign seed pubkey (pongHash (ping.extract 36 68)), hp, hh, hs⟩ := rfl

/-- The kind `Repair.ping` writes for a request of kind `asked`, as a `UInt32` below 3. -/
def pingKind (asked : UInt64) : UInt32 := if asked == 11 then 1 else if asked == 12 || asked == 13 then 2 else 0

theorem pingKind_lt (asked : UInt64) : pingKind asked < 3 := by
  unfold pingKind; split <;> (try split) <;> decide

/-- The existing `Repair.ping` writes exactly what `encodePing` writes for the ping it describes. -/
theorem ping_is_encodePing (asked : UInt64) (seed pubkey token : ByteArray) (hp : pubkey.size = 32)
    (ht : token.size = 32) (hs : (Ed25519.sign seed pubkey token).size = 64) :
    ping asked seed pubkey token
      = encodePing ⟨pingKind asked, pubkey, token, Ed25519.sign seed pubkey token, pingKind_lt asked, hp, ht, hs⟩ := by
  unfold ping encodePing pingKind
  split <;> (try split) <;> rfl

/-! ## The gossip pong

`Gossip.pong` answers a gossip ping with the same 132-byte layout as a repair pong, but kind 5
(`Protocol::PongMessage`). It hashes the whole token rather than bytes 36..68 of a ping. -/

/-- The 132 bytes of a gossip pong: kind 5, sender, hash, signature. -/
def encodeGossipPong (x : PongRec) : ByteArray :=
  (Wire.putU32 (ByteArray.emptyWithCapacity 132) 5 ++ x.sender ++ x.hash) ++ x.sig

/-- Read a gossip pong, or `none` if it is not exactly 132 bytes with kind 5. -/
def decodeGossipPong (p : ByteArray) : Option PongRec :=
  if hs : p.size = 132 then
    if Wire.u32 p 0 = 5 then
      some { sender := p.extract 4 36, hash := p.extract 36 68, sig := p.extract 68 132,
             senderSz := by simp [ByteArray.size_extract, hs], hashSz := by simp [ByteArray.size_extract, hs],
             sigSz := by simp [ByteArray.size_extract, hs] }
    else none
  else none

/-- What `encodeGossipPong` writes is read back as the same pong. -/
theorem decode_encodeGossipPong (x : PongRec) : decodeGossipPong (encodeGossipPong x) = some x := by
  obtain ⟨c1, c2, c3, c4⟩ := cut _ x.sender x.hash x.sig head_size x.senderSz x.hashSz x.sigSz
  have hk : Wire.u32 (encodeGossipPong x) 0 = 5 := by
    unfold encodeGossipPong
    rw [kind_read]
    rfl
  unfold decodeGossipPong
  rw [dite_eq_left (by unfold encodeGossipPong; exact c4), ite_eq_left hk]
  congr 1
  unfold encodeGossipPong at *
  cases x
  simp only [c1, c2, c3]

/-- A repair pong is never read as a gossip pong, nor the other way round. -/
theorem decodeGossipPong_encodePong (x : PongRec) : decodeGossipPong (encodePong x) = none := by
  have hk : Wire.u32 (encodePong x) 0 = 7 := by
    unfold encodePong
    rw [kind_read]
    rfl
  unfold decodeGossipPong
  split
  · rw [ite_eq_right (by rw [hk]; decide)]
  · rfl

theorem decodePong_encodeGossipPong (x : PongRec) : decodePong (encodeGossipPong x) = none := by
  have hk : Wire.u32 (encodeGossipPong x) 0 = 5 := by
    unfold encodeGossipPong
    rw [kind_read]
    rfl
  unfold decodePong
  split
  · rw [ite_eq_right (by rw [hk]; decide)]
  · rfl

/-- The existing `Gossip.pong` writes exactly what `encodeGossipPong` writes for the pong it describes. -/
theorem gossipPong_is_encodeGossipPong (seed pubkey token : ByteArray) (hp : pubkey.size = 32)
    (hh : (pongHash token).size = 32) (hs : (Ed25519.sign seed pubkey (pongHash token)).size = 64) :
    Gossip.pong seed pubkey token
      = encodeGossipPong ⟨pubkey, pongHash token, Ed25519.sign seed pubkey (pongHash token), hp, hh, hs⟩ := rfl

end Repair
