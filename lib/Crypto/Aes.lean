import Fast

/-!
# AES-128 and its use as an authenticated cipher (GCM)

AES turns a block of 16 bytes into another under a key, ten rounds of
substituting, shifting, mixing and adding round keys (FIPS 197). GCM (NIST
SP 800-38D) makes a cipher for messages of any length out of it: the message
is combined with the encryptions of a counter, and a 16-byte tag, a
polynomial in a secret point evaluated over the ciphertext and whatever else
is to be vouched for, shows that nothing was changed.

Only encryption of a block is needed: GCM never decrypts one. This is plain
table-free code, a megabyte or so a second, which is what a node's control
traffic needs; and like the rest of the cryptography here its timing depends
on its inputs.
-/

namespace Aes

/-- Multiplication by `x` in the field of 256 elements AES works in. -/
@[inline] def double (b : UInt8) : UInt8 := (b <<< 1) ^^^ (if b &&& 0x80 != 0 then 0x1b else 0)

/-- The substitution: each byte's inverse in that field, then a fixed shuffle of its bits. -/
def sbox : Vector UInt8 256 := Id.run do
  let mut table : Vector UInt8 256 := Vector.replicate 256 0
  let mut p : UInt8 := 1
  let mut q : UInt8 := 1
  for _ in [0:255] do
    -- p runs through the powers of 3, q through their inverses
    p := p ^^^ double p
    q := q ^^^ (q <<< 1)
    q := q ^^^ (q <<< 2)
    q := q ^^^ (q <<< 4)
    q := q ^^^ (if q &&& 0x80 != 0 then 0x09 else 0)
    let x := q ^^^ ((q <<< 1) ||| (q >>> 7)) ^^^ ((q <<< 2) ||| (q >>> 6)) ^^^ ((q <<< 3) ||| (q >>> 5)) ^^^ ((q <<< 4) ||| (q >>> 4))
    table := table.set p.toNat (x ^^^ 0x63) p.toNat_lt
  return table.set 0 0x63

/-- One byte substituted. -/
@[inline] def sub (b : UInt8) : UInt8 := sbox[b.toNat]'b.toNat_lt

/-- Four bytes as a word, the first the least significant: a column of the state, or a word of a round key. -/
@[inline] def pack (a b c d : UInt8) : UInt32 := a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)

/-- Word `i` of `b`'s bytes from `o` (zero past the end). -/
@[inline] def word (b : ByteArray) (o i : Nat) : UInt32 := (Fast.le32 b (o + 4 * i)).toUInt32

/-- The eleven round keys of a 16-byte key, 176 bytes (none for a key too short). -/
def roundKeys (key : ByteArray) : ByteArray := Id.run do
  if key.size < 16 then
    return ByteArray.empty
  let mut w0 := word key 0 0
  let mut w1 := word key 0 1
  let mut w2 := word key 0 2
  let mut w3 := word key 0 3
  let mut out := ByteArray.emptyWithCapacity 176
  let mut constant : UInt8 := 1
  for round in [0:11] do
    if round > 0 then
      -- the last word turned by a byte and substituted, with the round's constant
      w0 := w0 ^^^ pack (sub (w3 >>> 8).toUInt8 ^^^ constant) (sub (w3 >>> 16).toUInt8) (sub (w3 >>> 24).toUInt8) (sub w3.toUInt8)
      w1 := w1 ^^^ w0
      w2 := w2 ^^^ w1
      w3 := w3 ^^^ w2
      constant := double constant
    out := Fast.push32 (Fast.push32 (Fast.push32 (Fast.push32 out w0.toUInt64) w1.toUInt64) w2.toUInt64) w3.toUInt64
  return out

/-- Each byte substituted and then mixed as it would be in row 0 of a column (twice, itself, itself, thrice),
as a word; the other rows are the same word turned (`mixed`). -/
def mixTable : Vector UInt32 256 := Id.run do
  let mut t : Vector UInt32 256 := Vector.replicate 256 0
  for h : i in [0:256] do
    let s := sbox[i]'h.upper
    t := t.set i (pack (double s) s s (double s ^^^ s)) h.upper
  return t

/-- A word turned by `k` bytes. -/
@[inline] def turn (w : UInt32) (k : UInt32) : UInt32 := if k == 0 then w else (w <<< (8 * k)) ||| (w >>> (32 - 8 * k))

/-- `column` for the rounds but the last, from `mixTable`: the four bytes' rows of the mix, added. -/
@[inline] def mixed (c0 c1 c2 c3 : UInt32) : UInt32 :=
  let a := c0.toUInt8
  let b := (c1 >>> 8).toUInt8
  let c := (c2 >>> 16).toUInt8
  let d := (c3 >>> 24).toUInt8
  mixTable[a.toNat]'a.toNat_lt ^^^ turn (mixTable[b.toNat]'b.toNat_lt) 1 ^^^ turn (mixTable[c.toNat]'c.toNat_lt) 2
    ^^^ turn (mixTable[d.toNat]'d.toNat_lt) 3

/-- A column of the next round's state, before its round key: byte r substituted from column r of these
(each row taken from r columns on), then mixed, every byte twice itself, thrice the next, and the other
two (not in the last round). -/
@[inline] def column (c0 c1 c2 c3 : UInt32) (last : Bool) : UInt32 :=
  let a := sub c0.toUInt8
  let b := sub (c1 >>> 8).toUInt8
  let c := sub (c2 >>> 16).toUInt8
  let d := sub (c3 >>> 24).toUInt8
  if last then pack a b c d
  else mixed c0 c1 c2 c3

/-- One block encrypted: the 16 bytes at `from_` in `block`, under round keys `keys` (zeros if there is no
such block, or not all the keys). -/
def encrypt (keys block : ByteArray) (from_ : Nat) : ByteArray := Id.run do
  if keys.size < 176 || block.size < 16 || from_ > block.size - 16 then
    return Fast.zeroed 16 16
  -- the state as four columns
  let mut s0 := word block from_ 0 ^^^ word keys 0 0
  let mut s1 := word block from_ 1 ^^^ word keys 0 1
  let mut s2 := word block from_ 2 ^^^ word keys 0 2
  let mut s3 := word block from_ 3 ^^^ word keys 0 3
  for round in [1:11] do
    let t0 := column s0 s1 s2 s3 (round == 10) ^^^ word keys (16 * round) 0
    let t1 := column s1 s2 s3 s0 (round == 10) ^^^ word keys (16 * round) 1
    let t2 := column s2 s3 s0 s1 (round == 10) ^^^ word keys (16 * round) 2
    let t3 := column s3 s0 s1 s2 (round == 10) ^^^ word keys (16 * round) 3
    s0 := t0
    s1 := t1
    s2 := t2
    s3 := t3
  return Fast.push32 (Fast.push32 (Fast.push32 (Fast.push32 (ByteArray.emptyWithCapacity 16) s0.toUInt64) s1.toUInt64) s2.toUInt64) s3.toUInt64

-- ------------------------------------------------------------------- GCM

@[inline] def be64 (b : ByteArray) (o : Nat) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  for i in [0:8] do
    v := (v <<< 8) ||| (if h : o + i < b.size then b[o + i].toUInt64 else 0)
  return v

def putBe64 (b : ByteArray) (v : UInt64) : ByteArray := Id.run do
  let mut out := b
  for i in [0:8] do
    out := out.push (v >>> (56 - 8 * i).toUInt64).toUInt8
  return out

/-- The product of two 128-bit values (each two words, the first bit the highest power) as GCM's
field has it: bit by bit, reducing by x¹²⁸ = x⁷ + x² + x + 1. -/
def times (xh xl hh hl : UInt64) : UInt64 × UInt64 := Id.run do
  let mut zh : UInt64 := 0
  let mut zl : UInt64 := 0
  let mut vh := hh
  let mut vl := hl
  for i in [0:128] do
    let bit := if i < 64 then (xh >>> (63 - i).toUInt64) &&& 1 else (xl >>> (127 - i).toUInt64) &&& 1
    if bit == 1 then
      zh := zh ^^^ vh
      zl := zl ^^^ vl
    let carry := vl &&& 1
    vl := (vl >>> 1) ||| (vh <<< 63)
    vh := (vh >>> 1) ^^^ (if carry == 1 then 0xe100000000000000 else 0)
  return (zh, zl)

/-- The multiples of the hash key by each 4-bit polynomial: 16 high halves, then the 16 low (`timesBy`). -/
def table (hh hl : UInt64) : Array UInt64 := Id.run do
  let mut t : Array UInt64 := Array.replicate 32 0
  let mut vh := hh
  let mut vl := hl
  for k in [0:4] do
    let i := if k == 0 then 8 else if k == 1 then 4 else if k == 2 then 2 else 1
    if k != 0 then
      let carry := vl &&& 1
      vl := (vl >>> 1) ||| (vh <<< 63)
      vh := (vh >>> 1) ^^^ (if carry == 1 then 0xe100000000000000 else 0)
    if h : i + 16 < t.size then
      t := (t.set i vh (by omega)).set (i + 16) vl (by simp; omega)
  for k in [0:3] do
    let i := if k == 0 then 2 else if k == 1 then 4 else 8
    for j in [1:i] do
      if h : i + j + 16 < t.size then
        let ih := t[i]'(by omega) ^^^ (if hj : j < t.size then t[j] else 0)
        let il := t[i + 16]'(by omega) ^^^ (if hj : j + 16 < t.size then t[j + 16] else 0)
        t := (t.set (i + j) ih (by omega)).set (i + j + 16) il (by simp; omega)
  return t

/-- What multiplying by x⁴ carries past the end, for each value of the four bits that fall off (the low
four of the index; the reduction polynomial's multiples: bit 3 of the four is worth 0xE100, each lower one
half that). -/
def carriedTable : Vector UInt64 256 := Id.run do
  let mut t : Vector UInt64 256 := Vector.replicate 256 0
  for h : i in [0:256] do
    let r := i.toUInt64
    t := t.set i ((((if r &&& 8 != 0 then 0xE100 else 0) ^^^ (if r &&& 4 != 0 then 0x7080 else 0) ^^^
      (if r &&& 2 != 0 then 0x3840 else 0) ^^^ (if r &&& 1 != 0 then 0x1C20 else 0)) : UInt64) <<< 48) h.upper
  return t

@[inline] def carried (rem : UInt64) : UInt64 :=
  let r := (rem &&& 15).toUInt8
  carriedTable[r.toNat]'r.toNat_lt

/-- `times`, four bits at a time, with the key's `table`. -/
def timesBy (xh xl : UInt64) (t : Array UInt64) : UInt64 × UInt64 := Id.run do
  let mut zh : UInt64 := 0
  let mut zl : UInt64 := 0
  for k in [0:32] do
    -- the nibbles from the last
    let n := (if k < 16 then (xl >>> (4 * k).toUInt64) else (xh >>> (4 * (k - 16)).toUInt64)) &&& 15
    if k != 0 then
      let rem := zl
      zl := (zh <<< 60) ||| (zl >>> 4)
      zh := (zh >>> 4) ^^^ carried rem
    zh := zh ^^^ (if h : n.toNat < t.size then t[n.toNat] else 0)
    zl := zl ^^^ (if h : n.toNat + 16 < t.size then t[n.toNat + 16] else 0)
  return (zh, zl)

/-- The tag before it is masked: `extra` and `sealed`, each padded to whole blocks, then their lengths in bits, folded in one block at a time. -/
def digest (hh hl : UInt64) (extra sealed : ByteArray) : UInt64 × UInt64 := Id.run do
  let t := table hh hl
  let mut yh : UInt64 := 0
  let mut yl : UInt64 := 0
  for part in [0:2] do
    let data := if part == 0 then extra else sealed
    for block in [0:(data.size + 15) / 16] do
      let (zh, zl) := timesBy (yh ^^^ be64 data (16 * block)) (yl ^^^ be64 data (16 * block + 8)) t
      yh := zh
      yl := zl
  return timesBy (yh ^^^ (8 * extra.size.toUInt64)) (yl ^^^ (8 * sealed.size.toUInt64)) t

/-- `data` combined with the encryptions of the counter blocks that follow `nonce ‖ 1` (none for a nonce
too short). -/
def stream (keys nonce data : ByteArray) : ByteArray := Id.run do
  if nonce.size < 12 then
    return ByteArray.empty
  let mut out := ByteArray.emptyWithCapacity (data.size + 16)
  let start := nonce.extract 0 12
  for block in [0:(data.size + 15) / 16] do
    let n := block + 2
    let pad := encrypt keys ((((start.push (n >>> 24).toUInt8).push (n >>> 16).toUInt8).push (n >>> 8).toUInt8).push n.toUInt8) 0
    for h : i in [0:pad.size] do
      have : i < pad.size := h.upper
      if inside : 16 * block + i < data.size then
        out := out.push (data[16 * block + i] ^^^ pad[i])
  return out

/-- The 16-byte tag over `extra` and the ciphertext `sealed`, for a 12-byte nonce (none for one too short). -/
def tag (keys nonce extra sealed : ByteArray) : ByteArray :=
  if nonce.size < 12 then ByteArray.empty else
  let h := encrypt keys (Fast.zeroed 16 16) 0
  let (yh, yl) := digest (be64 h 0) (be64 h 8) extra sealed
  let mask := encrypt keys (((Fast.push32 nonce 0).extract 0 15).push 1) 0
  putBe64 (putBe64 (ByteArray.emptyWithCapacity 16) (yh ^^^ be64 mask 0)) (yl ^^^ be64 mask 8)

/-- Seals `plain` under the round keys and a 12-byte nonce, vouching for `extra` too: the ciphertext, then the tag. -/
def shut (keys nonce extra plain : ByteArray) : ByteArray :=
  let sealed := stream keys nonce plain
  sealed ++ tag keys nonce extra sealed

/-- Opens what `shut` made; none if the tag does not fit. -/
def unshut (keys nonce extra sealed : ByteArray) : Option ByteArray :=
  if sealed.size < 16 then none
  else
    let body := sealed.extract 0 (sealed.size - 16)
    if tag keys nonce extra body == sealed.extract (sealed.size - 16) sealed.size then some (stream keys nonce body) else none

end Aes
