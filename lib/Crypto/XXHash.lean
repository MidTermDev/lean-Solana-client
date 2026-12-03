import Solana.Wire

/-!
# XXH64
The 64-bit xxHash with seed 0, which the shared conformance fixtures use to name memory and
account contents. Not a cryptographic hash.
-/

namespace XXHash

def p1 : UInt64 := 0x9E3779B185EBCA87
def p2 : UInt64 := 0xC2B2AE3D27D4EB4F
def p3 : UInt64 := 0x165667B19E3779F9
def p4 : UInt64 := 0x85EBCA77C2B2AE63
def p5 : UInt64 := 0x27D4EB2F165667C5

@[inline] def rotl (x : UInt64) (r : UInt64) : UInt64 := (x <<< r) ||| (x >>> (64 - r))

@[inline] def round (acc input : UInt64) : UInt64 := rotl (acc + input * p2) 31 * p1

@[inline] def merge (acc v : UInt64) : UInt64 := (acc ^^^ round 0 v) * p1 + p4

def hash64 (b : ByteArray) : UInt64 := Id.run do
  let seed : UInt64 := 0
  let n := b.size
  let stripes := n / 32
  let mut h : UInt64 := 0
  if stripes != 0 then
    let mut v1 := seed + p1 + p2
    let mut v2 := seed + p2
    let mut v3 := seed
    let mut v4 := seed - p1
    for hk : k in [0:stripes] do
      have : k < n / 32 := hk.upper
      have : 32 * k + 32 ≤ n := by omega
      v1 := round v1 (Wire.u64 b (32 * k))
      v2 := round v2 (Wire.u64 b (32 * k + 8))
      v3 := round v3 (Wire.u64 b (32 * k + 16))
      v4 := round v4 (Wire.u64 b (32 * k + 24))
    h := rotl v1 1 + rotl v2 7 + rotl v3 12 + rotl v4 18
    h := merge (merge (merge (merge h v1) v2) v3) v4
  else
    h := seed + p5
  h := h + n.toUInt64
  -- what is left after the stripes: words of eight bytes, then perhaps four, then single bytes
  let base := 32 * stripes
  let words := (n - base) / 8
  for hk : k in [0:words] do
    have : k < (n - base) / 8 := hk.upper
    have : base + 8 * k + 8 ≤ n := by omega
    h := rotl (h ^^^ round 0 (Wire.u64 b (base + 8 * k))) 27 * p1 + p4
  let o := base + 8 * words
  let four := n - o >= 4
  if four then
    h := rotl (h ^^^ (Wire.u32 b o * p1)) 23 * p2 + p3
  let rest := if four then o + 4 else o
  for hk : k in [0:n - rest] do
    have : k < n - rest := hk.upper
    h := rotl (h ^^^ (Wire.u8 b (rest + k) * p5)) 11 * p1
  h := (h ^^^ (h >>> 33)) * p2
  h := (h ^^^ (h >>> 29)) * p3
  return h ^^^ (h >>> 32)

end XXHash
