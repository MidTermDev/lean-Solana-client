import Fast

/-!
# Modular exponentiation of big numbers

`sol_big_mod_exp` (SIMD-0529) raises a number of up to 512 bytes to a power of up to 512 bytes modulo an
odd number of up to 512 bytes, all little-endian. An odd modulus allows Montgomery's method: numbers are
kept multiplied by R = 2^(32n), n the modulus's digits, and a product is brought back into range with
multiplications only. A number is its 32-bit digits, least significant first, each in a 64-bit word, so
that the product of two digits and two more digits never overflows.
-/

namespace BigModExp

abbrev Num := Array UInt64

def digit (a : Num) (i : Nat) : UInt64 := if h : i < a.size then a[i] else 0

def put (a : Num) (i : Nat) (v : UInt64) : Num := if h : i < a.size then a.set i v h else a

/-- `b` (little-endian bytes) as `n` digits, cut or padded. -/
def ofBytes (b : ByteArray) (n : Nat) : Num := Id.run do
  let mut out : Num := Array.emptyWithCapacity n
  for i in [0:n] do
    let mut d : UInt64 := 0
    for k in [0:4] do
      let at_ := 4 * i + k
      d := d ||| ((if h : at_ < b.size then b[at_] else 0).toUInt64 <<< (8 * k).toUInt64)
    out := out.push d
  return out

/-- `a` as `size` little-endian bytes. -/
def toBytes (a : Num) (size : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity size
  for i in [0:size] do
    out := out.push ((digit a (i / 4) >>> (8 * (i % 4)).toUInt64) &&& 0xFF).toUInt8
  return out

/-- Is `a` at least `m` (both of `m`'s length, `a` perhaps with one digit more)? -/
def atLeast (a m : Num) : Bool := Id.run do
  if digit a m.size != 0 then
    return true
  for k in [0:m.size] do
    let i := m.size - 1 - k
    if digit a i != digit m i then
      return digit a i > digit m i
  return true

/-- `a - m`, `a` being at least `m`, in `m`'s length. -/
def sub (a m : Num) : Num := Id.run do
  let mut out : Num := Array.emptyWithCapacity m.size
  let mut borrow : UInt64 := 0
  for i in [0:m.size] do
    let x := digit a i
    let y := digit m i + borrow
    out := out.push ((x - y) &&& 0xFFFFFFFF)
    borrow := if x < y then 1 else 0
  return out

/-- `2a + bit` modulo `m`, for `a` below `m`. -/
def doubleMod (a m : Num) (bit : UInt64) : Num := Id.run do
  let mut out : Num := Array.emptyWithCapacity (m.size + 1)
  let mut carry := bit
  for i in [0:m.size] do
    let x := 2 * digit a i + carry
    out := out.push (x &&& 0xFFFFFFFF)
    carry := x >>> 32
  out := out.push carry
  return if atLeast out m then sub out m else out.pop

/-- `a · b · R⁻¹` modulo `m` (both below `m`; `minv` is `-m⁻¹` modulo 2^32). -/
def mul (a b m : Num) (minv : UInt64) : Num := Id.run do
  let n := m.size
  let mut t : Num := Array.replicate (n + 2) 0
  for i in [0:n] do
    let bi := digit b i
    let mut carry : UInt64 := 0
    for j in [0:n] do
      let x := digit t j + digit a j * bi + carry
      t := put t j (x &&& 0xFFFFFFFF)
      carry := x >>> 32
    let top := digit t n + carry
    t := put (put t n (top &&& 0xFFFFFFFF)) (n + 1) (top >>> 32)
    let u := (digit t 0 * minv) &&& 0xFFFFFFFF
    carry := (digit t 0 + u * digit m 0) >>> 32
    for j in [1:n] do
      let x := digit t j + u * digit m j + carry
      t := put t (j - 1) (x &&& 0xFFFFFFFF)
      carry := x >>> 32
    let last := digit t n + carry
    t := put (put t (n - 1) (last &&& 0xFFFFFFFF)) n (digit t (n + 1) + (last >>> 32))
  let mut out : Num := Array.emptyWithCapacity (n + 1)
  for i in [0:n + 1] do
    out := out.push (digit t i)
  return if atLeast out m then sub out m else out.pop

/-- `base ^ exponent mod modulus` (little-endian bytes), as many bytes as the modulus has; none if the
modulus is empty, even, 0 or 1. An exponent of zero gives 1. -/
def run (base exponent modulus : ByteArray) : Option ByteArray := Id.run do
  let n := (modulus.size + 3) / 4
  let m := ofBytes modulus n
  if n == 0 || digit m 0 &&& 1 == 0 then
    return none
  let mut big := false
  for i in [1:n] do
    if digit m i != 0 then
      big := true
  if !big && digit m 0 == 1 then
    return none
  -- -m⁻¹ mod 2^32, by Newton's iteration
  let mut inv : UInt64 := 1
  for _ in [0:5] do
    inv := (inv * (2 - digit m 0 * inv)) &&& 0xFFFFFFFF
  let minv := (0x100000000 - inv) &&& 0xFFFFFFFF
  -- R mod m and R² mod m by doubling; the base reduced bit by bit, most significant first
  let zero : Num := Array.replicate n 0
  let mut r := doubleMod zero m 1
  for _ in [0:32 * n] do
    r := doubleMod r m 0
  let mut r2 := r
  for _ in [0:32 * n] do
    r2 := doubleMod r2 m 0
  let mut b := zero
  for k in [0:8 * base.size] do
    let i := 8 * base.size - 1 - k
    let byte := if h : i / 8 < base.size then base[i / 8] else 0
    b := doubleMod b m ((byte >>> (i % 8).toUInt8) &&& 1).toUInt64
  -- left to right over the exponent's bits, in Montgomery form
  let bm := mul b r2 m minv
  let mut x := r
  for k in [0:8 * exponent.size] do
    let i := 8 * exponent.size - 1 - k
    let byte := if h : i / 8 < exponent.size then exponent[i / 8] else 0
    x := mul x x m minv
    if (byte >>> (i % 8).toUInt8) &&& 1 == 1 then
      x := mul x bm m minv
  let one : Num := put (Array.replicate n 0) 0 1
  return some (toBytes (mul x one m minv) modulus.size)

/-- What the operation costs, before it is divided by 189 (SIMD-0529). -/
def cost (baseLen modulusLen : UInt64) (exponent : ByteArray) : UInt64 := Id.run do
  let l := max baseLen modulusLen
  let mult := if l <= 64 then l * l else if l <= 1024 then l * l / 4 + 96 * l - 3072 else l * l / 16 + 480 * l - 199680
  let mut one := exponent.size != 0 && (if h : 0 < exponent.size then exponent[0] == 1 else false)
  for hi : i in [1:exponent.size] do
    if exponent[i] != 0 then
      one := false
  if one then
    return mult * 15
  -- the index of the highest set bit, of the last 32 bytes when there are more (most significant last)
  let top := if exponent.size > 32 then 32 else exponent.size
  let mut high : UInt64 := 0
  let mut found := false
  for k in [0:top] do
    let byte := if h : exponent.size - 1 - k < exponent.size then exponent[exponent.size - 1 - k] else 0
    if byte != 0 && !found then
      let mut b : UInt64 := 7
      while (byte.toUInt64 >>> b) &&& 1 == 0 do
        b := b - 1
      high := (top - 1 - k).toUInt64 * 8 + b
      found := true
  let adj := if exponent.size > 32 then (exponent.size - 32).toUInt64 * 8 + high else high
  return mult * max adj 75

end BigModExp
