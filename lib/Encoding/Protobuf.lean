import Solana.Wire

/-!
# Protocol buffers, read
Enough of the wire format to read the conformance fixtures Agave and Firedancer share: a message is a
run of fields, each a key (field number × 8 + wire type) and then a varint (type 0), eight bytes (1), a
length and that many bytes (2), or four bytes (5). A message inside another is a field of type 2.
-/

namespace Protobuf

structure Field where
  number : UInt64
  /-- the wire type: 0 varint, 1 eight bytes, 2 length-delimited, 5 four bytes -/
  kind : UInt64
  /-- the value of a varint or fixed field -/
  int : UInt64
  /-- the bytes of a length-delimited field (a string, bytes, a message, or a packed list) -/
  bytes : ByteArray
  deriving Inhabited

/-- The fields of a message, in order; reading stops at anything malformed. -/
def fields (b : ByteArray) : Array Field := Id.run do
  let mut out : Array Field := Array.emptyWithCapacity 16
  let mut o := 0
  -- (each step is taken only once what it reads is known to be there, so `o` never passes the end)
  while h : o < b.size do
    let n := Wire.varintLen b o
    if n == 0 || n > b.size - o then return out
    let key := Wire.varint b o
    let at_ := o + n
    let kind := key &&& 7
    if kind == 0 then
      let m := Wire.varintLen b at_
      if m == 0 || m > b.size - at_ then return out
      out := out.push ⟨key >>> 3, 0, Wire.varint b at_, ByteArray.empty⟩
      o := at_ + m
    else if kind == 1 then
      if 8 > b.size - at_ then return out
      out := out.push ⟨key >>> 3, 1, Wire.u64 b at_, ByteArray.empty⟩
      o := at_ + 8
    else if kind == 5 then
      if 4 > b.size - at_ then return out
      out := out.push ⟨key >>> 3, 5, Wire.u32 b at_, ByteArray.empty⟩
      o := at_ + 4
    else if kind == 2 then
      let m := Wire.varintLen b at_
      if m == 0 || m > b.size - at_ then return out
      let len := Wire.varint b at_
      let start := at_ + m
      if len.toNat > b.size - start then return out
      out := out.push ⟨key >>> 3, 2, 0, b.extract start (start + len.toNat)⟩
      o := start + len.toNat
    else
      return out
  return out

/-- The last value of field `n` (as proto3 has it: a field given twice takes the later), or 0. -/
def int (fs : Array Field) (n : UInt64) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  for f in fs do
    if f.number == n then v := f.int
  return v

/-- The bytes of field `n`, or none. -/
def bytes (fs : Array Field) (n : UInt64) : ByteArray := Id.run do
  let mut v := ByteArray.empty
  for f in fs do
    if f.number == n then v := f.bytes
  return v

/-- Every occurrence of field `n` (a repeated field), each as its bytes. -/
def all (fs : Array Field) (n : UInt64) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := Array.emptyWithCapacity 8
  for f in fs do
    if f.number == n then out := out.push f.bytes
  return out

/-- A repeated fixed64 field, packed (one run of bytes) or not. -/
def fixed64s (fs : Array Field) (n : UInt64) : Array UInt64 := Id.run do
  let mut out : Array UInt64 := Array.emptyWithCapacity 64
  for f in fs do
    if f.number == n then
      if f.kind == 1 then out := out.push f.int
      else
        for k in [0:f.bytes.size / 8] do
          out := out.push (Wire.u64 f.bytes (8 * k))
  return out

end Protobuf
