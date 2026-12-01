import Crypto.BigModExp
import Encoding.Hex

/-! `sol_big_mod_exp` (SIMD-0529): modular exponentiation of little-endian numbers of up to 512 bytes, and
what it costs. The results were checked against Python's `pow`. -/

/-- Little-endian bytes of a number given most significant first in hex. -/
def le (hex : String) : ByteArray := Id.run do
  let b := Hex.decode hex
  let mut out := ByteArray.emptyWithCapacity b.size
  for k in [0:b.size] do
    out := out.push (b.get! (b.size - 1 - k))
  return out

def rep (c : String) (n : Nat) : String := Id.run do
  let mut out := ""
  for _ in [0:n] do
    out := out ++ c
  return out

/-- The result, most significant first in hex, or "refused". -/
def show_ (r : Option ByteArray) : String :=
  match r with
  | none => "refused"
  | some b => Hex.encode (le (Hex.encode b))

def main : IO Unit := do
  IO.println s!"3^5 mod 7: {show_ (BigModExp.run (le "03") (le "05") (le "07"))}"
  IO.println s!"0^0 mod 9: {show_ (BigModExp.run (le "00") ByteArray.empty (le "09"))}"
  IO.println s!"a base longer than the modulus, 2^128+5 to the 65537 mod 1000003: {show_ (BigModExp.run (le "0100000000000000000000000000000005") (le "010001") (le "0f4243"))}"
  IO.println s!"an even modulus: {show_ (BigModExp.run (le "03") (le "05") (le "08"))}; 1: {show_ (BigModExp.run (le "03") (le "05") (le "01"))}; empty: {show_ (BigModExp.run (le "03") (le "05") ByteArray.empty)}"
  -- RSA-2048 sized: a 256-byte modulus, the exponent 65537
  let m := le ("c" ++ rep "7" 510 ++ "b")
  let b := le ("1234" ++ rep "a" 500 ++ "99")
  IO.println s!"a 2048-bit modulus, exponent 65537: {show_ (BigModExp.run b (le "010001") m)}"
  IO.println s!"the same, the exponent the modulus less 2: {show_ (BigModExp.run b (le ("c" ++ rep "7" 510 ++ "9")) m)}"
  -- costs (before dividing by 189)
  IO.println s!"costs: 65537 on 256 bytes {BigModExp.cost 1 256 (le "010001")}; exponent 1 {BigModExp.cost 1 256 (le "01")}; 64 bytes, exponent 2^300 {BigModExp.cost 64 64 ((Fast.pushZeros ByteArray.empty 37).push 16)}"
