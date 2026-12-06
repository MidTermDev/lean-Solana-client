import Leanc.GenBase
/-! The vector operations, `Op.vec` (C: gen.c 1236-1334): AVX-512 on 64-byte slots of a byte array.
`Gen.opVec` (Gen.lean) evaluates the operands and makes the array unique; the functions here are what
is particular to vectors. -/
namespace Leanc

/-- The literal slot numbers of a vector operation (slot 0 the destination; eight, zeros after the last,
as C's `u64 slot[8] = {0}`) and the highest slot. -/
def Gen.vecSlots (p : Prog) (e : Nat) : IO (Array UInt64 × UInt64) := do   -- C: gen.c 1238-1250
  let x := p.exprs[e]!
  let which := x.num2
  let n := x.args.size
  let scalar := which == V.set32   -- the last argument is a number computed at run time
  let mut slot := Array.replicate 8 (0 : UInt64)
  for i in [1:n - (if scalar then 1 else 0)] do
    let a := p.exprs[x.argAt i]!
    if a.kind != EK.int then
      fatal (Bytes.dec "line ".toUTF8 x.line ++ ": the slots of a vector operation must be literal numbers".toUTF8)
    slot := slot.set! (i - 1) a.num
  -- (the last argument of some is a count or a selector, not a slot)
  let count := which == V.ror32 || which == V.srl64 || which == V.sll64 || which == V.xorror32 || which == V.shuf128
  let nslots := n - 1 - (if count || scalar then 1 else 0)
  let mut top : UInt64 := 0
  for i in [0:nslots] do
    if slot[i]! > top then top := slot[i]!
  if top > 4096 || (count && slot[nslots]! > 255) then
    fatal (Bytes.dec "line ".toUTF8 x.line ++ ": vector operand out of range".toUTF8)
  return (slot, top)

/-- `62 F0|mm p1 48 opc modrm disp32`: an EVEX.512 instruction on the slot `[rax + 24 + 64 s]`. -/
def Gen.evex (g : Gen) (mm p1 opc modrm s : UInt64) : Gen :=   -- C: gen.c 1267 (EVEX)
  ((((((g.b1 0x62).b1 (0xF0 ||| mm)).b1 p1).b1 0x48).b1 opc).b1 modrm).u32 (24 + 64 * s)

/-- The first four bytes of an instruction between registers with destination zmm `d`. -/
def Gen.vPre (g : Gen) (d : UInt64) : Gen :=   -- C: gen.c 1289-1291 (VRR, VADDM, VROR)
  (((g.b1 0x62).b1 0xF1).b1 ((0x05 : UInt64) ||| ((~~~d &&& 15) <<< 3))).b1 0x48

def Gen.vRR (g : Gen) (opc d s : UInt64) : Gen :=   -- C: gen.c 1289 (VRR): zmm_d = zmm_d opc zmm_s
  ((g.vPre d).b1 opc).b1 ((0xC0 : UInt64) ||| (d <<< 3) ||| s)

def Gen.vAddM (g : Gen) (d s : UInt64) : Gen :=   -- C: gen.c 1290 (VADDM): vpaddd zmm_d, zmm_d, [slot s]
  (((g.vPre d).b1 0xFE).b1 ((0x80 : UInt64) ||| (d <<< 3))).u32 (24 + 64 * s)

def Gen.vRor (g : Gen) (d n : UInt64) : Gen :=   -- C: gen.c 1291 (VROR): vprord zmm_d, zmm_d, n
  (((g.vPre d).b1 0x72).b1 (0xC0 ||| d)).b1 n

/-- Four ChaCha/BLAKE quarter rounds side by side: a, b, c, d in zmm0-3, the message words from memory. -/
def Gen.vQuarter (g0 : Gen) (s : Array UInt64) : Gen := Id.run do   -- C: gen.c 1285-1308
  let mut g := g0
  for r in [0:4] do g := g.evex 1 0xFE 0x6F ((0x80 : UInt64) ||| (r.toUInt64 <<< 3)) s[r]!
  g := (g.vRR 0xFE 0 1).vAddM 0 s[4]!   -- a += b + mx
  g := (g.vRR 0xEF 3 0).vRor 3 16       -- d = (d ^ a) >>> 16
  g := g.vRR 0xFE 2 3                   -- c += d
  g := (g.vRR 0xEF 1 2).vRor 1 12       -- b = (b ^ c) >>> 12
  g := (g.vRR 0xFE 0 1).vAddM 0 s[5]!   -- a += b + my
  g := (g.vRR 0xEF 3 0).vRor 3 8
  g := g.vRR 0xFE 2 3
  g := (g.vRR 0xEF 1 2).vRor 1 7
  for r in [1:4] do g := g.evex 1 0xFE 0x7F ((0x80 : UInt64) ||| (r.toUInt64 <<< 3)) s[r]!
  return g

/-- `VLOAD0(s[1])` then one operation from memory on `s[2]`: the two-operand shape of most cases. -/
def Gen.vBin (g : Gen) (p1 opc : UInt64) (s : Array UInt64) : Gen :=   -- C: gen.c 1274-1279
  (g.evex 1 0xFE 0x6F 0x80 s[1]!).evex 1 p1 opc 0x80 s[2]!

/-- The operation's instructions, with the array in rax; zmm0 then holds the result. -/
def Gen.vecOp (g : Gen) (w : UInt64) (s : Array UInt64) : IO Gen := do   -- C: gen.c 1270-1324
  if w == V.add32 then return g.vBin 0x7D 0xFE s   -- vpaddd
  if w == V.xor then return g.vBin 0x7D 0xEF s   -- vpxord
  if w == V.and then return g.vBin 0x7D 0xDB s   -- vpandd
  if w == V.add16 then return g.vBin 0x7D 0xFD s   -- vpaddw
  if w == V.sub16 then return g.vBin 0x7D 0xF9 s   -- vpsubw
  if w == V.add64 then return g.vBin 0xFD 0xD4 s   -- vpaddq
  if w == V.ror32 then return (g.evex 1 0x7D 0x72 0x80 s[1]!).b1 s[2]!   -- vprord zmm0, [a], n
  if w == V.srl64 then return (g.evex 1 0xFD 0x73 0x90 s[1]!).b1 s[2]!   -- vpsrlq zmm0, [a], n
  if w == V.sll64 then return (g.evex 1 0xFD 0x73 0xB0 s[1]!).b1 s[2]!   -- vpsllq zmm0, [a], n
  if w == V.madd52lo || w == V.madd52hi then   -- zmm0 = acc + the low (high) 52 bits of a * b
    let opc : UInt64 := if w == V.madd52lo then 0xB4 else 0xB5
    return ((g.evex 1 0xFE 0x6F 0x80 s[1]!).evex 1 0xFE 0x6F 0x88 s[2]!).evex 2 0xF5 opc 0x80 s[3]!
  if w == V.quarter32 then return g.vQuarter s
  if w == V.move then return g.evex 1 0xFE 0x6F 0x80 s[1]!
  if w == V.set32 then return (((((g.b1 0x62).b1 0xF2).b1 0x7D).b1 0x48).b1 0x7C).b1 0xC1   -- vpbroadcastd zmm0, ecx
  if w == V.add32x3 then return (g.vBin 0x7D 0xFE s).evex 1 0x7D 0xFE 0x80 s[3]!
  if w == V.xorror32 then return (g.vBin 0x7D 0xEF s).vRor 0 s[3]!   -- vprord zmm0, zmm0, n
  if w == V.unpckldq then return g.vBin 0x7D 0x62 s
  if w == V.unpckhdq then return g.vBin 0x7D 0x6A s
  if w == V.unpcklqdq then return g.vBin 0xFD 0x6C s
  if w == V.unpckhqdq then return g.vBin 0xFD 0x6D s
  if w == V.shuf128 then return ((g.evex 1 0xFE 0x6F 0x80 s[1]!).evex 3 0x7D 0x43 0x80 s[2]!).b1 s[3]!   -- vshufi32x4
  fatal (Bytes.dec "internal: vector operation ".toUTF8 w.toNat)
  return g

/-- The operation, then the store of zmm0 to the destination slot. -/
def Gen.vecOps (g0 : Gen) (which : UInt64) (s : Array UInt64) : IO Gen := do   -- C: gen.c 1266-1333
  let g ← g0.vecOp which s
  return g.evex 1 0xFE 0x7F 0x80 s[0]!   -- VSTORE0

end Leanc
