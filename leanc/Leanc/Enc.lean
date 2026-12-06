import Leanc.Base
/-! The x86-64 encoders over `ByteArray`, the three fixed snippets, the SHA-256 block (C: gen.c). Pure and total.

Every number is a `UInt64`: registers, opcodes, and displacements and immediates in two's complement (C's
`i64`). Each encoder appends to the buffer it is given and returns it; none is marked inline (an inlined
encoder loses the in-place append). What needs the generator's state (labels, fixups, `patch8`'s limit,
`truncate`'s register test) is in `GenBase.lean`. -/
namespace Leanc

def R.rax : UInt64 := 0
def R.rcx : UInt64 := 1
def R.rdx : UInt64 := 2
def R.rbx : UInt64 := 3
def R.rsp : UInt64 := 4
def R.rbp : UInt64 := 5
def R.rsi : UInt64 := 6
def R.rdi : UInt64 := 7
def R.r8 : UInt64 := 8
def R.r9 : UInt64 := 9
def R.r10 : UInt64 := 10
def R.r11 : UInt64 := 11

def CC.o : UInt64 := 0
def CC.no : UInt64 := 1
def CC.b : UInt64 := 2
def CC.ae : UInt64 := 3
def CC.e : UInt64 := 4
def CC.ne : UInt64 := 5
def CC.be : UInt64 := 6
def CC.a : UInt64 := 7

def ALU.add : UInt64 := 0
def ALU.or : UInt64 := 1
def ALU.adc : UInt64 := 2
def ALU.sbb : UInt64 := 3
def ALU.and : UInt64 := 4
def ALU.sub : UInt64 := 5
def ALU.xor : UInt64 := 6
def ALU.cmp : UInt64 := 7

/-- No second opcode byte (C passes -1). -/
def Enc.no : UInt64 := 0xFFFFFFFFFFFFFFFF

def Enc.u32 (b : ByteArray) (v : UInt64) : ByteArray :=   -- C: util.c 118
  (((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

def Enc.u64 (b : ByteArray) (v : UInt64) : ByteArray :=   -- C: util.c 119
  Enc.u32 (Enc.u32 b v) (v >>> 32)

/-- Four bytes little-endian at `i`, over what is already there (a fixup, the frame size). -/
def Enc.put32 (b : ByteArray) (i : Nat) (v : UInt64) : ByteArray :=
  (((b.set! i v.toUInt8).set! (i + 1) (v >>> 8).toUInt8).set! (i + 2) (v >>> 16).toUInt8).set! (i + 3) (v >>> 24).toUInt8

-- ---------------------------------------------------------------- the core forms

def Enc.modrmMem (b : ByteArray) (reg base disp : UInt64) : ByteArray :=   -- C: gen.c 70-77
  let r := reg &&& 7
  let bs := base &&& 7
  let md : UInt64 := if disp == 0 && bs != 5 then 0 else if disp + 128 < 256 then 1 else 2
  let b := b.push ((md <<< 6) ||| (r <<< 3) ||| bs).toUInt8
  let b := if bs == 4 then b.push 0x24 else b
  if md == 1 then b.push disp.toUInt8 else if md == 2 then Enc.u32 b disp else b

/-- `op reg, [base + disp]`; `op1` is `Enc.no` for a one-byte opcode. -/
def Enc.insMem (b : ByteArray) (w op0 op1 reg base disp : UInt64) : ByteArray :=   -- C: gen.c 80-86
  let wide : UInt64 := if w != 0 then 8 else 0
  let rex := wide ||| ((reg >>> 3) <<< 2) ||| (base >>> 3) ||| 0x40
  let b := if rex != 0x40 then b.push rex.toUInt8 else b
  let b := b.push op0.toUInt8
  let b := if op1 != Enc.no then b.push op1.toUInt8 else b
  Enc.modrmMem b reg base disp

def Enc.insRR (b : ByteArray) (w op0 op1 reg rm : UInt64) : ByteArray :=   -- C: gen.c 88-94
  let wide : UInt64 := if w != 0 then 8 else 0
  let rex := wide ||| ((reg >>> 3) <<< 2) ||| (rm >>> 3) ||| 0x40
  let b := if rex != 0x40 then b.push rex.toUInt8 else b
  let b := b.push op0.toUInt8
  let b := if op1 != Enc.no then b.push op1.toUInt8 else b
  b.push (((reg &&& 7) <<< 3) ||| (rm &&& 7) ||| 0xC0).toUInt8

/-- `op reg, [base + idx * 2^scale + disp8]`. -/
def Enc.insIdx (b : ByteArray) (w op0 op1 reg base idx scale disp : UInt64) : ByteArray :=   -- C: gen.c 97-105
  let wide : UInt64 := if w != 0 then 8 else 0
  let rex := wide ||| ((reg >>> 3) <<< 2) ||| ((idx >>> 3) <<< 1) ||| (base >>> 3) ||| 0x40
  let b := if rex != 0x40 then b.push rex.toUInt8 else b
  let b := b.push op0.toUInt8
  let b := if op1 != Enc.no then b.push op1.toUInt8 else b
  let b := b.push (((reg &&& 7) <<< 3) ||| 4 ||| 0x40).toUInt8
  let b := b.push ((scale <<< 6) ||| ((idx &&& 7) <<< 3) ||| (base &&& 7)).toUInt8
  b.push disp.toUInt8

-- ---------------------------------------------------------------- the derived encoders

def Enc.movRM (b : ByteArray) (reg base disp : UInt64) : ByteArray :=   -- C: gen.c 107
  Enc.insMem b 1 0x8B Enc.no reg base disp

def Enc.movMR (b : ByteArray) (base disp reg : UInt64) : ByteArray :=   -- C: gen.c 108
  Enc.insMem b 1 0x89 Enc.no reg base disp

def Enc.movRR (b : ByteArray) (dst src : UInt64) : ByteArray :=   -- C: gen.c 109-111
  if dst != src then Enc.insRR b 1 0x89 Enc.no src dst else b

/-- A constant load that leaves the flags alone. -/
def Enc.movRI (b : ByteArray) (reg imm : UInt64) : ByteArray :=   -- C: gen.c 113-123
  if imm <= 0xffffffff then
    let b := if reg >>> 3 != 0 then b.push 0x41 else b
    Enc.u32 (b.push ((reg &&& 7) ||| 0xB8).toUInt8) imm
  else
    Enc.u64 ((b.push ((reg >>> 3) ||| 0x48).toUInt8).push ((reg &&& 7) ||| 0xB8).toUInt8) imm

def Enc.storeImm (b : ByteArray) (base disp imm : UInt64) : ByteArray :=   -- C: gen.c 124-127
  Enc.u32 (Enc.insMem b 1 0xC7 Enc.no 0 base disp) imm

def Enc.pushR (b : ByteArray) (reg : UInt64) : ByteArray :=   -- C: gen.c 128-131
  let b := if reg >>> 3 != 0 then b.push 0x41 else b
  b.push ((reg &&& 7) ||| 0x50).toUInt8

def Enc.popR (b : ByteArray) (reg : UInt64) : ByteArray :=   -- C: gen.c 132-135
  let b := if reg >>> 3 != 0 then b.push 0x41 else b
  b.push ((reg &&& 7) ||| 0x58).toUInt8

def Enc.pushImm (b : ByteArray) (imm : UInt64) : ByteArray :=   -- C: gen.c 136-139
  Enc.u32 (b.push 0x68) imm

def Enc.aluRR (b : ByteArray) (op dst src : UInt64) : ByteArray :=   -- C: gen.c 140
  Enc.insRR b 1 ((op <<< 3) ||| 1) Enc.no src dst

def Enc.aluRM (b : ByteArray) (op reg base disp : UInt64) : ByteArray :=   -- C: gen.c 141
  Enc.insMem b 1 ((op <<< 3) ||| 3) Enc.no reg base disp

def Enc.aluRI (b : ByteArray) (op reg imm : UInt64) : ByteArray :=   -- C: gen.c 142-150
  if imm + 128 < 256 then (Enc.insRR b 1 0x83 Enc.no op reg).push imm.toUInt8
  else Enc.u32 (Enc.insRR b 1 0x81 Enc.no op reg) imm

def Enc.testRR (b : ByteArray) (x y : UInt64) : ByteArray :=   -- C: gen.c 151
  Enc.insRR b 1 0x85 Enc.no y x

/-- `kind` 4 is shl, 5 shr. -/
def Enc.shiftRI (b : ByteArray) (w kind reg n : UInt64) : ByteArray :=   -- C: gen.c 152-155
  (Enc.insRR b w 0xC1 Enc.no kind reg).push n.toUInt8

def Enc.shiftCL (b : ByteArray) (w kind reg : UInt64) : ByteArray :=   -- C: gen.c 156
  Enc.insRR b w 0xD3 Enc.no kind reg

/-- `setcc al; movzx eax, al`. -/
def Enc.setccMovzx (b : ByteArray) (cc : UInt64) : ByteArray :=   -- C: gen.c 157-160
  (((((b.push 0x0F).push (cc ||| 0x90).toUInt8).push 0xC0).push 0x0F).push 0xB6).push 0xC0

def Enc.cmov (b : ByteArray) (cc dst src : UInt64) : ByteArray :=   -- C: gen.c 161
  Enc.insRR b 1 0x0F (cc ||| 0x40) dst src

/-- A short forward jump; the place to patch is the end of the result (C returns `code.len`). -/
def Enc.jcc8 (b : ByteArray) (cc : UInt64) : ByteArray :=   -- C: gen.c 174-177
  (b.push (cc ||| 0x70).toUInt8).push 0

def Enc.jmp8 (b : ByteArray) : ByteArray :=   -- C: gen.c 178-181
  (b.push 0xEB).push 0

def Enc.incMem (b : ByteArray) (base : UInt64) : ByteArray :=   -- C: gen.c 187
  Enc.insMem b 1 0xFF Enc.no 0 base 0

def Enc.decMem (b : ByteArray) (base : UInt64) : ByteArray :=   -- C: gen.c 188
  Enc.insMem b 1 0xFF Enc.no 1 base 0

/-- C fault: the CPU sign-extends the byte, so a tag of 128..255 never compares equal (codegen-1 4.2). -/
def Enc.cmpMemImm8 (b : ByteArray) (base disp imm : UInt64) : ByteArray :=   -- C: gen.c 189-192
  (Enc.insMem b 1 0x83 Enc.no 7 base disp).push imm.toUInt8

/-- `eax` = the value zero-extended from `bits`; other widths emit nothing. -/
def Enc.truncate (b : ByteArray) (reg bits : UInt64) : ByteArray :=   -- C: gen.c 194-201
  if bits == 32 then Enc.insRR b 0 0x89 Enc.no reg reg
  else if bits == 16 then Enc.insRR b 0 0x0F 0xB7 reg reg
  else if bits == 8 then Enc.insRR b 0 0x0F 0xB6 reg reg
  else b

-- ---------------------------------------------------------------- SSE

/-- An SSE instruction on two xmm registers: an optional prefix, 0F, an optional second map byte, the opcode. -/
def Enc.sseRR (b : ByteArray) (pfx map op reg rm : UInt64) : ByteArray :=   -- C: gen.c 734-741
  let b := if pfx != 0 then b.push pfx.toUInt8 else b
  let b := if reg > 7 || rm > 7 then b.push (((reg >>> 3) <<< 2) ||| (rm >>> 3) ||| 0x40).toUInt8 else b
  let b := b.push 0x0F
  let b := if map != 0 then b.push map.toUInt8 else b
  (b.push op.toUInt8).push (((reg &&& 7) <<< 3) ||| (rm &&& 7) ||| 0xC0).toUInt8

/-- The same with the second operand at `[base + disp8]`, base rsi or rdi. -/
def Enc.sseRM (b : ByteArray) (pfx map op reg base disp : UInt64) : ByteArray :=   -- C: gen.c 742-749
  let b := if pfx != 0 then b.push pfx.toUInt8 else b
  let b := if reg > 7 then b.push 0x44 else b
  let b := b.push 0x0F
  let b := if map != 0 then b.push map.toUInt8 else b
  ((b.push op.toUInt8).push (((reg &&& 7) <<< 3) ||| base ||| 0x40).toUInt8).push disp.toUInt8

/-- The same with the second operand at offset `target` of the code, addressed from rip. -/
def Enc.sseAt (b : ByteArray) (pfx map op reg : UInt64) (target : Nat) : ByteArray :=   -- C: gen.c 750-757
  let b := if pfx != 0 then b.push pfx.toUInt8 else b
  let b := if reg > 7 then b.push 0x44 else b
  let b := b.push 0x0F
  let b := if map != 0 then b.push map.toUInt8 else b
  let b := (b.push op.toUInt8).push (((reg &&& 7) <<< 3) ||| 0x05).toUInt8
  Enc.u32 b (target.toUInt64 - (b.size + 4).toUInt64)

-- ---------------------------------------------------------------- SHA-256

def Enc.sha256K : Array UInt32 := #[   -- C: gen.c 764-772
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

-- C's local macros of gen_sha256 (gen.c 774-779).
def Enc.movdqa (b : ByteArray) (d s : UInt64) : ByteArray := Enc.sseRR b 0x66 0 0x6F d s
def Enc.pshufd (b : ByteArray) (d s i : UInt64) : ByteArray := (Enc.sseRR b 0x66 0 0x70 d s).push i.toUInt8
def Enc.palignr (b : ByteArray) (d s i : UInt64) : ByteArray := (Enc.sseRR b 0x66 0x3A 0x0F d s).push i.toUInt8
def Enc.pblendw (b : ByteArray) (d s i : UInt64) : ByteArray := (Enc.sseRR b 0x66 0x3A 0x0E d s).push i.toUInt8
def Enc.paddd (b : ByteArray) (d s : UInt64) : ByteArray := Enc.sseRR b 0x66 0 0xFE d s
def Enc.rnds2 (b : ByteArray) (d s : UInt64) : ByteArray := Enc.sseRR b 0 0x38 0xCB d s

/-- One round group of the block: rounds 4i to 4i+3, message words `m`, `next`, `last` (C: the loop body). -/
def Enc.sha256Round (b0 : ByteArray) (i : UInt64) (k : Nat) : ByteArray := Id.run do   -- C: gen.c 805-819
  let m := 3 + i % 4
  let next := 3 + (i + 1) % 4
  let last := 3 + (i + 3) % 4
  let mut b := b0
  if i < 4 then
    b := Enc.sseRM b 0xF3 0 0x6F m R.rsi (16 * i)
    b := Enc.sseRR b 0x66 0x38 0x00 m 8   -- pshufb: the words are big-endian
  b := Enc.sseAt b 0xF3 0 0x6F 0 (k + 16 * i.toNat)
  b := Enc.paddd b 0 m
  b := Enc.rnds2 b 2 1
  if i >= 3 && i <= 14 then
    b := Enc.palignr (Enc.movdqa b 7 m) 7 last 4
    b := Enc.sseRR (Enc.paddd b next 7) 0 0x38 0xCD next m   -- sha256msg2
  b := Enc.rnds2 (Enc.pshufd b 0 0 0x0E) 1 2
  if i >= 1 && i <= 12 then
    b := Enc.sseRR b 0 0x38 0xCC last m   -- sha256msg1
  return b

/-- SHA-256's compression function by the SHA instructions: rdi = the eight words of state, rsi = the
data, rcx = how many 64-byte blocks. 1,112 bytes that refer only to themselves: the same at every site.
Registers: MSG 0, S0 1, S1 2, M0..M3 3..6, TMP 7, MASK 8, SAVE0 9, SAVE1 10. -/
def Enc.sha256Block (b0 : ByteArray) : ByteArray := Id.run do   -- C: gen.c 763-839
  let mut b := Enc.u32 (b0.push 0xE9) (64 * 4 + 16)   -- over the constants
  let k := b.size
  for c in Enc.sha256K do
    b := Enc.u32 b c.toUInt64
  let mask := b.size
  b := Enc.u32 (Enc.u32 (Enc.u32 (Enc.u32 b 0x00010203) 0x04050607) 0x08090a0b) 0x0c0d0e0f
  b := Enc.insRR b 1 0x85 Enc.no R.rcx R.rcx   -- test rcx, rcx
  b := Enc.u32 ((b.push 0x0F).push 0x84) 0
  let noneAt := b.size
  b := ((b.push 0xC5).push 0xF8).push 0x77   -- vzeroupper
  b := Enc.sseRM b 0xF3 0 0x6F 7 R.rdi 0   -- movdqu: DCBA
  b := Enc.sseRM b 0xF3 0 0x6F 2 R.rdi 16   -- HGFE
  b := Enc.pshufd b 7 7 0xB1   -- CDAB
  b := Enc.pshufd b 2 2 0x1B   -- EFGH
  b := Enc.movdqa b 1 7
  b := Enc.palignr b 1 2 8   -- ABEF
  b := Enc.pblendw b 2 7 0xF0   -- CDGH
  b := Enc.sseAt b 0xF3 0 0x6F 8 mask
  let top := b.size
  b := Enc.movdqa (Enc.movdqa b 9 1) 10 2
  for i in [0:16] do
    b := Enc.sha256Round b i.toUInt64 k
  b := Enc.paddd (Enc.paddd b 1 9) 2 10
  b := Enc.aluRI (Enc.aluRI b ALU.add R.rsi 64) ALU.sub R.rcx 1
  b := (b.push 0x0F).push 0x85
  b := Enc.u32 b (top.toUInt64 - (b.size + 4).toUInt64)
  b := Enc.pshufd b 7 1 0x1B   -- FEBA
  b := Enc.pshufd b 2 2 0xB1   -- DCHG
  b := Enc.movdqa b 1 7
  b := Enc.pblendw b 1 2 0xF0   -- DCBA
  b := Enc.palignr b 2 7 8   -- HGFE
  b := Enc.sseRM b 0xF3 0 0x7F 1 R.rdi 0
  b := Enc.sseRM b 0xF3 0 0x7F 2 R.rdi 16
  let d := (b.size - noneAt).toUInt64
  return Enc.put32 b (noneAt - 4) d

-- ---------------------------------------------------------------- the three fixed snippets

/-- Copies rcx bytes from rsi to rdi; the regions must not overlap. Up to 512 bytes go sixteen at a time:
      cmp rcx, 16 / jb 3f / cmp rcx, 512 / ja 5f
      movdqu xmm1, [rsi+rcx-16] / lea rdx, [rdi+rcx-16]        ; the last sixteen, and where they go
  1:  movdqu xmm0, [rsi] / movdqu [rdi], xmm0 / add rsi, 16 / add rdi, 16 / sub rcx, 16
      cmp rcx, 16 / jae 1b / movdqu [rdx], xmm1 / jmp 9f
  3:  cmp rcx, 8 / jb 5f                                       ; 8 to 15: two words that may overlap
      mov rax, [rsi] / mov rdx, [rsi+rcx-8] / mov [rdi], rax / mov [rdi+rcx-8], rdx / jmp 9f
  5:  rep movsb
  9: -/
def Enc.codeMove : ByteArray :=   -- C: gen.c 853-858
  unhex "
  48 83 F9 10 72 34 48 81 F9 00 02 00 00 77 43 F3 0F 6F 4C 0E F0 48 8D 54 0F F0 F3 0F 6F 06 F3 0F 7F 07
  48 83 C6 10 48 83 C7 10 48 83 E9 10 48 83 F9 10 73 E6 F3 0F 7F 0A EB 1A 48 83 F9 08 72 12 48 8B 06 48
  8B 54 0E F8 48 89 07 48 89 54 0F F8 EB 02 F3 A4".toUTF8

/-- rax = how many of the rcx bytes at rsi, from the first on, are zero:
      xor eax, eax / pxor xmm1, xmm1
  1:  lea rdx, [rax+16] / cmp rdx, rcx / ja 3f
      movdqu xmm0, [rsi+rax] / pcmpeqb xmm0, xmm1 / pmovmskb edx, xmm0    ; a bit for each zero byte
      cmp edx, 0xFFFF / jne 2f / add rax, 16 / jmp 1b
  2:  not edx / bsf edx, edx / add rax, rdx / jmp 9f
  3:  cmp rax, rcx / jae 9f / cmp byte [rsi+rax], 0 / jne 9f / inc rax / jmp 3b
  9: -/
def Enc.codeZerorun : ByteArray :=   -- C: gen.c 868-872
  unhex "
  31 C0 66 0F EF C9 48 8D 50 10 48 39 CA 77 25 F3 0F 6F 04 06 66 0F 74 C1 66 0F D7 D0 81 FA FF FF 00 00
  75 06 48 83 C0 10 EB DC F7 D2 0F BC D2 48 01 D0 EB 10 48 39 C8 73 0B 80 3C 06 00 75 05 48 FF C0 EB F0".toUTF8

/-- rax = how many of the rcx bytes at rsi, from the first on, are not zero: the same, looking for the
first zero byte (`test edx, edx / jnz 2f`, and no `not`; `je 9f` in the byte loop). -/
def Enc.codePlainrun : ByteArray :=   -- C: gen.c 876-880
  unhex "
  31 C0 66 0F EF C9 48 8D 50 10 48 39 CA 77 1F F3 0F 6F 04 06 66 0F 74 C1 66 0F D7 D0 85 D2 75 06
  48 83 C0 10 EB E0 0F BC D2 48 01 D0 EB 10 48 39 C8 73 0B 80 3C 06 00 74 05 48 FF C0 EB F0".toUTF8

end Leanc
