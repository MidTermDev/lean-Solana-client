import Leanc.Enc

/-!
# The x86-64 encoders against a decoder

`decode` reads one instruction of a family the encoders of `leanc/Leanc/Enc.lean` write: `push`/`pop` of a
register, and the 64-bit forms with a ModRM byte and a one-byte opcode (the eight ALU operations both ways,
`test`, `mov` both ways) on two registers or on a register and `[base + disp]`: REX, ModRM, SIB, no
displacement or one of 8 or 32 bits. It is written from the x86 encoding rules (fields taken apart with
`/` and `%`), not from the encoders. Checked by Lean's kernel, for all operands:

* `insRR_decode`, `insMem_decode`, `pushR_decode`, `popR_decode`: the bytes each encoder writes decode to
  the instruction it was given, and their number is the instruction's length. Registers are 0..15; a
  displacement must be a sign-extended 32-bit number (the encoder keeps its low 32 bits otherwise).
* `movRR_decode`, `testRR_decode`, `aluRR_decode`, `movRM_decode`, `movMR_decode`, `aluRM_decode`: the
  same for the encoders built on them.
* `insRR_appends`, `insMem_appends`: an encoder only appends to the buffer it is given, the same bytes
  whatever was there.
-/

namespace Leanc.Enc

/-- The instructions of the family decoded here; registers 0..15, numbers as the encoders take them. -/
inductive Ins where
  | push (r : UInt64)
  | pop (r : UInt64)
  | rr (op : Nat) (reg rm : UInt64)               -- REX.W op /r, both operands registers
  | mem (op : Nat) (reg base disp : UInt64)       -- REX.W op /r, the second operand [base + disp]
  deriving DecidableEq, Repr

/-- The number of little-endian bytes. -/
def le : List UInt8 → Nat
  | [] => 0
  | x :: xs => x.toNat + 256 * le xs

/-- A two's-complement number of `bits` bits as a word (sign extension). -/
def sext (v bits : Nat) : UInt64 :=
  if v < 2 ^ (bits - 1) then UInt64.ofNat v else UInt64.ofNat (v + 2^64 - 2^bits)

/-- The one-byte opcodes with a ModRM byte and no immediate that the encoders use: the eight ALU
operations both ways (`01 03 … 39 3B`), `test` (85), `mov` both ways (89, 8B). -/
def ModrmOp (op : Nat) : Prop := (op < 0x40 ∧ (op % 8 = 1 ∨ op % 8 = 3)) ∨ op = 0x85 ∨ op = 0x89 ∨ op = 0x8B

instance (op : Nat) : Decidable (ModrmOp op) := by unfold ModrmOp; infer_instance

/-- The memory operand of a ModRM byte `m` (mode 0..2) and what follows it: base, displacement, bytes.
No index (a SIB byte must say none), no rip-relative form. -/
def memOperand (B m : Nat) (rest : List UInt8) : Option (UInt64 × UInt64 × Nat) :=
  let (base, rest, n) := if m % 8 = 4 then
      match rest with
      | s :: r => if s.toNat / 8 % 8 = 4 then (some (B * 8 + s.toNat % 8), r, 1) else (none, r, 1)
      | [] => (none, [], 0)
    else (some (B * 8 + m % 8), rest, 0)
  match base with
  | none => none
  | some base =>
    if m / 64 = 0 then (if base % 8 = 5 then none else some (UInt64.ofNat base, 0, n))
    else if m / 64 = 1 then (match rest with | d :: _ => some (UInt64.ofNat base, sext d.toNat 8, n + 1) | [] => none)
    else if rest.length < 4 then none
    else some (UInt64.ofNat base, sext (le (rest.take 4)) 32, n + 4)

/-- Decodes the instruction at the start of `bytes`: the instruction and its length. -/
def decode (bytes : List UInt8) : Option (Ins × Nat) :=
  let (rex, body, n0) := match bytes with
    | x :: r => if x.toNat / 16 = 4 then (x.toNat % 16, r, 1) else (0, bytes, 0)
    | [] => (0, [], 0)
  let W := rex / 8
  let R := rex / 4 % 2
  let X := rex / 2 % 2
  let B := rex % 2
  match body with
  | [] => none
  | o :: rest =>
    let op := o.toNat
    if 0x50 ≤ op ∧ op < 0x58 ∧ W = 0 then some (.push (UInt64.ofNat (B * 8 + op - 0x50)), n0 + 1)
    else if 0x58 ≤ op ∧ op < 0x60 ∧ W = 0 then some (.pop (UInt64.ofNat (B * 8 + op - 0x58)), n0 + 1)
    else match rest with
    | [] => none
    | mm :: rest =>
      let m := mm.toNat
      if W ≠ 1 ∨ X ≠ 0 then none
      else if ModrmOp op then
        let reg := UInt64.ofNat (R * 8 + m / 8 % 8)
        if m / 64 = 3 then some (.rr op reg (UInt64.ofNat (B * 8 + m % 8)), n0 + 2)
        else (memOperand B m rest).map fun (base, disp, k) => (.mem op reg base disp, n0 + 2 + k)
      else none

theorem decode_rr (x o m : UInt8) (rest : List UInt8) (hx : x.toNat / 16 = 4) (hW : x.toNat % 16 / 8 = 1)
    (hX : x.toNat % 16 / 2 % 2 = 0) (hop : ModrmOp o.toNat) (hm : m.toNat / 64 = 3) :
    decode (x :: o :: m :: rest) = some (.rr o.toNat (UInt64.ofNat (x.toNat % 16 / 4 % 2 * 8 + m.toNat / 8 % 8))
      (UInt64.ofNat (x.toNat % 16 % 2 * 8 + m.toNat % 8)), 3) := by
  simp [decode, hx, hW, hX, hop, hm]

/-- A register below 16 is one of the sixteen. -/
theorem reg16 {P : UInt64 → Prop} (h : ∀ i : Fin 16, P (UInt64.ofNat i.val)) (r : UInt64) (hr : r < 16) : P r := by
  have := h ⟨r.toNat, by simpa [UInt64.lt_iff_toNat_lt] using hr⟩
  simpa using this

theorem push_toList (b : ByteArray) (x : UInt8) : (b.push x).data.toList = b.data.toList ++ [x] := by
  simp [ByteArray.push]

/-- The REX and ModRM bytes of two registers, field by field (all 256 pairs, by evaluation). -/
theorem rr_bytes : ∀ i j : Fin 16,
    let reg := UInt64.ofNat i.val
    let rm := UInt64.ofNat j.val
    let x := ((8 : UInt64) ||| ((reg >>> 3) <<< 2) ||| (rm >>> 3) ||| 0x40)
    let m := (((reg &&& 7) <<< 3) ||| (rm &&& 7) ||| 0xC0).toUInt8.toNat
    (x != 0x40) = true ∧ x.toUInt8.toNat / 16 = 4 ∧ x.toUInt8.toNat % 16 / 8 = 1 ∧
    x.toUInt8.toNat % 16 / 2 % 2 = 0 ∧ m / 64 = 3 ∧
    x.toUInt8.toNat % 16 / 4 % 2 * 8 + m / 8 % 8 = i.val ∧ x.toUInt8.toNat % 16 % 2 * 8 + m % 8 = j.val := by
  decide

theorem op_byte (op : UInt64) (h : ModrmOp op.toNat) : op.toUInt8.toNat = op.toNat := by
  unfold ModrmOp at h; simp; omega

theorem empty_toList : ByteArray.empty.data.toList = [] := rfl

theorem size_toList (b : ByteArray) : b.size = b.data.toList.length := rfl

theorem rr_list (op : UInt64) (i j : Fin 16) :
    (Enc.insRR .empty 1 op Enc.no (UInt64.ofNat i.val) (UInt64.ofNat j.val)).data.toList =
      [((8 : UInt64) ||| ((UInt64.ofNat i.val >>> 3) <<< 2) ||| (UInt64.ofNat j.val >>> 3) ||| 0x40).toUInt8,
       op.toUInt8, (((UInt64.ofNat i.val &&& 7) <<< 3) ||| (UInt64.ofNat j.val &&& 7) ||| (0xC0 : UInt64)).toUInt8] := by
  unfold Enc.insRR
  simp [show ((1 : UInt64) != 0) = true by decide, (rr_bytes i j).1]

theorem insRR_appends (b : ByteArray) (w op0 op1 reg rm : UInt64) :
    (Enc.insRR b w op0 op1 reg rm).data.toList = b.data.toList ++ (Enc.insRR .empty w op0 op1 reg rm).data.toList := by
  unfold Enc.insRR
  simp only
  repeat' split
  all_goals simp

/-- `insRR` with a 64-bit operation and a one-byte opcode writes REX, opcode, ModRM; they decode to it. -/
theorem insRR_decode (op reg rm : UInt64) (hop : ModrmOp op.toNat) (hr : reg < 16) (hm : rm < 16) :
    decode (Enc.insRR .empty 1 op Enc.no reg rm).data.toList =
      some (.rr op.toNat reg rm, (Enc.insRR .empty 1 op Enc.no reg rm).size) := by
  revert reg; apply reg16; intro i
  revert rm; apply reg16; intro j
  obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := rr_bytes i j
  rw [size_toList, rr_list, decode_rr _ _ _ _ h1 h2 h3 (by rw [op_byte _ hop]; exact hop) h4, h5, h6, op_byte _ hop]
  rfl

-- ---------------------------------------------------------------- numbers

theorem u32_toList (b : ByteArray) (v : UInt64) : (Enc.u32 b v).data.toList =
    b.data.toList ++ [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8] := by
  simp [Enc.u32]

theorem le_u32 (v : UInt64) : le [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8] =
    v.toNat % 2^32 := by
  simp [le, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; omega

theorem eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b := UInt64.toNat_inj.mp h

/-- A word that is a sign-extended byte comes back from its low byte. -/
theorem sext8 (v : UInt64) (h : v + 128 < 256) : sext (v.toNat % 256) 8 = v := by
  have := v.toNat_lt
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.reduceToNat] at h
  apply eq_of_toNat; simp only [sext]; split <;> simp_all <;> omega

/-- A word that is a sign-extended 32-bit number comes back from its low four bytes. -/
theorem sext32 (v : UInt64) (h : v + 0x80000000 < 0x100000000) :
    sext (le [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]) 32 = v := by
  have := v.toNat_lt
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.reduceToNat] at h
  rw [le_u32]; apply eq_of_toNat; simp only [sext]; split <;> simp_all <;> omega

-- ---------------------------------------------------------------- memory operands

theorem decode_mem (x o m : UInt8) (rest : List UInt8) (hx : x.toNat / 16 = 4) (hW : x.toNat % 16 / 8 = 1)
    (hX : x.toNat % 16 / 2 % 2 = 0) (hop : ModrmOp o.toNat) (hm : m.toNat / 64 ≠ 3) :
    decode (x :: o :: m :: rest) = (memOperand (x.toNat % 16 % 2) m.toNat rest).map fun (base, disp, k) =>
      (.mem o.toNat (UInt64.ofNat (x.toNat % 16 / 4 % 2 * 8 + m.toNat / 8 % 8)) base disp, 3 + k) := by
  simp [decode, hx, hW, hX, hop, hm]

/-- The REX and ModRM (and SIB) bytes of a register and a base, for each mode, field by field. -/
theorem mem_bytes : ∀ i j : Fin 16, ∀ md : Fin 3,
    let reg := UInt64.ofNat i.val
    let base := UInt64.ofNat j.val
    let x := ((8 : UInt64) ||| ((reg >>> 3) <<< 2) ||| (base >>> 3) ||| 0x40)
    let m := (((md.val.toUInt64) <<< 6) ||| ((reg &&& 7) <<< 3) ||| (base &&& 7)).toUInt8.toNat
    (x != 0x40) = true ∧ x.toUInt8.toNat / 16 = 4 ∧ x.toUInt8.toNat % 16 / 8 = 1 ∧
    x.toUInt8.toNat % 16 / 2 % 2 = 0 ∧ m / 64 = md.val ∧ m % 8 = j.val % 8 ∧
    x.toUInt8.toNat % 16 / 4 % 2 * 8 + m / 8 % 8 = i.val ∧ x.toUInt8.toNat % 16 % 2 * 8 + j.val % 8 = j.val ∧
    (base &&& 7 == 4) = decide (j.val % 8 = 4) ∧ (base &&& 7 != 5) = decide (j.val % 8 ≠ 5) := by
  decide

theorem modrmMem_appends (b : ByteArray) (reg base disp : UInt64) :
    (Enc.modrmMem b reg base disp).data.toList = b.data.toList ++ (Enc.modrmMem .empty reg base disp).data.toList := by
  unfold Enc.modrmMem
  simp only
  repeat' split
  all_goals simp [u32_toList]

theorem insMem_appends (b : ByteArray) (w op0 op1 reg base disp : UInt64) :
    (Enc.insMem b w op0 op1 reg base disp).data.toList =
      b.data.toList ++ (Enc.insMem .empty w op0 op1 reg base disp).data.toList := by
  unfold Enc.insMem
  simp only
  rw [modrmMem_appends]
  conv => rhs; rw [modrmMem_appends]
  repeat' split
  all_goals simp

/-- `insMem` with a 64-bit operation and a one-byte opcode writes REX, opcode, ModRM, a SIB byte when the
base is rsp or r12, and a displacement of 0, 1 or 4 bytes; they decode to it. The displacement must be a
sign-extended 32-bit number (the encoder keeps its low 32 bits). -/
theorem insMem_decode (op reg base disp : UInt64) (hop : ModrmOp op.toNat) (hr : reg < 16)
    (hb : base < 16) (hd : disp + 0x80000000 < 0x100000000) :
    decode (Enc.insMem .empty 1 op Enc.no reg base disp).data.toList =
      some (.mem op.toNat reg base disp, (Enc.insMem .empty 1 op Enc.no reg base disp).size) := by
  revert reg; apply reg16; intro i
  revert base; apply reg16; intro j
  have hop' : ModrmOp op.toUInt8.toNat := by rw [op_byte _ hop]; exact hop
  rw [size_toList]
  simp only [Enc.insMem, Enc.modrmMem]
  obtain ⟨md, hmd, hd1, hd2⟩ : ∃ md : Fin 3, (if (disp == 0 && UInt64.ofNat j.val &&& 7 != 5) = true then 0
      else if disp + 128 < 256 then 1 else 2 : UInt64) = UInt64.ofNat md.val ∧
      (md.val = 0 → disp = 0 ∧ j.val % 8 ≠ 5) ∧ (md.val = 1 → disp + 128 < 256) := by
    have e9 := (mem_bytes i j 0).2.2.2.2.2.2.2.2.2
    by_cases h : (disp == 0 && UInt64.ofNat j.val &&& 7 != 5) = true
    · refine ⟨0, by simp only [h, ite_true]; rfl, fun _ => ?_, fun h' => absurd h' (by decide)⟩
      rw [e9] at h; simpa using h
    · by_cases h' : disp + 128 < 256
      · exact ⟨1, by simp only [h, h', ite_true, ite_false, Bool.false_eq_true]; rfl,
          fun h => absurd h (by decide), fun _ => h'⟩
      · exact ⟨2, by simp only [h, h', ite_false, Bool.false_eq_true]; rfl,
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  rw [hmd]
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := mem_bytes i j md
  simp only [show ((1 : UInt64) != 0) = true by decide, e0, show (Enc.no != Enc.no) = false by decide,
    ite_true, ite_false, Bool.false_eq_true, e8]
  generalize ((8 : UInt64) ||| UInt64.ofNat i.val >>> 3 <<< 2 ||| UInt64.ofNat j.val >>> 3 ||| 64).toUInt8 = x
    at e1 e2 e3 e6 e7 ⊢
  generalize (UInt64.ofNat md.val <<< 6 ||| (UInt64.ofNat i.val &&& 7) <<< 3 ||| UInt64.ofNat j.val &&& 7).toUInt8 = m
    at e4 e5 e6 ⊢
  have hreg : UInt64.ofNat (x.toNat % 16 / 4 % 2 * 8 + m.toNat / 8 % 8) = UInt64.ofNat i.val := by rw [e6]
  have hbase : UInt64.ofNat (x.toNat % 16 % 2 * 8 + j.val % 8) = UInt64.ofNat j.val := by rw [e7]
  have hdm := decode_mem x op.toUInt8 m
  rcases md with ⟨_ | _ | _ | k, hk⟩
  · obtain ⟨rfl, h5⟩ := hd1 rfl
    simp only [show (UInt64.ofNat 0 == 1) = false by decide, show (UInt64.ofNat 0 == 2) = false by decide,
      Bool.false_eq_true, ite_false]
    by_cases h4 : j.val % 8 = 4 <;> simp only [h4, decide_true, decide_false, ite_true, ite_false,
      Bool.false_eq_true, push_toList, empty_toList, List.nil_append, List.cons_append] <;>
      rw [hdm _ e1 e2 e3 hop' (by simp at e4; omega)] <;> simp at e4 <;>
      simp [memOperand, e4, e5, h4, op_byte _ hop, hreg, ← hbase] <;> omega
  · have h1 := hd2 rfl
    simp only [show (UInt64.ofNat 1 == 1) = true by decide, ite_true]
    by_cases h4 : j.val % 8 = 4 <;> simp only [h4, decide_true, decide_false, ite_true, ite_false,
      Bool.false_eq_true, push_toList, empty_toList, List.nil_append, List.cons_append] <;>
      rw [hdm _ e1 e2 e3 hop' (by simp at e4; omega)] <;> simp at e4 <;>
      simp [memOperand, e4, e5, h4, op_byte _ hop, hreg, ← hbase, sext8 _ h1]
  · simp only [show (UInt64.ofNat 2 == 1) = false by decide, show (UInt64.ofNat 2 == 2) = true by decide,
      Bool.false_eq_true, ite_false, ite_true]
    by_cases h4 : j.val % 8 = 4 <;> simp only [h4, decide_true, decide_false, ite_true, ite_false,
      Bool.false_eq_true, push_toList, u32_toList, empty_toList, List.nil_append, List.cons_append] <;>
      rw [hdm _ e1 e2 e3 hop' (by simp at e4; omega)] <;> simp at e4 <;>
      simp [memOperand, e4, e5, h4, op_byte _ hop, hreg, ← hbase, sext32 _ hd] <;> omega
  · omega

-- ---------------------------------------------------------------- push, pop, mov r, imm; alu r, imm

theorem pushR_decode (reg : UInt64) (hr : reg < 16) :
    decode (Enc.pushR .empty reg).data.toList = some (.push reg, (Enc.pushR .empty reg).size) := by
  revert reg; apply reg16; decide

theorem popR_decode (reg : UInt64) (hr : reg < 16) :
    decode (Enc.popR .empty reg).data.toList = some (.pop reg, (Enc.popR .empty reg).size) := by
  revert reg; apply reg16; decide

-- ---------------------------------------------------------------- the derived encoders

theorem alu_op (op : UInt64) (h : op < 8) (k : Nat) (hk : k = 1 ∨ k = 3) :
    ModrmOp ((op <<< 3) ||| UInt64.ofNat k).toNat ∧ ((op <<< 3) ||| UInt64.ofNat k).toNat = op.toNat * 8 + k := by
  have : ∀ i : Fin 8, ∀ k : Fin 4, (k.val = 1 ∨ k.val = 3) → ModrmOp ((UInt64.ofNat i.val <<< 3) ||| UInt64.ofNat k.val).toNat ∧
      ((UInt64.ofNat i.val <<< 3) ||| UInt64.ofNat k.val).toNat = i.val * 8 + k.val := by decide
  have := this ⟨op.toNat, by simpa [UInt64.lt_iff_toNat_lt] using h⟩ ⟨k, by omega⟩ hk
  simpa using this

/-- `mov dst, src` (when they differ): 48+ 89 /r with src in the reg field. -/
theorem movRR_decode (dst src : UInt64) (hd : dst < 16) (hs : src < 16) (h : dst ≠ src) :
    decode (Enc.movRR .empty dst src).data.toList = some (.rr 0x89 src dst, (Enc.movRR .empty dst src).size) := by
  have e : Enc.movRR .empty dst src = Enc.insRR .empty 1 0x89 Enc.no src dst := by simp [Enc.movRR, h]
  rw [e]; exact insRR_decode _ _ _ (by decide) hs hd

theorem testRR_decode (x y : UInt64) (hx : x < 16) (hy : y < 16) :
    decode (Enc.testRR .empty x y).data.toList = some (.rr 0x85 y x, (Enc.testRR .empty x y).size) :=
  insRR_decode _ _ _ (by decide) hy hx

/-- `op dst, src` for the eight ALU operations: 48+ (op·8 + 1) /r. -/
theorem aluRR_decode (op dst src : UInt64) (ho : op < 8) (hd : dst < 16) (hs : src < 16) :
    decode (Enc.aluRR .empty op dst src).data.toList =
      some (.rr (op.toNat * 8 + 1) src dst, (Enc.aluRR .empty op dst src).size) := by
  have := alu_op op ho 1 (by omega)
  rw [← this.2]; exact insRR_decode _ _ _ this.1 hs hd

theorem movRM_decode (reg base disp : UInt64) (hr : reg < 16) (hb : base < 16)
    (hd : disp + 0x80000000 < 0x100000000) :
    decode (Enc.movRM .empty reg base disp).data.toList =
      some (.mem 0x8B reg base disp, (Enc.movRM .empty reg base disp).size) :=
  insMem_decode _ _ _ _ (by decide) hr hb hd

theorem movMR_decode (base disp reg : UInt64) (hr : reg < 16) (hb : base < 16)
    (hd : disp + 0x80000000 < 0x100000000) :
    decode (Enc.movMR .empty base disp reg).data.toList =
      some (.mem 0x89 reg base disp, (Enc.movMR .empty base disp reg).size) :=
  insMem_decode _ _ _ _ (by decide) hr hb hd

theorem aluRM_decode (op reg base disp : UInt64) (ho : op < 8) (hr : reg < 16) (hb : base < 16)
    (hd : disp + 0x80000000 < 0x100000000) :
    decode (Enc.aluRM .empty op reg base disp).data.toList =
      some (.mem (op.toNat * 8 + 3) reg base disp, (Enc.aluRM .empty op reg base disp).size) := by
  have := alu_op op ho 3 (by omega)
  rw [← this.2]; exact insMem_decode _ _ _ _ this.1 hr hb hd

end Leanc.Enc
