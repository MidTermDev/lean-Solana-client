import Leanc.Base

/-!
# Signed numbers in words

The compiler keeps C's `i64` in a `UInt64` (two's complement) and works on it with `I64.*`
(`leanc/Leanc/Base.lean`). `val` reads a word as the integer it stands for (`BitVec.toInt`). Checked by
Lean's kernel, for all words:

* `isNeg_iff`, `lt_iff`, `le_iff`: the sign and the comparisons are those of the integers.
* `val_neg`: negation, but of `-2^63`; `abs_toNat`: `abs` is the magnitude (of `-2^63` too, as a word).
* `addOk_iff`, `mulOk_iff`: `addOk` and `mulOk` (C's `!__builtin_add_overflow` and `_mul_`) answer exactly
  whether the integer sum or product lies in `[-2^63, 2^63)`; `val_add`, `val_mul`: then the word holds it.
* `val_div`, `val_mod`: `div` and `mod` are C's `/` and `%` (`Int.tdiv`, `Int.tmod`), but `-2^63 / -1`.
-/

namespace Leanc.I64

/-- The integer a word stands for, in two's complement. -/
def val (a : UInt64) : Int := a.toBitVec.toInt

theorem val_eq (a : UInt64) : val a = if a.toNat < 2^63 then (a.toNat : Int) else (a.toNat : Int) - 2^64 := by
  simp only [val, BitVec.toInt_eq_toNat_cond, UInt64.toNat_toBitVec]
  split <;> split <;> omega

theorem isNeg_iff (a : UInt64) : I64.isNeg a = true ↔ val a < 0 := by
  simp only [I64.isNeg, val_eq, ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le]
  have := a.toNat_lt; split <;> simp_all <;> omega

theorem xor_top (a : UInt64) : (a ^^^ 0x8000000000000000).toNat = (a.toNat + 2^63) % 2^64 := by
  have h := a.toNat_lt
  rw [UInt64.toNat_xor]
  have e : (0x8000000000000000 : UInt64).toNat = 2^63 := rfl
  rw [e]
  have h1 := @Nat.xor_div_two_pow a.toNat (2^63) 63
  have h2 := @Nat.xor_mod_two_pow a.toNat (2^63) 63
  rw [Nat.div_self (by decide)] at h1
  rw [Nat.mod_self, Nat.xor_zero] at h2
  have := Nat.div_add_mod (a.toNat ^^^ 2^63) (2^63)
  rcases (by omega : a.toNat / 2^63 = 0 ∨ a.toNat / 2^63 = 1) with k | k <;> rw [k] at h1 <;>
    simp only [Nat.reduceXor] at h1 <;> rw [h1, h2] at this <;> omega

theorem lt_iff (a b : UInt64) : I64.lt a b = true ↔ val a < val b := by
  simp only [I64.lt, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, xor_top, val_eq]
  have := a.toNat_lt; have := b.toNat_lt
  split <;> split <;> omega

theorem le_iff (a b : UInt64) : I64.le a b = true ↔ val a ≤ val b := by
  simp only [I64.le, decide_eq_true_eq, UInt64.le_iff_toNat_le, xor_top, val_eq]
  have := a.toNat_lt; have := b.toNat_lt
  split <;> split <;> omega

theorem val_neg (a : UInt64) (h : a ≠ 0x8000000000000000) : val (I64.neg a) = - val a := by
  have h' : a.toNat ≠ 2^63 := fun e => h (UInt64.toNat_inj.mp (by rw [e]; rfl))
  simp only [I64.neg, val_eq, UInt64.toNat_sub, UInt64.toNat_zero]
  have := a.toNat_lt
  split <;> split <;> omega

theorem abs_toNat (a : UInt64) : (I64.abs a).toNat = (val a).natAbs := by
  have := a.toNat_lt
  by_cases hn : a.toNat < 2^63
  · have : I64.isNeg a = false := by simp [I64.isNeg, UInt64.le_iff_toNat_le]; omega
    simp only [I64.abs, this, val_eq, hn]; simp
  · have : I64.isNeg a = true := by simp [I64.isNeg, UInt64.le_iff_toNat_le]; omega
    simp only [I64.abs, this, val_eq, hn, ite_true, ite_false, UInt64.toNat_sub, UInt64.toNat_zero]
    simp; omega

theorem lt_top (x : UInt64) : (x < 0x8000000000000000) = (x.toBitVec.msb = false) := by
  simp [BitVec.msb_eq_decide, UInt64.lt_iff_toNat_lt]

theorem addOk_eq (a b : UInt64) : I64.addOk a b = !(a.toBitVec.saddOverflow b.toBitVec) := by
  simp only [I64.addOk, lt_top, BitVec.saddOverflow_eq, UInt64.toBitVec_and, UInt64.toBitVec_xor,
    UInt64.toBitVec_add, BitVec.msb_and, BitVec.msb_xor]
  cases a.toBitVec.msb <;> cases b.toBitVec.msb <;> cases (a.toBitVec + b.toBitVec).msb <;> decide

theorem addOk_iff (a b : UInt64) : I64.addOk a b = true ↔ -2^63 ≤ val a + val b ∧ val a + val b < 2^63 := by
  rw [addOk_eq]; simp [BitVec.saddOverflow, val]; omega

theorem val_add (a b : UInt64) (h : I64.addOk a b = true) : val (a + b) = val a + val b := by
  rw [addOk_eq] at h
  simp only [val, UInt64.toBitVec_add]
  exact BitVec.toInt_add_of_not_saddOverflow (by simpa using h)

theorem val_range (a : UInt64) : -2^63 ≤ val a ∧ val a < 2^63 := by
  rw [val_eq]; have := a.toNat_lt; split <;> omega

theorem div_ok (X Y : Nat) (hx : X ≠ 0) : (X * Y % 2^64 / X = Y) ↔ X * Y < 2^64 := by
  constructor
  · intro h
    apply Classical.byContradiction; intro hc
    have : X * Y % 2^64 < Y * X := Nat.mul_comm X Y ▸ Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by omega)
    have : X * Y % 2^64 / X < Y := (Nat.div_lt_iff_lt_mul (by omega)).mpr this
    omega
  · intro h; rw [Nat.mod_eq_of_lt h, Nat.mul_div_cancel_left _ (by omega)]

theorem isNeg_eq (a : UInt64) : I64.isNeg a = decide (val a < 0) := by
  exact Bool.eq_iff_iff.mpr (by simp [isNeg_iff])

theorem bne_eq (x y : UInt64) : (x != y) = decide (x.toNat ≠ y.toNat) := by
  rw [Bool.eq_iff_iff]; simp [bne_iff_ne, UInt64.toNat_inj]

theorem mulOk_nat (X Y : Nat) (neg : Bool) :
    (if (decide (X < 2^31) && decide (Y < 2^31)) = true then true
     else if (decide (X ≠ 0) && decide (X * Y % 2^64 / X ≠ Y)) = true then false
     else if neg = true then decide (X * Y % 2^64 ≤ 2^63) else decide (X * Y % 2^64 < 2^63)) =
    (if neg = true then decide (X * Y ≤ 2^63) else decide (X * Y < 2^63)) := by
  by_cases hs : X < 2^31 ∧ Y < 2^31
  · have : X * Y < 2^62 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' hs.1 hs.2) (by decide)
    cases neg <;> simp [hs] <;> omega
  · have e : (decide (X < 2^31) && decide (Y < 2^31)) = false := by simp; omega
    rw [e]; simp only [Bool.false_eq_true, ite_false]
    by_cases hx : X = 0
    · subst hx; cases neg <;> simp
    · have := div_ok X Y hx
      by_cases hm : X * Y < 2^64
      · rw [Nat.mod_eq_of_lt hm, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hx)]; cases neg <;> simp
      · rw [ite_eq_left (by simp_all)]; cases neg <;> simp <;> omega

theorem mulOk_iff (a b : UInt64) : I64.mulOk a b = true ↔ -2^63 ≤ val a * val b ∧ val a * val b < 2^63 := by
  have ha := val_range a; have hb := val_range b
  simp only [I64.mulOk, isNeg_eq, bne_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
    UInt64.toNat_div, UInt64.toNat_mul, abs_toNat, UInt64.reduceToNat, UInt64.toNat_zero]
  rw [mulOk_nat]
  generalize val a = p at *; generalize val b = q at *
  obtain ⟨X, rfl | rfl⟩ := Int.eq_nat_or_neg p <;> obtain ⟨Y, rfl | rfl⟩ := Int.eq_nat_or_neg q <;>
    simp only [Int.natAbs_neg, Int.natAbs_natCast, Int.neg_mul, Int.mul_neg, Int.neg_neg,
      ← Int.natCast_mul] at * <;>
    rcases Nat.eq_zero_or_pos X with h | h <;> rcases Nat.eq_zero_or_pos Y with h' | h' <;>
    simp_all [show ((X : Int) < 0) = False by simp, show ((Y : Int) < 0) = False by simp] <;>
    simp only [← Int.natCast_mul] <;> omega

theorem val_mul (a b : UInt64) (h : I64.mulOk a b = true) : val (a * b) = val a * val b := by
  rw [mulOk_iff] at h
  simp only [val, UInt64.toBitVec_mul]
  apply BitVec.toInt_mul_of_not_smulOverflow
  simp only [BitVec.smulOverflow]; simp only [val] at h; simp; omega

theorem val_of_natAbs (u : UInt64) (n : Int) (neg : Bool) (hu : u.toNat = n.natAbs)
    (hn : n.natAbs ≤ 2^63) (hp : neg = false → n.natAbs < 2^63) :
    val (if neg then 0 - u else u) = if neg then -(n.natAbs : Int) else (n.natAbs : Int) := by
  have := u.toNat_lt
  cases neg <;> simp only [Bool.false_eq_true, ite_false, ite_true, val_eq, UInt64.toNat_sub, UInt64.toNat_zero] <;>
    split <;> simp_all <;> omega

theorem val_div (a b : UInt64) (h : ¬(a = 0x8000000000000000 ∧ b = 0xFFFFFFFFFFFFFFFF)) :
    val (I64.div a b) = (val a).tdiv (val b) := by
  have ha := val_range a; have hb := val_range b
  have hab : ¬(val a = -2^63 ∧ val b = -1) := by
    intro ⟨e1, e2⟩; apply h; constructor <;> apply UInt64.toNat_inj.mp <;> rw [val_eq] at e1 e2 <;>
      have := a.toNat_lt <;> have := b.toNat_lt <;> split at e1 <;> split at e2 <;> simp <;> omega
  have hq : (I64.abs a / I64.abs b).toNat = (val a).natAbs / (val b).natAbs := by
    simp [UInt64.toNat_div, abs_toNat]
  simp only [I64.div, isNeg_eq]
  rw [val_of_natAbs _ ((val a).tdiv (val b)) _ (by rw [Int.natAbs_tdiv]; exact hq)]
  · generalize val a = p at *; generalize val b = q at *
    obtain ⟨X, rfl | rfl⟩ := Int.eq_nat_or_neg p <;> obtain ⟨Y, rfl | rfl⟩ := Int.eq_nat_or_neg q <;>
      simp only [Int.tdiv_neg, Int.neg_tdiv, ← Int.ofNat_tdiv, Int.natAbs_neg, Int.natAbs_natCast] <;>
      rcases Nat.eq_zero_or_pos X with h | h <;> rcases Nat.eq_zero_or_pos Y with h' | h' <;>
      simp_all [show ((X : Int) < 0) = False by simp, show ((Y : Int) < 0) = False by simp]
  · rw [Int.natAbs_tdiv]; exact Nat.le_trans (Nat.div_le_self _ _) (by omega)
  · intro e; rw [Int.natAbs_tdiv]
    generalize val a = p at *; generalize val b = q at *
    obtain ⟨X, rfl | rfl⟩ := Int.eq_nat_or_neg p <;> obtain ⟨Y, rfl | rfl⟩ := Int.eq_nat_or_neg q <;>
      simp only [Int.natAbs_neg, Int.natAbs_natCast] at * <;>
      rcases Nat.eq_zero_or_pos X with h | h <;> rcases Nat.eq_zero_or_pos Y with h' | h' <;>
      simp_all [show ((X : Int) < 0) = False by simp, show ((Y : Int) < 0) = False by simp] <;>
      first
      | exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      | (rcases (by omega : Y = 1 ∨ 2 ≤ Y) with h2 | h2
         · subst h2; show X / 1 < _; rw [Nat.div_one]; simp at hab; omega
         · exact Nat.lt_of_lt_of_le (Nat.div_lt_self (by omega) h2) (by omega))

theorem val_mod (a b : UInt64) : val (I64.mod a b) = (val a).tmod (val b) := by
  have ha := val_range a; have hb := val_range b
  have hr : (I64.abs a % I64.abs b).toNat = (val a).natAbs % (val b).natAbs := by
    simp [UInt64.toNat_mod, abs_toNat]
  simp only [I64.mod, isNeg_eq]
  rw [val_of_natAbs _ ((val a).tmod (val b)) _ (by simpa using hr)]
  · generalize val a = p at *; generalize val b = q at *
    obtain ⟨X, rfl | rfl⟩ := Int.eq_nat_or_neg p <;> obtain ⟨Y, rfl | rfl⟩ := Int.eq_nat_or_neg q <;>
      simp only [Int.tmod_neg, Int.neg_tmod, ← Int.ofNat_tmod, Int.natAbs_neg, Int.natAbs_natCast] <;>
      rcases Nat.eq_zero_or_pos X with h | h <;>
      simp_all [show ((X : Int) < 0) = False by simp]
  · rw [Int.natAbs_tmod]; exact Nat.le_trans (Nat.mod_le _ _) (by omega)
  · intro e; rw [Int.natAbs_tmod]
    have : (val a).natAbs < 2^63 := by simp at e; omega
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) this

end Leanc.I64
