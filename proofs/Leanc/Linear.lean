import Leanc.Lin
import Leanc.Signed

/-!
# The prover's linear arithmetic

`leanc/Leanc/Lin.lean` keeps a linear form in 18 words of an array: a constant, a count `n`, `n` atoms and
their coefficients. `eval env l i` is its value when atom `x` has the integer value `env x`. Checked by Lean's
kernel:

* `addTo_spec`, `add_eval`: `ka·a + kb·b`, when made (count `≤ 8`), evaluates to `ka` times the value of `a`
  plus `kb` times the value of `b`, at every `env`; `addTo` writes nothing outside the form at `d`.
* `gcd_spec`: `Lin.gcd` gives a common divisor of its numbers (Euclid ends within its 128 turns), and of two
  numbers `≥ 0` a number `≥ 0`.
* `norm_spec`: `norm` changes only the constant and the coefficients, and a row (a form `≥ 0`) that holds at
  an `env` still holds after it.
* `const_refutes`, `elim_step`, `elim_refutes`: one step of `refute`'s elimination is sound: the row `round`
  makes from a row where the eliminated atom has a coefficient `> 0` and one where it has a coefficient
  `< 0` (not `-2^63`) holds wherever both hold, so when it says `c >= 0` with `c < 0` the two rows have no
  common solution.

Not yet proven: that `round` and `refute` as a whole answer "no solution" only when the rows have none.
What that needs besides `elim_step`: the bookkeeping of `round` (rows and coefficients read back from its
scratch area are those written there; the rows of the next round stay in place), and the case of a
coefficient `-2^63`, where `0 - k` is `k` again and a multiplier can come out negative (`gcd` gives `kp`, a
power of two, and the multipliers are `-2^63/kp` and 1); it is sound only because the atoms of every row
are in rising order (as `addTo` keeps them), so `addTo` meets the eliminated atom of both rows in one turn,
where the two products, both `-2^63`, fail `addOk`.
-/

namespace Leanc.Lin
open I64 (val)

/-- What one turn of a loop gives: going on, the invariant of the next turn; stopping, `D`. -/
def Step {β} (I : Nat → β → Prop) (D : β → Prop) (k : Nat) : ForInStep β → Prop
  | .yield b => I (k + 1) b
  | .done b => D b

/-- A loop over `[:n]` keeps an invariant `I`, indexed by the turns done, or stops where `D` holds. -/
theorem loop {β} {n : Nat} {init r : β} {f : Nat → β → Id (ForInStep β)}
    (hr : forIn [:n] init f = r) (I : Nat → β → Prop) (D : β → Prop) (h0 : I 0 init)
    (hs : ∀ k b, k < n → I k b → Step I D k (f k b)) : I n r ∨ D r := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hr
  have e : [:n].size = n := by simp [Std.Legacy.Range.size]
  rw [e] at hr
  suffices ∀ m s (b : β), s + m = n → I s b → forIn (List.range' s m 1) b f = r → I n r ∨ D r from
    this n 0 init (by omega) h0 hr
  intro m
  induction m with
  | zero => intro s b h hb hr; simp at hr; subst hr; left; rw [← h]; exact hb
  | succ m ih =>
    intro s b h hb hr
    rw [List.range'_succ, List.forIn_cons] at hr
    have := hs s b (by omega) hb
    revert hr this
    generalize f s b = st
    cases st with
    | done b' => intro hr hd; exact Or.inr (hr ▸ hd)
    | yield b' => intro hr hi; exact ih (s + 1) b' (by omega) hi hr

theorem id_bind {α β} (x : α) (f : α → Id β) : (x >>= f : Id β) = f x := rfl

theorem get_set (a : Array UInt64) (p q : Nat) (v : UInt64) :
    (a.set! p v)[q]! = if p = q ∧ p < a.size then v else a[q]! := by
  simp only [Array.set!, getElem!_def, Array.getElem?_setIfInBounds]
  by_cases h : p = q <;> simp [h] <;> split <;> simp_all <;> intro <;> omega

theorem get_set_ne (a : Array UInt64) {p q : Nat} (v : UInt64) (h : p ≠ q) : (a.set! p v)[q]! = a[q]! := by
  rw [get_set]; simp [h]

theorem size_set (a : Array UInt64) (p : Nat) (v : UInt64) : (a.set! p v).size = a.size := by
  simp [Array.set!]

/-- `Σ_{j<n} k_j · env at_j` over the form at `i` of `l`. -/
def terms (env : UInt64 → Int) (l : Array UInt64) (i : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => terms env l i n + val l[i + 10 + n]! * env l[i + 2 + n]!

/-- The value of the form at `i` of `l` with the atoms' values `env`: `c + k0·env at0 + …`, as
many terms as its count says. -/
def eval (env : UInt64 → Int) (l : Array UInt64) (i : Nat) : Int :=
  val l[i]! + terms env l i l[i + 1]!.toNat

theorem terms_frame (env : UInt64 → Int) (l : Array UInt64) (i n p : Nat) (v : UInt64)
    (h : ∀ j < n, p ≠ i + 2 + j ∧ p ≠ i + 10 + j) : terms env (l.set! p v) i n = terms env l i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [terms, get_set]
    rw [ih (fun j hj => h j (by omega))]
    have := h n (by omega)
    simp [this.1, this.2]

/-- A term written at place `n` of the form at `d`. -/
theorem terms_push (env : UInt64 → Int) (w : Array UInt64) (d n : Nat) (x k : UInt64) (hn : n < 8)
    (hs : d + 18 ≤ w.size) :
    terms env ((w.set! (d + 2 + n) x).set! (d + 10 + n) k) d (n + 1) = terms env w d n + val k * env x := by
  simp only [terms]
  rw [terms_frame _ _ _ _ _ _ (fun j hj => by omega), terms_frame _ _ _ _ _ _ (fun j hj => by omega)]
  simp only [get_set, size_set]
  simp [show d + 10 + n < w.size by omega, show d + 2 + n < w.size by omega]

/-- `w` differs from `w0` only inside the form at `d`, whose count says it is not made (9). -/
def Kept (w0 : Array UInt64) (d : Nat) (w : Array UInt64) : Prop :=
  w.size = w0.size ∧ (∀ q, q < d ∨ d + 18 ≤ q → w[q]! = w0[q]!) ∧ w[d + 1]! = 9

theorem kept_write {w0 w : Array UInt64} {d n : Nat} (x k : UInt64) (h : Kept w0 d w) (hn : n < 8) :
    Kept w0 d ((w.set! (d + 2 + n) x).set! (d + 10 + n) k) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], fun q hq => ?_, ?_⟩
  · rw [get_set_ne _ _ (by omega), get_set_ne _ _ (by omega)]; exact h2 q hq
  · rw [get_set_ne _ _ (by omega), get_set_ne _ _ (by omega)]; exact h3

/-- What the loop of `addTo` keeps: the form being written at `d` of `w` is, so far, `ka·` the first `i`
terms of `a` plus `kb·` the first `j` of `b`. -/
def AddInv (env : UInt64 → Int) (w0 : Array UInt64) (d : Nat) (a : Array UInt64) (ia : Nat) (ka : UInt64)
    (b : Array UInt64) (ib : Nat) (kb : UInt64) (s : Array UInt64 × Nat × Nat × Nat) : Prop :=
  Kept w0 d s.1 ∧ s.2.1 ≤ a[ia + 1]!.toNat ∧ s.2.2.1 ≤ b[ib + 1]!.toNat ∧ s.2.2.2 ≤ 8 ∧
  terms env s.1 d s.2.2.2 = val ka * terms env a ia s.2.1 + val kb * terms env b ib s.2.2.1

theorem addTo_spec (env : UInt64 → Int) (w0 : Array UInt64) (d : Nat) (a : Array UInt64) (ia : Nat)
    (ka : UInt64) (b : Array UInt64) (ib : Nat) (kb : UInt64) (hs : d + 18 ≤ w0.size) :
    let r := Lin.addTo w0 d a ia ka b ib kb
    r.size = w0.size ∧ (∀ q, q < d ∨ d + 18 ≤ q → r[q]! = w0[q]!) ∧
    (r[d + 1]! ≤ 8 → eval env r d = val ka * eval env a ia + val kb * eval env b ib) := by
  intro r
  have h0 : Kept w0 d (w0.set! (d + 1) 9) := by
    refine ⟨size_set .., fun q hq => get_set_ne _ _ (by omega), ?_⟩
    rw [get_set]; split <;> simp_all <;> omega
  unfold r Lin.addTo
  simp only [Id.run]
  split
  · dsimp only [pure]
    exact ⟨h0.1, h0.2.1, fun h => absurd (h0.2.2 ▸ h) (by decide)⟩
  · rename_i hm
    generalize hr : forIn (m := Id) (_ : Std.Legacy.Range) (_ : Option (Array UInt64) × Array UInt64 × Nat × Nat × Nat) _ = st
    have := loop hr (fun k s => s.1 = none ∧ AddInv env w0 d a ia ka b ib kb s.2 ∧ k ≤ s.2.2.1 + s.2.2.2.1)
      (fun s => (∀ r, s.1 = some r → Kept w0 d r) ∧ (s.1 = none → AddInv env w0 d a ia ka b ib kb s.2 ∧
        s.2.2.1 = a[ia + 1]!.toNat ∧ s.2.2.2.1 = b[ib + 1]!.toNat))
      ⟨rfl, ⟨h0, by simp [terms]⟩, Nat.le_refl _⟩ ?step
    case step =>
      intro k st hk ⟨ho, hinv, hkij⟩
      obtain ⟨o, w, i, j, n⟩ := st
      simp only [AddInv] at ho hinv hkij; subst ho
      obtain ⟨hw, hi, hj, hn, ht⟩ := hinv
      dsimp only
      split
      · rename_i h; simp at h
        exact ⟨by simp, fun _ => ⟨⟨hw, hi, hj, hn, ht⟩, by simp; omega, by simp; omega⟩⟩
      rename_i hb; simp at hb
      split
      · rename_i h1
        have hia : i < a[ia + 1]!.toNat := by simp at h1; omega
        split
        · exact ⟨fun r e => by simp at e; exact e ▸ hw, by simp⟩
        rename_i hmu
        have hu := I64.val_mul _ _ (by simpa using hmu)
        split
        · split
          · exact ⟨fun r e => by simp at e; exact e ▸ hw, by simp⟩
          · have hn8 : n < 8 := by simp at *; omega
            refine ⟨rfl, ⟨kept_write _ _ hw hn8, by simp; omega, by simpa using hj, by simp; omega, ?_⟩,
              by simp; omega⟩
            dsimp only
            rw [terms_push _ _ _ _ _ _ hn8 (by rw [hw.1]; exact hs), ht, hu]; simp only [terms]; grind
        · rename_i hz; simp at hz
          refine ⟨rfl, ⟨hw, by simp; omega, by simpa using hj, by simpa using hn, ?_⟩, by simp; omega⟩
          dsimp only
          rw [hz] at hu; simp only [terms, ht]
          have : val 0 = 0 := rfl
          grind
      rename_i h1; simp at h1
      split
      · rename_i h2
        have hjb : j < b[ib + 1]!.toNat := by omega
        split
        · exact ⟨fun r e => by simp at e; exact e ▸ hw, by simp⟩
        rename_i hmv
        have hv := I64.val_mul _ _ (by simpa using hmv)
        split
        · split
          · exact ⟨fun r e => by simp at e; exact e ▸ hw, by simp⟩
          · have hn8 : n < 8 := by simp at *; omega
            refine ⟨rfl, ⟨kept_write _ _ hw hn8, by simpa using hi, by simp; omega, by simp; omega, ?_⟩,
              by simp; omega⟩
            dsimp only
            rw [terms_push _ _ _ _ _ _ hn8 (by rw [hw.1]; exact hs), ht, hv]; simp only [terms]; grind
        · rename_i hz; simp at hz
          refine ⟨rfl, ⟨hw, by simpa using hi, by simp; omega, by simpa using hn, ?_⟩, by simp; omega⟩
          dsimp only
          rw [hz] at hv; simp only [terms, ht]
          have : val 0 = 0 := rfl
          grind
      · rename_i h2; simp at h2
        have hia : i < a[ia + 1]!.toNat := by omega
        have hjb : j < b[ib + 1]!.toNat := by omega
        have hx : a[ia + 2 + i]! = b[ib + 2 + j]! :=
          UInt64.le_antisymm h2.2 (h1.2 hia)
        split
        · exact ⟨fun r e => by simp at e; exact e ▸ hw, by simp⟩
        rename_i hm2; simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hm2
        have hk : val (a[ia + 10 + i]! * ka + b[ib + 10 + j]! * kb) =
            val a[ia + 10 + i]! * val ka + val b[ib + 10 + j]! * val kb := by
          rw [I64.val_add _ _ hm2.2, I64.val_mul _ _ hm2.1.1, I64.val_mul _ _ hm2.1.2]
        split
        · split
          · exact ⟨fun r e => by simp at e; exact e ▸ hw, by simp⟩
          · have hn8 : n < 8 := by simp at *; omega
            refine ⟨rfl, ⟨kept_write _ _ hw hn8, by simp; omega, by simp; omega, by simp; omega, ?_⟩,
              by simp; omega⟩
            dsimp only
            rw [terms_push _ _ _ _ _ _ hn8 (by rw [hw.1]; exact hs), ht, hk]; simp only [terms, hx]; grind
        · rename_i hz; simp at hz
          refine ⟨rfl, ⟨hw, by simp; omega, by simp; omega, by simpa using hn, ?_⟩, by simp; omega⟩
          dsimp only
          rw [hz] at hk; simp only [terms, ht, hx]
          have : val 0 = 0 := rfl
          grind
    have hD : (∀ r, st.1 = some r → Kept w0 d r) ∧ (st.1 = none → AddInv env w0 d a ia ka b ib kb st.2 ∧
        st.2.2.1 = a[ia + 1]!.toNat ∧ st.2.2.2.1 = b[ib + 1]!.toNat) := by
      rcases this with ⟨h1, h2, h3⟩ | h
      · exact ⟨fun r e => by simp [h1] at e, fun _ => ⟨h2, by have := h2.2.1; have := h2.2.2.1; omega⟩⟩
      · exact h
    obtain ⟨o, w, i, j, n⟩ := st
    simp only [id_bind] at hD ⊢
    cases o with
    | some r' => have := hD.1 r' rfl; exact ⟨this.1, this.2.1, fun h => absurd (this.2.2 ▸ h) (by decide)⟩
    | none =>
      obtain ⟨⟨hw, -, -, hn, ht⟩, hi, hj⟩ := hD.2 rfl
      simp only at hw hn ht hi hj
      dsimp only [pure]
      refine ⟨by simp [hw.1], fun q hq => ?_, fun _ => ?_⟩
      · rw [get_set_ne _ _ (by omega), get_set_ne _ _ (by omega)]; exact hw.2.1 q hq
      · simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hm
        have hn' : (n.toUInt64).toNat = n := by simp; omega
        simp only [eval, get_set, size_set, hw.1, show d < w0.size by omega, show d + 1 < w0.size by omega,
          show d + 1 ≠ d by omega, and_true, ite_true, ite_false, hn']
        rw [terms_frame _ _ _ _ _ _ (fun j hj => by omega), terms_frame _ _ _ _ _ _ (fun j hj => by omega), ht,
          I64.val_add _ _ hm.2, I64.val_mul _ _ hm.1.1, I64.val_mul _ _ hm.1.2, ← hi, ← hj]
        grind

theorem add_eval (env : UInt64 → Int) (a : Array UInt64) (ka : UInt64) (b : Array UInt64) (kb : UInt64)
    (h : Lin.ok (Lin.add a ka b kb) 0 = true) :
    eval env (Lin.add a ka b kb) 0 = val ka * eval env a 0 + val kb * eval env b 0 := by
  unfold Lin.ok Lin.add at *
  exact (addTo_spec env _ 0 a 0 ka b 0 kb (by simp)).2.2 (by simpa using h)

-- ---------------------------------------------------------------- gcd

theorem val_abs (a : UInt64) : val (I64.abs a) = val a ∨ val (I64.abs a) = -val a := by
  unfold I64.abs; split
  · rename_i h; rw [I64.isNeg_iff] at h
    by_cases e : a = 0x8000000000000000
    · subst e; left; rfl
    · right; exact I64.val_neg a e
  · left; rfl

theorem abs_of_nonneg (a : UInt64) (h : 0 ≤ val a) : I64.abs a = a := by
  unfold I64.abs; split
  · rename_i e; rw [I64.isNeg_iff] at e; omega
  · rfl

theorem dvd_abs (d : Int) (a : UInt64) : d ∣ val (I64.abs a) ↔ d ∣ val a := by
  rcases val_abs a with h | h <;> rw [h]; simp

theorem dvd_mod (d : Int) (a b : UInt64) : d ∣ val b → (d ∣ val (I64.mod a b) ↔ d ∣ val a) := by
  intro hb
  rw [I64.val_mod, Int.tmod_def]
  constructor
  · intro h
    have := Int.dvd_add h (Int.dvd_trans hb (Int.dvd_mul_right (val b) ((val a).tdiv (val b))))
    simpa using this
  · intro h; exact Int.dvd_sub h (Int.dvd_trans hb (Int.dvd_mul_right (val b) ((val a).tdiv (val b))))

theorem mod_half (A B : Nat) (h0 : 0 < B) (h : B ≤ A) : A % B * 2 ≤ A := by
  have h1 := Nat.mod_lt A h0
  have h2 : A % B ≤ A - B := by rw [Nat.mod_eq_sub_mod h]; exact Nat.mod_le _ _
  omega

/-- What Euclid's loop keeps: the common divisors, the sizes halving every two turns, and signs. -/
def GcdInv (a0 b0 : UInt64) (k : Nat) (s : UInt64 × UInt64) : Prop :=
  (∀ d : Int, (d ∣ val s.1 ∧ d ∣ val s.2) ↔ (d ∣ val a0 ∧ d ∣ val b0)) ∧
  (val s.2).natAbs * 2 ^ (k / 2) ≤ 2^63 ∧
  (1 ≤ k → (val s.2).natAbs ≤ (val s.1).natAbs ∧ (val s.1).natAbs * 2 ^ ((k - 1) / 2) ≤ 2^63) ∧
  (0 ≤ val a0 → 0 ≤ val b0 → 0 ≤ val s.1 ∧ 0 ≤ val s.2)

theorem natAbs_le (a : UInt64) : (val a).natAbs ≤ 2^63 := by
  have := I64.val_range a; omega

/-- `Lin.gcd` gives a common divisor of its two numbers (as signed numbers): Euclid ends within its 128
turns. Of two numbers `>= 0` it gives a number `>= 0`. -/
theorem gcd_spec (a0 b0 : UInt64) :
    val (Lin.gcd a0 b0) ∣ val a0 ∧ val (Lin.gcd a0 b0) ∣ val b0 ∧
    (0 ≤ val a0 → 0 ≤ val b0 → 0 ≤ val (Lin.gcd a0 b0)) := by
  unfold Lin.gcd
  simp only [Id.run, id_bind]
  generalize hr : forIn (m := Id) (_ : Std.Legacy.Range) (_ : UInt64 × UInt64) _ = st
  have h := loop hr (GcdInv a0 b0) (fun s => GcdInv a0 b0 0 s ∧ val s.2 = 0) ?h0 ?step
  case h0 =>
    refine ⟨fun d => by simp only [dvd_abs], by simpa using natAbs_le _, by omega, fun h1 h2 => ?_⟩
    simp only [abs_of_nonneg a0 h1, abs_of_nonneg b0 h2]; omega
  case step =>
    intro k ⟨a, b⟩ hk ⟨hd, hb, ha, hs⟩
    dsimp only
    split
    · rename_i hz; simp at hz; subst hz
      exact ⟨⟨hd, by simp; decide, by omega, hs⟩, rfl⟩
    · rename_i hz; simp at hz
      have hz' : val b ≠ 0 := fun e => hz (by
        have h1 := I64.val_eq b; rw [e] at h1; apply UInt64.toNat_inj.mp; have := b.toNat_lt
        split at h1 <;> simp <;> omega)
      have hm := Int.natAbs_tmod (val a) (val b)
      rw [← I64.val_mod] at hm
      refine ⟨fun d => ?_, ?_, fun _ => ⟨?_, ?_⟩, fun h1 h2 => ⟨(hs h1 h2).2, ?_⟩⟩
      · simp only; rw [← hd d]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨(dvd_mod d a b h1).mp h2, h1⟩
        · intro ⟨h1, h2⟩; exact ⟨h2, (dvd_mod d a b h2).mpr h1⟩
      · simp only; rw [hm]
        rcases Nat.eq_zero_or_pos k with e | e
        · subst e; have := Nat.mod_lt (val a).natAbs (Int.natAbs_pos.mpr hz'); simp at hb ⊢; omega
        · have := (ha e)
          have hh := mod_half (val a).natAbs (val b).natAbs (Int.natAbs_pos.mpr hz') this.1
          have : (k + 1) / 2 = (k - 1) / 2 + 1 := by omega
          rw [this, Nat.pow_succ]
          calc (val a).natAbs % (val b).natAbs * (2 ^ ((k - 1) / 2) * 2)
              = (val a).natAbs % (val b).natAbs * 2 * 2 ^ ((k - 1) / 2) := by
                rw [Nat.mul_comm (2 ^ _) 2, Nat.mul_assoc]
            _ ≤ (val a).natAbs * 2 ^ ((k - 1) / 2) := Nat.mul_le_mul_right _ hh
            _ ≤ 2^63 := (ha e).2
      · simp only; rw [hm]; exact Nat.le_of_lt (Nat.mod_lt _ (Int.natAbs_pos.mpr hz'))
      · simp only; simpa using hb
      · simp only; rw [I64.val_mod]; exact Int.tmod_nonneg _ (hs h1 h2).1
  have hfin : GcdInv a0 b0 0 st ∧ val st.2 = 0 := by
    rcases h with ⟨hd, hb, ha, hs⟩ | h
    · refine ⟨⟨hd, by simp; omega, by omega, hs⟩, ?_⟩
      have : (val st.2).natAbs = 0 := by
        apply Classical.byContradiction; intro e
        have : 2^64 ≤ (val st.2).natAbs * 2 ^ (128 / 2) := by
          rw [show 128 / 2 = 64 by rfl]; exact Nat.le_mul_of_pos_left _ (by omega)
        omega
      omega
    · exact h
  obtain ⟨⟨hd, -, -, hs⟩, hz⟩ := hfin
  have := (hd (val st.1)).mp ⟨Int.dvd_refl _, by rw [hz]; exact Int.dvd_zero _⟩
  exact ⟨this.1, this.2, fun h1 h2 => (hs h1 h2).1⟩

-- ---------------------------------------------------------------- norm

theorem val_of_lt (a : UInt64) (h : a.toNat < 2^63) : val a = a.toNat := by
  rw [I64.val_eq, ite_eq_left h]

/-- The constant `norm` writes for `c` and a divisor `g > 1`: rounded down, or more (a weaker row). -/
theorem norm_const (c g : UInt64) (hg : 1 < val g) :
    val c < val g * val (if (!I64.isNeg c) = true then c / g
      else if I64.lt c (0 - Lin.big) = true then I64.div c g else 0 - I64.div (0 - c + g - 1) g) + val g := by
  have hgr := I64.val_range g; have hcr := I64.val_range c
  have hgn : g.toNat < 2^63 := by have := g.toNat_lt; rw [I64.val_eq] at hg; split at hg <;> omega
  have hgv := val_of_lt g hgn
  rw [hgv]
  have hgm : g ≠ 0xFFFFFFFFFFFFFFFF := fun e => by subst e; simp at hgn
  split
  · rename_i h; simp only [Bool.not_eq_true', I64.isNeg_eq, decide_eq_false_iff_not] at h
    have hcn : c.toNat < 2^63 := by have := c.toNat_lt; rw [I64.val_eq] at h; split at h <;> omega
    have hq : (c / g).toNat < 2^63 := by rw [UInt64.toNat_div]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hcn
    rw [val_of_lt _ hq, val_of_lt _ hcn, UInt64.toNat_div]
    have := Nat.div_add_mod c.toNat g.toNat
    have := Nat.mod_lt c.toNat (show 0 < g.toNat by omega)
    have : ((g.toNat * (c.toNat / g.toNat) : Nat) : Int) = (g.toNat : Int) * ((c.toNat / g.toNat : Nat) : Int) := by
      push_cast; rfl
    omega
  split
  · rename_i _ h
    rw [I64.lt_iff] at h
    have hd := I64.val_div c g (fun e => hgm e.2)
    have hneg : val c < 0 := Int.lt_trans h (by decide)
    rw [hd, hgv]
    obtain ⟨X, hX⟩ : ∃ X : Nat, val c = -(X : Int) := ⟨(val c).natAbs, by omega⟩
    rw [hX, Int.neg_tdiv, ← Int.ofNat_tdiv]
    have := Nat.div_mul_le_self X g.toNat
    have : (((X / g.toNat) * g.toNat : Nat) : Int) = ((X / g.toNat : Nat) : Int) * (g.toNat : Int) := by push_cast; rfl
    rw [Int.mul_neg, Int.mul_comm]; omega
  · rename_i h1 h2
    simp only [Bool.not_eq_true', I64.isNeg_eq, decide_eq_false_iff_not, Classical.not_not] at h1
    simp only [I64.lt_iff] at h2
    have hb : val (0 - Lin.big) = -2^62 := rfl
    rw [hb] at h2
    have hcv := I64.val_eq c; rw [ite_eq_right (by omega)] at hcv
    have hx : (0 - c + g - 1).toNat = (2^64 - c.toNat) + g.toNat - 1 := by
      simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_zero, UInt64.toNat_one]
      have := c.toNat_lt; omega
    have hdx := I64.val_div (0 - c + g - 1) g (fun e => hgm e.2)
    by_cases hxs : (0 - c + g - 1).toNat < 2^63
    · rw [val_of_lt _ hxs] at hdx
      have hq0 : 0 ≤ val (I64.div (0 - c + g - 1) g) := by rw [hdx]; exact Int.tdiv_nonneg (by omega) (by omega)
      have hne : I64.div (0 - c + g - 1) g ≠ 0x8000000000000000 := fun e => by rw [e] at hq0; exact absurd hq0 (by decide)
      rw [show (0 : UInt64) - I64.div (0 - c + g - 1) g = I64.neg (I64.div (0 - c + g - 1) g) from rfl,
        I64.val_neg _ hne, hdx, hgv, hx, ← Int.ofNat_tdiv]
      have := Nat.div_mul_le_self ((2^64 - c.toNat) + g.toNat - 1) g.toNat
      have : ((((2^64 - c.toNat) + g.toNat - 1) / g.toNat * g.toNat : Nat) : Int) =
          (((2^64 - c.toNat) + g.toNat - 1) / g.toNat : Nat) * (g.toNat : Int) := by push_cast; rfl
      rw [Int.mul_neg, Int.mul_comm]; have := c.toNat_lt; omega
    · have hxv : val (0 - c + g - 1) < 0 := by rw [I64.val_eq, ite_eq_right hxs]; have := (0 - c + g - 1).toNat_lt; omega
      have hq : (val (0 - c + g - 1)).tdiv (val g) ≤ 0 := by
        obtain ⟨X, hX⟩ : ∃ X : Nat, val (0 - c + g - 1) = -(X : Int) :=
          ⟨(val (0 - c + g - 1)).natAbs, by omega⟩
        rw [hX, Int.neg_tdiv]
        have := Int.tdiv_nonneg (show (0 : Int) ≤ X by omega) (show 0 ≤ val g by omega); omega
      have hq2 : -2^63 < (val (0 - c + g - 1)).tdiv (val g) := by
        have h3 := Int.natAbs_tdiv (val (0 - c + g - 1)) (val g)
        have h4 : (val (0 - c + g - 1)).natAbs ≤ 2^63 := natAbs_le _
        have h5 : (val (0 - c + g - 1)).natAbs.div (val g).natAbs < 2^63 := by
          rw [hgv]; simp only [Int.natAbs_natCast]
          exact Nat.lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)) (Nat.le_refl _)
        omega
      rw [← hdx] at hq hq2
      have hne : I64.div (0 - c + g - 1) g ≠ 0x8000000000000000 := fun e => by rw [e] at hq2; exact absurd hq2 (by decide)
      rw [show (0 : UInt64) - I64.div (0 - c + g - 1) g = I64.neg (I64.div (0 - c + g - 1) g) from rfl,
        I64.val_neg _ hne]
      have : (0 : Int) ≤ (g.toNat : Int) * -val (I64.div (0 - c + g - 1) g) := Int.mul_nonneg (by omega) (by omega)
      omega

theorem terms_scale (env : UInt64 → Int) (o o' : Array UInt64) (d n : Nat) (g : Int)
    (h : ∀ j < n, o'[d + 2 + j]! = o[d + 2 + j]! ∧ val o[d + 10 + j]! = g * val o'[d + 10 + j]!) :
    terms env o d n = g * terms env o' d n := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    simp only [terms]
    rw [ih (fun j hj => h j (by omega)), (h n (by omega)).2, (h n (by omega)).1]
    grind

/-- `norm` changes only the constant and the coefficients of the form at `d`, and a row it is given
that holds still holds after it: the coefficients divided by a common divisor, the constant rounded
down (or more). For integer atoms. -/
theorem norm_spec (env : UInt64 → Int) (o : Array UInt64) (d : Nat) (hs : d + 18 ≤ o.size)
    (hn : o[d + 1]!.toNat ≤ 8) :
    let o' := Lin.norm o d
    o'.size = o.size ∧ (∀ q, q < d ∨ (d < q ∧ q < d + 10) ∨ d + 18 ≤ q → o'[q]! = o[q]!) ∧
    (0 ≤ eval env o d → 0 ≤ eval env o' d) := by
  intro o'
  unfold o' Lin.norm
  simp only [Id.run, id_bind]
  generalize hr1 : forIn (m := Id) (_ : Std.Legacy.Range) (_ : UInt64) _ = g
  change UInt64 at g
  have h1 := loop hr1 (fun k g => ∀ j < k, val g ∣ val o[d + 10 + j]!) (fun g => g = 1) (by simp) ?step1
  case step1 =>
    intro k g hk hg
    have hd := gcd_spec g o[d + 10 + k]!
    split
    · rename_i e; simpa [Step, pure] using e
    · show ∀ j < k + 1, _
      intro j hj
      rcases (by omega : j < k ∨ j = k) with h | h
      · exact Int.dvd_trans hd.1 (hg j h)
      · subst h; exact hd.2.1
  split
  · exact ⟨rfl, fun _ _ => rfl, id⟩
  rename_i hg1
  simp only [Bool.not_eq_true', Bool.not_eq_false, I64.lt_iff] at hg1
  rw [show val 1 = 1 from rfl] at hg1
  have hgd : ∀ j < o[d + 1]!.toNat, val g ∣ val o[d + 10 + j]! := by
    rcases h1 with h | h
    · exact h
    · subst h; exact absurd hg1 (by decide)
  have hgm : g ≠ 0xFFFFFFFFFFFFFFFF := fun e => by subst e; exact absurd hg1 (by decide)
  generalize hr2 : forIn (m := Id) (_ : Std.Legacy.Range) (_ : Array UInt64) _ = o1
  change Array UInt64 at o1
  have h2 := loop hr2 (fun k o1 => o1.size = o.size ∧ (∀ q, q < d + 10 ∨ d + 10 + k ≤ q → o1[q]! = o[q]!) ∧
      ∀ j < k, o1[d + 10 + j]! = I64.div o[d + 10 + j]! g) (fun _ => False) ⟨rfl, fun _ _ => rfl, by simp⟩ ?step2
  case step2 =>
    intro k o2 hk ⟨hsz, hfr, hset⟩
    refine ⟨by simp [hsz], fun q hq => ?_, fun j hj => ?_⟩
    · rw [get_set_ne _ _ (by omega)]; exact hfr q (by omega)
    · rw [get_set]
      by_cases e : j = k
      · subst e; rw [ite_eq_left ⟨rfl, by omega⟩, hfr _ (by omega)]
      · rw [ite_eq_right (by omega)]; exact hset j (by omega)
  have h2 : o1.size = o.size ∧ (∀ q, q < d + 10 ∨ d + 10 + o[d + 1]!.toNat ≤ q → o1[q]! = o[q]!) ∧
      ∀ j < o[d + 1]!.toNat, o1[d + 10 + j]! = I64.div o[d + 10 + j]! g := by
    rcases h2 with h | h
    · exact h
    · exact h.elim
  obtain ⟨hsz, hfr, hset⟩ := h2
  have hc := norm_const o1[d]! g hg1
  rw [hfr d (by omega)] at hc
  have key : ∀ c' : UInt64, val o[d]! < val g * val c' + val g →
      (o1.set! d c').size = o.size ∧ (∀ q, q < d ∨ (d < q ∧ q < d + 10) ∨ d + 18 ≤ q → (o1.set! d c')[q]! = o[q]!) ∧
      (0 ≤ eval env o d → 0 ≤ eval env (o1.set! d c') d) := by
    intro c' hc'
    refine ⟨by simp [hsz], fun q hq => by rw [get_set_ne _ _ (by omega)]; exact hfr q (by omega), ?_⟩
    have hT := terms_scale env o o1 d o[d + 1]!.toNat (val g) (fun j hj => ⟨hfr _ (by omega), by
      rw [hset j hj, I64.val_div _ _ (fun e => hgm e.2), Int.mul_tdiv_cancel' (hgd j hj)]⟩)
    simp only [eval, get_set, hsz, show d < o.size by omega, show d ≠ d + 1 by omega, and_true,
      ite_true, ite_false]
    rw [terms_frame _ _ _ _ _ _ (fun j hj => by omega), hfr (d + 1) (by omega), hT]
    intro h
    have : 0 < val g * (val c' + terms env o1 d o[d + 1]!.toNat + 1) := by
      rw [Int.mul_add, Int.mul_add]; omega
    apply Classical.byContradiction; intro hn
    have := Int.mul_le_mul_of_nonneg_left (show val c' + terms env o1 d o[d + 1]!.toNat + 1 ≤ 0 by omega)
      (show 0 ≤ val g by omega)
    rw [Int.mul_zero] at this
    omega
  rw [hfr d (by omega)]
  split
  · rename_i h; apply key; simpa [h] using hc
  · rename_i h; split
    · rename_i h'; apply key; rwa [ite_eq_right h, ite_eq_left h'] at hc
    · rename_i h'; apply key; rwa [ite_eq_right h, ite_eq_right h'] at hc

-- ---------------------------------------------------------------- one elimination step

/-- A row with no atoms and a constant `< 0` holds for no values of the atoms (`round`'s first answer
"no solution"). -/
theorem const_refutes (env : UInt64 → Int) (l : Array UInt64) (i : Nat) (h0 : l[i + 1]! = 0)
    (hn : I64.isNeg l[i]! = true) : eval env l i < 0 := by
  rw [I64.isNeg_iff] at hn
  simp [eval, h0, terms, hn]

/-- One step of the elimination, as `round` makes it: row `ip` of `r` has the eliminated atom with a
coefficient `kp > 0`, row `iq` with a coefficient `k < 0` (not `-2^63`); the new row is `ip·(-k/g) + iq·(kp/g)`,
`g` their gcd, written at `d` of `o` and normalized. When it is made, it holds wherever both rows hold. -/
theorem elim_step (env : UInt64 → Int) (r o : Array UInt64) (d ip iq : Nat) (kp k : UInt64)
    (hs : d + 18 ≤ o.size) (hkp : 0 < val kp) (hk : val k < 0) (hmin : k ≠ 0x8000000000000000)
    (hp : 0 ≤ eval env r ip) (hq : 0 ≤ eval env r iq) :
    let g := Lin.gcd (0 - k) kp
    let o1 := Lin.addTo o d r ip (I64.div (0 - k) g) r iq (I64.div kp g)
    o1[d + 1]! ≤ 8 → 0 ≤ eval env (Lin.norm o1 d) d := by
  intro g o1 hm
  have hkq : val (0 - k) = -val k := I64.val_neg k hmin
  have hmn : val 0x8000000000000000 = -2^63 := rfl
  have hg := (gcd_spec (0 - k) kp).2.2 (by omega) (by omega)
  have hmp : 0 ≤ val (I64.div (0 - k) g) := by
    rw [I64.val_div _ _ (fun e => by have := congrArg val e.1; rw [hkq, hmn] at this; omega)]
    exact Int.tdiv_nonneg (by omega) hg
  have hmq : 0 ≤ val (I64.div kp g) := by
    rw [I64.val_div _ _ (fun e => by have := congrArg val e.1; rw [hmn] at this; omega)]
    exact Int.tdiv_nonneg (by omega) hg
  have ha := addTo_spec env o d r ip (I64.div (0 - k) g) r iq (I64.div kp g) hs
  have hn := norm_spec env o1 d (by rw [ha.1]; exact hs) (by simp [UInt64.le_iff_toNat_le] at hm; omega)
  apply hn.2.2
  rw [ha.2.2 hm]
  exact Int.add_nonneg (Int.mul_nonneg hmp hp) (Int.mul_nonneg hmq hq)

/-- So when the new row has no atoms and a constant `< 0` (`round`'s second answer "no solution"), the two
rows it was made from have no common solution. -/
theorem elim_refutes (env : UInt64 → Int) (r o : Array UInt64) (d ip iq : Nat) (kp k : UInt64)
    (hs : d + 18 ≤ o.size) (hkp : 0 < val kp) (hk : val k < 0) (hmin : k ≠ 0x8000000000000000) :
    let g := Lin.gcd (0 - k) kp
    let o1 := Lin.addTo o d r ip (I64.div (0 - k) g) r iq (I64.div kp g)
    o1[d + 1]! ≤ 8 → (Lin.norm o1 d)[d + 1]! = 0 → I64.isNeg (Lin.norm o1 d)[d]! = true →
    eval env r ip < 0 ∨ eval env r iq < 0 := by
  intro g o1 hm h0 hn
  apply Classical.byContradiction; intro h
  have h1 := elim_step env r o d ip iq kp k hs hkp hk hmin (by omega) (by omega) hm
  exact absurd h1 (Int.not_le.mpr (const_refutes env _ d h0 hn))

end Leanc.Lin
