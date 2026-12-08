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

/-- The same for `for h : k in [:n]`, whose body has a proof that `k` is in the range. -/
theorem loop' {β} {n : Nat} {init r : β} {f : (k : Nat) → k ∈ [:n] → β → Id (ForInStep β)}
    (hr : forIn' [:n] init f = r) (I : Nat → β → Prop) (D : β → Prop) (h0 : I 0 init)
    (hs : ∀ k h b, I k b → Step I D k (f k h b)) : I n r ∨ D r := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range'] at hr
  have e : [:n].size = n := by simp [Std.Legacy.Range.size]
  have e1 : [:n].step = 1 := rfl
  suffices ∀ m s (b : β) (g : (a : Nat) → a ∈ List.range' s m 1 → β → Id (ForInStep β)),
      (∀ k h b, I k b → Step I D k (g k h b)) → s + m = n → I s b →
      forIn' (List.range' s m 1) b g = r → I n r ∨ D r from
    this _ _ init _ (fun k h b hb => hs k _ b hb) (by rw [e]; exact Nat.zero_add n) h0 hr
  intro m
  induction m with
  | zero => intro s b g _ h hb hr; subst hr; left; rw [← h]; exact hb
  | succ m ih =>
    intro s b g hg h hb hr
    have hr' : forIn' (s :: List.range' (s + 1) m 1) b (fun a (h : a ∈ s :: List.range' (s + 1) m 1) b => g a h b) = r := hr
    rw [List.forIn'_cons] at hr'
    clear hr
    have hst := hg s (by simp) b hb
    cases h' : g s (by simp) b with
    | done b' => rw [h'] at hr' hst; exact Or.inr (hr' ▸ hst)
    | yield b' => rw [h'] at hr' hst; exact ih (s + 1) b' _ (fun k h b hb => hg k _ b hb) (by omega) hst hr'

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

/-! `addTo` and `norm` write a `Vector` and read with proofs; the statements below are about its array and
`a[i]!`, which these turn them into. -/

theorem vset {m : Nat} (v : Vector UInt64 m) (i : Nat) (x : UInt64) (h : i < m) :
    (v.set i x h).toArray = v.toArray.set! i x := by
  simp [Array.set!, Array.setIfInBounds, h]

theorem aget (a : Array UInt64) (i : Nat) (h : i < a.size) : a[i] = a[i]! := by
  simp [getElem!_pos, h]

theorem vget {m : Nat} (v : Vector UInt64 m) (i : Nat) (h : i < m) : v[i] = v.toArray[i]! := by
  simp [getElem!_pos, h]

/-- A turn of a loop body, split at its `if`s. -/
theorem step_dite {β} {I : Nat → β → Prop} {D : β → Prop} {k : Nat} {c : Prop} [Decidable c]
    {x : c → Id (ForInStep β)} {y : ¬c → Id (ForInStep β)}
    (hx : ∀ h, Step I D k (x h)) (hy : ∀ h, Step I D k (y h)) : Step I D k (dite c x y) := by
  by_cases h : c
  · rw [dite_eq_left h]; exact hx h
  · rw [dite_eq_right h]; exact hy h

theorem step_ite {β} {I : Nat → β → Prop} {D : β → Prop} {k : Nat} {c : Prop} [Decidable c]
    {x y : Id (ForInStep β)} (hx : c → Step I D k x) (hy : ¬c → Step I D k y) : Step I D k (ite c x y) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact hx h
  · rw [ite_eq_right h]; exact hy h

/-- What the loop of `addTo` keeps: the form being written at `d` of `w` is, so far, `ka·` the first `i`
terms of `a` plus `kb·` the first `j` of `b`. -/
def AddInv (env : UInt64 → Int) (w0 : Array UInt64) (d : Nat) (a : Array UInt64) (ia : Nat) (ka : UInt64)
    (b : Array UInt64) (ib : Nat) (kb : UInt64) (w : Array UInt64) (i j n : Nat) : Prop :=
  Kept w0 d w ∧ i ≤ a[ia + 1]!.toNat ∧ j ≤ b[ib + 1]!.toNat ∧ n ≤ 8 ∧
  terms env w d n = val ka * terms env a ia i + val kb * terms env b ib j

/-- A turn that takes terms whose sum is 0 (nothing written), and one that writes the term `K·x`. -/
theorem inv_zero {env : UInt64 → Int} {w0 : Array UInt64} {d : Nat} {a : Array UInt64} {ia : Nat} {ka : UInt64}
    {b : Array UInt64} {ib : Nat} {kb : UInt64} {w : Array UInt64} {i j n : Nat}
    (hI : AddInv env w0 d a ia ka b ib kb w i j n) {i' j' : Nat} (hi : i' ≤ a[ia + 1]!.toNat) (hj : j' ≤ b[ib + 1]!.toNat)
    {x K : UInt64} (hK : K = 0)
    (hsum : val ka * terms env a ia i' + val kb * terms env b ib j' =
      val ka * terms env a ia i + val kb * terms env b ib j + val K * env x) :
    AddInv env w0 d a ia ka b ib kb w i' j' n := by
  refine ⟨hI.1, hi, hj, hI.2.2.2.1, ?_⟩
  rw [hI.2.2.2.2, hsum, hK]; simp [show val 0 = 0 from rfl]

theorem inv_write {env : UInt64 → Int} {w0 : Array UInt64} {d : Nat} {a : Array UInt64} {ia : Nat} {ka : UInt64}
    {b : Array UInt64} {ib : Nat} {kb : UInt64} {w : Array UInt64} {i j n : Nat}
    (hI : AddInv env w0 d a ia ka b ib kb w i j n) (hn : n < 8) (hs : d + 18 ≤ w0.size)
    {i' j' : Nat} (hi : i' ≤ a[ia + 1]!.toNat) (hj : j' ≤ b[ib + 1]!.toNat) {x K : UInt64}
    (hsum : val ka * terms env a ia i' + val kb * terms env b ib j' =
      val ka * terms env a ia i + val kb * terms env b ib j + val K * env x) :
    AddInv env w0 d a ia ka b ib kb ((w.set! (d + 2 + n) x).set! (d + 10 + n) K) i' j' (n + 1) := by
  refine ⟨kept_write x K hI.1 hn, hi, hj, by omega, ?_⟩
  rw [terms_push _ _ _ _ _ _ hn (by rw [hI.1.1]; exact hs), hI.2.2.2.2, hsum]

/-- What the term taken adds: of `a` alone, of `b` alone, of both (the same atom). -/
theorem sum_a (env : UInt64 → Int) (a : Array UInt64) (ia : Nat) (ka kb : UInt64) (T : Int) (i : Nat)
    (h : I64.mulOk a[ia + 10 + i]! ka = true) :
    val ka * terms env a ia (i + 1) + val kb * T =
      val ka * terms env a ia i + val kb * T + val (a[ia + 10 + i]! * ka) * env a[ia + 2 + i]! := by
  simp only [terms]; rw [I64.val_mul _ _ h]; grind

theorem sum_b (env : UInt64 → Int) (b : Array UInt64) (ib : Nat) (ka kb : UInt64) (T : Int) (j : Nat)
    (h : I64.mulOk b[ib + 10 + j]! kb = true) :
    val ka * T + val kb * terms env b ib (j + 1) =
      val ka * T + val kb * terms env b ib j + val (0 + b[ib + 10 + j]! * kb) * env b[ib + 2 + j]! := by
  simp only [terms, UInt64.zero_add]; rw [I64.val_mul _ _ h]; grind

theorem sum_ab (env : UInt64 → Int) (a : Array UInt64) (ia : Nat) (b : Array UInt64) (ib : Nat) (ka kb : UInt64)
    (i j : Nat) (hx : a[ia + 2 + i]! = b[ib + 2 + j]!) (hu : I64.mulOk a[ia + 10 + i]! ka = true)
    (hv : I64.mulOk b[ib + 10 + j]! kb = true) (hs : I64.addOk (a[ia + 10 + i]! * ka) (b[ib + 10 + j]! * kb) = true) :
    val ka * terms env a ia (i + 1) + val kb * terms env b ib (j + 1) =
      val ka * terms env a ia i + val kb * terms env b ib j +
        val (a[ia + 10 + i]! * ka + b[ib + 10 + j]! * kb) * env b[ib + 2 + j]! := by
  simp only [terms]; rw [I64.val_add _ _ hs, I64.val_mul _ _ hu, I64.val_mul _ _ hv, hx]; grind

set_option maxHeartbeats 1000000 in
theorem addTo_spec (env : UInt64 → Int) {m : Nat} (w0 : Vector UInt64 m) (d : Nat) (a : Array UInt64) (ia : Nat)
    (ka : UInt64) (b : Array UInt64) (ib : Nat) (kb : UInt64) (hs : d + 18 ≤ m) :
    let r := (Lin.addTo w0 d a ia ka b ib kb).toArray
    (∀ q, q < d ∨ d + 18 ≤ q → r[q]! = w0.toArray[q]!) ∧
    (r[d + 1]! ≤ 8 → eval env r d = val ka * eval env a ia + val kb * eval env b ib) := by
  intro r
  have hm : w0.toArray.size = m := by simp
  have h0 : Kept w0.toArray d (w0.set (d + 1) 9 (by omega)).toArray := by
    rw [vset]
    refine ⟨size_set .., fun q hq => get_set_ne _ _ (by omega), ?_⟩
    rw [get_set]; split <;> simp_all <;> omega
  have kept : ∀ w : Vector UInt64 m, Kept w0.toArray d w.toArray →
      (∀ q, q < d ∨ d + 18 ≤ q → w.toArray[q]! = w0.toArray[q]!) ∧
      (w.toArray[d + 1]! ≤ 8 → eval env w.toArray d = val ka * eval env a ia + val kb * eval env b ib) :=
    fun w hk => ⟨hk.2.1, fun h => absurd (hk.2.2 ▸ h) (by decide)⟩
  unfold r Lin.addTo
  split
  case isFalse hw => exact absurd (show 18 ≤ m ∧ d ≤ m - 18 by omega) hw
  rename_i hw
  split
  case isFalse => exact kept _ h0
  rename_i h
  dsimp only
  by_cases hmul : (!(I64.mulOk (a[ia]'(by omega)) ka && I64.mulOk (b[ib]'(by omega)) kb &&
      I64.addOk ((a[ia]'(by omega)) * ka) ((b[ib]'(by omega)) * kb))) = true
  · rw [ite_eq_left hmul]; exact kept _ h0
  rw [ite_eq_right hmul]
  by_cases hn : (a[ia + 1]'(by omega)).toNat ≤ 8 ∧ (b[ib + 1]'(by omega)).toNat ≤ 8
  · rw [dite_eq_left hn]
    have hn' := hn
    simp only [aget] at hn'
    generalize hr : forIn (m := Id) (_ : Std.Legacy.Range) (_ : Option (Vector UInt64 m) × Vector UInt64 m × Nat × Nat × Nat) _ = st
    have := loop hr (fun k s => s.1 = none ∧ AddInv env w0.toArray d a ia ka b ib kb s.2.1.toArray s.2.2.1 s.2.2.2.1 s.2.2.2.2 ∧ k ≤ s.2.2.1 + s.2.2.2.1)
      (fun s => (∀ r, s.1 = some r → Kept w0.toArray d r.toArray) ∧ (s.1 = none → AddInv env w0.toArray d a ia ka b ib kb s.2.1.toArray s.2.2.1 s.2.2.2.1 s.2.2.2.2 ∧
        s.2.2.1 = a[ia + 1]!.toNat ∧ s.2.2.2.1 = b[ib + 1]!.toNat))
      ⟨rfl, ⟨h0, by simp, by simp, by simp, by simp [terms]⟩, Nat.le_refl _⟩ ?step
    case step =>
      intro k st hk ⟨ho, hinv, hkij⟩
      obtain ⟨o, w, i, j, n⟩ := st
      simp only at ho hinv hkij; subst ho
      have hs' : d + 18 ≤ w0.toArray.size := by simp; omega
      have hi0 := hinv.2.1
      have hj0 := hinv.2.2.1
      clear hr kept h0
      dsimp only
      simp only [aget]
      repeat' (first | (apply step_dite <;> intro _) | (apply step_ite <;> intro _))
      all_goals simp only [Step, pure, true_and] at *
      all_goals first
        | exact ⟨fun r e => by cases e; exact hinv.1, fun e => by cases e⟩
        | exact ⟨fun r e => by simp at e, fun _ => ⟨hinv, by omega, by omega⟩⟩
        | (refine ⟨?_, by omega⟩
           first
             | exact inv_zero hinv (by omega) (by omega) (by simp_all) (sum_a env a ia ka kb _ i (by simp_all))
             | exact inv_zero hinv (by omega) (by omega) (by simp_all) (sum_b env b ib ka kb _ j (by simp_all))
             | exact inv_zero hinv (by omega) (by omega) (by simp_all)
                 (sum_ab env a ia b ib ka kb i j (UInt64.le_antisymm (by simp_all) (by simp_all)) (by simp_all) (by simp_all) (by simp_all))
             | (rw [vset, vset]
                first
                  | exact inv_write hinv (by omega) hs' (by omega) (by omega) (sum_a env a ia ka kb _ i (by simp_all))
                  | exact inv_write hinv (by omega) hs' (by omega) (by omega) (sum_b env b ib ka kb _ j (by simp_all))
                  | exact inv_write hinv (by omega) hs' (by omega) (by omega)
                      (sum_ab env a ia b ib ka kb i j (UInt64.le_antisymm (by simp_all) (by simp_all)) (by simp_all) (by simp_all) (by simp_all))))
        | (exfalso; rcases UInt64.le_total a[ia + 2 + i]! b[ib + 2 + j]! with h | h <;> simp_all; done)
        | (exfalso; simp_all; done)
        | skip
    have hD : (∀ r, st.1 = some r → Kept w0.toArray d r.toArray) ∧ (st.1 = none →
        AddInv env w0.toArray d a ia ka b ib kb st.2.1.toArray st.2.2.1 st.2.2.2.1 st.2.2.2.2 ∧
        st.2.2.1 = a[ia + 1]!.toNat ∧ st.2.2.2.1 = b[ib + 1]!.toNat) := by
      rcases this with ⟨h1, h2, h3⟩ | h
      · exact ⟨fun r e => by simp [h1] at e, fun _ => ⟨h2, by have := h2.2.1; have := h2.2.2.1; omega,
          by have := h2.2.1; have := h2.2.2.1; omega⟩⟩
      · exact h
    obtain ⟨o, w, i, j, n⟩ := st
    clear hr this
    simp only [id_bind] at hD ⊢
    cases o with
    | some r' => exact kept _ (hD.1 r' rfl)
    | none =>
      obtain ⟨⟨hw, -, -, hn8, ht⟩, hi, hj⟩ := hD.2 rfl
      dsimp only [Id.run, pure]
      rw [vset, vset]
      simp only [aget] at hmul ⊢
      have hs0 : d + 18 ≤ w.toArray.size := by rw [hw.1]; simp; omega
      refine ⟨fun q hq => ?_, fun _ => ?_⟩
      · rw [get_set_ne _ _ (by omega), get_set_ne _ _ (by omega)]; exact hw.2.1 q hq
      · simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hmul
        have hn' : (n.toUInt64).toNat = n := by simp; omega
        simp only [eval, get_set, size_set, show d < w.toArray.size by omega, show d + 1 < w.toArray.size by omega,
          show d + 1 ≠ d by omega, and_true, ite_true, ite_false, hn']
        rw [terms_frame _ _ _ _ _ _ (fun j hj => by omega), terms_frame _ _ _ _ _ _ (fun j hj => by omega), ht,
          I64.val_add _ _ hmul.2, I64.val_mul _ _ hmul.1.1, I64.val_mul _ _ hmul.1.2, ← hi, ← hj]
        grind
  · rw [dite_eq_right hn]; exact kept _ h0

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

theorem ok_le (l : Array UInt64) (i : Nat) (h : Lin.ok l i = true) : l[i + 1]! ≤ 8 := by
  unfold Lin.ok at h; split at h
  · simpa [aget] using h
  · simp at h

theorem add_eval (env : UInt64 → Int) (a : Array UInt64) (ka : UInt64) (b : Array UInt64) (kb : UInt64)
    (h : Lin.ok (Lin.add a ka b kb) 0 = true) :
    eval env (Lin.add a ka b kb) 0 = val ka * eval env a 0 + val kb * eval env b 0 :=
  (addTo_spec env _ 0 a 0 ka b 0 kb (by omega)).2 (ok_le _ 0 h)

/-- `norm` changes only the constant and the coefficients of the form at `d`, and a row it is given
that holds still holds after it: the coefficients divided by a common divisor, the constant rounded
down (or more). For integer atoms. -/
theorem norm_spec (env : UInt64 → Int) {m : Nat} (o : Vector UInt64 m) (d : Nat) (hs : d + 18 ≤ m)
    (hn : o.toArray[d + 1]!.toNat ≤ 8) :
    let o' := (Lin.norm o d).toArray
    (∀ q, q < d ∨ (d < q ∧ q < d + 10) ∨ d + 18 ≤ q → o'[q]! = o.toArray[q]!) ∧
    (0 ≤ eval env o.toArray d → 0 ≤ eval env o' d) := by
  intro o'
  unfold o' Lin.norm
  split
  case isFalse hw => exact absurd (show 18 ≤ m ∧ d ≤ m - 18 by omega) hw
  rename_i hw
  have hsz : d + 18 ≤ o.toArray.size := by simp; omega
  have hn' : (o[d + 1]'(by omega)).toNat ≤ 8 := by rw [vget]; exact hn
  dsimp only
  rw [dite_eq_left hn']
  generalize hr1 : forIn' (m := Id) (_ : Std.Legacy.Range) (_ : UInt64) _ = g
  have h1 := loop' hr1 (fun k g => ∀ j < k, val g ∣ val o.toArray[d + 10 + j]!) (fun g => g = 1) (by simp) ?step1
  case step1 =>
    intro k hk g hg
    have hd := gcd_spec g o.toArray[d + 10 + k]!
    simp only [vget]
    split
    · rename_i e; simpa [Step, pure] using e
    · show ∀ j < k + 1, _
      intro j hj
      rcases (by omega : j < k ∨ j = k) with h | h
      · exact Int.dvd_trans hd.1 (hg j h)
      · subst h; exact hd.2.1
  simp only [Id.run, id_bind]
  split
  · exact ⟨fun _ _ => rfl, id⟩
  rename_i hg1
  simp only [Bool.not_eq_true', Bool.not_eq_false, I64.lt_iff] at hg1
  rw [show val 1 = 1 from rfl] at hg1
  have htn : (o[d + 1]'(by omega)).toNat = o.toArray[d + 1]!.toNat := by rw [vget]
  have hgd : ∀ j < o.toArray[d + 1]!.toNat, val g ∣ val o.toArray[d + 10 + j]! := by
    rcases h1 with h | h
    · rw [htn] at h; exact h
    · subst h; exact absurd hg1 (by decide)
  have hgm : g ≠ 0xFFFFFFFFFFFFFFFF := fun e => by subst e; exact absurd hg1 (by decide)
  generalize hr2 : forIn' (m := Id) (_ : Std.Legacy.Range) (_ : Vector UInt64 m) _ = o1
  have h2 := loop' hr2 (fun k o1 => (∀ q, q < d + 10 ∨ d + 10 + k ≤ q → o1.toArray[q]! = o.toArray[q]!) ∧
      ∀ j < k, o1.toArray[d + 10 + j]! = I64.div o.toArray[d + 10 + j]! g) (fun _ => False) ⟨fun _ _ => rfl, by simp⟩ ?step2
  case step2 =>
    intro k hk o2 ⟨hfr, hset⟩
    have hk' : k < o.toArray[d + 1]!.toNat := by rw [← htn]; exact Membership.get_elem_helper hk rfl
    simp only [Step, pure]
    rw [vset, vget]
    refine ⟨fun q hq => ?_, fun j hj => ?_⟩
    · rw [get_set_ne _ _ (by omega)]; exact hfr q (by omega)
    · rw [get_set]
      by_cases e : j = k
      · subst e; rw [ite_eq_left ⟨rfl, by simp; omega⟩, hfr _ (by omega)]
      · rw [ite_eq_right (by omega)]; exact hset j (by omega)
  have h2 : (∀ q, q < d + 10 ∨ d + 10 + o[d + 1].toNat ≤ q → o1.toArray[q]! = o.toArray[q]!) ∧
      ∀ j < o[d + 1].toNat, o1.toArray[d + 10 + j]! = I64.div o.toArray[d + 10 + j]! g := by
    rcases h2 with h | h
    · exact h
    · exact h.elim
  rw [htn] at h2
  obtain ⟨hfr, hset⟩ := h2
  have hc := norm_const o1.toArray[d]! g hg1
  rw [hfr d (by omega)] at hc
  have key : ∀ c' : UInt64, val o.toArray[d]! < val g * val c' + val g →
      (∀ q, q < d ∨ (d < q ∧ q < d + 10) ∨ d + 18 ≤ q → (o1.toArray.set! d c')[q]! = o.toArray[q]!) ∧
      (0 ≤ eval env o.toArray d → 0 ≤ eval env (o1.toArray.set! d c') d) := by
    intro c' hc'
    refine ⟨fun q hq => by rw [get_set_ne _ _ (by omega)]; exact hfr q (by omega), ?_⟩
    have hT := terms_scale env o.toArray o1.toArray d o.toArray[d + 1]!.toNat (val g) (fun j hj => ⟨hfr _ (by omega), by
      rw [hset j hj, I64.val_div _ _ (fun e => hgm e.2), Int.mul_tdiv_cancel' (hgd j hj)]⟩)
    simp only [eval, get_set, show d < o1.toArray.size by simp; omega, show d ≠ d + 1 by omega, and_true,
      ite_true, ite_false]
    rw [terms_frame _ _ _ _ _ _ (fun j hj => by omega), hfr (d + 1) (by omega), hT]
    intro h
    have : 0 < val g * (val c' + terms env o1.toArray d o.toArray[d + 1]!.toNat + 1) := by
      rw [Int.mul_add, Int.mul_add]; omega
    apply Classical.byContradiction; intro hn
    have := Int.mul_le_mul_of_nonneg_left (show val c' + terms env o1.toArray d o.toArray[d + 1]!.toNat + 1 ≤ 0 by omega)
      (show 0 ≤ val g by omega)
    rw [Int.mul_zero] at this
    omega
  simp only [vget, pure]
  rw [hfr d (by omega)]
  split
  · rename_i h; rw [vset]; apply key; simpa [h] using hc
  · rename_i h; split
    · rename_i h'; rw [vset]; apply key; rwa [ite_eq_right h, ite_eq_left h'] at hc
    · rename_i h'; rw [vset]; apply key; rwa [ite_eq_right h, ite_eq_right h'] at hc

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
theorem elim_step (env : UInt64 → Int) (r : Array UInt64) {m : Nat} (o : Vector UInt64 m) (d ip iq : Nat)
    (kp k : UInt64) (hs : d + 18 ≤ m) (hkp : 0 < val kp) (hk : val k < 0) (hmin : k ≠ 0x8000000000000000)
    (hp : 0 ≤ eval env r ip) (hq : 0 ≤ eval env r iq) :
    let g := Lin.gcd (0 - k) kp
    let o1 := Lin.addTo o d r ip (I64.div (0 - k) g) r iq (I64.div kp g)
    o1.toArray[d + 1]! ≤ 8 → 0 ≤ eval env (Lin.norm o1 d).toArray d := by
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
  have hn := norm_spec env o1 d hs (by simp [UInt64.le_iff_toNat_le] at hm; omega)
  apply hn.2
  rw [ha.2 hm]
  exact Int.add_nonneg (Int.mul_nonneg hmp hp) (Int.mul_nonneg hmq hq)

/-- So when the new row has no atoms and a constant `< 0` (`round`'s second answer "no solution"), the two
rows it was made from have no common solution. -/
theorem elim_refutes (env : UInt64 → Int) (r : Array UInt64) {m : Nat} (o : Vector UInt64 m) (d ip iq : Nat)
    (kp k : UInt64) (hs : d + 18 ≤ m) (hkp : 0 < val kp) (hk : val k < 0) (hmin : k ≠ 0x8000000000000000) :
    let g := Lin.gcd (0 - k) kp
    let o1 := Lin.addTo o d r ip (I64.div (0 - k) g) r iq (I64.div kp g)
    o1.toArray[d + 1]! ≤ 8 → (Lin.norm o1 d).toArray[d + 1]! = 0 → I64.isNeg (Lin.norm o1 d).toArray[d]! = true →
    eval env r ip < 0 ∨ eval env r iq < 0 := by
  intro g o1 hm h0 hn
  apply Classical.byContradiction; intro h
  have h1 := elim_step env r o d ip iq kp k hs hkp hk hmin (by omega) (by omega) hm
  exact absurd h1 (Int.not_le.mpr (const_refutes env _ d h0 hn))

end Leanc.Lin
