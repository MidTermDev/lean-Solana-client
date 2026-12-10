import Leanc.Linear

/-!
# Soundness of `Lin.round` and `Lin.refute`

Completes the linear-prover verification started in `Leanc.Linear`:

* `copy_spec`, `addTo_rising`, `norm_rising`: `copy`, `addTo`, and `norm` keep every row's atoms in
  strictly rising order, and whenever `addTo` succeeds (`count ≤ 8`) on two rising rows, every atom
  shared by both rows passed its `mulOk`/`addOk` checks in the merge turn.
* `int64_min_fails`, `elim_step_full`: when a negative-side row has coefficient `-2^63`
  (`0x8000000000000000`), `addTo` cannot succeed on the shared eliminated atom — removing the
  `k ≠ -2^63` side condition from `elim_step`.
* `round_sound`, `refute_sound`, `refute_unsat`: `Lin.round` (with its scratch layout `3024..3951`)
  and `Lin.refute` (all 48 rounds) answer `true` ("no solution") only when no integer valuation
  `env : UInt64 → Int` satisfies all input rows.
-/

namespace Leanc.Lin
open I64 (val)

-- ---------------------------------------------------------------- rising atoms and row framing

/-- A form at offset `i` of `l` has at most 8 atoms in strictly rising order. -/
def Rising (l : Array UInt64) (i : Nat) : Prop :=
  l[i + 1]!.toNat ≤ 8 ∧
  ∀ j1 j2, j1 < j2 → j2 < l[i + 1]!.toNat → l[i + 2 + j1]! < l[i + 2 + j2]!

/-- Two arrays agree on all 18 words of the form at `i`. -/
theorem eval_congr (env : UInt64 → Int) (w o : Array UInt64) (iw io : Nat)
    (h : ∀ k < 18, w[iw + k]! = o[io + k]!) (hn : o[io + 1]!.toNat ≤ 8) :
    eval env w iw = eval env o io := by
  have hterms : ∀ m ≤ o[io + 1]!.toNat, terms env w iw m = terms env o io m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ k ih =>
      simp only [terms]
      rw [ih (by omega)]
      have h1 : w[iw + 10 + k]! = o[io + 10 + k]! := by
        rw [Nat.add_assoc, Nat.add_assoc]; exact h (10 + k) (by omega)
      have h2 : w[iw + 2 + k]! = o[io + 2 + k]! := by
        rw [Nat.add_assoc, Nat.add_assoc]; exact h (2 + k) (by omega)
      rw [h1, h2]
  have h0 : w[iw]! = o[io]! := by simpa using h 0 (by omega)
  simp only [eval, h0, h 1 (by omega)]
  rw [hterms _ (Nat.le_refl _)]

theorem rising_congr (w o : Array UInt64) (iw io : Nat)
    (h : ∀ k < 18, w[iw + k]! = o[io + k]!) (ho : Rising o io) : Rising w iw := by
  refine ⟨by rw [h 1 (by omega)]; exact ho.1, fun j1 j2 h1 h2 => ?_⟩
  rw [h 1 (by omega)] at h2
  have := ho.1
  have he1 : w[iw + 2 + j1]! = o[io + 2 + j1]! := by
    rw [Nat.add_assoc, Nat.add_assoc]; exact h (2 + j1) (by omega)
  have he2 : w[iw + 2 + j2]! = o[io + 2 + j2]! := by
    rw [Nat.add_assoc, Nat.add_assoc]; exact h (2 + j2) (by omega)
  rw [he1, he2]
  exact ho.2 j1 j2 h1 h2

theorem copy_spec (env : UInt64 → Int) (w0 : Array UInt64) (d : Nat) (src : Array UInt64) (s : Nat)
    (hs : d + 18 ≤ w0.size) (hsrc : Rising src s) :
    let w := Lin.copy w0 d src s
    w.size = w0.size ∧
    (∀ q, q < d ∨ d + 18 ≤ q → w[q]! = w0[q]!) ∧
    Rising w d ∧
    eval env w d = eval env src s := by
  unfold Lin.copy
  simp only [Id.run, id_bind]
  have hlen : src[s + 1]!.toNat ≤ 8 := hsrc.1
  have hlenEq : Lin.len src s = src[s + 1]!.toNat := by
    unfold Lin.len
    rw [ite_eq_right (by simp [UInt64.lt_iff_toNat_lt]; omega)]
  rw [hlenEq]
  let w1 := (w0.set! d src[s]!).set! (d + 1) src[s + 1]!
  have hw1Sz : w1.size = w0.size := by simp [w1]
  have hw1Fr : ∀ q, q < d ∨ d + 18 ≤ q → w1[q]! = w0[q]! := fun q hq => by
    simp only [w1]; rw [get_set_ne _ _ (by omega), get_set_ne _ _ (by omega)]
  have hw1C : w1[d]! = src[s]! := by
    simp only [w1]; rw [get_set_ne _ _ (by omega), get_set, ite_eq_left ⟨rfl, by omega⟩]
  have hw1N : w1[d + 1]! = src[s + 1]! := by
    simp only [w1]; rw [get_set, ite_eq_left ⟨rfl, by rw [size_set]; omega⟩]
  generalize hr : forIn (m := Id) [:src[s + 1]!.toNat] w1 _ = w
  have h := loop hr
    (fun k a => a.size = w0.size ∧ (∀ q, q < d ∨ d + 18 ≤ q → a[q]! = w0[q]!) ∧
      a[d]! = src[s]! ∧ a[d + 1]! = src[s + 1]! ∧
      ∀ j < k, a[d + 2 + j]! = src[s + 2 + j]! ∧ a[d + 10 + j]! = src[s + 10 + j]!)
    (fun _ => False) ⟨hw1Sz, hw1Fr, hw1C, hw1N, fun _ h => by omega⟩ ?step
  case step =>
    intro k a hk ⟨hsz, hfr, hc, hn, hcp⟩
    dsimp only [Step, pure]
    refine ⟨by simp [hsz],
      fun q hq => by rw [get_set_ne _ _ (by omega), get_set_ne _ _ (by omega)]; exact hfr q hq,
      by rw [get_set_ne _ _ (by omega), get_set_ne _ _ (by omega)]; exact hc,
      by rw [get_set_ne _ _ (by omega), get_set_ne _ _ (by omega)]; exact hn,
      fun j hj => ?_⟩
    by_cases e : j = k
    · subst e
      refine ⟨by rw [get_set_ne _ _ (by omega), get_set, ite_eq_left ⟨rfl, by omega⟩],
              by rw [get_set, ite_eq_left ⟨rfl, by rw [size_set]; omega⟩]⟩
    · refine ⟨by rw [get_set_ne _ _ (by omega), get_set_ne _ _ (by omega)]; exact (hcp j (by omega)).1,
              by rw [get_set_ne _ _ (by omega), get_set_ne _ _ (by omega)]; exact (hcp j (by omega)).2⟩
  rcases h with ⟨hsz, hfr, hc, hn, hcp⟩ | hF
  · dsimp only [pure]
    refine ⟨hsz, hfr, ⟨by rw [hn]; exact hsrc.1, fun j1 j2 h1 h2 => ?_⟩, ?_⟩
    · rw [hn] at h2
      rw [(hcp j1 (by omega)).1, (hcp j2 h2).1]
      exact hsrc.2 j1 j2 h1 h2
    · have hterms : ∀ m ≤ src[s + 1]!.toNat, terms env w d m = terms env src s m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ k ih =>
          simp only [terms]
          rw [ih (by omega), (hcp k (by omega)).1, (hcp k (by omega)).2]
      simp only [eval]
      rw [hc, hn, hterms _ (Nat.le_refl _)]
  · exact hF.elim

theorem norm_rising (o : Array UInt64) (d : Nat) (hs : d + 18 ≤ o.size) (ho : Rising o d) :
    Rising (Lin.norm o d) d := by
  have hn := norm_spec (fun _ => 0) o d hs ho.1
  have hfr := hn.2.1
  have := ho.1
  refine ⟨by rw [hfr (d + 1) (by omega)]; exact ho.1, fun j1 j2 h1 h2 => ?_⟩
  rw [hfr (d + 1) (by omega)] at h2
  rw [hfr (d + 2 + j1) (by omega), hfr (d + 2 + j2) (by omega)]
  exact ho.2 j1 j2 h1 h2

-- ---------------------------------------------------------------- addTo rising order & shared atoms

/-- Loop invariant for `addTo` tracking strictly rising atoms and shared-atom overflow checks. -/
private def AddOrdInv (w0 : Array UInt64) (d : Nat) (a : Array UInt64) (ia : Nat) (ka : UInt64)
    (b : Array UInt64) (ib : Nat) (kb : UInt64) (s : Array UInt64 × Nat × Nat × Nat) : Prop :=
  let (w, i, j, n) := s
  let na := a[ia + 1]!.toNat
  let nb := b[ib + 1]!.toNat
  Kept w0 d w ∧ i ≤ na ∧ j ≤ nb ∧ n ≤ 8 ∧
  (∀ t1 t2, t1 < t2 → t2 < n → w[d + 2 + t1]! < w[d + 2 + t2]!) ∧
  (∀ t < n, i < na → w[d + 2 + t]! < a[ia + 2 + i]!) ∧
  (∀ t < n, j < nb → w[d + 2 + t]! < b[ib + 2 + j]!) ∧
  (∀ jq < j, i < na → b[ib + 2 + jq]! < a[ia + 2 + i]!) ∧
  (∀ jp < i, j < nb → a[ia + 2 + jp]! < b[ib + 2 + j]!) ∧
  (∀ jp < i, ∀ jq < j, a[ia + 2 + jp]! = b[ib + 2 + jq]! →
    I64.mulOk a[ia + 10 + jp]! ka = true ∧
    I64.mulOk b[ib + 10 + jq]! kb = true ∧
    I64.addOk (a[ia + 10 + jp]! * ka) (b[ib + 10 + jq]! * kb) = true)

private theorem ui64_lt_trans {x y z : UInt64} (h1 : x < y) (h2 : y < z) : x < z := by
  simp only [UInt64.lt_iff_toNat_lt] at *; omega

private theorem ui64_ne_of_lt {x y : UInt64} (h : x < y) : x ≠ y := by
  intro e; subst e; simp only [UInt64.lt_iff_toNat_lt] at h; omega

/-- When `addTo` succeeds on two rising rows, the output row is rising and every atom appearing in
both rows passed its `mulOk`/`addOk` checks in the merge turn. -/
theorem addTo_rising (w0 : Array UInt64) (d : Nat) (a : Array UInt64) (ia : Nat) (ka : UInt64)
    (b : Array UInt64) (ib : Nat) (kb : UInt64) (hs : d + 18 ≤ w0.size)
    (ha : Rising a ia) (hb : Rising b ib) :
    let r := Lin.addTo w0 d a ia ka b ib kb
    r[d + 1]! ≤ 8 →
    Rising r d ∧
    ∀ jp < a[ia + 1]!.toNat, ∀ jq < b[ib + 1]!.toNat, a[ia + 2 + jp]! = b[ib + 2 + jq]! →
      I64.mulOk a[ia + 10 + jp]! ka = true ∧
      I64.mulOk b[ib + 10 + jq]! kb = true ∧
      I64.addOk (a[ia + 10 + jp]! * ka) (b[ib + 10 + jq]! * kb) = true := by
  intro r
  have h0 : Kept w0 d (w0.set! (d + 1) 9) := by
    refine ⟨size_set .., fun q hq => get_set_ne _ _ (by omega), ?_⟩
    rw [get_set]; split <;> simp_all <;> omega
  unfold r Lin.addTo
  simp only [Id.run, id_bind]
  split
  · dsimp only [pure]
    intro hm; exact absurd (h0.2.2 ▸ hm) (by decide)
  · rename_i hm
    generalize hr : forIn (m := Id) (_ : Std.Legacy.Range)
      (_ : Option (Array UInt64) × Array UInt64 × Nat × Nat × Nat) _ = st
    have hloop := loop hr
      (fun k s => s.1 = none ∧ AddOrdInv w0 d a ia ka b ib kb s.2 ∧ k ≤ s.2.2.1 + s.2.2.2.1)
      (fun s => (∀ r, s.1 = some r → Kept w0 d r) ∧
        (s.1 = none → AddOrdInv w0 d a ia ka b ib kb s.2 ∧
          s.2.2.1 = a[ia + 1]!.toNat ∧ s.2.2.2.1 = b[ib + 1]!.toNat))
      ⟨rfl, ⟨h0, by omega, by omega, by omega, fun _ _ _ h => by omega, fun _ h => by omega,
        fun _ h => by omega, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩,
        Nat.le_refl _⟩ ?step
    case step =>
      intro k st hk ⟨ho, hinv, hkij⟩
      obtain ⟨o, w, i, j, n⟩ := st
      simp only [AddOrdInv] at ho hinv hkij; subst ho
      obtain ⟨hw, hi, hj, hn, hord, hta, htb, hba, hab, hsh⟩ := hinv
      have hpush : ∀ (x coeff : UInt64) (hn8 : n < 8),
          (∀ t < n, w[d + 2 + t]! < x) →
          let w' := (w.set! (d + 2 + n) x).set! (d + 10 + n) coeff
          (∀ t1 t2, t1 < t2 → t2 < n + 1 → w'[d + 2 + t1]! < w'[d + 2 + t2]!) ∧
          (∀ t < n + 1, ∀ y : UInt64, x < y → w'[d + 2 + t]! < y) := by
        intro x coeff hn8 htx
        have hget : ∀ t < n + 1, ((w.set! (d + 2 + n) x).set! (d + 10 + n) coeff)[d + 2 + t]! =
            if t = n then x else w[d + 2 + t]! := by
          intro t ht
          rw [get_set_ne _ _ (by omega), get_set]
          by_cases e : t = n
          · subst e; rw [ite_eq_left ⟨rfl, by rw [hw.1]; omega⟩, ite_eq_left rfl]
          · rw [ite_eq_right (by omega), ite_eq_right e]
        refine ⟨fun t1 t2 h1 h2 => ?_, fun t ht y hxy => ?_⟩
        · rw [hget t1 (by omega), hget t2 (by omega)]
          by_cases e2 : t2 = n
          · subst e2; rw [ite_eq_right (by omega), ite_eq_left rfl]; exact htx t1 h1
          · rw [ite_eq_right (by omega), ite_eq_right e2]; exact hord t1 t2 h1 (by omega)
        · rw [hget t ht]
          by_cases e : t = n
          · subst e; rw [ite_eq_left rfl]; exact hxy
          · rw [ite_eq_right e]; exact ui64_lt_trans (htx t (by omega)) hxy
      dsimp only
      split
      · rename_i h; simp at h
        exact ⟨by simp, fun _ => ⟨⟨hw, hi, hj, hn, hord, hta, htb, hba, hab, hsh⟩,
          by dsimp only; omega, by dsimp only; omega⟩⟩
      rename_i hdone; simp at hdone
      split
      · -- branch `a`: `j ≥ nb ∨ (i < na ∧ a[i] < b[j])`
        rename_i h1
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
        have hia : i < a[ia + 1]!.toNat := by
          rcases h1 with hge | hlt
          · omega
          · exact hlt.1
        have hltb : j < b[ib + 1]!.toNat → a[ia + 2 + i]! < b[ib + 2 + j]! := by
          intro hjb; rcases h1 with hge | hlt
          · omega
          · exact hlt.2
        have hba' : ∀ jq < j, i + 1 < a[ia + 1]!.toNat → b[ib + 2 + jq]! < a[ia + 2 + (i + 1)]! :=
          fun jq hjq hi1 => ui64_lt_trans (hba jq hjq hia) (ha.2 i (i + 1) (by omega) hi1)
        have hab' : ∀ jp < i + 1, j < b[ib + 1]!.toNat → a[ia + 2 + jp]! < b[ib + 2 + j]! := by
          intro jp hjp hjb
          by_cases e : jp = i
          · subst e; exact hltb hjb
          · exact hab jp (by omega) hjb
        have hsh' : ∀ jp < i + 1, ∀ jq < j, a[ia + 2 + jp]! = b[ib + 2 + jq]! →
            I64.mulOk a[ia + 10 + jp]! ka = true ∧ I64.mulOk b[ib + 10 + jq]! kb = true ∧
            I64.addOk (a[ia + 10 + jp]! * ka) (b[ib + 10 + jq]! * kb) = true := by
          intro jp hjp jq hjq heq
          by_cases e : jp = i
          · subst e; exact absurd heq.symm (ui64_ne_of_lt (hba jq hjq hia))
          · exact hsh jp (by omega) jq hjq heq
        split
        · exact ⟨fun r e => by simp at e; exact e ▸ hw, by simp⟩
        split
        · split
          · exact ⟨fun r e => by simp at e; exact e ▸ hw, by simp⟩
          · have hn8 : n < 8 := by simp at *; omega
            have hp := hpush a[ia + 2 + i]! (a[ia + 10 + i]! * ka) hn8 (fun t ht => hta t ht hia)
            refine ⟨rfl, ⟨kept_write _ _ hw hn8, by omega, by simpa using hj, by omega,
              hp.1, fun t ht hi1 => hp.2 t ht _ (ha.2 i (i + 1) (by omega) hi1),
              fun t ht hjb => hp.2 t ht _ (hltb hjb), hba', hab', hsh'⟩, by dsimp only; omega⟩
        · refine ⟨rfl, ⟨hw, by omega, by simpa using hj, by simpa using hn, hord,
            fun t ht hi1 => ui64_lt_trans (hta t ht hia) (ha.2 i (i + 1) (by omega) hi1),
            htb, hba', hab', hsh'⟩, by dsimp only; omega⟩
      rename_i h1; simp at h1
      split
      · -- branch `b`: `i ≥ na ∨ b[j] < a[i]`
        rename_i h2
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
        have hjb : j < b[ib + 1]!.toNat := by omega
        have hlta : i < a[ia + 1]!.toNat → b[ib + 2 + j]! < a[ia + 2 + i]! := by
          intro hia; rcases h2 with hge | hlt
          · omega
          · exact hlt
        have hab' : ∀ jp < i, j + 1 < b[ib + 1]!.toNat → a[ia + 2 + jp]! < b[ib + 2 + (j + 1)]! :=
          fun jp hjp hj1 => ui64_lt_trans (hab jp hjp hjb) (hb.2 j (j + 1) (by omega) hj1)
        have hba' : ∀ jq < j + 1, i < a[ia + 1]!.toNat → b[ib + 2 + jq]! < a[ia + 2 + i]! := by
          intro jq hjq hia
          by_cases e : jq = j
          · subst e; exact hlta hia
          · exact hba jq (by omega) hia
        have hsh' : ∀ jp < i, ∀ jq < j + 1, a[ia + 2 + jp]! = b[ib + 2 + jq]! →
            I64.mulOk a[ia + 10 + jp]! ka = true ∧ I64.mulOk b[ib + 10 + jq]! kb = true ∧
            I64.addOk (a[ia + 10 + jp]! * ka) (b[ib + 10 + jq]! * kb) = true := by
          intro jp hjp jq hjq heq
          by_cases e : jq = j
          · subst e; exact absurd heq (ui64_ne_of_lt (hab jp hjp hjb))
          · exact hsh jp hjp jq (by omega) heq
        split
        · exact ⟨fun r e => by simp at e; exact e ▸ hw, by simp⟩
        split
        · split
          · exact ⟨fun r e => by simp at e; exact e ▸ hw, by simp⟩
          · have hn8 : n < 8 := by simp at *; omega
            have hp := hpush b[ib + 2 + j]! (b[ib + 10 + j]! * kb) hn8 (fun t ht => htb t ht hjb)
            refine ⟨rfl, ⟨kept_write _ _ hw hn8, by simpa using hi, by omega, by omega,
              hp.1, fun t ht hia => hp.2 t ht _ (hlta hia),
              fun t ht hj1 => hp.2 t ht _ (hb.2 j (j + 1) (by omega) hj1), hba', hab', hsh'⟩,
              by dsimp only; omega⟩
        · refine ⟨rfl, ⟨hw, by simpa using hi, by omega, by simpa using hn, hord, hta,
            fun t ht hj1 => ui64_lt_trans (htb t ht hjb) (hb.2 j (j + 1) (by omega) hj1),
            hba', hab', hsh'⟩, by dsimp only; omega⟩
      · -- branch `both`: `a[i] = b[j]`
        rename_i h2; simp at h2
        have hia : i < a[ia + 1]!.toNat := by omega
        have hjb : j < b[ib + 1]!.toNat := by omega
        have hx : a[ia + 2 + i]! = b[ib + 2 + j]! := UInt64.le_antisymm h2.2 (h1.2 hia)
        split
        · exact ⟨fun r e => by simp at e; exact e ▸ hw, by simp⟩
        rename_i hm2; simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hm2
        have hba' : ∀ jq < j + 1, i + 1 < a[ia + 1]!.toNat → b[ib + 2 + jq]! < a[ia + 2 + (i + 1)]! := by
          intro jq hjq hi1
          have hi1' := ha.2 i (i + 1) (by omega) hi1
          by_cases e : jq = j
          · subst e; rw [← hx]; exact hi1'
          · exact ui64_lt_trans (hb.2 jq j (by omega) hjb) (hx ▸ hi1')
        have hab' : ∀ jp < i + 1, j + 1 < b[ib + 1]!.toNat → a[ia + 2 + jp]! < b[ib + 2 + (j + 1)]! := by
          intro jp hjp hj1
          have hj1' := hb.2 j (j + 1) (by omega) hj1
          by_cases e : jp = i
          · subst e; rw [hx]; exact hj1'
          · exact ui64_lt_trans (ha.2 jp i (by omega) hia) (hx.symm ▸ hj1')
        have hsh' : ∀ jp < i + 1, ∀ jq < j + 1, a[ia + 2 + jp]! = b[ib + 2 + jq]! →
            I64.mulOk a[ia + 10 + jp]! ka = true ∧ I64.mulOk b[ib + 10 + jq]! kb = true ∧
            I64.addOk (a[ia + 10 + jp]! * ka) (b[ib + 10 + jq]! * kb) = true := by
          intro jp hjp jq hjq heq
          by_cases ei : jp = i
          · subst ei
            by_cases ej : jq = j
            · subst ej; exact ⟨hm2.1.1, hm2.1.2, hm2.2⟩
            · exact absurd (hx.symm.trans heq) (ui64_ne_of_lt (hb.2 jq j (by omega) hjb)).symm
          · by_cases ej : jq = j
            · subst ej; exact absurd (heq.trans hx.symm) (ui64_ne_of_lt (ha.2 jp i (by omega) hia))
            · exact hsh jp (by omega) jq (by omega) heq
        split
        · split
          · exact ⟨fun r e => by simp at e; exact e ▸ hw, by simp⟩
          · have hn8 : n < 8 := by simp at *; omega
            have hp := hpush a[ia + 2 + i]! (a[ia + 10 + i]! * ka + b[ib + 10 + j]! * kb) hn8
              (fun t ht => hta t ht hia)
            refine ⟨rfl, ⟨kept_write _ _ hw hn8, by omega, by omega, by omega,
              hp.1, fun t ht hi1 => hp.2 t ht _ (ha.2 i (i + 1) (by omega) hi1),
              fun t ht hj1 => hp.2 t ht _ (hx ▸ hb.2 j (j + 1) (by omega) hj1), hba', hab', hsh'⟩,
              by dsimp only; omega⟩
        · refine ⟨rfl, ⟨hw, by omega, by omega, by simpa using hn, hord,
            fun t ht hi1 => ui64_lt_trans (hta t ht hia) (ha.2 i (i + 1) (by omega) hi1),
            fun t ht hj1 => ui64_lt_trans (htb t ht hjb) (hb.2 j (j + 1) (by omega) hj1),
            hba', hab', hsh'⟩, by dsimp only; omega⟩
    -- extract post-loop result
    obtain ⟨o, w, i, j, n⟩ := st
    cases o with
    | some r' =>
      have hk' : Kept w0 d r' := by
        rcases hloop with h | h
        · exact absurd h.1 (by simp)
        · exact h.1 r' rfl
      intro hle; exact absurd (hk'.2.2 ▸ hle) (by decide)
    | none =>
      have hfin : AddOrdInv w0 d a ia ka b ib kb (w, i, j, n) ∧
          i = a[ia + 1]!.toNat ∧ j = b[ib + 1]!.toNat := by
        rcases hloop with ⟨_, hinv, h16⟩ | h
        · dsimp only at h16
          have hi := hinv.2.1; have hj := hinv.2.2.1
          have ha8 := ha.1; have hb8 := hb.1
          exact ⟨hinv, by omega, by omega⟩
        · exact h.2 rfl
      obtain ⟨⟨hw, _, _, hn, hord, _, _, _, _, hsh⟩, hiEq, hjEq⟩ := hfin
      simp only [pure]
      intro _
      have hwSz : w.size = w0.size := hw.1
      have hcnt : ((w.set! d (a[ia]! * ka + b[ib]! * kb)).set! (d + 1) n.toUInt64)[d + 1]!.toNat = n := by
        rw [get_set, ite_eq_left ⟨rfl, by rw [size_set, hwSz]; omega⟩]
        simp [Nat.toUInt64, Nat.mod_eq_of_lt (by omega : n < 2^64)]
      refine ⟨⟨by rw [hcnt]; exact hn, fun j1 j2 h1 h2 => ?_⟩, ?_⟩
      · rw [hcnt] at h2
        rw [get_set_ne _ _ (by omega), get_set_ne _ _ (by omega),
            get_set_ne _ _ (by omega), get_set_ne _ _ (by omega)]
        exact hord j1 j2 h1 h2
      · rw [← hiEq, ← hjEq]; exact hsh

-- ---------------------------------------------------------------- unconditional -2^63 elimination

/-- When a negative-side row has coefficient `k = -2^63`, `addTo` cannot pass `mulOk`/`addOk` on
the eliminated atom (either `|kp / g| ≥ 2` overflows `k * (kp / g)`, or `kp ∣ 2^63` gives `g = kp`
and `kp * (-2^63 / kp) + (-2^63) * 1 = -2^64`, overflowing `addOk`). -/
theorem int64_min_fails (kp : UInt64) (hkp : 0 < val kp) :
    let k : UInt64 := 0x8000000000000000
    let g := Lin.gcd (0 - k) kp
    let ka := I64.div (0 - k) g
    let kb := I64.div kp g
    ¬ (I64.mulOk kp ka = true ∧ I64.mulOk k kb = true ∧ I64.addOk (kp * ka) (k * kb) = true) := by
  intro k g ka kb ⟨hm1, hm2, ha12⟩
  have hkEq : (0 - k : UInt64) = k := by decide
  have hkVal : val k = -2^63 := rfl
  have hkpRng := I64.val_range kp
  have hkpNeMin : kp ≠ 0x8000000000000000 := fun e => by
    rw [e, hkVal] at hkp; omega
  have hgSpec := gcd_spec (0 - k) kp
  have hgDvdK : val g ∣ -2^63 := by
    have h1 : val g ∣ val (0 - k) := hgSpec.1
    rw [show val (0 - k) = -2^63 by rw [hkEq, hkVal]] at h1
    exact h1
  have hgDvdKp : val g ∣ val kp := hgSpec.2.1
  have hgNe0 : val g ≠ 0 := by intro e; rw [e] at hgDvdKp; simp at hgDvdKp; omega
  have hkbVal : val kb = (val kp).tdiv (val g) :=
    I64.val_div kp g (fun h => hkpNeMin h.1)
  have hdivAbs : (val kb).natAbs = (val kp).natAbs / (val g).natAbs := by
    rw [hkbVal, Int.natAbs_tdiv]; rfl
  have hdvdNat : (val g).natAbs ∣ (val kp).natAbs := Int.natAbs_dvd_natAbs.mpr hgDvdKp
  have hgPosNat : 0 < (val g).natAbs := Int.natAbs_pos.mpr hgNe0
  have hgLeKp : (val g).natAbs ≤ (val kp).natAbs := Nat.le_of_dvd (by omega) hdvdNat
  by_cases h1 : (val g).natAbs < (val kp).natAbs
  · -- `|kp / g| ≥ 2`, so `|(-2^63) * (kp / g)| ≥ 2^64`, contradicting `mulOk k kb`.
    have hqGe2 : 2 ≤ (val kb).natAbs := by
      rw [hdivAbs]
      have hmul := Nat.mul_div_cancel' hdvdNat
      have hqPos : 0 < (val kp).natAbs / (val g).natAbs := Nat.div_pos hgLeKp hgPosNat
      have hne1 : (val kp).natAbs / (val g).natAbs ≠ 1 := by
        intro e; rw [e, Nat.mul_one] at hmul; omega
      omega
    have hm2' := (I64.mulOk_iff k kb).mp hm2
    have hprod : (val k * val kb).natAbs = 2^63 * (val kb).natAbs := by
      rw [Int.natAbs_mul, hkVal, Int.natAbs_neg]; simp
    have hge : 2^63 * 2 ≤ (val k * val kb).natAbs := by
      rw [hprod]; exact Nat.mul_le_mul_left _ hqGe2
    omega
  · -- `|g| = kp`, so `kp ∣ 2^63`, hence `I64.mod k kp = 0`, `g = kp`, and `addOk (-2^63) (-2^63)` fails.
    have hgAbsEq : (val g).natAbs = (val kp).natAbs := by omega
    have hkpDvd63 : val kp ∣ -2^63 := by
      have : (val kp).natAbs ∣ (-2^63 : Int).natAbs := by
        rw [← hgAbsEq]; exact Int.natAbs_dvd_natAbs.mpr hgDvdK
      exact Int.natAbs_dvd_natAbs.mp this
    have hmod0 : I64.mod k kp = 0 := by
      have hm : val (I64.mod k kp) = 0 := by
        rw [I64.val_mod, hkVal, Int.tmod_eq_zero_of_dvd hkpDvd63]
      have hve := I64.val_eq (I64.mod k kp)
      have := (I64.mod k kp).toNat_lt
      apply UInt64.toNat_inj.mp; rw [hm] at hve; split at hve <;> simp <;> omega
    have hkpNe0 : (kp == 0) = false := by
      cases hq : (kp == 0)
      · rfl
      · have e : kp = 0 := beq_iff_eq.mp hq
        have h0 : val (0 : UInt64) = 0 := rfl
        rw [e, h0] at hkp; omega
    have hgEqKp : g = kp := by
      change Lin.gcd (0 - k) kp = kp
      rw [hkEq]
      unfold Lin.gcd
      have hkAbs : I64.abs k = k := by decide
      rw [hkAbs, abs_of_nonneg kp (by omega)]
      simp only [Id.run, id_bind, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
      rw [show (128 - 0 + 1 - 1) / 1 = 127 + 1 from rfl, List.range'_succ, List.forIn_cons]
      simp only [hkpNe0, Bool.false_eq_true, ↓reduceIte, hmod0, id_bind, pure]
      rw [show (127 : Nat) = 126 + 1 from rfl, List.range'_succ, List.forIn_cons]
      simp only [beq_self_eq_true, ↓reduceIte, id_bind, pure]
    have hkaVal : val ka = (-2^63 : Int).tdiv (val kp) := by
      change val (I64.div (0 - k) g) = _
      have hkpNeM1 : kp ≠ 0xFFFFFFFFFFFFFFFF := fun e => by
        have hm1 : val (0xFFFFFFFFFFFFFFFF : UInt64) = -1 := rfl
        rw [e, hm1] at hkp; omega
      rw [hkEq, hgEqKp, I64.val_div k kp (fun h => hkpNeM1 h.2), hkVal]
    have hkbVal1 : val kb = 1 := by
      rw [hkbVal, hgEqKp, Int.tdiv_self (by omega)]
    have hp1 : val (kp * ka) = -2^63 := by
      rw [I64.val_mul kp ka hm1, hkaVal, Int.mul_tdiv_cancel' hkpDvd63]
    have hp2 : val (k * kb) = -2^63 := by
      rw [I64.val_mul k kb hm2, hkVal, hkbVal1]; omega
    have hs := (I64.addOk_iff (kp * ka) (k * kb)).mp ha12
    rw [hp1, hp2] at hs; omega

/-- Unconditional single elimination step (including `k = -2^63`): if the new row at `d` succeeds
(`o1[d+1]! ≤ 8`), then `Lin.norm o1 d` has rising atoms and holds at `env`. -/
theorem elim_step_full (env : UInt64 → Int) (r o : Array UInt64) (d ip iq : Nat) (kp k : UInt64)
    (hs : d + 18 ≤ o.size) (hrp : Rising r ip) (hrq : Rising r iq)
    (hkp : 0 < val kp) (hk : val k < 0)
    (hshared : ∃ jp < r[ip + 1]!.toNat, ∃ jq < r[iq + 1]!.toNat,
      r[ip + 2 + jp]! = r[iq + 2 + jq]! ∧ r[ip + 10 + jp]! = kp ∧ r[iq + 10 + jq]! = k)
    (hp : 0 ≤ eval env r ip) (hq : 0 ≤ eval env r iq) :
    let g := Lin.gcd (0 - k) kp
    let o1 := Lin.addTo o d r ip (I64.div (0 - k) g) r iq (I64.div kp g)
    o1[d + 1]! ≤ 8 →
    (Lin.norm o1 d).size = o.size ∧
    (∀ q, q < d ∨ d + 18 ≤ q → (Lin.norm o1 d)[q]! = o[q]!) ∧
    Rising (Lin.norm o1 d) d ∧
    0 ≤ eval env (Lin.norm o1 d) d := by
  intro g o1 hm
  have ha := addTo_spec env o d r ip (I64.div (0 - k) g) r iq (I64.div kp g) hs
  have haOrd := addTo_rising o d r ip (I64.div (0 - k) g) r iq (I64.div kp g) hs hrp hrq hm
  have hn := norm_spec env o1 d (by rw [ha.1]; exact hs) haOrd.1.1
  refine ⟨by rw [hn.1, ha.1], fun q hq => by rw [hn.2.1 q (by omega), ha.2.1 q hq],
    norm_rising o1 d (by rw [ha.1]; exact hs) haOrd.1, ?_⟩
  by_cases hmin : k = 0x8000000000000000
  · exfalso
    obtain ⟨jp, hjp, jq, hjq, hx, h1, h2⟩ := hshared
    have hfail := haOrd.2 jp hjp jq hjq hx
    rw [h1, h2] at hfail
    subst hmin
    exact int64_min_fails kp hkp hfail
  · exact elim_step env r o d ip iq kp k hs hkp hk hmin hp hq hm

-- ---------------------------------------------------------------- full round & refute soundness

/-- All `n` rows in buffer `r` have rising atoms and hold (`≥ 0`) at `env`. -/
def RowsSat (env : UInt64 → Int) (r : Array UInt64) (n : Nat) : Prop :=
  n ≤ 160 ∧ Lin.bufWords ≤ r.size ∧
  ∀ i < n, Rising r (i * 18) ∧ 0 ≤ eval env r (i * 18)

private theorem row_preserve (env : UInt64 → Int) (w o : Array UInt64) (idx : Nat)
    (hsame : ∀ k < 18, w[idx * 18 + k]! = o[idx * 18 + k]!)
    (hprev : Rising o (idx * 18) ∧ 0 ≤ eval env o (idx * 18)) :
    Rising w (idx * 18) ∧ 0 ≤ eval env w (idx * 18) :=
  ⟨rising_congr w o (idx * 18) (idx * 18) hsame hprev.1,
   by rw [eval_congr env w o (idx * 18) (idx * 18) hsame hprev.1.1]; exact hprev.2⟩

/-- One round of Fourier-Motzkin elimination (`Lin.round`) never answers `0` ("no solution") on a
satisfiable system, and whenever it returns `k ≥ 2` rows, all `k - 2` output rows remain rising
and satisfied at `env`. -/
theorem round_sound (env : UInt64 → Int) (r o0 : Array UInt64) (n : Nat)
    (hr : RowsSat env r n) (ho0 : Lin.bufWords ≤ o0.size) :
    let (k, o1) := Lin.round r o0 n
    k ≠ 0 ∧ (k ≥ 2 → RowsSat env o1 (k - 2)) := by
  obtain ⟨hn160, hrSz, hRows⟩ := hr
  unfold Lin.round
  simp only [Id.run, id_bind]
  -- Phase 1: check for 0-atom negative rows & collect atom counts into `3024..3311`.
  generalize hp1 : forIn (m := Id) [:n] ((none : Option (Nat × Array UInt64)), o0, 0) _ = s1
  have h1 := loop hp1
    (fun _ s => s.1 = none ∧ s.2.1.size = o0.size) (fun _ => False) ⟨rfl, rfl⟩ ?step1
  case step1 =>
    intro i ⟨ret, o, na⟩ hi ⟨_, hsz⟩
    dsimp only [Step]
    have hnot : (r[i * 18 + 1]!.toNat == 0 && I64.isNeg r[i * 18]!) = false := by
      cases hq : (r[i * 18 + 1]!.toNat == 0 && I64.isNeg r[i * 18]!)
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, beq_iff_eq] at hq
        have h0 : r[i * 18 + 1]! = 0 := UInt64.toNat_inj.mp hq.1
        have hlt := const_refutes env r (i * 18) h0 hq.2
        have hge := (hRows i hi).2
        omega
    simp only [hnot, Bool.false_eq_true, ↓reduceIte, pure]
    generalize h1in : forIn (m := Id) [:r[i * 18 + 1]!.toNat] (o, na) _ = s1in
    have hszIn := loop h1in (fun _ s => s.1.size = o.size) (fun _ => False) rfl (by
      intro j ⟨o', na'⟩ _ hsz'
      dsimp only [id_bind]
      generalize ha : forIn (m := Id) [:na'] na' _ = a
      change Nat at a
      by_cases h96 : a < 96
      · simp only [h96, ↓reduceIte]
        by_cases heq : (a == na') = true
        · simp only [heq, ↓reduceIte]
          by_cases hlt : I64.lt 0 r[i * 18 + 10 + j]! = true <;>
            simp [hlt, Step, hsz']
        · simp only [heq, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : I64.lt 0 r[i * 18 + 10 + j]! = true <;>
            simp [hlt, Step, hsz']
      · simp only [h96, ↓reduceIte, Step]
        exact hsz')
    rcases hszIn with hszIn | hF
    · exact ⟨trivial, by rw [hszIn, hsz]⟩
    · exact hF.elim
  have hs1 : s1.1 = none ∧ s1.2.1.size = o0.size := by
    rcases h1 with h | h
    · exact h
    · exact h.elim
  obtain ⟨r1, o1, na⟩ := s1
  obtain ⟨hr1, ho1Sz⟩ := hs1
  dsimp only at hr1 ho1Sz; subst hr1
  dsimp only
  by_cases hna0 : (na == 0) = true
  · simp only [hna0, ↓reduceIte, pure]; exact ⟨by omega, fun h => by omega⟩
  simp only [hna0, Bool.false_eq_true, ↓reduceIte]
  -- Phase 2: pick elimination atom `x := o1[3024 + best]!`
  generalize hbest : forIn (m := Id) [1:na] 0 _ = best
  change Nat at best
  -- Phase 3: partition rows into copied rows `0..m-1`, positive `3312/3632`, negative `3472/3792`
  generalize hp3 : forIn (m := Id) [:n] (o1, 0, 0, 0) _ = s3
  let x := o1[3024 + best]!
  let Inv3 (i : Nat) : Array UInt64 × Nat × Nat × Nat → Prop
    | (o, m, np, nn) =>
      o.size = o0.size ∧
      m + np + nn = i ∧
      (∀ idx < m, Rising o (idx * 18) ∧ 0 ≤ eval env o (idx * 18)) ∧
      (∀ p < np, o[3312 + p]!.toNat < n ∧ 0 < val o[3632 + p]! ∧
        ∃ j < r[o[3312 + p]!.toNat * 18 + 1]!.toNat,
          r[o[3312 + p]!.toNat * 18 + 2 + j]! = x ∧
          r[o[3312 + p]!.toNat * 18 + 10 + j]! = o[3632 + p]!) ∧
      (∀ q < nn, o[3472 + q]!.toNat < n ∧
        ∃ j < r[o[3472 + q]!.toNat * 18 + 1]!.toNat,
          r[o[3472 + q]!.toNat * 18 + 2 + j]! = x ∧
          val r[o[3472 + q]!.toNat * 18 + 10 + j]! < 0 ∧
          o[3792 + q]! = 0 - r[o[3472 + q]!.toNat * 18 + 10 + j]!)
  have h3 := loop hp3 Inv3 (fun _ => False)
    ⟨ho1Sz, rfl, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩ ?step3
  case step3 =>
    intro i ⟨o, m, np, nn⟩ hi ⟨hsz, hsum, hrowsM, hposP, hnegQ⟩
    dsimp only [id_bind]
    have hoSz : Lin.bufWords ≤ o.size := by rw [hsz]; exact ho0
    generalize hfk : forIn (m := Id) [:r[i * 18 + 1]!.toNat] (0 : UInt64) _ = k
    change UInt64 at k
    have hFindK : k = 0 ∨ ∃ j < r[i * 18 + 1]!.toNat,
        r[i * 18 + 2 + j]! = x ∧ r[i * 18 + 10 + j]! = k := by
      have hf := loop hfk
        (fun j cur => cur = 0 ∨ ∃ j0 < j, r[i * 18 + 2 + j0]! = x ∧ r[i * 18 + 10 + j0]! = cur)
        (fun _ => False) (Or.inl rfl) (by
          intro j cur _ hcur
          by_cases hx : (r[i * 18 + 2 + j]! == o1[3024 + best]!) = true
          · simp only [hx, ↓reduceIte, Step, pure]
            exact Or.inr ⟨j, by omega, beq_iff_eq.mp hx, rfl⟩
          · simp only [hx, Bool.false_eq_true, ↓reduceIte, Step, pure]
            rcases hcur with rfl | ⟨j0, hj0, h1, h2⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨j0, by omega, h1, h2⟩)
      rcases hf with h | h
      · exact h
      · exact h.elim
    by_cases hk0 : (k == 0) = true
    · -- `k == 0`: copy row `i` to `m * 18`
      simp only [hk0, ↓reduceIte, Step, pure]
      have hcp := copy_spec env o (m * 18) r (i * 18) (by unfold Lin.bufWords at hoSz; omega) (hRows i hi).1
      obtain ⟨hcpSz, hcpFr, hcpRise, hcpEv⟩ := hcp
      refine ⟨by rw [hcpSz, hsz], by omega, ?_, ?_, ?_⟩
      · intro idx hidx
        by_cases e : idx = m
        · subst e; exact ⟨hcpRise, by rw [hcpEv]; exact (hRows i hi).2⟩
        · exact row_preserve env _ o idx
            (fun j hj => hcpFr (idx * 18 + j) (Or.inl (by omega))) (hrowsM idx (by omega))
      · intro p hp
        rw [hcpFr (3312 + p) (Or.inr (by omega)), hcpFr (3632 + p) (Or.inr (by omega))]
        exact hposP p hp
      · intro q hq
        rw [hcpFr (3472 + q) (Or.inr (by omega)), hcpFr (3792 + q) (Or.inr (by omega))]
        exact hnegQ q hq
    · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
      have hkNe0 : k ≠ 0 := fun e => hk0 (by simp [e])
      obtain ⟨jF, hjF, hxF, hkF⟩ := hFindK.resolve_left hkNe0
      have hiNat : i.toUInt64.toNat = i := by
        simp [Nat.toUInt64, Nat.mod_eq_of_lt (by omega : i < 2^64)]
      by_cases hkPos : I64.lt 0 k = true
      · -- `0 < val k`: record in `3312/3632`
        simp only [hkPos, ↓reduceIte, Step, pure]
        have hkGt0 : 0 < val k := (I64.lt_iff 0 k).mp hkPos
        let o' := (o.set! (3312 + np) i.toUInt64).set! (3632 + np) k
        have hfr : ∀ idx, idx ≠ 3312 + np → idx ≠ 3632 + np → o'[idx]! = o[idx]! := fun idx h1 h2 => by
          simp only [o']; rw [get_set_ne _ _ h2.symm, get_set_ne _ _ h1.symm]
        refine ⟨by simp [hsz], by omega, ?_, ?_, ?_⟩
        · intro idx hidx
          exact row_preserve env o' o idx (fun j hj => hfr _ (by omega) (by omega)) (hrowsM idx hidx)
        · intro p hp
          by_cases e : p = np
          · subst e
            have h1 : o'[3312 + p]! = i.toUInt64 := by
              simp only [o']; rw [get_set_ne _ _ (by omega), get_set,
                ite_eq_left ⟨rfl, by unfold Lin.bufWords at hoSz; omega⟩]
            have h2 : o'[3632 + p]! = k := by
              simp only [o']; rw [get_set,
                ite_eq_left ⟨rfl, by rw [size_set]; unfold Lin.bufWords at hoSz; omega⟩]
            rw [h1, h2, hiNat]; exact ⟨hi, hkGt0, jF, hjF, hxF, hkF⟩
          · rw [hfr (3312 + p) (by omega) (by omega), hfr (3632 + p) (by omega) (by omega)]
            exact hposP p (by omega)
        · intro q hq
          rw [hfr (3472 + q) (by omega) (by omega), hfr (3792 + q) (by omega) (by omega)]
          exact hnegQ q hq
      · -- `val k < 0`: record in `3472/3792`
        simp only [hkPos, Bool.false_eq_true, ↓reduceIte, Step, pure]
        have hkLt0 : val k < 0 := by
          have hle : val k ≤ 0 := by
            apply Classical.byContradiction; intro hgt
            have h0 : val (0 : UInt64) = 0 := rfl
            exact hkPos ((I64.lt_iff 0 k).mpr (by rw [h0]; omega))
          have hne : val k ≠ 0 := by
            intro e; apply hkNe0; apply UInt64.toNat_inj.mp
            have hve := I64.val_eq k; have := k.toNat_lt; rw [e] at hve; split at hve <;> simp <;> omega
          omega
        let o' := (o.set! (3472 + nn) i.toUInt64).set! (3792 + nn) (0 - k)
        have hfr : ∀ idx, idx ≠ 3472 + nn → idx ≠ 3792 + nn → o'[idx]! = o[idx]! := fun idx h1 h2 => by
          simp only [o']; rw [get_set_ne _ _ h2.symm, get_set_ne _ _ h1.symm]
        refine ⟨by simp [hsz], by omega, ?_, ?_, ?_⟩
        · intro idx hidx
          exact row_preserve env o' o idx (fun j hj => hfr _ (by omega) (by omega)) (hrowsM idx hidx)
        · intro p hp
          rw [hfr (3312 + p) (by omega) (by omega), hfr (3632 + p) (by omega) (by omega)]
          exact hposP p hp
        · intro q hq
          by_cases e : q = nn
          · subst e
            have h1 : o'[3472 + q]! = i.toUInt64 := by
              simp only [o']; rw [get_set_ne _ _ (by omega), get_set,
                ite_eq_left ⟨rfl, by unfold Lin.bufWords at hoSz; omega⟩]
            have h2 : o'[3792 + q]! = 0 - k := by
              simp only [o']; rw [get_set,
                ite_eq_left ⟨rfl, by rw [size_set]; unfold Lin.bufWords at hoSz; omega⟩]
            rw [h1, h2, hiNat]
            exact ⟨hi, jF, hjF, hxF, by rw [hkF]; exact hkLt0, by rw [hkF]⟩
          · rw [hfr (3472 + q) (by omega) (by omega), hfr (3792 + q) (by omega) (by omega)]
            exact hnegQ q (by omega)
  have hs3 : Inv3 n s3 := by
    rcases h3 with h | h
    · exact h
    · exact h.elim
  obtain ⟨o2, m0, np, nn⟩ := s3
  obtain ⟨ho2Sz, hsum3, hrows3, hpos3, hneg3⟩ := hs3
  -- Phase 4: combine every positive row `p < np` with every negative row `q < nn`.
  let Inv4 : Option (Nat × Array UInt64) × Array UInt64 × Nat → Prop
    | (ret, o, m) =>
      ret = none ∧ o.size = o0.size ∧ m ≤ 160 ∧
      (∀ idx < m, Rising o (idx * 18) ∧ 0 ≤ eval env o (idx * 18)) ∧
      (∀ p < np, o[3312 + p]! = o2[3312 + p]! ∧ o[3632 + p]! = o2[3632 + p]!) ∧
      (∀ q < nn, o[3472 + q]! = o2[3472 + q]! ∧ o[3792 + q]! = o2[3792 + q]!)
  let Done4 : Option (Nat × Array UInt64) × Array UInt64 × Nat → Prop
    | (some (k, _), _, _) => k = 1
    | (none, _, _) => False
  generalize hp4 : forIn (m := Id) [:np] ((none : Option (Nat × Array UInt64)), o2, m0) _ = s4
  have h4 := loop hp4 (fun _ s => Inv4 s) Done4
    ⟨rfl, ho2Sz, by omega, hrows3, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩ ?step4
  case step4 =>
    intro p ⟨ret, o, m⟩ hp hInv
    dsimp only [id_bind]
    generalize h4in : forIn (m := Id) [:nn] ((none : Option (Nat × Array UInt64)), o, m) _ = s4in
    have hin := loop h4in (fun _ s => Inv4 s) Done4 ⟨rfl, hInv.2⟩ (by
      intro q ⟨ret', o', m'⟩ hq ⟨_, hsz, hmLe, hrowsM, hscP, hscQ⟩
      have hoSz : Lin.bufWords ≤ o'.size := by rw [hsz]; exact ho0
      have hipEq := (hscP p hp).1; have hkpEq := (hscP p hp).2
      have hiqEq := (hscQ q hq).1; have hkqEq := (hscQ q hq).2
      obtain ⟨hipLt, hkpPos, jp, hjpLt, hjpX, hjpK⟩ := hpos3 p hp
      obtain ⟨hiqLt, jq, hjqLt, hjqX, hjqNeg, hkqDef⟩ := hneg3 q hq
      have hdBound : m' * 18 + 18 ≤ o'.size := by unfold Lin.bufWords at hoSz; omega
      have hRowP := hRows o'[3312 + p]!.toNat (by rw [hipEq]; exact hipLt)
      have hRowQ := hRows o'[3472 + q]!.toNat (by rw [hiqEq]; exact hiqLt)
      have hkeep : ∀ (w : Array UInt64), w.size = o'.size →
          (∀ idx, idx < m' * 18 ∨ m' * 18 + 18 ≤ idx → w[idx]! = o'[idx]!) →
          (∀ idx < m', Rising w (idx * 18) ∧ 0 ≤ eval env w (idx * 18)) ∧
          (∀ p' < np, w[3312 + p']! = o2[3312 + p']! ∧ w[3632 + p']! = o2[3632 + p']!) ∧
          (∀ q' < nn, w[3472 + q']! = o2[3472 + q']! ∧ w[3792 + q']! = o2[3792 + q']!) := by
        intro w hwSz hwFr
        refine ⟨fun idx hidx => row_preserve env w o' idx
            (fun j hj => hwFr (idx * 18 + j) (Or.inl (by omega))) (hrowsM idx hidx),
          fun p' hp' => by rw [hwFr (3312 + p') (Or.inr (by omega)), hwFr (3632 + p') (Or.inr (by omega))]; exact hscP p' hp',
          fun q' hq' => by rw [hwFr (3472 + q') (Or.inr (by omega)), hwFr (3792 + q') (Or.inr (by omega))]; exact hscQ q' hq'⟩
      let oA := Lin.addTo o' (m' * 18) r (o'[3312 + p]!.toNat * 18)
        (I64.div o'[3792 + q]! (Lin.gcd o'[3792 + q]! o'[3632 + p]!))
        r (o'[3472 + q]!.toNat * 18)
        (I64.div o'[3632 + p]! (Lin.gcd o'[3792 + q]! o'[3632 + p]!))
      have hadd := addTo_spec env o' (m' * 18) r (o'[3312 + p]!.toNat * 18)
        (I64.div o'[3792 + q]! (Lin.gcd o'[3792 + q]! o'[3632 + p]!))
        r (o'[3472 + q]!.toNat * 18)
        (I64.div o'[3632 + p]! (Lin.gcd o'[3792 + q]! o'[3632 + p]!)) hdBound
      by_cases hok : oA[m' * 18 + 1]! ≤ 8
      · simp only [show Lin.addTo o' (m' * 18) r (o'[3312 + p]!.toNat * 18)
            (I64.div o'[3792 + q]! (Lin.gcd o'[3792 + q]! o'[3632 + p]!))
            r (o'[3472 + q]!.toNat * 18)
            (I64.div o'[3632 + p]! (Lin.gcd o'[3792 + q]! o'[3632 + p]!)) = oA from rfl, hok, ↓reduceIte]
        let korig := r[o'[3472 + q]!.toNat * 18 + 10 + jq]!
        have hkqEqOrig : o'[3792 + q]! = 0 - korig := by
          dsimp only [korig]; rw [hkqEq, hiqEq]; exact hkqDef
        have helim := elim_step_full env r o' (m' * 18)
          (o'[3312 + p]!.toNat * 18) (o'[3472 + q]!.toNat * 18) o'[3632 + p]! korig
          hdBound hRowP.1 hRowQ.1 (by rw [hkpEq]; exact hkpPos)
          (by dsimp only [korig]; rw [hiqEq]; exact hjqNeg)
          ⟨jp, by rw [hipEq]; exact hjpLt, jq, by rw [hiqEq]; exact hjqLt,
            by rw [hipEq, hiqEq, hjpX, hjqX], by rw [hipEq, hkpEq]; exact hjpK, rfl⟩
          hRowP.2 hRowQ.2 (by rw [← hkqEqOrig]; exact hok)
        rw [← hkqEqOrig] at helim
        let oN := Lin.norm oA (m' * 18)
        obtain ⟨hnSz, hnFr, hnRise, hnEv⟩ := helim
        have hold := hkeep oN hnSz hnFr
        by_cases h0 : (oN[m' * 18 + 1]! == 0) = true
        · simp only [show Lin.norm oA (m' * 18) = oN from rfl, h0, ↓reduceIte]
          have hnotNeg : I64.isNeg oN[m' * 18]! = false := by
            cases hq' : I64.isNeg oN[m' * 18]!
            · rfl
            · exfalso
              have hlt := const_refutes env oN (m' * 18) (beq_iff_eq.mp h0) hq'
              change 0 ≤ eval env oN (m' * 18) at hnEv
              omega
          simp only [hnotNeg, Bool.false_eq_true, ↓reduceIte, Step, pure]
          exact ⟨rfl, by rw [hnSz, hsz], hmLe, hold.1, hold.2.1, hold.2.2⟩
        · simp only [show Lin.norm oA (m' * 18) = oN from rfl, h0, Bool.false_eq_true, ↓reduceIte]
          generalize hdupLoop : forIn (m := Id) [:m'] false _ = dup
          change Bool at dup
          by_cases hdup : (!dup) = true
          · simp only [hdup, ↓reduceIte]
            by_cases h160 : m' ≥ 160
            · simp only [h160, ↓reduceIte, Step, pure]; rfl
            · simp only [h160, ↓reduceIte, Step, pure]
              refine ⟨rfl, by rw [hnSz, hsz], by omega, fun idx hidx => ?_, hold.2.1, hold.2.2⟩
              by_cases e : idx = m'
              · subst e; exact ⟨hnRise, hnEv⟩
              · exact hold.1 idx (by omega)
          · simp only [hdup, Bool.false_eq_true, ↓reduceIte, Step, pure]
            exact ⟨rfl, by rw [hnSz, hsz], hmLe, hold.1, hold.2.1, hold.2.2⟩
      · simp only [show Lin.addTo o' (m' * 18) r (o'[3312 + p]!.toNat * 18)
            (I64.div o'[3792 + q]! (Lin.gcd o'[3792 + q]! o'[3632 + p]!))
            r (o'[3472 + q]!.toNat * 18)
            (I64.div o'[3632 + p]! (Lin.gcd o'[3792 + q]! o'[3632 + p]!)) = oA from rfl,
          hok, ↓reduceIte, Step, pure]
        have hold := hkeep oA hadd.1 hadd.2.1
        exact ⟨rfl, by rw [hadd.1, hsz], hmLe, hold.1, hold.2.1, hold.2.2⟩)
    obtain ⟨ir, io, im⟩ := s4in
    cases ir with
    | none =>
      dsimp only [Step, pure]
      rcases hin with hI | hD
      · exact hI
      · exact hD.elim
    | some rv =>
      dsimp only [Step, pure]
      rcases hin with hI | hD
      · exact absurd hI.1 (by simp)
      · exact hD
  obtain ⟨r4, o4, m4⟩ := s4
  cases r4 with
  | none =>
    dsimp only [pure]
    rcases h4 with hI | hD
    · obtain ⟨_, hsz4, hm4, hrows4, _, _⟩ := hI
      exact ⟨by omega, fun _ => ⟨hm4, by rw [hsz4]; exact ho0, by simpa using hrows4⟩⟩
    · exact hD.elim
  | some rv =>
    obtain ⟨rk, ro⟩ := rv
    dsimp only [pure]
    rcases h4 with hI | hD
    · exact absurd hI.1 (by simp)
    · have hk1 : rk = 1 := hD
      subst hk1
      exact ⟨by omega, fun h => by omega⟩

/-- Full soundness of `Lin.refute`: if `env` satisfies all `n0 ≤ 160` rising input rows in
`Lin.bufWords`-sized buffers, `Lin.refute r0 o0 n0` never returns `true`. -/
theorem refute_sound (env : UInt64 → Int) (r0 o0 : Array UInt64) (n0 : Nat)
    (hr0 : RowsSat env r0 n0) (ho0 : Lin.bufWords ≤ o0.size) :
    (Lin.refute r0 o0 n0).1 = false := by
  unfold Lin.refute
  simp only [Id.run, id_bind]
  generalize hloop : forIn (m := Id) [:48]
    ((none : Option (Bool × Array UInt64 × Array UInt64)), r0, o0, n0) _ = s
  have h := loop hloop
    (fun _ st => st.1 = none ∧ RowsSat env st.2.1 st.2.2.2 ∧ Lin.bufWords ≤ st.2.2.1.size)
    (fun st => match st.1 with | some (b, _, _) => b = false | none => False)
    ⟨rfl, hr0, ho0⟩ ?step
  case step =>
    intro _ ⟨_, r, o, n⟩ _ ⟨_, hr, ho⟩
    dsimp only [Step]
    have hrd := round_sound env r o n hr ho
    generalize Lin.round r o n = rd at hrd ⊢
    obtain ⟨k, o1⟩ := rd
    obtain ⟨hk0, hk2⟩ := hrd
    by_cases hlt : k < 2
    · simp only [hlt, ↓reduceIte, pure]
      exact beq_false_of_ne hk0
    · simp only [hlt, ↓reduceIte, pure]
      exact ⟨trivial, hk2 (by omega), hr.2.1⟩
  obtain ⟨r1, rr, ro, rn⟩ := s
  cases r1 with
  | none => rfl
  | some rv =>
    obtain ⟨rb, _, _⟩ := rv
    rcases h with hI | hD
    · exact absurd hI.1 (by simp)
    · exact hD

/-- Contrapositive form: whenever `Lin.refute` returns `true`, no integer valuation satisfies all
input rows. -/
theorem refute_unsat (r0 o0 : Array UInt64) (n0 : Nat)
    (hn0 : n0 ≤ 160) (hr0 : Lin.bufWords ≤ r0.size) (ho0 : Lin.bufWords ≤ o0.size)
    (hrise : ∀ i < n0, Rising r0 (i * 18))
    (href : (Lin.refute r0 o0 n0).1 = true) :
    ¬ ∃ env : UInt64 → Int, ∀ i < n0, 0 ≤ eval env r0 (i * 18) := by
  rintro ⟨env, hsat⟩
  have hf := refute_sound env r0 o0 n0 ⟨hn0, hr0, fun i hi => ⟨hrise i hi, hsat i hi⟩⟩ ho0
  rw [hf] at href
  exact Bool.false_ne_true href

end Leanc.Lin
