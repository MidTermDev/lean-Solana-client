import Solana.VoteGuard

/-!
# The guard never lets through two votes that contradict each other

`VoteGuard.Guard.admit` is the function every vote of this validator passes before it is signed
(`RunVote.Side.allow`). Here, checked by Lean's kernel:

* `conflicts_comm`: contradiction is symmetric, so "no vote contradicts one before it" is "no two
  contradict".
* `safe`: from a guard whose record holds no contradiction, after any sequence of votes put to it
  and of roots moved, no two of all the votes ever cast (those recorded at the start and every vote
  let through since) contradict each other. Votes forgotten when the root moved cannot be
  contradicted later: every vote let through is of a slot at or after the root, and contradiction
  is only within a slot.
* `fallback_limit`: a notarize-fallback is let through only while fewer than three for other blocks
  of its slot are recorded, and `complete` says the record holds every vote cast in the slots from the
  root on: no validator sees from this one a fourth block voted for as a fallback.
* `restart_refuses` and `restart_safe`: after a restart the guard is rebuilt from the record of votes
  on disk (`Guard.ofRecord`), whatever it holds. A vote that contradicts any vote of any line of the
  record is refused, and whatever follows, no vote let through contradicts one of the record or
  another let through (`sent_safe`, which asks nothing of the record).
-/

namespace VoteGuard

/-! ## The loops, as lists -/

theorem clashes_eq (g : Guard) (v : Vote) : g.clashes v = g.cast.toList.any (conflicts v ·) := by
  unfold Guard.clashes
  rw [← Array.forIn_toList]
  induction g.cast.toList with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : conflicts v x = true
    · simp [hx]
    · have hb : conflicts v x = false := by simpa using hx
      simp [hb] at ih ⊢
      exact ih

theorem holds_eq (g : Guard) (v : Vote) : g.holds v = g.cast.toList.any (same v ·) := by
  unfold Guard.holds
  rw [← Array.forIn_toList]
  induction g.cast.toList with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : same v x = true
    · simp [hx]
    · have hb : same v x = false := by simpa using hx
      simp [hb] at ih ⊢
      exact ih

theorem count_loop (v : Vote) (l : List Vote) (n : Nat) :
    (forIn (m := Id) l n (fun w r => if otherFallback v w = true then pure (ForInStep.yield (r + 1)) else pure (ForInStep.yield r)))
      = n + (l.filter (otherFallback v ·)).length := by
  induction l generalizing n with
  | nil => simp; rfl
  | cons x xs ih =>
    by_cases hx : otherFallback v x = true
    · simp [hx, ih, Nat.add_assoc, Nat.add_comm 1]
    · have hb : otherFallback v x = false := by simpa using hx
      simp [hb, ih]

theorem fallbacks_eq (g : Guard) (v : Vote) :
    g.fallbacks v = (g.cast.toList.filter (otherFallback v ·)).length := by
  unfold Guard.fallbacks
  simp only [Id.run]
  rw [← Array.forIn_toList]
  have := count_loop v g.cast.toList 0
  simp only [bind_pure]
  rw [this]
  simp

theorem keep_loop (r : UInt64) (l : List Vote) (acc : Array Vote) :
    (forIn (m := Id) l acc (fun w kept => if w.slot ≥ r then pure (ForInStep.yield (kept.push w)) else pure (ForInStep.yield kept))).toList
      = acc.toList ++ l.filter (fun w => decide (w.slot ≥ r)) := by
  induction l generalizing acc with
  | nil => simp; rfl
  | cons x xs ih =>
    by_cases hx : x.slot ≥ r
    · simp [hx, ih]
    · simp [hx, ih]

theorem prune_cast (g : Guard) (r : UInt64) (h : g.root < r) :
    (g.prune r).cast.toList = g.cast.toList.filter (fun w => decide (w.slot ≥ r)) := by
  have hn : ¬ r ≤ g.root := UInt64.not_le.mpr h
  unfold Guard.prune
  simp only [hn, ite_false, Id.run]
  change (forIn (m := Id) g.cast (Array.emptyWithCapacity g.cast.size) (fun w kept => if w.slot ≥ r then pure (ForInStep.yield (kept.push w)) else pure (ForInStep.yield kept))).toList = _
  rw [← Array.forIn_toList, keep_loop]
  simp

theorem prune_root (g : Guard) (r : UInt64) : (g.prune r).root = (if r ≤ g.root then g.root else r) := by
  unfold Guard.prune
  by_cases h : r ≤ g.root
  · simp only [h, ite_true, Id.run]; rfl
  · simp only [h, ite_false, Id.run]
    rfl

theorem prune_same (g : Guard) (r : UInt64) (h : r ≤ g.root) : g.prune r = g := by
  unfold Guard.prune
  simp only [h, ite_true, Id.run]; rfl

/-! ## Contradiction is symmetric, and only within a slot -/

theorem beq_symm {α} [BEq α] [LawfulBEq α] (a b : α) : (a == b) = (b == a) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩

theorem bne_symm {α} [BEq α] [LawfulBEq α] (a b : α) : (a != b) = (b != a) := by
  simp only [bne, beq_symm a b]

theorem conflicts_comm (v w : Vote) : conflicts v w = conflicts w v := by
  unfold conflicts
  rw [beq_symm w.slot v.slot, bne_symm v.id w.id, beq_symm v.id w.id]
  generalize (v.kind == 1) = a1; generalize (v.kind == 2) = a2; generalize (v.kind == 3) = a3
  generalize (v.kind == 4) = a4; generalize (v.kind == 5) = a5
  generalize (w.kind == 1) = b1; generalize (w.kind == 2) = b2; generalize (w.kind == 3) = b3
  generalize (w.kind == 4) = b4; generalize (w.kind == 5) = b5
  generalize (v.slot == w.slot) = s; generalize (w.id != v.id) = n; generalize (w.id == v.id) = e
  revert a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 s n e
  decide

theorem conflicts_self (a : Vote) : conflicts a a = false := by
  unfold conflicts
  have hn : (a.id != a.id) = false := by simp
  have he : (a.id == a.id) = true := by simp
  have hs : (a.slot == a.slot) = true := by simp
  rw [hn, he, hs]
  generalize a.kind = k
  revert k
  decide

theorem conflicts_slot {v w : Vote} (h : conflicts v w = true) : v.slot = w.slot := by
  unfold conflicts at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

/-! ## What `admit` does -/

theorem admit_true {g g' : Guard} {v : Vote} (h : g.admit v = (g', true)) :
    g.root ≤ v.slot ∧ (∀ w ∈ g.cast.toList, conflicts v w = false) ∧ g'.root = g.root ∧
      (g'.cast.toList = g.cast.toList ∨ g'.cast.toList = g.cast.toList ++ [v]) ∧ v ∈ g'.cast.toList := by
  unfold Guard.admit at h
  by_cases hbad : (v.kind == 0 || v.kind > 5 || v.slot < g.root || g.clashes v || (v.kind == 4 && g.fallbacks v >= 3)) = true
  · simp only [hbad, ite_true, Prod.mk.injEq] at h
    exact absurd h.2 (by simp)
  · have hf : (v.kind == 0 || v.kind > 5 || v.slot < g.root || g.clashes v || (v.kind == 4 && g.fallbacks v >= 3)) = false := by
      simpa using hbad
    simp only [Bool.or_eq_false_iff] at hf
    obtain ⟨⟨⟨⟨_, _⟩, hslot⟩, hclash⟩, _⟩ := hf
    have hroot : g.root ≤ v.slot := by
      have : ¬ v.slot < g.root := by simpa using hslot
      exact UInt64.not_lt.mp this
    have hnone : ∀ w ∈ g.cast.toList, conflicts v w = false := by
      rw [clashes_eq] at hclash
      intro w hw
      have := List.any_eq_false.mp hclash w hw
      simpa using this
    have hb : (v.kind == 0 || v.kind > 5 || v.slot < g.root || g.clashes v || (v.kind == 4 && g.fallbacks v >= 3)) = false := by
      simpa using hbad
    simp only [hb, Bool.false_eq_true, ite_false] at h
    by_cases hh : g.holds v = true
    · simp only [hh, ite_true, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      refine ⟨hroot, hnone, rfl, Or.inl rfl, ?_⟩
      rw [holds_eq] at hh
      obtain ⟨w, hw, hs⟩ := List.any_eq_true.mp hh
      unfold same at hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨⟨hk, hsl⟩, hid⟩ := hs
      have : v = w := by
        cases v; cases w; simp_all
      exact this ▸ hw
    · simp only [hh, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      refine ⟨hroot, hnone, rfl, Or.inr (by simp), by simp⟩

theorem admit_false {g g' : Guard} {v : Vote} (h : g.admit v = (g', false)) : g' = g := by
  unfold Guard.admit at h
  by_cases hbad : (v.kind == 0 || v.kind > 5 || v.slot < g.root || g.clashes v || (v.kind == 4 && g.fallbacks v >= 3)) = true
  · simp only [hbad, ite_true, Prod.mk.injEq] at h
    exact h.1.symm
  · have hb : (v.kind == 0 || v.kind > 5 || v.slot < g.root || g.clashes v || (v.kind == 4 && g.fallbacks v >= 3)) = false := by
      simpa using hbad
    simp only [hb, Bool.false_eq_true, ite_false] at h
    by_cases hh : g.holds v = true
    · simp [hh] at h
    · simp [hh] at h

theorem fallback_limit {g g' : Guard} {v : Vote} (h : g.admit v = (g', true)) (hk : v.kind = 4) :
    (g.cast.toList.filter (otherFallback v ·)).length < 3 := by
  unfold Guard.admit at h
  by_cases hbad : (v.kind == 0 || v.kind > 5 || v.slot < g.root || g.clashes v || (v.kind == 4 && g.fallbacks v >= 3)) = true
  · simp only [hbad, ite_true, Prod.mk.injEq] at h
    exact absurd h.2 (by simp)
  · have hf : (v.kind == 4 && g.fallbacks v >= 3) = false := by
      simp only [Bool.or_eq_true, not_or] at hbad
      simpa using hbad.2
    rw [hk] at hf
    simp only [beq_self_eq_true, Bool.true_and, decide_eq_false_iff_not, Nat.not_le] at hf
    rw [fallbacks_eq] at hf
    exact hf

/-! ## Any run -/

/-- What can happen to the guard: a vote put to it, or the root moved. -/
inductive Step where
  | propose (v : Vote)
  | root (r : UInt64)

/-- A run: the guard after `steps`, and the votes it let through, in order. -/
def run (g : Guard) : List Step → Guard × List Vote
  | [] => (g, [])
  | Step.propose v :: rest =>
    let (g1, ok) := g.admit v
    let (g2, sent) := run g1 rest
    (g2, if ok then v :: sent else sent)
  | Step.root r :: rest => run (g.prune r) rest

/-- What a guard, the record it started from (`r`) and the votes let through since (`h`) must be to
each other: no vote let through contradicts one recorded at the start or let through; the record is
part of those; and every one of them that is not in the record is of a slot before the root. (Nothing
is asked of the votes recorded at the start among themselves.) -/
structure Inv (g : Guard) (r h : List Vote) : Prop where
  pairwise : ∀ v ∈ h, ∀ w ∈ r ++ h, conflicts v w = false
  recorded : ∀ w ∈ g.cast.toList, w ∈ r ++ h
  forgotten : ∀ w ∈ r ++ h, w ∉ g.cast.toList → w.slot < g.root

theorem inv_start (g : Guard) : Inv g g.cast.toList [] :=
  ⟨fun _ hv => absurd hv (by simp), fun _ hw => by simpa using hw, fun _ hw hn => absurd (by simpa using hw) hn⟩

theorem inv_admit {g g' : Guard} {r h : List Vote} {v : Vote} {ok : Bool} (hi : Inv g r h) (ha : g.admit v = (g', ok)) :
    Inv g' r (if ok then h ++ [v] else h) := by
  cases ok with
  | false =>
    have := admit_false ha
    subst this
    simpa using hi
  | true =>
    obtain ⟨hroot, hnone, hr', hcast, hmem⟩ := admit_true ha
    simp only [ite_true]
    -- v contradicts nothing in the history: what is recorded by the check, what is not by its slot
    have hv : ∀ w ∈ r ++ h, conflicts v w = false := by
      intro w hw
      by_cases hin : w ∈ g.cast.toList
      · exact hnone w hin
      · have hlt := hi.forgotten w hw hin
        cases hc : conflicts v w with
        | false => rfl
        | true =>
          have := conflicts_slot hc
          rw [this] at hroot
          exact absurd (UInt64.lt_of_lt_of_le hlt hroot) (UInt64.lt_irrefl _)
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy
      rw [← List.append_assoc] at hy
      rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy
      · exact hi.pairwise x hx y hy
      · rw [List.mem_singleton.mp hy, conflicts_comm]; exact hv x (List.mem_append_right _ hx)
      · rw [List.mem_singleton.mp hx]; exact hv y hy
      · rw [List.mem_singleton.mp hx, List.mem_singleton.mp hy]; exact conflicts_self _
    · intro w hw
      rw [← List.append_assoc]
      rcases hcast with hc | hc
      · rw [hc] at hw; exact List.mem_append_left _ (hi.recorded w hw)
      · rw [hc] at hw
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact List.mem_append_left _ (hi.recorded w hw)
        · simp
    · intro w hw hn
      rw [hr']
      rw [← List.append_assoc] at hw
      rcases List.mem_append.mp hw with hw | hw
      · exact hi.forgotten w hw (fun hc => hn (by rcases hcast with h1 | h1 <;> rw [h1] <;> simp [hc]))
      · rw [List.mem_singleton.mp hw] at hn; exact absurd hmem hn

theorem inv_prune {g : Guard} {r h : List Vote} (hi : Inv g r h) (x : UInt64) : Inv (g.prune x) r h := by
  by_cases hle : x ≤ g.root
  · rw [prune_same g x hle]; exact hi
  · have hlt : g.root < x := UInt64.not_le.mp hle
    refine ⟨hi.pairwise, ?_, ?_⟩
    · intro w hw
      rw [prune_cast g x hlt] at hw
      exact hi.recorded w (List.mem_filter.mp hw).1
    · intro w hw hn
      simp only [prune_root, hle, ↓reduceIte]
      rw [prune_cast g x hlt] at hn
      by_cases hin : w ∈ g.cast.toList
      · have : ¬ w.slot ≥ x := fun hge => hn (List.mem_filter.mpr ⟨hin, by simpa using hge⟩)
        exact UInt64.not_le.mp this
      · exact UInt64.lt_trans (hi.forgotten w hw hin) hlt

theorem inv_run (g : Guard) (r h : List Vote) (steps : List Step) (hi : Inv g r h) :
    Inv (run g steps).1 r (h ++ (run g steps).2) := by
  induction steps generalizing g h with
  | nil => simpa [run] using hi
  | cons s rest ih =>
    cases s with
    | propose v =>
      simp only [run]
      cases hadm : g.admit v with
      | mk g1 ok =>
        have h1 := inv_admit hi hadm
        cases ok with
        | false => simpa using ih g1 h h1
        | true =>
          have := ih g1 (h ++ [v]) (by simpa using h1)
          simpa using this
    | root x =>
      simp only [run]
      exact ih (g.prune x) h (inv_prune hi x)

/-- From any guard, whatever its record holds: put to it any votes, move the root any way. No vote it
lets through contradicts one recorded at the start or one let through. -/
theorem sent_safe (g : Guard) (steps : List Step) :
    ∀ v ∈ (run g steps).2, ∀ w ∈ g.cast.toList ++ (run g steps).2, conflicts v w = false := by
  have := (inv_run g g.cast.toList [] steps (inv_start g)).pairwise
  simpa using this

/-- **Safety.** Start from a record with no contradiction (an empty one, or one put back from disk);
put to the guard any votes, move the root any way. No two of the votes recorded at the start and
let through since contradict each other. -/
theorem safe (g : Guard) (steps : List Step)
    (hg : ∀ v ∈ g.cast.toList, ∀ w ∈ g.cast.toList, conflicts v w = false) :
    ∀ v ∈ g.cast.toList ++ (run g steps).2, ∀ w ∈ g.cast.toList ++ (run g steps).2, conflicts v w = false := by
  intro v hv w hw
  rcases List.mem_append.mp hv with hv' | hv'
  · rcases List.mem_append.mp hw with hw' | hw'
    · exact hg v hv' w hw'
    · rw [conflicts_comm]; exact sent_safe g steps w hw' v hv
  · exact sent_safe g steps v hv' w hw

/-- The record holds every vote cast in the slots from the root on. -/
theorem complete (g : Guard) (steps : List Step) :
    ∀ w ∈ g.cast.toList ++ (run g steps).2, (run g steps).1.root ≤ w.slot → w ∈ (run g steps).1.cast.toList := by
  intro w hw hge
  have hi := inv_run g g.cast.toList [] steps (inv_start g)
  by_cases hin : w ∈ (run g steps).1.cast.toList
  · exact hin
  · exact absurd hge (UInt64.not_le.mpr (hi.forgotten w (by simpa using hw) hin))

/-! ## After a restart

The guard is rebuilt from the record of votes on disk (`Guard.ofRecord`, `RunVote`): its root is the
record's, and it holds every vote of every line of the record. `line_votes` says what a line holds;
`restart_refuses`: a vote that contradicts any vote of the record is refused; `restart_safe`: whatever
follows, no vote let through contradicts a vote of the record, or another let through since. -/

/-- The votes line `k` of a record holds. -/
def lineAt (record : ByteArray) (k : Nat) : List Vote :=
  (line #[] (Wire.u64 record (8 + 41 * k)) (Wire.u8 record (16 + 41 * k)) (record.extract (17 + 41 * k) (49 + 41 * k))).toList

theorem line_eq (cast : Array Vote) (slot bits : UInt64) (id : ByteArray) :
    (line cast slot bits id).toList = cast.toList ++ (line #[] slot bits id).toList := by
  unfold line
  simp only [Id.run]
  by_cases h1 : (bits &&& 1 != 0) = true <;> by_cases h2 : (bits &&& 2 != 0) = true <;>
    by_cases h4 : (bits &&& 4 != 0) = true <;> by_cases h8 : (bits &&& 8 != 0) = true <;>
    by_cases h16 : (bits &&& 16 != 0) = true <;> simp [h1, h2, h4, h8, h16, pure]

theorem line_votes (slot bits : UInt64) (id : ByteArray) (w : Vote) :
    w ∈ (line #[] slot bits id).toList ↔
      (bits &&& 1 != 0 ∧ w = ⟨1, slot, id⟩) ∨ (bits &&& 2 != 0 ∧ w = ⟨3, slot, ByteArray.empty⟩) ∨
      (bits &&& 4 != 0 ∧ w = ⟨2, slot, ByteArray.empty⟩) ∨ (bits &&& 8 != 0 ∧ w = ⟨4, slot, id⟩) ∨
      (bits &&& 16 != 0 ∧ w = ⟨5, slot, ByteArray.empty⟩) := by
  unfold line
  simp only [Id.run]
  by_cases h1 : (bits &&& 1 != 0) = true <;> by_cases h2 : (bits &&& 2 != 0) = true <;>
    by_cases h4 : (bits &&& 4 != 0) = true <;> by_cases h8 : (bits &&& 8 != 0) = true <;>
    by_cases h16 : (bits &&& 16 != 0) = true <;> simp [h1, h2, h4, h8, h16, pure]

theorem ofRecord_loop (record : ByteArray) (l : List Nat) (acc : Array Vote) :
    (forIn (m := Id) l acc (fun k cast => pure (ForInStep.yield (line cast (Wire.u64 record (8 + 41 * k)) (Wire.u8 record (16 + 41 * k)) (record.extract (17 + 41 * k) (49 + 41 * k)))))).toList
      = acc.toList ++ l.flatMap (lineAt record) := by
  induction l generalizing acc with
  | nil => simp; rfl
  | cons k rest ih =>
    rw [List.forIn_cons]
    simp only [pure, bind] at ih ⊢
    rw [ih, line_eq]
    simp [lineAt]

theorem ofRecord_root (record : ByteArray) : (Guard.ofRecord record).root = Wire.u64 record 0 := rfl

theorem ofRecord_cast (record : ByteArray) :
    (Guard.ofRecord record).cast.toList = (List.range' 0 ((record.size - 8) / 41)).flatMap (lineAt record) := by
  unfold Guard.ofRecord
  simp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hs : ([:(record.size - 8) / 41] : Std.Legacy.Range).size = (record.size - 8) / 41 := by
    simp [Std.Legacy.Range.size]
  rw [hs]
  have := ofRecord_loop record (List.range' 0 ((record.size - 8) / 41)) (Array.emptyWithCapacity 64)
  simp only [pure, bind] at this ⊢
  rw [this]
  simp

theorem ofRecord_holds (record : ByteArray) (k : Nat) (hk : k < (record.size - 8) / 41) (w : Vote)
    (hw : w ∈ lineAt record k) : w ∈ (Guard.ofRecord record).cast.toList := by
  rw [ofRecord_cast]
  exact List.mem_flatMap.mpr ⟨k, List.mem_range'.mpr ⟨k, hk, by omega⟩, hw⟩

/-- Right after a restart, a vote that contradicts any vote of any line of the record is refused. -/
theorem restart_refuses (record : ByteArray) (k : Nat) (hk : k < (record.size - 8) / 41) (w : Vote)
    (hw : w ∈ lineAt record k) (v : Vote) (hc : conflicts v w = true) :
    ((Guard.ofRecord record).admit v).2 = false := by
  cases ha : (Guard.ofRecord record).admit v with
  | mk g' ok =>
    cases ok with
    | false => rfl
    | true =>
      have := (admit_true ha).2.1 w (ofRecord_holds record k hk w hw)
      rw [hc] at this
      exact absurd this (by simp)

/-- **Safety across a restart.** Rebuild the guard from the record on disk, whatever it holds; put to
it any votes, move the root any way. No vote let through contradicts a vote of any line of the
record, or another vote let through. -/
theorem restart_safe (record : ByteArray) (steps : List Step) :
    ∀ v ∈ (run (Guard.ofRecord record) steps).2,
      (∀ k, k < (record.size - 8) / 41 → ∀ w ∈ lineAt record k, conflicts v w = false) ∧
      ∀ w ∈ (run (Guard.ofRecord record) steps).2, conflicts v w = false := by
  intro v hv
  have hs := sent_safe (Guard.ofRecord record) steps v hv
  exact ⟨fun k hk w hw => hs w (List.mem_append_left _ (ofRecord_holds record k hk w hw)),
    fun w hw => hs w (List.mem_append_right _ hw)⟩

end VoteGuard
