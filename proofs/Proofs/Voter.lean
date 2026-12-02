import Solana.Voter

/-!
# Every slot gets a vote by its deadline

`Voter` keeps, for every slot from the root on, what this validator voted there, and deadlines for
the slots of each window once the window is ready to be built on. Here, checked by Lean's kernel,
about the functions the vote service runs:

* `arm_deadlines` and `parentReady_arms`: when a window becomes ready to be built on (and its
  deadlines are not running already), every slot of it from the ready one on gets a deadline: slot
  `i` after it is waited for until `i + 1` slot times (and the wait of `State.delay`) after that.
* `tick_live`: whenever the time comes past a deadline, the slot is voted in (a block, or a skip),
  unless it is no longer after the root.
* `skipWindow_live`: what a deadline does: every slot of the window after the root that was not voted
  in is voted to be skipped.
* `skip_keeps`, `put_about_same`, `put_about_other`: a vote once noted is never taken back.
* `keeps_run`: no event the vote service gives the rules (a block, a certificate, the stake that voted in
  a slot, a stall, the time) moves the root back, takes a deadline away (other than by the time passing it
  or the root), or takes back a vote (unless the root passes its slot).
* `deadline_met` and `voted_by_deadline`, end to end: when a window becomes ready to be built on, then
  whatever events follow, once the time is told past now plus a wait of at most an hour plus a slot time,
  its slot is voted in, unless the root has passed it.
-/

namespace Voter


theorem about_eq (st : State) (x : UInt64) :
    st.about x = (st.slots.toList.find? (fun s => s.slot == x)).getD (blank x) := by
  unfold State.about
  rw [← Array.forIn_toList]
  induction st.slots.toList with
  | nil => simp
  | cons s rest ih =>
    by_cases hs : s.slot = x
    · simp [hs]
    · have hb : (s.slot == x) = false := by simpa using hs
      simp [hs, hb] at ih ⊢
      exact ih

/-- The body of `put`'s loop. -/
def putStep (r : Slot) (s : Slot) (p : Array Slot × Bool) : Id (ForInStep (Array Slot × Bool)) :=
  if (!p.snd && decide (s.slot ≥ r.slot)) = true then
    (if (s.slot != r.slot) = true then pure (ForInStep.yield ((p.fst.push r).push s, true)) else pure (ForInStep.yield (p.fst.push r, true)))
  else (if (s.slot != r.slot) = true then pure (ForInStep.yield (p.fst.push s, p.snd)) else pure (ForInStep.yield (p.fst, p.snd)))

def putList (r : Slot) : List Slot → List Slot
  | [] => [r]
  | s :: rest => if s.slot ≥ r.slot then r :: (s :: rest).filter (fun x => x.slot != r.slot) else s :: putList r rest

theorem put_placed (r : Slot) (l : List Slot) (out : Array Slot) :
    (forIn (m := Id) l (out, true) (putStep r)) = (out ++ (l.filter (fun x => x.slot != r.slot)).toArray, true) := by
  induction l generalizing out with
  | nil => simp; rfl
  | cons s rest ih =>
    rw [List.forIn_cons]
    by_cases hs : (s.slot != r.slot) = true
    · have : putStep r s (out, true) = pure (ForInStep.yield (out.push s, true)) := by simp [putStep, hs]
      rw [this]
      show forIn rest (out.push s, true) (putStep r) = _
      rw [ih]
      simp [hs]
    · have : putStep r s (out, true) = pure (ForInStep.yield (out, true)) := by simp [putStep, hs]
      rw [this]
      show forIn rest (out, true) (putStep r) = _
      rw [ih]
      simp [hs]

theorem put_open (r : Slot) (l : List Slot) (out : Array Slot) :
    let res := forIn (m := Id) l (out, false) (putStep r)
    (if res.snd then res.fst else res.fst.push r).toList = out.toList ++ putList r l := by
  induction l generalizing out with
  | nil => simp [putList]; rfl
  | cons s rest ih =>
    simp only
    rw [List.forIn_cons]
    by_cases hge : s.slot ≥ r.slot
    · by_cases hs : (s.slot != r.slot) = true
      · have : putStep r s (out, false) = pure (ForInStep.yield ((out.push r).push s, true)) := by simp [putStep, hs, hge]
        rw [this]
        show (let res := forIn rest ((out.push r).push s, true) (putStep r); if res.snd then res.fst else res.fst.push r).toList = _
        simp only [put_placed]
        simp [putList, hge, hs]
      · have : putStep r s (out, false) = pure (ForInStep.yield (out.push r, true)) := by simp [putStep, hs, hge]
        rw [this]
        show (let res := forIn rest (out.push r, true) (putStep r); if res.snd then res.fst else res.fst.push r).toList = _
        simp only [put_placed]
        simp [putList, hge, hs]
    · have hs : (s.slot != r.slot) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro he; exact hge (by rw [he]; exact UInt64.le_refl _)
      have : putStep r s (out, false) = pure (ForInStep.yield (out.push s, false)) := by simp [putStep, hs, hge]
      rw [this]
      show (let res := forIn rest (out.push s, false) (putStep r); if res.snd then res.fst else res.fst.push r).toList = _
      rw [ih]
      simp [putList, hge]

theorem put_slots (st : State) (r : Slot) : (st.put r).slots.toList = putList r st.slots.toList := by
  unfold State.put
  simp only [Id.run]
  rw [← Array.forIn_toList]
  have h := put_open r st.slots.toList (Array.emptyWithCapacity (st.slots.size + 1))
  change (let res := forIn (m := Id) st.slots.toList (Array.emptyWithCapacity (st.slots.size + 1), false) (putStep r)
    if (!res.snd) = true then ({ st with slots := res.fst.push r } : State) else { st with slots := res.fst }).slots.toList = _
  simp only at h ⊢
  generalize forIn (m := Id) st.slots.toList (Array.emptyWithCapacity (st.slots.size + 1), false) (putStep r) = res at h ⊢
  cases hb : res.snd <;> simp_all


theorem find_filter_of (l : List Slot) (x y : UInt64) (hxy : x ≠ y) :
    (l.filter (fun s => s.slot != y)).find? (fun s => s.slot == x) = l.find? (fun s => s.slot == x) := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    by_cases hs : s.slot = x
    · simp [hs, hxy]
    · by_cases hy : (s.slot != y) = true
      · simp [hy, hs, ih]
      · simp [hy, hs, ih]

theorem find_putList_same (r : Slot) (l : List Slot) : (putList r l).find? (fun s => s.slot == r.slot) = some r := by
  induction l with
  | nil => simp [putList]
  | cons s rest ih =>
    by_cases hge : s.slot ≥ r.slot
    · simp [putList, hge]
    · have hne : s.slot ≠ r.slot := by intro he; exact hge (by rw [he]; exact UInt64.le_refl _)
      simp [putList, hge, hne, ih]

theorem find_putList_other (r : Slot) (l : List Slot) (x : UInt64) (hx : x ≠ r.slot) :
    (putList r l).find? (fun s => s.slot == x) = l.find? (fun s => s.slot == x) := by
  induction l with
  | nil =>
    have : r.slot ≠ x := fun h => hx h.symm
    simp [putList, this]
  | cons s rest ih =>
    by_cases hge : s.slot ≥ r.slot
    · have hr : r.slot ≠ x := fun h => hx h.symm
      simp only [putList, hge, ite_true]
      rw [List.find?_cons_of_neg (by simpa using hr)]
      exact find_filter_of (s :: rest) x r.slot hx
    · simp only [putList, hge, ite_false]
      by_cases hs : s.slot = x
      · simp [hs]
      · simp [hs, ih]

theorem put_about_same (st : State) (r : Slot) : (st.put r).about r.slot = r := by
  rw [about_eq, put_slots, find_putList_same]; rfl

theorem put_about_other (st : State) (r : Slot) (x : UInt64) (hx : x ≠ r.slot) : (st.put r).about x = st.about x := by
  rw [about_eq, about_eq, put_slots, find_putList_other r _ x hx]

theorem put_root (st : State) (r : Slot) : (st.put r).root = st.root := by
  unfold State.put; simp only [Id.run]
  generalize forIn (m := Id) st.slots _ _ = res
  rcases res with ⟨a, b⟩
  cases b <;> rfl

theorem put_timers (st : State) (r : Slot) : (st.put r).timers = st.timers := by
  unfold State.put; simp only [Id.run]
  generalize forIn (m := Id) st.slots _ _ = res
  rcases res with ⟨a, b⟩
  cases b <;> rfl

theorem does_slots (st : State) (k : UInt8) (s : UInt64) (id : ByteArray) : (st.does k s id).slots = st.slots := by
  unfold State.does; split <;> rfl

theorem does_root (st : State) (k : UInt8) (s : UInt64) (id : ByteArray) : (st.does k s id).root = st.root := by
  unfold State.does; split <;> rfl

theorem does_timers (st : State) (k : UInt8) (s : UInt64) (id : ByteArray) : (st.does k s id).timers = st.timers := by
  unfold State.does; split <;> rfl

theorem does_about (st : State) (k : UInt8) (s : UInt64) (id : ByteArray) (x : UInt64) : (st.does k s id).about x = st.about x := by
  rw [about_eq, about_eq, does_slots]

/-! ## A skip -/

theorem put_about_at (st : State) (r : Slot) (x : UInt64) (h : r.slot = x) : (st.put r).about x = r := by
  subst h; exact put_about_same st r

theorem skip_root (st : State) (x : UInt64) : (st.skip x).root = st.root := by
  unfold State.skip; dsimp only; split
  · rw [does_root, put_root]
  · rfl

theorem skip_timers (st : State) (x : UInt64) : (st.skip x).timers = st.timers := by
  unfold State.skip; dsimp only; split
  · rw [does_timers, put_timers]
  · rfl

theorem about_slot (st : State) (x : UInt64) : (st.about x).slot = x := by
  rw [about_eq]
  cases h : st.slots.toList.find? (fun s => s.slot == x) with
  | none => rfl
  | some s =>
    have := List.find?_some h
    simpa using this

/-- After a skip in `x` (after the root), `x` is voted in. -/
theorem skip_any (st : State) (x : UInt64) (hx : st.root < x) : ((st.skip x).about x).any = true := by
  unfold State.skip; dsimp only
  by_cases ha : (st.about x).any = true
  · have : ¬ (decide (x > st.root) && !(st.about x).any) = true := by simp [ha]
    rw [ite_cond_eq_false _ _ (by simpa using this)]; exact ha
  · have hc : (decide (x > st.root) && !(st.about x).any) = true := by simp [ha]; exact hx
    rw [ite_cond_eq_true _ _ (eq_true hc), does_about, put_about_at (r := { st.about x with skipped := true }) _ _ (about_slot st x)]
    simp [Slot.any]

/-- A vote noted is never taken back by a skip. -/
theorem skip_keeps (st : State) (x y : UInt64) (hy : (st.about y).any = true) : ((st.skip x).about y).any = true := by
  unfold State.skip; dsimp only
  split
  · rw [does_about]
    by_cases hxy : y = x
    · subst hxy
      rw [put_about_at (r := { st.about y with skipped := true }) _ _ (about_slot st y)]; simp [Slot.any]
    · rw [put_about_other _ _ _ (by rw [about_slot]; exact hxy)]; exact hy
  · exact hy

theorem skipWindow_root (st : State) (s : UInt64) : (st.skipWindow s).root = st.root := by
  simp [State.skipWindow, skip_root]

theorem skipWindow_timers (st : State) (s : UInt64) : (st.skipWindow s).timers = st.timers := by
  simp [State.skipWindow, skip_timers]

theorem skipWindow_keeps (st : State) (s y : UInt64) (hy : (st.about y).any = true) : ((st.skipWindow s).about y).any = true := by
  unfold State.skipWindow
  exact skip_keeps _ _ _ (skip_keeps _ _ _ (skip_keeps _ _ _ (skip_keeps _ _ _ hy)))

/-- What a deadline does: every slot of the window after the root is then voted in. -/
theorem skipWindow_live (st : State) (s : UInt64) (i : UInt64) (hi : i < 4) (hx : st.root < first s + i) :
    ((st.skipWindow s).about (first s + i)).any = true := by
  unfold State.skipWindow
  simp only
  have h0 : ∀ (t : State) (y : UInt64), t.root = st.root → y = first s + i → st.root < y → ((t.skip y).about (first s + i)).any = true := by
    intro t y ht hy hr; subst hy; exact skip_any t _ (by rw [ht]; exact hr)
  have r1 := skip_root st (first s)
  have r2 := skip_root (st.skip (first s)) (first s + 1)
  have r3 := skip_root ((st.skip (first s)).skip (first s + 1)) (first s + 2)
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    have : i.toNat < 4 := by simpa [UInt64.lt_iff_toNat_lt] using hi
    rcases (by omega : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3) with h | h | h | h
    · left; exact UInt64.toNat_inj.mp (by simpa using h)
    · right; left; exact UInt64.toNat_inj.mp (by simpa using h)
    · right; right; left; exact UInt64.toNat_inj.mp (by simpa using h)
    · right; right; right; exact UInt64.toNat_inj.mp (by simpa using h)
  rcases hi' with rfl | rfl | rfl | rfl
  · simp only [UInt64.add_zero] at hx ⊢
    exact skip_keeps _ _ _ (skip_keeps _ _ _ (skip_keeps _ _ _ (skip_any _ _ hx)))
  · exact skip_keeps _ _ _ (skip_keeps _ _ _ (h0 _ _ (by rw [r1]) rfl hx))
  · exact skip_keeps _ _ _ (h0 _ _ (by rw [r2, r1]) rfl hx)
  · exact h0 _ _ (by rw [r3, r2, r1]) rfl hx

/-! ## The root moves -/

def bestStep (st : State) (b : Block) (best : Block) : Id (ForInStep Block) :=
  if (decide (b.slot > best.slot) && (st.about b.slot).any && (st.about b.slot).holds b) = true then pure (ForInStep.yield b)
  else pure (ForInStep.yield best)

theorem best_loop (st : State) (l : List Block) (init : Block) : init.slot ≤ (forIn (m := Id) l init (bestStep st)).slot := by
  induction l generalizing init with
  | nil => exact UInt64.le_refl _
  | cons b rest ih =>
    rw [List.forIn_cons]
    by_cases hc : (decide (b.slot > init.slot) && (st.about b.slot).any && (st.about b.slot).holds b) = true
    · have : bestStep st b init = pure (ForInStep.yield b) := by simp only [bestStep, hc, ite_true]
      rw [this]
      show init.slot ≤ (forIn rest b (bestStep st)).slot
      have h1 := ih b
      have h2 : init.slot < b.slot := by simp at hc; exact hc.1.1
      exact UInt64.le_trans (UInt64.le_of_lt h2) h1
    · have : bestStep st b init = pure (ForInStep.yield init) := by simp only [bestStep, hc]; rfl
      rw [this]
      exact ih init

theorem best_ge (st : State) : st.root ≤ st.best.slot := by
  unfold State.best
  simp only [Id.run]
  rw [← Array.forIn_toList]
  exact best_loop st st.final.toList ⟨st.root, ByteArray.empty⟩

def keepStep (r : UInt64) (s : Slot) (acc : Array Slot) : Id (ForInStep (Array Slot)) :=
  if s.slot ≥ r then pure (ForInStep.yield (acc.push s)) else pure (ForInStep.yield acc)

theorem keep_slots (r : UInt64) (l : List Slot) (acc : Array Slot) :
    (forIn (m := Id) l acc (keepStep r)).toList = acc.toList ++ l.filter (fun s => decide (s.slot ≥ r)) := by
  induction l generalizing acc with
  | nil => simp; rfl
  | cons s rest ih =>
    rw [List.forIn_cons]
    by_cases hs : s.slot ≥ r
    · have : keepStep r s acc = pure (ForInStep.yield (acc.push s)) := by simp [keepStep, hs]
      rw [this]; show (forIn rest (acc.push s) (keepStep r)).toList = _
      rw [ih]; simp [hs]
    · have : keepStep r s acc = pure (ForInStep.yield acc) := by simp [keepStep, hs]
      rw [this]; show (forIn rest acc (keepStep r)).toList = _
      rw [ih]; simp [hs]

theorem find_keep (l : List Slot) (r x : UInt64) (hx : r ≤ x) :
    (l.filter (fun s => decide (s.slot ≥ r))).find? (fun s => s.slot == x) = l.find? (fun s => s.slot == x) := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    by_cases hs : s.slot = x
    · simp [hs, hx]
    · by_cases hk : s.slot ≥ r
      · simp [hs, hk, ih]
      · simp [hs, hk, ih]

/-- What `tryRoot` does: either nothing, or the root moves up to the best block, the records of the
slots from it on kept as they were. -/
theorem tryRoot_cases (st : State) :
    st.tryRoot = st ∨
      (st.tryRoot.root = st.best.slot ∧ st.root < st.best.slot ∧
        st.tryRoot.slots.toList = st.slots.toList.filter (fun s => decide (s.slot ≥ st.best.slot))) := by
  unfold State.tryRoot
  simp only [Id.run]
  by_cases h : st.best.slot ≤ st.root
  · left; simp [h]; rfl
  · right
    simp only [h, ite_false]
    refine ⟨?_, UInt64.not_le.mp h, ?_⟩
    · exact does_root _ _ _ _
    · refine (congrArg Array.toList (does_slots _ _ _ _)).trans ?_
      show (forIn (m := Id) st.slots (Array.emptyWithCapacity st.slots.size) (keepStep st.best.slot)).toList = _
      rw [← Array.forIn_toList, keep_slots]
      simp

theorem tryRoot_root (st : State) : st.root ≤ st.tryRoot.root := by
  rcases tryRoot_cases st with h | ⟨h1, h2, _⟩
  · rw [h]; exact UInt64.le_refl _
  · rw [h1]; exact UInt64.le_of_lt h2

/-- A slot voted in stays voted in when the root moves, unless the root moves past it. -/
theorem tryRoot_keeps (st : State) (x : UInt64) (hx : (st.about x).any = true) :
    x ≤ st.tryRoot.root ∨ (st.tryRoot.about x).any = true := by
  rcases tryRoot_cases st with h | ⟨h1, _, h3⟩
  · right; rw [h]; exact hx
  · by_cases hle : x ≤ st.tryRoot.root
    · left; exact hle
    · right
      have hlt : st.best.slot ≤ x := by rw [← h1]; exact UInt64.le_of_lt (UInt64.not_le.mp hle)
      rw [about_eq, h3, find_keep _ _ _ hlt, ← about_eq]
      exact hx

/-! ## Deadlines -/

theorem first_add (s : UInt64) : first s + s % 4 = s := by
  unfold first
  have h4 : (s % 4).toNat ≤ s.toNat := by simp [UInt64.toNat_mod]; omega
  have h5 : s.toNat < 18446744073709551616 := s.toNat_lt
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h4)]
  simp [UInt64.toNat_mod]
  omega

theorem skipWindow_self (st : State) (s : UInt64) (hs : st.root < s) : ((st.skipWindow s).about s).any = true := by
  have hi : s % 4 < 4 := UInt64.lt_iff_toNat_lt.mpr (by simp [UInt64.toNat_mod]; omega)
  have := skipWindow_live st s (s % 4) hi (by rw [first_add]; exact hs)
  rwa [first_add] at this

def tickStep (now : UInt64) (t : Timer) (st : State) : Id (ForInStep State) :=
  if (decide (t.at_ ≤ now) && decide (t.slot > st.root) && !(st.about t.slot).any) = true then pure (ForInStep.yield (st.skipWindow t.slot))
  else pure (ForInStep.yield st)

theorem tick_loop (now : UInt64) (l : List Timer) (st : State) :
    (forIn (m := Id) l st (tickStep now)).root = st.root ∧
    (∀ y, (st.about y).any = true → ((forIn (m := Id) l st (tickStep now)).about y).any = true) ∧
    (∀ t ∈ l, t.at_ ≤ now → t.slot ≤ st.root ∨ ((forIn (m := Id) l st (tickStep now)).about t.slot).any = true) := by
  induction l generalizing st with
  | nil => exact ⟨rfl, fun _ h => h, fun _ h => absurd h (by simp)⟩
  | cons t rest ih =>
    rw [List.forIn_cons]
    by_cases hc : (decide (t.at_ ≤ now) && decide (t.slot > st.root) && !(st.about t.slot).any) = true
    · have : tickStep now t st = pure (ForInStep.yield (st.skipWindow t.slot)) := by simp only [tickStep, hc, ite_true]
      rw [this]
      show (forIn rest (st.skipWindow t.slot) (tickStep now)).root = st.root ∧ _ ∧ _
      obtain ⟨h1, h2, h3⟩ := ih (st.skipWindow t.slot)
      have hr := skipWindow_root st t.slot
      have hgt : st.root < t.slot := by simp at hc; exact hc.1.2
      refine ⟨by rw [h1, hr], fun y hy => h2 y (skipWindow_keeps _ _ _ hy), ?_⟩
      intro u hu hdue
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · right; exact h2 _ (skipWindow_self st _ hgt)
      · rw [← hr]; exact h3 u hu hdue
    · have : tickStep now t st = pure (ForInStep.yield st) := by simp only [tickStep, hc]; rfl
      rw [this]
      show (forIn rest st (tickStep now)).root = st.root ∧ _ ∧ _
      obtain ⟨h1, h2, h3⟩ := ih st
      refine ⟨h1, h2, ?_⟩
      intro u hu hdue
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · -- not skipped here: it was not due, was not after the root, or was voted in already
        by_cases hg : u.slot > st.root
        · right
          have : (st.about u.slot).any = true := by
            simp [hdue, hg] at hc; exact hc
          exact h2 _ this
        · left; exact UInt64.not_lt.mp hg
      · exact h3 u hu hdue

/-- **Liveness, the deadline.** At any time `now`, every slot whose deadline has come is voted in
(a block, or a skip) once the time is told, unless the root has passed it. -/
theorem tick_live (st : State) (now : UInt64) (t : Timer) (ht : t ∈ st.timers.toList) (hdue : t.at_ ≤ now) :
    t.slot ≤ (st.tick now).root ∨ ((st.tick now).about t.slot).any = true := by
  unfold State.tick
  simp only [Id.run]
  generalize forIn (m := Id) st.timers _ _ = later
  show t.slot ≤ (forIn (m := Id) st.timers { st with timers := later } (tickStep now)).tryRoot.root ∨
    ((forIn (m := Id) st.timers { st with timers := later } (tickStep now)).tryRoot.about t.slot).any = true
  rw [← Array.forIn_toList]
  obtain ⟨h1, _, h3⟩ := tick_loop now st.timers.toList { st with timers := later }
  rcases h3 t ht hdue with h | h
  · left
    have := tryRoot_root (forIn (m := Id) st.timers.toList { st with timers := later } (tickStep now))
    rw [h1] at this
    exact UInt64.le_trans h this
  · exact tryRoot_keeps _ _ h

/-! ## Deadlines are set when a window is ready -/

theorem tryFinal_timers (st : State) (b : Block) : (st.tryFinal b).timers = st.timers := by
  unfold State.tryFinal; dsimp only; split
  · rfl
  · rw [does_timers, put_timers]

theorem tryFinal_root (st : State) (b : Block) : (st.tryFinal b).root = st.root := by
  unfold State.tryFinal; dsimp only; split
  · rfl
  · rw [does_root, put_root]

theorem tryNotarize_timers (st : State) (b p : Block) : (st.tryNotarize b p).1.timers = st.timers := by
  unfold State.tryNotarize
  simp only [Id.run]
  split
  · rfl
  · split
    · split
      · rfl
      · exact (tryFinal_timers _ _).trans ((does_timers _ _ _ _).trans (put_timers _ _))
    · split
      · rfl
      · exact (tryFinal_timers _ _).trans ((does_timers _ _ _ _).trans (put_timers _ _))

theorem tryNotarize_root (st : State) (b p : Block) : (st.tryNotarize b p).1.root = st.root := by
  unfold State.tryNotarize
  simp only [Id.run]
  split
  · rfl
  · split
    · split
      · rfl
      · exact (tryFinal_root _ _).trans ((does_root _ _ _ _).trans (put_root _ _))
    · split
      · rfl
      · exact (tryFinal_root _ _).trans ((does_root _ _ _ _).trans (put_root _ _))

/-- A loop whose every step keeps `P` (and goes on) keeps `P`. -/
theorem forIn_keeps {α β : Type} (P : β → Prop) (l : List α) (init : β) (f : α → β → Id (ForInStep β))
    (hf : ∀ a b, P b → ∃ c, f a b = pure (ForInStep.yield c) ∧ P c) (h0 : P init) : P (forIn (m := Id) l init f) := by
  induction l generalizing init with
  | nil => exact h0
  | cons a rest ih =>
    rw [List.forIn_cons]
    obtain ⟨c, hc, hP⟩ := hf a init h0
    rw [hc]
    exact ih c hP

theorem tryWaiting_keeps (st : State) : (st.tryWaiting).timers = st.timers ∧ (st.tryWaiting).root = st.root := by
  unfold State.tryWaiting
  simp only [Id.run]
  rw [← Array.forIn_toList]
  apply forIn_keeps (fun s : State => s.timers = st.timers ∧ s.root = st.root)
  · intro r b hb
    refine ⟨_, rfl, ?_⟩
    rw [← Array.forIn_toList]
    apply forIn_keeps (fun s : State => s.timers = st.timers ∧ s.root = st.root)
    · intro h c hc
      exact ⟨_, rfl, by rw [tryNotarize_timers, tryNotarize_root]; exact hc⟩
    · exact hb
  · exact ⟨rfl, rfl⟩

theorem arm_deadlines (ts : Array Timer) (slot start t : UInt64) :
    (∀ x ∈ ts.toList, x ∈ (arm ts slot start t).toList) ∧
    (⟨slot, slot, start + t⟩ : Timer) ∈ (arm ts slot start t).toList ∧
    (slot % 4 ≤ 2 → (⟨slot, slot + 1, start + 2 * t⟩ : Timer) ∈ (arm ts slot start t).toList) ∧
    (slot % 4 ≤ 1 → (⟨slot, slot + 2, start + 3 * t⟩ : Timer) ∈ (arm ts slot start t).toList) ∧
    (slot % 4 = 0 → (⟨slot, slot + 3, start + 4 * t⟩ : Timer) ∈ (arm ts slot start t).toList) := by
  unfold arm
  by_cases h2 : slot % 4 ≤ 2 <;> by_cases h1 : slot % 4 ≤ 1 <;> by_cases h0 : slot % 4 = 0 <;>
    simp only [h2, h1, h0, ↓reduceIte, beq_iff_eq] <;> simp_all

theorem cap_le (w : UInt64) : (if w > 3600000 then 3600000 else w) ≤ 3600000 := by
  split
  · exact UInt64.le_refl _
  · rename_i h; exact UInt64.not_lt.mp h

theorem delay_le (st : State) (slot : UInt64) : st.delay slot ≤ 3600000 := by
  unfold State.delay
  exact cap_le _

def runStep (slot : UInt64) (t : Timer) (r : Bool) : Id (ForInStep Bool) :=
  if (t.ready == slot) = true then pure (ForInStep.yield true) else pure (ForInStep.yield r)

theorem running_loop (slot : UInt64) (l : List Timer) (r : Bool) :
    forIn (m := Id) l r (runStep slot) = true → r = true ∨ ∃ t ∈ l, t.ready = slot := by
  induction l generalizing r with
  | nil => intro h; left; exact h
  | cons t rest ih =>
    intro h
    rw [List.forIn_cons] at h
    by_cases hc : (t.ready == slot) = true
    · right; exact ⟨t, by simp, by simpa using hc⟩
    · have : runStep slot t r = pure (ForInStep.yield r) := by simp only [runStep, hc]; rfl
      rw [this] at h
      rcases ih r h with h1 | ⟨u, hu, hr⟩
      · left; exact h1
      · right; exact ⟨u, List.mem_cons_of_mem _ hu, hr⟩

theorem startTimers_eq (st : State) (slot now : UInt64) :
    st.startTimers slot now = if Id.run (forIn (m := Id) st.timers false (runStep slot)) = true then st
      else { st with timers := arm st.timers slot (now + st.delay slot) st.slotTime } := rfl

theorem startTimers_arms (st : State) (slot now : UInt64) :
    (∃ t ∈ st.timers.toList, t.ready = slot) ∨
      (st.startTimers slot now).timers = arm st.timers slot (now + st.delay slot) st.slotTime := by
  rw [startTimers_eq]
  by_cases h : Id.run (forIn (m := Id) st.timers false (runStep slot)) = true
  · left
    have h' : forIn (m := Id) st.timers.toList false (runStep slot) = true := by
      rw [Array.forIn_toList]; exact h
    rcases running_loop slot st.timers.toList false h' with h1 | h1
    · exact absurd h1 (by simp)
    · exact h1
  · right; rw [if_neg h]

theorem startTimers_keeps (st : State) (slot now : UInt64) :
    (st.startTimers slot now).root = st.root ∧ (st.startTimers slot now).slotTime = st.slotTime ∧
      ∀ t ∈ st.timers.toList, t ∈ (st.startTimers slot now).timers.toList := by
  rw [startTimers_eq]
  by_cases h : Id.run (forIn (m := Id) st.timers false (runStep slot)) = true
  · rw [if_pos h]; exact ⟨rfl, rfl, fun _ ht => ht⟩
  · rw [if_neg h]
    exact ⟨rfl, rfl, (arm_deadlines _ _ _ _).1⟩

/-- **Liveness, the deadlines.** When the window of `slot` (after the root) becomes ready to be built
on, either deadlines for it run already, or from then on every slot of the window from `slot` has one:
slot `i` after it is waited for until `now + wait + (i + 1)` slot times, where the wait is at most an
hour (400 ms while blocks are being made final). -/
theorem parentReady_arms (st : State) (slot : UInt64) (parent : Block) (now : UInt64) (h : st.root < slot) :
    (∃ t ∈ st.timers.toList, t.ready = slot) ∨
    ∃ wait ≤ (3600000 : UInt64),
      let ts := (st.parentReady slot parent now).timers.toList
      let T := (st.parentReady slot parent now).slotTime
      (⟨slot, slot, now + wait + T⟩ : Timer) ∈ ts ∧
      (slot % 4 ≤ 2 → (⟨slot, slot + 1, now + wait + 2 * T⟩ : Timer) ∈ ts) ∧
      (slot % 4 ≤ 1 → (⟨slot, slot + 2, now + wait + 3 * T⟩ : Timer) ∈ ts) ∧
      (slot % 4 = 0 → (⟨slot, slot + 3, now + wait + 4 * T⟩ : Timer) ∈ ts) := by
  have hn : ¬ slot ≤ st.root := UInt64.not_le.mpr h
  unfold State.parentReady
  simp only [hn, ite_false]
  generalize hs1 : (if among (st.about slot).ready parent then st else st.put { st.about slot with ready := (st.about slot).ready.push parent }) = s1
  have ht1 : s1.timers = st.timers := by
    rw [← hs1]; split
    · rfl
    · exact put_timers _ _
  have ⟨ht2, _⟩ := tryWaiting_keeps s1
  rcases startTimers_arms s1.tryWaiting slot now with ⟨t, ht, hr⟩ | harm
  · left; rw [ht2, ht1] at ht; exact ⟨t, ht, hr⟩
  · right
    refine ⟨s1.tryWaiting.delay slot, delay_le _ _, ?_⟩
    rw [harm]
    have hT := (startTimers_keeps s1.tryWaiting slot now).2.1
    rw [hT]
    exact (arm_deadlines _ _ _ _).2

/-! ## No event takes a deadline away -/


/-- What every event keeps: the root never goes back; every deadline stays, or its slot is passed by the
root or voted in; every slot voted in stays so, unless the root passes it. -/
def Keeps (a b : State) : Prop :=
  a.root ≤ b.root ∧
  (∀ t ∈ a.timers.toList, t ∈ b.timers.toList ∨ t.slot ≤ b.root ∨ (b.about t.slot).any = true) ∧
  (∀ x, (a.about x).any = true → (b.about x).any = true ∨ x ≤ b.root)

theorem keeps_refl (a : State) : Keeps a a :=
  ⟨UInt64.le_refl _, fun t ht => Or.inl ht, fun _ h => Or.inl h⟩

theorem keeps_trans {a b c : State} (h1 : Keeps a b) (h2 : Keeps b c) : Keeps a c := by
  obtain ⟨r1, t1, v1⟩ := h1
  obtain ⟨r2, t2, v2⟩ := h2
  refine ⟨UInt64.le_trans r1 r2, ?_, ?_⟩
  · intro t ht
    rcases t1 t ht with h | h | h
    · exact t2 t h
    · exact Or.inr (Or.inl (UInt64.le_trans h r2))
    · rcases v2 _ h with h' | h'
      · exact Or.inr (Or.inr h')
      · exact Or.inr (Or.inl h')
  · intro x hx
    rcases v1 x hx with h | h
    · exact v2 x h
    · exact Or.inr (UInt64.le_trans h r2)

theorem keeps_of (a b : State) (hr : b.root = a.root) (ht : b.timers = a.timers)
    (hv : ∀ x, (a.about x).any = true → (b.about x).any = true) : Keeps a b :=
  ⟨by rw [hr]; exact UInt64.le_refl _, fun t h => Or.inl (by rw [ht]; exact h), fun x h => Or.inl (hv x h)⟩

/-- A record put in that keeps its slot's votes. -/
theorem keeps_put (st : State) (r : Slot) (h : (st.about r.slot).any = true → r.any = true) : Keeps st (st.put r) := by
  apply keeps_of _ _ (put_root _ _) (put_timers _ _)
  intro x hx
  by_cases hxr : x = r.slot
  · subst hxr; rw [put_about_same]; exact h hx
  · rw [put_about_other _ _ _ hxr]; exact hx

theorem keeps_does (st : State) (k : UInt8) (s : UInt64) (id : ByteArray) : Keeps st (st.does k s id) :=
  keeps_of _ _ (does_root _ _ _ _) (does_timers _ _ _ _) (fun x h => by rw [does_about]; exact h)

theorem keeps_skip (st : State) (x : UInt64) : Keeps st (st.skip x) :=
  keeps_of _ _ (skip_root _ _) (skip_timers _ _) (fun y h => skip_keeps _ _ _ h)

theorem keeps_skipWindow (st : State) (s : UInt64) : Keeps st (st.skipWindow s) :=
  keeps_of _ _ (skipWindow_root _ _) (skipWindow_timers _ _) (fun y h => skipWindow_keeps _ _ _ h)

/-- `{ r with … }` for the record of its own slot, any field but the votes changed. -/
theorem any_with (r : Slot) : (r.any = true → ({ r with voted := r.voted } : Slot).any = true) := fun h => h

theorem keeps_wants (st : State) (b : Block) : Keeps st (st.wants b) := by
  unfold State.wants; split
  · exact keeps_refl _
  · exact keeps_does _ _ _ _

theorem keeps_tryFinal (st : State) (b : Block) : Keeps st (st.tryFinal b) := by
  unfold State.tryFinal; dsimp only; split
  · exact keeps_refl _
  · exact keeps_trans (keeps_put _ _ (by rw [about_slot]; exact fun h => h)) (keeps_does _ _ _ _)

theorem keeps_tryNotarize (st : State) (b p : Block) : Keeps st (st.tryNotarize b p).1 := by
  unfold State.tryNotarize
  simp only [Id.run]
  split
  · exact keeps_refl _
  · rename_i hn
    have hna : (st.about b.slot).any = false := by simp at hn; simpa using hn.1
    have hp : Keeps st (((st.put { st.about b.slot with voted := b.id }).does 1 b.slot b.id).tryFinal b) :=
      keeps_trans (keeps_trans (keeps_put _ _ (by rw [about_slot, hna]; simp)) (keeps_does _ _ _ _)) (keeps_tryFinal _ _)
    split
    · split
      · exact keeps_refl _
      · exact hp
    · split
      · exact keeps_refl _
      · exact hp


/-- A loop each of whose steps (going on or stopping) keeps `P` keeps `P`. -/
theorem forIn_value {α β : Type} (P : β → Prop) (l : List α) (init : β) (f : α → β → Id (ForInStep β))
    (hf : ∀ a b, P b → P (f a b).value) (h0 : P init) : P (forIn (m := Id) l init f) := by
  induction l generalizing init with
  | nil => exact h0
  | cons a rest ih =>
    rw [List.forIn_cons]
    have h1 := hf a init h0
    generalize f a init = s at h1
    cases s with
    | done c => exact h1
    | yield c => exact ih c h1

theorem keeps_notarFallback (st : State) (b : Block) : Keeps st (st.notarFallback b) := by
  unfold State.notarFallback; dsimp only
  refine keeps_trans (keeps_skipWindow st b.slot) ?_
  split
  · exact keeps_refl _
  · rename_i hn
    have ha : ((st.skipWindow b.slot).about b.slot).any = true := by
      cases hc : ((st.skipWindow b.slot).about b.slot).any
      · exact absurd (by simp [hc]) hn
      · rfl
    exact keeps_trans (keeps_put _ _ (by rw [about_slot]; intro _; exact ha)) (keeps_does _ _ _ _)

theorem keeps_skipFallbackVote (st : State) (s : UInt64) : Keeps st (st.skipFallbackVote s) := by
  unfold State.skipFallbackVote; dsimp only
  refine keeps_trans (keeps_skipWindow st s) ?_
  split
  · exact keeps_refl _
  · rename_i hn
    have ha : ((st.skipWindow s).about s).any = true := by
      cases hc : ((st.skipWindow s).about s).any
      · exact absurd (by simp [hc]) hn
      · rfl
    exact keeps_trans (keeps_put _ _ (by rw [about_slot]; intro _; exact ha)) (keeps_does _ _ _ _)

theorem keeps_trySafe (st0 : State) : Keeps st0 st0.trySafe := by
  unfold State.trySafe
  simp only [Id.run, bind_pure]
  rw [← Array.forIn_toList]
  refine forIn_value (fun s => Keeps st0 s) _ _ _ ?_ (keeps_refl _)
  intro r s hs
  show Keeps st0 (forIn (m := Id) r.safe s _)
  rw [← Array.forIn_toList]
  refine forIn_value (fun s => Keeps st0 s) _ _ _ ?_ hs
  intro b s hs
  split
  · exact keeps_trans hs (keeps_notarFallback _ _)
  · rw [← Array.forIn_toList]
    have inner := forIn_value (fun p : State × Bool => Keeps st0 p.1) r.held.toList (s, false)
      (fun h p => if h.block.same b = true then
          if among (p.fst.about h.parent.slot).certified h.parent = true then pure (ForInStep.yield (p.fst.notarFallback b, true))
          else pure (ForInStep.yield (p.fst, true))
        else pure (ForInStep.yield (p.fst, p.snd)))
      (by
        intro h p hp
        split
        · split
          · exact keeps_trans hp (keeps_notarFallback _ _)
          · exact hp
        · exact hp) hs
    generalize forIn (m := Id) r.held.toList (s, false) _ = res at inner ⊢
    show Keeps st0 (if (!res.snd) = true then pure (ForInStep.yield (res.fst.wants b)) else pure (ForInStep.yield res.fst) : Id _).value
    split
    · exact keeps_trans inner (keeps_wants _ _)
    · exact inner

theorem keeps_tryWaiting (st0 : State) : Keeps st0 st0.tryWaiting := by
  unfold State.tryWaiting
  simp only [Id.run, bind_pure]
  rw [← Array.forIn_toList]
  refine forIn_value (fun s => Keeps st0 s) _ _ _ ?_ (keeps_refl _)
  intro r s hs
  show Keeps st0 (forIn (m := Id) r.held s _)
  rw [← Array.forIn_toList]
  refine forIn_value (fun s => Keeps st0 s) _ _ _ ?_ hs
  intro h s hs
  exact keeps_trans hs (keeps_tryNotarize _ _ _)

theorem keeps_startTimers (st : State) (slot now : UInt64) : Keeps st (st.startTimers slot now) := by
  obtain ⟨hr, _, ht⟩ := startTimers_keeps st slot now
  refine ⟨by rw [hr]; exact UInt64.le_refl _, fun t h => Or.inl (ht t h), fun x h => Or.inl ?_⟩
  rw [startTimers_eq]
  split
  · exact h
  · exact h

theorem keeps_parentReady (st : State) (slot : UInt64) (p : Block) (now : UInt64) : Keeps st (st.parentReady slot p now) := by
  unfold State.parentReady
  split
  · exact keeps_refl _
  · dsimp only
    have h1 : Keeps st (if among (st.about slot).ready p then st else st.put { st.about slot with ready := (st.about slot).ready.push p }) := by
      split
      · exact keeps_refl _
      · exact keeps_put _ _ (by rw [about_slot]; exact fun h => h)
    have h2 := keeps_trans (keeps_trans h1 (keeps_tryWaiting _)) (keeps_startTimers _ slot now)
    generalize ((if among (st.about slot).ready p then st else st.put { st.about slot with ready := (st.about slot).ready.push p }).tryWaiting).startTimers slot now = s at h2 ⊢
    exact keeps_trans h2 (keeps_of _ _ rfl rfl (fun x h => h))

def keepTimer (r : UInt64) (t : Timer) (acc : Array Timer) : Id (ForInStep (Array Timer)) :=
  if t.slot > r then pure (ForInStep.yield (acc.push t)) else pure (ForInStep.yield acc)

theorem keep_timers (r : UInt64) (l : List Timer) (acc : Array Timer) :
    (forIn (m := Id) l acc (keepTimer r)).toList = acc.toList ++ l.filter (fun t => decide (t.slot > r)) := by
  induction l generalizing acc with
  | nil => simp; rfl
  | cons t rest ih =>
    rw [List.forIn_cons]
    by_cases ht : t.slot > r
    · have : keepTimer r t acc = pure (ForInStep.yield (acc.push t)) := by simp [keepTimer, ht]
      rw [this]; show (forIn rest (acc.push t) (keepTimer r)).toList = _
      rw [ih]; simp [ht]
    · have : keepTimer r t acc = pure (ForInStep.yield acc) := by simp [keepTimer, ht]
      rw [this]; show (forIn rest acc (keepTimer r)).toList = _
      rw [ih]; simp [ht]

theorem tryRoot_timers (st : State) :
    st.tryRoot = st ∨
      (st.tryRoot.root = st.best.slot ∧ st.tryRoot.timers.toList = st.timers.toList.filter (fun t => decide (t.slot > st.best.slot))) := by
  unfold State.tryRoot
  simp only [Id.run]
  by_cases h : st.best.slot ≤ st.root
  · left; simp [h]; rfl
  · right
    simp only [h, ite_false]
    refine ⟨does_root _ _ _ _, ?_⟩
    refine (congrArg Array.toList (does_timers _ _ _ _)).trans ?_
    show (forIn (m := Id) st.timers (Array.emptyWithCapacity st.timers.size) (keepTimer st.best.slot)).toList = _
    rw [← Array.forIn_toList, keep_timers]
    simp

theorem keeps_tryRoot (st : State) : Keeps st st.tryRoot := by
  refine ⟨tryRoot_root st, ?_, fun x h => (tryRoot_keeps st x h).symm⟩
  intro t ht
  rcases tryRoot_timers st with h | ⟨h1, h2⟩
  · left; rw [h]; exact ht
  · by_cases hs : t.slot > st.best.slot
    · left; rw [h2]; exact List.mem_filter.mpr ⟨ht, by simpa using hs⟩
    · right; left; rw [h1]; exact UInt64.not_lt.mp hs

theorem keeps_settle (st0 : State) (b : Block) (now : UInt64) : Keeps st0 (st0.settle b now) := by
  unfold State.settle
  simp only [Id.run]
  split
  · rw [← Array.forIn_toList]
    have h := forIn_value (fun s => Keeps st0 s) (st0.about b.slot).held.toList st0
      (fun h s => if h.block.same b = true then pure (ForInStep.yield (s.parentReady b.slot h.parent now)) else pure (ForInStep.yield s))
      (by
        intro h s hs
        split
        · exact keeps_trans hs (keeps_parentReady _ _ _ _)
        · exact hs) (keeps_refl _)
    generalize forIn (m := Id) (st0.about b.slot).held.toList st0 _ = res at h ⊢
    exact keeps_trans h (keeps_tryRoot _)
  · exact keeps_tryRoot _

theorem keeps_finalized (st0 : State) (b : Block) (now : UInt64) : Keeps st0 (st0.finalized b now) := by
  unfold State.finalized
  dsimp only
  have h0 : Keeps st0 (if st0.stalled && b.slot > st0.standstill then { st0 with stalled := false } else st0) := by
    split
    · exact keeps_of _ _ rfl rfl (fun x h => h)
    · exact keeps_refl _
  generalize (if st0.stalled && b.slot > st0.standstill then { st0 with stalled := false } else st0) = st at h0 ⊢
  split
  · exact h0
  · split
    · exact keeps_trans h0 (keeps_settle _ _ _)
    · have e1 : Keeps st ({ st with final := st.final.push b } : State) := keeps_of st _ rfl rfl (fun x h => h)
      have e2 := keeps_wants ({ st with final := st.final.push b } : State) b
      have e3 := keeps_settle (({ st with final := st.final.push b } : State).wants b) b now
      exact keeps_trans h0 (keeps_trans (keeps_trans e1 e2) e3)

theorem keeps_spread (st0 : State) (from_ : UInt64) (parents : Array Block) (now : UInt64) : Keeps st0 (st0.spread from_ parents now) := by
  unfold State.spread
  simp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine forIn_value (fun p : State × UInt64 => Keeps st0 p.1) _ (st0, from_) _ ?_ (keeps_refl _)
  intro _ p hp
  rw [← Array.forIn_toList]
  have inner := forIn_value (fun s => Keeps st0 s) parents.toList p.1
    (fun q s => if (!among (s.about p.2).ready q) = true then
        pure (ForInStep.yield (if (p.2 % 4 == 0) = true then s.parentReady p.2 q now
          else s.put { s.about p.2 with ready := (s.about p.2).ready.push q }))
      else pure (ForInStep.yield s))
    (by
      intro q s hs
      split
      · show Keeps st0 (if (p.2 % 4 == 0) = true then s.parentReady p.2 q now
          else s.put { s.about p.2 with ready := (s.about p.2).ready.push q })
        split
        · exact keeps_trans hs (keeps_parentReady _ _ _ _)
        · exact keeps_trans hs (keeps_put _ _ (by rw [about_slot]; exact fun h => h))
      · exact hs) hp
  generalize forIn (m := Id) parents.toList p.1 _ = res at inner ⊢
  show Keeps st0 ((if (!(res.about p.2).skipCert) = true then pure (ForInStep.done (res, p.2)) else pure (ForInStep.yield (res, p.2 + 1)) : Id _).value).1
  split
  · exact inner
  · exact inner

theorem keeps_certifiedBlock (st : State) (b : Block) (now : UInt64) : Keeps st (st.certifiedBlock b now) := by
  unfold State.certifiedBlock
  dsimp only
  split
  · exact keeps_refl _
  · have h1 := keeps_trans (keeps_put st { st.about b.slot with certified := (st.about b.slot).certified.push b }
      (by rw [about_slot]; exact fun h => h)) (keeps_spread _ (b.slot + 1) ((Array.emptyWithCapacity 1 : Array Block).push b) now)
    generalize (st.put { st.about b.slot with certified := (st.about b.slot).certified.push b }).spread (b.slot + 1) ((Array.emptyWithCapacity 1 : Array Block).push b) now = s at h1 ⊢
    split
    · exact keeps_trans h1 (keeps_trySafe _)
    · exact h1

theorem keeps_stall (st : State) (f : UInt64) : Keeps st (st.stall f) := by
  unfold State.stall; split
  · exact keeps_refl _
  · exact keeps_of _ _ rfl rfl (fun x h => h)

theorem keeps_certificate (st0 : State) (kind : UInt8) (slot : UInt64) (id : ByteArray) (now : UInt64) :
    Keeps st0 (st0.certificate kind slot id now) := by
  unfold State.certificate
  simp only [Id.run]
  have hp : ∀ (r : Slot), r = st0.about slot → (r.any = true → ({ r with notarized := r.notarized.push ⟨slot, id⟩ } : Slot).any = true) :=
    fun r _ h => h
  split
  · exact keeps_refl _
  · split
    · -- 10
      split
      · exact keeps_trans (keeps_wants _ _) (keeps_certifiedBlock _ _ _)
      · exact keeps_certifiedBlock _ _ _
    · split
      · -- 9
        split
        · exact keeps_refl _
        · have h1 : Keeps st0 ((((st0.put { st0.about slot with notarized := (st0.about slot).notarized.push ⟨slot, id⟩ }).tryFinal ⟨slot, id⟩).wants ⟨slot, id⟩).certifiedBlock ⟨slot, id⟩ now) :=
            keeps_trans (keeps_trans (keeps_trans (keeps_put _ _ (by rw [about_slot]; exact fun h => h)) (keeps_tryFinal _ _)) (keeps_wants _ _)) (keeps_certifiedBlock _ _ _)
          split
          · exact keeps_trans h1 (keeps_finalized _ _ _)
          · exact h1
      · split
        · -- 7
          split
          · exact keeps_refl _
          · rw [← Array.forIn_toList]
            refine forIn_value (fun s => Keeps st0 s) _ _ _ ?_ (keeps_put _ _ (by rw [about_slot]; exact fun h => h))
            intro x s hs
            exact keeps_trans hs (keeps_finalized _ _ _)
        · split
          · exact keeps_trans (keeps_certifiedBlock _ _ _) (keeps_finalized _ _ _)
          · split
            · exact keeps_trans (keeps_put _ _ (by rw [about_slot]; exact fun h => h)) (keeps_spread _ _ _ _)
            · exact keeps_refl _

theorem keeps_withSafe (st : State) (slot : UInt64) (safe : Array Block) : Keeps st (st.withSafe slot safe) := by
  unfold State.withSafe; dsimp only; split
  · exact keeps_trans (keeps_put _ _ (by rw [about_slot]; exact fun h => h)) (keeps_trySafe _)
  · exact keeps_refl _

theorem keeps_weigh (st : State) (slot : UInt64) (notar : Array (ByteArray × UInt64)) (skip total : UInt64) :
    Keeps st (st.weigh slot notar skip total) := by
  unfold State.weigh; dsimp only; split
  · exact keeps_refl _
  · split
    · exact keeps_trans (keeps_withSafe _ _ _) (keeps_skipFallbackVote _ _)
    · exact keeps_withSafe _ _ _

theorem keeps_hold (st : State) (b p : Block) : Keeps st (st.hold b p) := by
  unfold State.hold; dsimp only; split
  · exact keeps_refl _
  · exact keeps_put _ _ (by rw [about_slot]; exact fun h => h)

theorem keeps_notarizeHeld (st : State) (b p : Block) : Keeps st (st.notarizeHeld b p) := by
  unfold State.notarizeHeld; dsimp only; split
  · exact keeps_trans (keeps_tryNotarize _ _ _) (keeps_tryWaiting _)
  · exact keeps_tryNotarize _ _ _

theorem keeps_safeAgain (st : State) : Keeps st st.safeAgain := by
  unfold State.safeAgain; split
  · exact keeps_trySafe _
  · exact keeps_refl _

theorem keeps_block (st : State) (b p : Block) (now : UInt64) : Keeps st (st.block b p now) := by
  unfold State.block; split
  · exact keeps_refl _
  · exact keeps_trans (keeps_trans (keeps_trans (keeps_hold _ _ _) (keeps_notarizeHeld _ _ _)) (keeps_safeAgain _)) (keeps_settle _ _ _)

def laterStep (now : UInt64) (t : Timer) (acc : Array Timer) : Id (ForInStep (Array Timer)) :=
  if t.at_ > now then pure (ForInStep.yield (acc.push t)) else pure (ForInStep.yield acc)

theorem later_timers (now : UInt64) (l : List Timer) (acc : Array Timer) :
    (forIn (m := Id) l acc (laterStep now)).toList = acc.toList ++ l.filter (fun t => decide (t.at_ > now)) := by
  induction l generalizing acc with
  | nil => simp; rfl
  | cons t rest ih =>
    rw [List.forIn_cons]
    by_cases ht : t.at_ > now
    · have : laterStep now t acc = pure (ForInStep.yield (acc.push t)) := by simp [laterStep, ht]
      rw [this]; show (forIn rest (acc.push t) (laterStep now)).toList = _
      rw [ih]; simp [ht]
    · have : laterStep now t acc = pure (ForInStep.yield acc) := by simp [laterStep, ht]
      rw [this]; show (forIn rest acc (laterStep now)).toList = _
      rw [ih]; simp [ht]

theorem tick_loop_timers (now : UInt64) (l : List Timer) (st : State) :
    (forIn (m := Id) l st (tickStep now)).timers = st.timers := by
  refine forIn_value (fun s => s.timers = st.timers) l st _ ?_ rfl
  intro t s hs
  show (tickStep now t s).value.timers = st.timers
  unfold tickStep
  split
  · show (s.skipWindow t.slot).timers = _; rw [skipWindow_timers]; exact hs
  · exact hs

theorem tick_eq (st : State) (now : UInt64) :
    st.tick now = (forIn (m := Id) st.timers.toList
      { st with timers := forIn (m := Id) st.timers (Array.emptyWithCapacity st.timers.size) (laterStep now) } (tickStep now)).tryRoot := by
  rw [Array.forIn_toList]; rfl

theorem keeps_tick (st : State) (now : UInt64) : Keeps st (st.tick now) := by
  have hlive := tick_live st now
  rw [tick_eq] at hlive ⊢
  have hlater := later_timers now st.timers.toList (Array.emptyWithCapacity st.timers.size)
  rw [Array.forIn_toList] at hlater
  generalize forIn (m := Id) st.timers (Array.emptyWithCapacity st.timers.size) (laterStep now) = later at hlive hlater ⊢
  obtain ⟨h1, h2, _⟩ := tick_loop now st.timers.toList { st with timers := later }
  have h4 := tick_loop_timers now st.timers.toList { st with timers := later }
  generalize forIn (m := Id) st.timers.toList { st with timers := later } (tickStep now) = s at h1 h2 h4 hlive ⊢
  have kr := keeps_tryRoot s
  refine ⟨?_, ?_, ?_⟩
  · have := kr.1; rw [h1] at this; exact this
  · intro t ht
    by_cases hd : t.at_ ≤ now
    · rcases hlive t ht hd with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · have hin : t ∈ s.timers.toList := by
        rw [h4]; show t ∈ later.toList
        rw [hlater]; simp [ht, UInt64.not_le.mp hd]
      exact kr.2.1 t hin
  · intro x hx
    rcases kr.2.2 x (h2 x hx) with h | h
    · exact Or.inl h
    · exact Or.inr h

/-! ## Any run of events -/

/-- What the vote service tells the rules: a block executed and found valid, a certificate checked, the
stake that voted in a slot, that nothing has been final for a while, the time. -/
inductive Event where
  | block (b parent : Block) (now : UInt64)
  | certificate (kind : UInt8) (slot : UInt64) (id : ByteArray) (now : UInt64)
  | weigh (slot : UInt64) (notar : Array (ByteArray × UInt64)) (skip total : UInt64)
  | stall (final : UInt64)
  | tick (now : UInt64)

def Event.apply (st : State) : Event → State
  | .block b p now => st.block b p now
  | .certificate k s id now => st.certificate k s id now
  | .weigh s notar skip total => st.weigh s notar skip total
  | .stall f => st.stall f
  | .tick now => st.tick now

def run (st : State) : List Event → State
  | [] => st
  | e :: es => run (e.apply st) es

theorem keeps_apply (st : State) (e : Event) : Keeps st (e.apply st) := by
  cases e with
  | block b p now => exact keeps_block _ _ _ _
  | certificate k s id now => exact keeps_certificate _ _ _ _ _
  | weigh s notar skip total => exact keeps_weigh _ _ _ _ _
  | stall f => exact keeps_stall _ _
  | tick now => exact keeps_tick _ _

theorem keeps_run (st : State) (es : List Event) : Keeps st (run st es) := by
  induction es generalizing st with
  | nil => exact keeps_refl _
  | cons e es ih => exact keeps_trans (keeps_apply st e) (ih _)

/-- **Liveness, end to end.** A deadline the rules hold is met: whatever events come after (blocks,
certificates, votes weighed, stalls, other ticks), once the time is told past it, its slot is voted in, a
block or a skip, unless the root has passed it. -/
theorem deadline_met (st : State) (t : Timer) (ht : t ∈ st.timers.toList) (es : List Event) (now : UInt64)
    (hdue : t.at_ ≤ now) :
    t.slot ≤ ((run st es).tick now).root ∨ (((run st es).tick now).about t.slot).any = true := by
  have k := keeps_run st es
  have kt := keeps_tick (run st es) now
  rcases k.2.1 t ht with h | h | h
  · exact tick_live _ now t h hdue
  · exact Or.inl (UInt64.le_trans h kt.1)
  · rcases kt.2.2 _ h with h' | h'
    · exact Or.inr h'
    · exact Or.inl h'

/-- **Liveness, from the window being ready.** When the window of `slot` (after the root, its deadlines
not yet running) becomes ready to be built on at `now`, then whatever events follow, once the time is
told past `now` plus a wait of at most an hour plus one slot time, `slot` is voted in, unless the root has
passed it. (The later slots of the window likewise, `i + 1` slot times on: `parentReady_arms`.) -/
theorem voted_by_deadline (st : State) (slot : UInt64) (parent : Block) (now : UInt64) (h : st.root < slot)
    (fresh : ¬ ∃ t ∈ st.timers.toList, t.ready = slot) (es : List Event) :
    ∃ wait ≤ (3600000 : UInt64), ∀ later, now + wait + (st.parentReady slot parent now).slotTime ≤ later →
      let st' := (run (st.parentReady slot parent now) es).tick later
      slot ≤ st'.root ∨ (st'.about slot).any = true := by
  rcases parentReady_arms st slot parent now h with hr | ⟨wait, hw, h0, _⟩
  · exact absurd hr fresh
  · exact ⟨wait, hw, fun later hl => deadline_met _ _ h0 es later hl⟩

end Voter
