import Solana.VoteService

/-!
# What a peer can make the vote service do

The vote service reads datagrams from anyone who connects. Here, checked by Lean's kernel, about the
functions it runs on what arrives:

* `rate_limit`: a peer's datagrams are let through a bucket (`Bucket.take`, 50 a second with bursts
  of 100 for a validator's connection, 200 a second for new handshakes). However the datagrams come,
  from a full bucket on at most `burst + rate × elapsed seconds` are let through.
* `outbox_bounded`: no more than 250 messages ever wait to be sent; more are dropped and counted.
* `rankFor_window`: a vote is counted only from a validator of its slot's epoch (whose identity the
  connection's handshake proved), not this one's own, and only for a slot from 8 before the root to 40
  past the highest slot ready to be built on. What is kept of votes is so bounded by the slots near the
  root and the validators of the epoch, whatever anyone sends.
-/

namespace VoteService

theorem take_nat (b : Bucket) (rate burst now : UInt64) (hnow : b.at_ ≤ now)
    (hcap : 1000 * burst.toNat < 2 ^ 63) (hb : b.left.toNat ≤ 1000 * burst.toNat)
    (hgrow : (now.toNat - b.at_.toNat) * rate.toNat < 2 ^ 63) :
    (b.take rate burst now).1.at_ = now ∧ (b.take rate burst now).1.left.toNat ≤ 1000 * burst.toNat ∧
      1000 * (if (b.take rate burst now).2 then 1 else 0) + (b.take rate burst now).1.left.toNat
        ≤ b.left.toNat + (now.toNat - b.at_.toNat) * rate.toNat := by
  have hsub : (now - b.at_).toNat = now.toNat - b.at_.toNat := UInt64.toNat_sub_of_le _ _ hnow
  have hcapN : ((1000 : UInt64) * burst).toNat = 1000 * burst.toNat := by
    rw [UInt64.toNat_mul]; simp; omega
  -- what the bucket has grown to
  have hgr : (b.left + (if now > b.at_ then (now - b.at_) * rate else 0)).toNat
      = b.left.toNat + (now.toNat - b.at_.toNat) * rate.toNat := by
    by_cases hg : now > b.at_
    · rw [if_pos hg, UInt64.toNat_add, UInt64.toNat_mul, hsub]
      have : (now.toNat - b.at_.toNat) * rate.toNat % 2 ^ 64 = (now.toNat - b.at_.toNat) * rate.toNat := Nat.mod_eq_of_lt (by omega)
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
    · rw [if_neg hg]
      have heq : now = b.at_ := UInt64.le_antisymm (UInt64.not_lt.mp hg) hnow
      subst heq; simp
  have h1k : (1000 : UInt64).toNat = 1000 := rfl
  unfold Bucket.take
  generalize hG : b.left + (if now > b.at_ then (now - b.at_) * rate else 0) = G at hgr
  by_cases hc : G > 1000 * burst
  · have hcN : 1000 * burst.toNat < G.toNat := by rw [← hcapN]; exact UInt64.lt_iff_toNat_lt.mp hc
    simp only [hc, ite_true]
    by_cases hk : (1000 * burst) ≥ (1000 : UInt64)
    · have hkN : 1000 ≤ 1000 * burst.toNat := by rw [← hcapN]; exact UInt64.le_iff_toNat_le.mp hk
      simp only [hk, ite_true]
      refine ⟨trivial, ?_, ?_⟩ <;> simp only [UInt64.toNat_sub_of_le _ _ hk, hcapN, h1k] <;> omega
    · have hkN : 1000 * burst.toNat < 1000 := by rw [← hcapN]; exact UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hk)
      simp only [hk, ite_false]
      refine ⟨trivial, ?_, ?_⟩ <;> simp only [hcapN, Bool.false_eq_true, ite_false] <;> omega
  · have hcN : G.toNat ≤ 1000 * burst.toNat := by rw [← hcapN]; exact UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hc)
    simp only [hc, ite_false]
    by_cases hk : G ≥ (1000 : UInt64)
    · have hkN : 1000 ≤ G.toNat := UInt64.le_iff_toNat_le.mp hk
      simp only [hk, ite_true]
      refine ⟨trivial, ?_, ?_⟩ <;> simp only [UInt64.toNat_sub_of_le _ _ hk, h1k] <;> omega
    · simp only [hk, ite_false]
      refine ⟨trivial, ?_, ?_⟩
      · omega
      · show 1000 * 0 + G.toNat ≤ _; omega
/-- Datagrams offered at the times `ts`, one each: the bucket after, and how many were let through. -/
def takes (b : Bucket) (rate burst : UInt64) : List UInt64 → Bucket × Nat
  | [] => (b, 0)
  | t :: ts =>
    let r := b.take rate burst t
    let after := takes r.1 rate burst ts
    (after.1, after.2 + (if r.2 then 1 else 0))

/-- Times that never go back, from `a` on. -/
def Rising : UInt64 → List UInt64 → Prop
  | _, [] => True
  | a, t :: ts => a ≤ t ∧ Rising t ts

theorem takes_bound (b : Bucket) (rate burst T : UInt64) (ts : List UInt64) (hr : Rising b.at_ ts)
    (hT : ∀ t ∈ ts, t ≤ T) (hat : b.at_ ≤ T)
    (hcap : 1000 * burst.toNat < 2 ^ 63) (hb : b.left.toNat ≤ 1000 * burst.toNat)
    (hgrow : (T.toNat - b.at_.toNat) * rate.toNat < 2 ^ 63) :
    1000 * (takes b rate burst ts).2 + (takes b rate burst ts).1.left.toNat
      ≤ b.left.toNat + (T.toNat - b.at_.toNat) * rate.toNat := by
  induction ts generalizing b with
  | nil => simp [takes]
  | cons t rest ih =>
    obtain ⟨hle, hrest⟩ := hr
    have htT : t ≤ T := hT t (by simp)
    have hleN : b.at_.toNat ≤ t.toNat := UInt64.le_iff_toNat_le.mp hle
    have htN : t.toNat ≤ T.toNat := UInt64.le_iff_toNat_le.mp htT
    have hmono : (t.toNat - b.at_.toNat) * rate.toNat ≤ (T.toNat - b.at_.toNat) * rate.toNat :=
      Nat.mul_le_mul_right _ (by omega)
    obtain ⟨h1, h2, h3⟩ := take_nat b rate burst t hle hcap hb (by omega)
    generalize hr1 : b.take rate burst t = r1 at h1 h2 h3
    have hmono2 : (T.toNat - t.toNat) * rate.toNat ≤ (T.toNat - b.at_.toNat) * rate.toNat :=
      Nat.mul_le_mul_right _ (by omega)
    have ih1 := ih r1.1 (by rw [h1]; exact hrest) (fun x hx => hT x (by simp [hx])) (by rw [h1]; exact htT) h2
      (by rw [h1]; omega)
    rw [h1] at ih1
    have hsplit : (t.toNat - b.at_.toNat) * rate.toNat + (T.toNat - t.toNat) * rate.toNat
        = (T.toNat - b.at_.toNat) * rate.toNat := by
      rw [← Nat.add_mul]; congr 1; omega
    simp only [takes, hr1]
    cases hok : r1.2 <;> simp only [hok, Bool.false_eq_true, ↓reduceIte] at h3 ⊢ <;> omega

/-- **What one peer can make this service read.** However datagrams come, at most `burst` plus `rate`
a second (times in ms) are let through over any stretch of time from a full bucket on. -/
theorem rate_limit (b : Bucket) (rate burst T : UInt64) (ts : List UInt64) (hr : Rising b.at_ ts)
    (hT : ∀ t ∈ ts, t ≤ T) (hat : b.at_ ≤ T)
    (hcap : 1000 * burst.toNat < 2 ^ 63) (hb : b.left.toNat ≤ 1000 * burst.toNat)
    (hgrow : (T.toNat - b.at_.toNat) * rate.toNat < 2 ^ 63) :
    1000 * (takes b rate burst ts).2 ≤ 1000 * burst.toNat + (T.toNat - b.at_.toNat) * rate.toNat := by
  have := takes_bound b rate burst T ts hr hT hat hcap hb hgrow
  omega

/-- **The queue out is bounded.** However many messages are added, no more than 250 wait to be sent. -/
theorem outbox_bounded (o : Outbox) (m : ByteArray) (h : o.waiting.size - o.next ≤ 250) :
    (o.add m).waiting.size - (o.add m).next ≤ 250 := by
  unfold Outbox.add
  split
  · exact h
  · rename_i hlt
    simp only [Array.size_push]
    omega

/-- **What a vote must be to be counted.** A vote is counted only if it is not this validator's own,
its slot is no more than 8 before the root and no more than 40 after the highest slot ready to be built
on (or the root), and it came from one of the validators of that slot's epoch. So the votes kept are of
a band of slots around the root, from known validators only, whatever arrives. -/
theorem rankFor_window (epochs : Array Epoch) (self node : ByteArray) (slot root highest : UInt64)
    (e : Epoch) (k : Nat) (h : rankFor epochs self node slot root highest = some (e, k)) :
    node ≠ self ∧ ¬ (slot + rewardDelay ≤ root) ∧ slot ≤ (if highest > root then highest else root) + 40 ∧
      k < e.members.size ∧ find epochs (slot / slotsPerEpoch) = some e := by
  unfold rankFor at h
  simp only [Id.run] at h
  by_cases hbad : (node == self || slot + rewardDelay ≤ root || slot > (if highest > root then highest else root) + 40) = true
  · rw [if_pos hbad] at h; exact absurd h (by simp)
  · rw [if_neg hbad] at h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad
    obtain ⟨⟨hn, hr⟩, hs⟩ := hbad
    cases hf : find epochs (slot / slotsPerEpoch) with
    | none => rw [hf] at h; exact absurd h (by simp)
    | some e' =>
      rw [hf] at h
      change (if e'.rank node < e'.members.size then some (e', e'.rank node) else none) = some (e, k) at h
      by_cases hk : e'.rank node < e'.members.size
      · rw [if_pos hk] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hn, hr, UInt64.not_lt.mp hs, hk, rfl⟩
      · rw [if_neg hk] at h; exact absurd h (by simp)

end VoteService
