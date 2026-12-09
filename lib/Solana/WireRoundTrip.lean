import Solana.Wire
import Solana.Repair

/-!
# Gossip wire numbers: what is written is what is read

Every gossip and repair record (ping, pong, request, contact info) is laid out with `Wire.putU32` and
`Wire.putU64` and taken apart with `Wire.u32` and `Wire.u64`. The theorems here say that reading a
number back from where it was written gives the number (a 32-bit field gives the low 32 bits of what
was put), whatever bytes come before and after it. They are checked by Lean's kernel (`lake build`, the
CI job "official Lean agrees") and use no `sorry`, no extra axiom and no `native_decide`. Nothing here is
compiled into the client: it does not import this file.
-/

namespace Wire

/-- The four bytes `putU32` writes, read back as one number, are the low 32 bits of it. -/
theorem le32_id (v : UInt64) :
    v.toUInt8.toUInt64 ||| ((v >>> 8).toUInt8.toUInt64 <<< 8) ||| ((v >>> 16).toUInt8.toUInt64 <<< 16) ||| (((v >>> 16) >>> 8).toUInt8.toUInt64 <<< 24) = v &&& 0xFFFFFFFF := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | simp

/-- The eight bytes `putU64` writes, read back as one number, are that number. -/
theorem le64_id (v : UInt64) :
    (v).toUInt8.toUInt64 ||| ((v >>> 8).toUInt8.toUInt64 <<< 8) ||| ((v >>> 16).toUInt8.toUInt64 <<< 16) ||| (((v >>> 16) >>> 8).toUInt8.toUInt64 <<< 24) ||| ((v >>> 32).toUInt8.toUInt64 <<< 32) ||| ((v >>> 32 >>> 8).toUInt8.toUInt64 <<< 40) ||| ((v >>> 32 >>> 16).toUInt8.toUInt64 <<< 48) ||| (((v >>> 32 >>> 16) >>> 8).toUInt8.toUInt64 <<< 56) = v := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | simp


/-- A byte read is the byte at that index, or zero past the end. -/
theorem byte_eq (b : ByteArray) (o : Nat) : Fast.byte b o = b[o]!.toUInt64 := by
  unfold Fast.byte
  split
  · rename_i h; rw [getElem!_pos b o h]
  · rename_i h; rw [getElem!_neg b o h]; rfl

/-- Appending a byte: it is read at the end, and the bytes before it are where they were. -/
theorem byte_push (b : ByteArray) (x : UInt8) (o : Nat) :
    Fast.byte (b.push x) o = if o = b.size then x.toUInt64 else Fast.byte b o := by
  rw [byte_eq, byte_eq, ByteArray.getElem!_push]
  split <;> rfl

/-- Bytes appended after a number leave it where it was. -/
theorem byte_append (a c : ByteArray) (o : Nat) (h : o < a.size) :
    Fast.byte (a ++ c) o = Fast.byte a o := by
  have h2 : o < (a ++ c).size := by rw [ByteArray.size_append]; omega
  simp only [Fast.byte, h, h2, ↓reduceDIte, ByteArray.getElem_append_left h]

theorem le64_unfold (b : ByteArray) (o : Nat) : Fast.le64 b o =
    Fast.byte b o ||| (Fast.byte b (o + 1) <<< 8) ||| (Fast.byte b (o + 2) <<< 16) ||| (Fast.byte b (o + 3) <<< 24)
    ||| (Fast.byte b (o + 4) <<< 32) ||| (Fast.byte b (o + 5) <<< 40) ||| (Fast.byte b (o + 6) <<< 48)
    ||| (Fast.byte b (o + 7) <<< 56) := by
  unfold Fast.le64
  simp only [Id.run]
  simp [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range'_succ]
  rfl

/-- **Round trip, 32 bits.** `u32` reads at the offset where `putU32` wrote: the low 32 bits of the number,
whatever came before and whatever follows. -/
theorem u32_putU32 (b rest : ByteArray) (v : UInt64) :
    u32 (putU32 b v ++ rest) b.size = v &&& 0xFFFFFFFF := by
  have hs : ∀ k, k < 4 → b.size + k < (putU32 b v).size := by
    intro k hk; simp [putU32, Fast.push32, Fast.push16, ByteArray.size_push]; omega
  have e : ∀ k, k < 4 → Fast.byte (putU32 b v ++ rest) (b.size + k) = Fast.byte (putU32 b v) (b.size + k) :=
    fun k hk => byte_append _ _ _ (hs k hk)
  unfold u32 Fast.le32
  have e0 := e 0 (by omega)
  rw [Nat.add_zero] at e0
  rw [e0, e 1 (by omega), e 2 (by omega), e 3 (by omega)]
  simp only [putU32, Fast.push32, Fast.push16, byte_push, ByteArray.size_push]
  simp +arith
  exact le32_id v

/-- **Round trip, 64 bits.** `u64` reads at the offset where `putU64` wrote: the number itself, whatever came
before and whatever follows. -/
theorem u64_putU64 (b rest : ByteArray) (v : UInt64) :
    u64 (putU64 b v ++ rest) b.size = v := by
  have hs : ∀ k, k < 8 → b.size + k < (putU64 b v).size := by
    intro k hk; simp [putU64, Fast.push64, Fast.push32, Fast.push16, ByteArray.size_push]; omega
  have e : ∀ k, k < 8 → Fast.byte (putU64 b v ++ rest) (b.size + k) = Fast.byte (putU64 b v) (b.size + k) :=
    fun k hk => byte_append _ _ _ (hs k hk)
  unfold u64
  rw [le64_unfold]
  have e0 := e 0 (by omega)
  rw [Nat.add_zero] at e0
  rw [e0, e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega), e 5 (by omega), e 6 (by omega),
    e 7 (by omega)]
  simp only [putU64, Fast.push64, Fast.push32, Fast.push16, byte_push, ByteArray.size_push]
  simp +arith
  exact le64_id v

end Wire

namespace Repair

/-- **A real record.** A pong's first four bytes read back as its kind, 7, whoever signed it and
whatever it carries: the receiver's `Wire.u32 p 0 == 7` test sees what `Repair.pong` wrote. -/
theorem pong_kind (seed pubkey ping : ByteArray) : Wire.u32 (pong seed pubkey ping) 0 = 7 := by
  have h := Wire.u32_putU32 (ByteArray.emptyWithCapacity 132)
    (pubkey ++ (pongHash (ping.extract 36 68) ++ Ed25519.sign seed pubkey (pongHash (ping.extract 36 68)))) 7
  have z : (ByteArray.emptyWithCapacity 132).size = 0 := rfl
  rw [z] at h
  unfold pong
  rw [ByteArray.append_assoc, ByteArray.append_assoc]
  exact h

end Repair
