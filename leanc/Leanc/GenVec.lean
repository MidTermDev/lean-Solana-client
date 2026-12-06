import Leanc.GenBase
/-! The vector operations, `Op.vec` (C: gen.c 1236-1334): AVX-512 on 64-byte slots of a byte array.
`Gen.opVec` (Gen.lean) evaluates the operands and makes the array unique; the two functions here are
what is particular to vectors. Milestone B5. -/
namespace Leanc

/-- The literal slot numbers of a vector operation (slot 0 the destination) and the highest of them. -/
def Gen.vecSlots (p : Prog) (e : Nat) : IO (Array UInt64 × UInt64) := do   -- C: gen.c 1238-1250
  fatal "internal: the vector operations are not written yet".toUTF8
  return (Array.empty, 0)

/-- The instructions of the operation, with the array in rax, and the store of its result. -/
def Gen.vecOps (g : Gen) (which : UInt64) (slots : Array UInt64) : IO Gen := do   -- C: gen.c 1266-1333
  fatal "internal: the vector operations are not written yet".toUTF8
  return g

end Leanc
