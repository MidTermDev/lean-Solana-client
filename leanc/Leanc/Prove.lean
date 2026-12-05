import Leanc.ProveBase
/-! The prover's walk, the rounds over the whole program, the tally (C: prove.c). -/
namespace Leanc

/-- Marks the runtime checks that can never fire; writes the `not proven` lines and the walk line. -/
def Prove.run (p : Prog) (o : Options) : IO ProveOut := do   -- C: prove.c 1371-1424
  fatal "internal: the prover is not written yet".toUTF8
  return ⟨ByteArray.empty, ByteArray.empty, ByteArray.empty, Array.empty, Array.empty, Array.empty, 0⟩

end Leanc
