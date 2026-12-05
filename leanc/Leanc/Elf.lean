import Leanc.Gen
/-! Program order, the map, the ELF image (C: gen.c 1870-1961). -/
namespace Leanc

/-- The executable and the text of the map (empty unless `-m`). -/
def Gen.program (p : Prog) (lv : LiveOut) (pr : ProveOut) (o : Options) (mainFn : Nat) : IO (ByteArray × ByteArray) := do   -- C: gen.c 1870-1961
  fatal "internal: the generator is not written yet".toUTF8
  return (ByteArray.empty, ByteArray.empty)

end Leanc
