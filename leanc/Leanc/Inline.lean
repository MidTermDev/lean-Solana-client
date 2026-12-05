import Leanc.Elab
/-! Constant folding and inlining (C: elab.c 1812-1970). The last pass that changes `Prog`. -/
namespace Leanc

def finishDecls (p : Prog) : IO Prog := do   -- C: elab.c 1967-1970
  fatal "internal: the inliner is not written yet".toUTF8
  return p

end Leanc
