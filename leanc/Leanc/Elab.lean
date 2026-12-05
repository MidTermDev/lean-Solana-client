import Leanc.ElabDecl
/-! The elaborator's mutual core: expressions, calls, methods, patterns, match, do (C: elab.c 597-1810). -/
namespace Leanc

/-- Elaborates the body of a queued function; what it calls joins `Prog.work`. -/
def elabFunc (p : Prog) (f : Nat) : IO Prog := do   -- C: elab.c 1759-1780
  fatal "internal: the elaborator is not written yet".toUTF8
  return p

end Leanc
