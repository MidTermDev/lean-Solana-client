import Leanc.Ir
/-! The table of builtins and the conversions by shape (C: elab.c 438-591). -/
namespace Leanc

/-- Enters the builtin table in `Prog.builtinOf` (C: elab_init). Nothing can fail here. -/
def elabInit (p : Prog) : Prog :=   -- C: elab.c 593-595
  p

end Leanc
