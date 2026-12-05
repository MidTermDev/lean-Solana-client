import Leanc.Lex
import Leanc.Ir
/-! The parser (C: parse.c): one module's text to syntax nodes in `Prog.nodes`. -/
namespace Leanc

def parseModule (p : Prog) (file : Name) (src : ByteArray) : IO (Prog × Module) := do   -- C: parse.c 1076-1090
  fatal "internal: the parser is not written yet".toUTF8
  return (p, ⟨Array.empty, Array.empty⟩)

end Leanc
