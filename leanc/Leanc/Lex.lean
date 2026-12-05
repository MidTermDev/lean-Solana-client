import Leanc.Syntax
/-! The lexer (C: lex.c). Pure: it returns at its first error and its callers raise it. -/
namespace Leanc

/-- The tokens of `buf[start:stop]`, read in place; `line0`, `col0`: where its first byte stands. -/
def lex (nm : Names) (file : Name) (buf : ByteArray) (start stop line0 col0 : Nat) : LexOut :=   -- C: lex.c 108-352
  ⟨nm, Array.empty, "internal: the lexer is not written yet".toUTF8, line0, col0⟩

end Leanc
