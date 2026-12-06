structure S where
  x : Nat
def main : IO Unit := IO.println s!"{(⟨1⟩ : S)}"
