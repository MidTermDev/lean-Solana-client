structure P where
  x : Nat
def f (p : P) : Nat := p.x 1
def main : IO Unit := IO.println s!"{f ⟨1⟩}"
