structure P where
  x : Nat
  y : Nat
def f : P := P.mk 1
def main : IO Unit := IO.println s!"{f.x}"
