structure P where
  x : Nat
  y : Nat
def f : P := { x := 1 }
def main : IO Unit := IO.println s!"{f.x}"
