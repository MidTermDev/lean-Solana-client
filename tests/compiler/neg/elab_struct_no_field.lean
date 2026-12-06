structure P where
  x : Nat
def f : P := { x := 1, z := 2 }
def main : IO Unit := IO.println s!"{f.x}"
