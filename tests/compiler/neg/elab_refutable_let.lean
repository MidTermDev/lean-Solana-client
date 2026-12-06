def main : IO Unit := do
  let (some x, y) := ((some 1 : Option Nat), 2)
  IO.println s!"{x}"
