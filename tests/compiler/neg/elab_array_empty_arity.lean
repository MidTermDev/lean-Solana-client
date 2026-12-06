def main : IO Unit := do
  let a : Array Nat := Array.emptyWithCapacity 4 5
  IO.println s!"{a.size}"
