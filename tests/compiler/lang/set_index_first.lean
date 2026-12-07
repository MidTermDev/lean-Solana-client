-- `a.set! i v` elaborates the index before the value, as Lean does: the first error is the index's.
def main : IO Unit := do
  let mut a : Array Nat := #[1, 2, 3]
  a := a.set! first second
  IO.println s!"{a.size}"
