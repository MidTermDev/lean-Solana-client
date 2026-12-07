-- A `where` after a skipped `termination_by` is refused, not skipped with it: Lean prints 1 (its `go`).
def go (k : Nat) : Nat := k + 1000
def f (n : Nat) : Nat :=
  if _h : n = 0 then go 0 else f (n - 1)
  termination_by n
  where go (k : Nat) : Nat := k + 1
def main : IO Unit := IO.println s!"{f 3}"
