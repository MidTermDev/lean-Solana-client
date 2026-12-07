-- A loop that lies wholly inside `(← do ...)` may `break` and `continue`, as in Lean.
def f (xs : Array Nat) : IO Nat := do
  let mut s := 0
  for y in xs do
    s := s + (← do
      let mut t := 0
      for x in xs do
        if x == 2 then continue
        if x == 4 then break
        t := t + x * y
      pure t)
  pure s

def main : IO Unit := do
  IO.println s!"{← f #[1, 2, 3]} {← f #[1, 3, 4, 5]}"
