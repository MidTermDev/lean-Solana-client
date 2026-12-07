-- A do, `if` or `match` on the right of `←` belongs to the enclosing do block, as in Lean: its
-- `return` leaves that block, its `break` and `continue` are those of the loop around it, and it may
-- assign the block's mutable variables.
def f (xs : Array String) : IO String := do
  let mut acc := ""
  for s in xs do
    let t ← do
      if s == "stop" then return acc ++ "."
      if s == "skip" then continue
      acc := acc ++ "+"
      pure (s ++ "!")
    acc := acc ++ t
  pure acc

def g (n : Nat) : IO Nat := do
  let mut total := 0
  for i in [0:n] do
    let v ← match i with
      | 3 => do
        break
      | k => pure (k + 1)
    total := total + v
  let k ← if total > 5 then do
      return 999
    else pure total
  pure (k + 1)

def main : IO Unit := do
  IO.println s!"{← f #["a", "skip", "b", "stop", "c"]} {← f #["a", "b"]} {← g 2} {← g 9}"
