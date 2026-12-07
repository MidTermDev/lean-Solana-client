-- A term `let y ← do ...`, leanc's own form, keeps its do block, so this `continue` has no loop.
def g (a b : Nat) : Nat := a + b
def f (n : Nat) : IO Nat := do
  let mut s := 0
  for x in [0:n] do
    s := g s (let y ← do
        if x % 2 == 0 then continue
        pure x
      y + 1)
  pure s
def main : IO Unit := do IO.println s!"{← f 10}"
