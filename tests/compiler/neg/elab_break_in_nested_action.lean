-- In Lean this `break` ends the loop around the statement; leanc runs a nested action in place and refuses it.
def main : IO Unit := do
  let mut s := 0
  for x in [0:5] do
    s := s + (← do
      if x == 3 then break
      pure x)
  IO.println s!"{s}"
