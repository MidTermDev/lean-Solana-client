-- In Lean this `return` leaves `main`; leanc runs a nested action in place and refuses it.
def main : IO Unit := do
  let y := (← do
    if true then return
    pure 1)
  IO.println s!"{y}"
