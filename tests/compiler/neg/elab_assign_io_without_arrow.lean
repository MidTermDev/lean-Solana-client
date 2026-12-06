def g : IO Nat := pure 1
def main : IO Unit := do
  let mut y := 1
  y := g
  IO.println s!"{y}"
