def g : IO Nat := pure 1
def main : IO Unit := do
  let x := g
  IO.println "x"
