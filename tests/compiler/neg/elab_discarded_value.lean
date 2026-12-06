def g : IO Nat := pure 1
def main : IO Unit := do
  g
  IO.println "x"
