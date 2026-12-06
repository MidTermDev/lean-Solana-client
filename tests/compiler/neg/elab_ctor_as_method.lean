inductive Color where
  | red
  | green
def f (c : Color) : Color := c.red
def main : IO Unit := do
  let _ := f .green
  IO.println "x"
