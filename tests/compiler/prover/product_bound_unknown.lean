-- The same with operands no whole-program claim bounds.
def g (a : Array Nat) (x y : Nat) : IO Nat := do
  let mut r := 0
  if x < 4 then
    if y < 4 then
      r := x * y
  if a.size > 70000 then
    return a[x * y]!
  return r

def main : IO Unit := do
  let a : Array Nat := Array.replicate 80000 5
  let mut b : Array Nat := #[]
  for i in [0:3] do b := b.push (300 + i * 0)
  let r ← g a b[0]! b[1]!
  IO.println s!"{r}"
