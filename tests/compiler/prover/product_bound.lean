-- A product's bound from one path's facts is not the shared atom's bound.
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
  let r ← g a 300 300
  IO.println s!"{r}"
