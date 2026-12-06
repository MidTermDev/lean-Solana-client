-- The same, where the path walked last is dead: its facts contradict each other.
def f (a : Array Nat) (x i : Nat) : IO Nat := do
  let k ← (do
    if x < 5 then return 1
    if 5 ≤ x then return 2
    return 3)
  return a[x]! + k

def main : IO Unit := do
  let mut a : Array Nat := #[]
  for i in [0:3] do a := a.push i
  let r ← f a 9 1000
  IO.println s!"{r}"
