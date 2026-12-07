-- The facts of a path that leaves an inner do block by return do not hold after the block.
def f (a b : Array Nat) (i : Nat) : IO Nat := do
  if i < b.size then
    let k ← (do
      if i < a.size then return 7
      return 9)
    return b[a.size]! + k
  return 0

def main : IO Unit := do
  let mut a : Array Nat := #[]
  let mut b : Array Nat := #[]
  for i in [0:5] do a := a.push i
  for i in [0:3] do b := b.push (i + 100)
  let r ← f a b 2
  IO.println s!"{r}"
