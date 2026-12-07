-- As in Lean, no binding of a do block, nor of a do, `if` or `match` on the right of `←` or in its
-- branches (which belong to the block), may shadow the block's mutable variables; a term may: a do
-- block of its own (`Id.run do`, `(do ...)`), a `match` or `let` term.
def main : IO Unit := do
  let mut x := 1
  let y := Id.run do
    let mut x := 5
    x := x + 1
    return x
  let z := match some 2 with
    | some x => x
    | none => 0
  let w ← (do
    let x := 3
    pure x : IO Nat)
  x := x + y + z + w
  let v ← do
    let mut x := 2
    x := x + 1
    pure x
  IO.println s!"{x} {v}"
