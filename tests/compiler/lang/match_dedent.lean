-- An arm left of the first arm of the inner match belongs to the outer match, as in Lean.
def g (a b : Nat) : Nat :=
  match a with
  | 0 =>
    match b with
    | 0 => 10
    | _ => 11
  | _ => 20

def main : IO Unit := do
  match g 1 0 with
  | 20 =>
    match g 0 1 with
    | 11 => IO.println s!"{g 0 0} {g 0 1} {g 1 0}"
    | _ => IO.println "inner"
  | _ => IO.println "outer"
