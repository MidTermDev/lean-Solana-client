def f (a b : Nat) : Nat := match a, b with
  | 0 => 1
  | _, _ => 0
def main : IO Unit := IO.println s!"{f 1 2}"
