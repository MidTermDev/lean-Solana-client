def f (s : String) : Nat := match s with
  | 5 => 1
  | _ => 0
def main : IO Unit := IO.println s!"{f "a"}"
