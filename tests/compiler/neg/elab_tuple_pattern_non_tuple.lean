def f (o : Nat) : Nat := match o with
  | (a, b) => a
def main : IO Unit := IO.println s!"{f 1}"
