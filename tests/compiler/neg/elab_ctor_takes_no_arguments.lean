def f (o : Option Nat) : Nat := match o with
  | some x => x
  | none y => 0
def main : IO Unit := IO.println s!"{f none}"
