def f (o : Option Nat) : Nat := match o with
  | some x y => x
  | none => 0
def main : IO Unit := IO.println s!"{f none}"
