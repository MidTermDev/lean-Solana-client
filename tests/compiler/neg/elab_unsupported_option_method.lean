def f (a : Option Nat) : Nat := a.getD 0
def main : IO Unit := IO.println s!"{f none}"
