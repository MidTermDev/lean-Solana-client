def f : Option Nat := .nope
def main : IO Unit := IO.println s!"{f.isSome}"
