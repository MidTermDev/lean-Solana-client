def f (a : Array Nat) : Nat := a.foldl 0
def main : IO Unit := IO.println s!"{f #[1]}"
