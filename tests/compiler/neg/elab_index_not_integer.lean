def f (a : Array Nat) : Nat := a["x"]!
def main : IO Unit := IO.println s!"{f #[1]}"
