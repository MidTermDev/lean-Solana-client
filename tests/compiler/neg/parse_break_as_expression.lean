def f (x : Nat) : Nat := x + (if x == 0 then break else 1)
def main : IO Unit := IO.println s!"{f 1}"
