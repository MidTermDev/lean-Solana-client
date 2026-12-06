def g : IO Nat := pure 1
def h (x : Nat) : Nat := x
def main : IO Unit := IO.println s!"{h g}"
