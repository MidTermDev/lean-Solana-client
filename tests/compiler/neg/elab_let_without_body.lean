def f (x : Nat) : Nat := (let y := x)
def main : IO Unit := IO.println s!"{f 1}"
