def f (p : Nat × Nat) : Nat := p.3
def main : IO Unit := IO.println s!"{f (1, 2)}"
