structure S where
  act : IO Unit
def f (s : S) : Nat := 1
def main : IO Unit := IO.println s!"{f ⟨pure ()⟩}"
