def f (n : Nat) : Nat := match n with
  | ⟨a⟩ => a
def main : IO Unit := IO.println s!"{f 1}"
