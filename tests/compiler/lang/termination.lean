-- `termination_by` and `decreasing_by` are for Lean's kernel; leanc skips them.
def sumTo (n : Nat) : Nat :=
  if _h : n = 0 then 0 else n + sumTo (n - 1)
termination_by n
decreasing_by omega

def halves (n : Nat) : Nat :=
  if _h : n < 2 then 0 else 1 + halves (n / 2)
  termination_by n
  decreasing_by omega

def main : IO Unit := IO.println s!"{sumTo 10} {halves 100}"
