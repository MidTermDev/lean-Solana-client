-- A skipped `termination_by` ends at the next line not right of it: the indented `def`, which Lean
-- accepts, is refused, not skipped.
mutual
def ev (n : Nat) : Bool := if _h : n = 0 then true else od (n - 1)
  termination_by n
  def od (n : Nat) : Bool := if _h : n = 0 then false else ev (n - 1)
  termination_by n
end
def main : IO Unit := IO.println s!"{ev 4}"
