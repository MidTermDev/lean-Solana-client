-- Functions and constants are elaborated in the order they are first needed, starting from main:
-- `second` is met first, so its error (line 4) is the one reported, not the one on line 3.
def first : Nat := nopeFirst
def second : Nat := nopeSecond
def main : IO Unit := do
  IO.println s!"{second}"
  IO.println s!"{first}"
