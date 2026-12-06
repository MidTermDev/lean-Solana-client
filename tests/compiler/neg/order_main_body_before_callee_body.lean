-- A function's body is elaborated after the body of the function that queued it: main's own error
-- (line 6) comes before the error inside `f` (line 4), although main calls f first.
def f (x : Nat) : Nat :=
  x + nopeInF
def main : IO Unit := do
  IO.println s!"{f 1} {nopeInMain}"
