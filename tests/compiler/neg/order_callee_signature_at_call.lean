-- A callee's signature is resolved when the call is met: the unknown type in f's signature (line 3)
-- is reported before the error later in main's body (line 5).
def f (x : Widget) : Nat := 1
def main : IO Unit := do
  IO.println s!"{f 1} {nopeInMain}"
