-- Functions are elaborated on demand, from `main`: a mistake in one that is never called is not seen.
-- (This program must COMPILE; it is here because it is about diagnostics.)
def broken (x : Widget) : String := x + nope
def main : IO Unit := IO.println "x"
