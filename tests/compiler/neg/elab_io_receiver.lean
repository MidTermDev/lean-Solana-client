def g : IO String := pure "a"
def main : IO Unit := IO.println s!"{g.length}"
