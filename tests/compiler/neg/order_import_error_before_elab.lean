import OrderBad
-- This file parses; its import does not: the import's error comes before any elaboration error here.
def main : IO Unit := IO.println s!"{nope}"
