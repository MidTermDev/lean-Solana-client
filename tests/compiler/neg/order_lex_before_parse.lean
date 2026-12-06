-- The whole file is tokenised before any of it is parsed: the bad escape on line 4 is reported,
-- not the syntax error on line 3.
def early : Nat := )
def main : IO Unit := IO.println "a\qb"
