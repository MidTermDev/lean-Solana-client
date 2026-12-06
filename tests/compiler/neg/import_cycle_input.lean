import ImportBack
-- The input file is never marked as loaded (the driver calls loadFile on it, not loadModule), so a module
-- that imports it back loads it a second time: its definitions are entered twice.
def fromInput : Nat := 1
def main : IO Unit := IO.println s!"{fromInput + fromBack}"
