import OrderDup
-- Declarations are entered module by module, imports first: the duplicate is reported at THIS file's line.
def shared : Nat := 2
def main : IO Unit := IO.println s!"{shared}"
