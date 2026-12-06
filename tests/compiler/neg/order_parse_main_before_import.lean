import OrderBad
-- The whole file is parsed before its imports are loaded (Driver.loadFile): the error reported is
-- this file's, at line 5, not the imported module's.
def main : IO Unit := IO.println "x"
def late : Nat := )
