import import_self
-- A file that imports itself: as a module it is loaded once more, and `main` is defined twice.
def main : IO Unit := IO.println "x"
