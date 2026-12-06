-- `Dir.lean` beside this file is a directory. open(2) succeeds on it and read(2) fails, so the compiler
-- takes it for a module that is found and empty (readFile in leanc/native/LeancHost.lean): this compiles.
import Dir
def main : IO Unit := IO.println "a directory was the module"
