structure A where
  x : Nat
structure B extends A where
  y : Nat
def main : IO Unit := IO.println "x"
