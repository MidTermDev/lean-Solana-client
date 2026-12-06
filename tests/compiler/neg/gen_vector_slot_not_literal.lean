import Fast
def f (v : Vector UInt8 256) (i : Nat) : Vector UInt8 256 := Fast.xor v i 1 2 (by sorry)
def main : IO Unit := IO.println s!"{(f (Vector.replicate 256 0) 0).size}"
