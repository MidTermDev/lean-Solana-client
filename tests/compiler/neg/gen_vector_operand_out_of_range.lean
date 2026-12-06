import Fast
def f (v : Vector UInt8 256) : Vector UInt8 256 := Fast.xor v 5000 1 2 (by sorry)
def main : IO Unit := IO.println s!"{(f (Vector.replicate 256 0)).size}"
