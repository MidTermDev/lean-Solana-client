def f (b : ByteArray) : ByteArray := b.extract 1
def main : IO Unit := IO.println s!"{(f ByteArray.empty).size}"
