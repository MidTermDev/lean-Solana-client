@[extern "puts"] opaque puts (x : UInt64) : UInt64
def main : IO Unit := IO.println s!"{puts 1}"
