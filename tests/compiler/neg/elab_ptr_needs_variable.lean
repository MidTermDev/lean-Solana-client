@[extern "leanc_ptr"] opaque addr (b : @& ByteArray) : UInt64
def main : IO Unit := IO.println s!"{addr (ByteArray.empty.push 1)}"
