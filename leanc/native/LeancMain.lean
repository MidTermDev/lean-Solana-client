import Leanc.Driver
/-! The compiler as leanc builds it: `leanc -I rt -I leanc/native -I leanc -o OUT leanc/native/LeancMain.lean` (and the `--kernel` prefixes of the Makefile's `KERNEL_NS`). -/
def main : IO UInt32 := do
  let args ← LeancHost.args
  Leanc.run args
