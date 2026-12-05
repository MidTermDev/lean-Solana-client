import Leanc.Driver
/-! The compiler as leanc builds it: `leanc -I rt -I leanc/native -I leanc -o OUT leanc/native/LeancMain.lean`. -/
def main : IO UInt32 := do
  let args ← LeancHost.args
  Leanc.run args
