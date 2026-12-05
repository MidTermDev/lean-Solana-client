import Leanc.Driver
/-! The compiler as official Lean builds it: `lake build leanc-official`. -/
def main (args : List String) : IO UInt32 :=
  Leanc.run (#["leanc".toUTF8] ++ args.toArray.map String.toUTF8)
