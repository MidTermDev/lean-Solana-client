-- Functions with one unproven run-time check each (and one with none), in namespaces that the
-- --proven, --unproven and --kernel prefixes of cli.txt select.
namespace Chk
def sum (b : ByteArray) : Nat := Id.run do
  let mut s := 0
  for i in [0:b.size] do
    s := s + b[i]!.toNat
  return s
def get (a : Array UInt64) (i : Nat) : UInt64 := a[i]!
def clean (x : UInt64) : UInt64 := x + 1
end Chk

def main : IO Unit :=
  IO.println s!"{Chk.sum (ByteArray.empty.push 3)} {Chk.get #[5, 6] 1} {Chk.clean 7}"
