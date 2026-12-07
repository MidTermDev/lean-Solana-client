-- `open X in open Y in section` is Lean's `section open X section open Y section end`: only X lasts to
-- the section's `end`. Before `mutual`, a single command, every `open ... in` of the chain lasts to its `end`.
namespace X
def w : Nat := 7
def v : Nat := 1
end X
namespace Y
def w : Nat := 30
def u : Nat := 5
end Y
namespace Z
def w : Nat := 100
end Z

open X in open Y in
section
def a : Nat := w
end

open Y in
open X in
open Z in
section
def b : Nat := w
end

open X in
open Y in
mutual
partial def c (n : Nat) : Nat := if n == 0 then v + u else d (n - 1)
partial def d (n : Nat) : Nat := c n
end

def main : IO Unit := IO.println s!"{a} {b} {c 3}"
