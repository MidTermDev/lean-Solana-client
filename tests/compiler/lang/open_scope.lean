-- An `open` ends with its section or namespace, and `open ... in` with the next command, as in Lean;
-- one before a block (`mutual`, `section`) lasts to the block's `end`.
namespace A
def v : Nat := 1
end A
namespace B
def v : Nat := 2
end B
namespace D
def k : Nat := 5
end D

section
open A
def x : Nat := v
end

open B in def y : Nat := v

namespace C
open A
def z : Nat := v
end C

open A in
mutual
partial def f (n : Nat) : Nat := if n == 0 then v else g (n - 1)
partial def g (n : Nat) : Nat := if n == 0 then v + 10 else f (n - 1)
end

open A in
section
open D in def u : Nat := k + v
def t : Nat := v
end

open B
def w : Nat := v

def main : IO Unit := IO.println s!"{x} {y} {C.z} {f 3} {f 4} {u} {t} {w}"
