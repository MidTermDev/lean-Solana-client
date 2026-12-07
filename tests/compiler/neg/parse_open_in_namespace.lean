-- Lean puts the command after `open ... in` in a section of its own, so it refuses `end Q` here.
namespace A
def v : Nat := 1
end A
open A in
namespace Q
def x : Nat := v
end Q
def main : IO Unit := IO.println s!"{Q.x}"
