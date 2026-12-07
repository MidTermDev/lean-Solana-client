-- Lean puts the command after `open ... in` in a section of its own, so it refuses `end S` here.
namespace A
def v : Nat := 1
end A
open A in
section S
def x : Nat := v
end S
def main : IO Unit := IO.println s!"{x}"
