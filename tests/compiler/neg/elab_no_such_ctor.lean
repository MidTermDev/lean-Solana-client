inductive Color where
  | red
  | green
def f (c : Color) : Nat := match c with
  | .blue => 1
  | _ => 0
def main : IO Unit := IO.println s!"{f .red}"
