def f (o : Option Nat) : Nat := match o with
  | Foo.bar => 1
  | _ => 0
def main : IO Unit := IO.println s!"{f none}"
