-- hello.lean (the README's example: `leanc -I rt -o hello hello.lean`)
def greet (name : String) : String := s!"hello, {name}"

def main : IO Unit := do
  IO.println (greet "world")
