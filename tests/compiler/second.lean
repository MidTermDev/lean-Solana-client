-- A program whose module is found only through -I tests/compiler/mod.
import Greeting

def main : IO Unit := IO.println Greeting.text
