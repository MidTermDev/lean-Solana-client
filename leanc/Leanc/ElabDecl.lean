import Leanc.Parse
import Leanc.Builtins
/-! Declarations, lazy types and signatures, lookup, the work queue (C: elab.c 170-436). -/
namespace Leanc

/-- Enters a module's declarations, after those of every module it imports. -/
def addModule (p : Prog) (m : Module) : IO Prog := do   -- C: elab.c 295-393
  fatal "internal: declarations are not written yet".toUTF8
  return p

/-- The function of that name, or 0. -/
def findFunc (p : Prog) (name : ByteArray) : Nat :=   -- C: elab.c 395
  mapGet p.funcOf (p.names.find name)

/-- Finds a function the generator calls by name and puts it in the work queue. -/
def require (p : Prog) (name : ByteArray) : IO (Prog × Nat) := do   -- C: elab.c 412-417
  fatal "internal: the work queue is not written yet".toUTF8
  return (p, 0)

end Leanc
