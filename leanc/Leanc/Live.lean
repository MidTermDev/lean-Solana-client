import Leanc.Ir
/-! Liveness: which read of a variable is its last (C: live.c). Pure; its one error is returned. -/
namespace Leanc

/-- How an operation takes each operand: one byte an argument (C: op_modes). -/
def Live.opModes (p : Prog) (e : Nat) : ByteArray :=   -- C: live.c 64-82
  ByteArray.empty

def Live.operandDeferred (p : Prog) (a : Nat) (mode : UInt8) : Bool :=   -- C: live.c 85-88
  false

def Live.isPath (p : Prog) (e : Nat) : Bool :=   -- C: live.c 52-56
  false

def Live.run (p : Prog) : LiveOut :=   -- C: live.c 245-253, over work then gwork (main.c 110-111)
  ⟨ByteArray.empty, Array.empty, Array.empty, "internal: liveness is not written yet".toUTF8⟩

end Leanc
