import Rt
/-! The compiler's host when leanc compiles it: the system calls of the C compiler's util.c, in its order.
Official Lean only type-checks this file; it builds the compiler with leanc/official/LeancHost.lean. -/
namespace LeancHost

@[extern "leanc_ptr"] opaque addr (b : @& ByteArray) : UInt64
@[extern "leanc_ofptr"] opaque ofAddr (p : UInt64) : ByteArray

def isErr (r : UInt64) : Bool := r > 0xFFFFFFFFFFFFF000

def writeAll (fd : UInt64) (data : ByteArray) : IO Unit := do   -- C: util.c 42-50
  let len := data.size.toUInt64
  let mut off : UInt64 := 0
  while off < len do
    let r ← Sys.syscall 1 fd (addr data + 24 + off) (len - off) 0 0 0
    if isErr r || r == 0 then
      off := len
    else
      off := off + r

/-- The command line, the program's name first. -/
def args : IO (Array ByteArray) := do
  let n ← Rt.argc
  let mut out : Array ByteArray := #[]
  let mut i : UInt64 := 0
  while i < n do
    let p ← Rt.argv i
    out := out.push (ofAddr p)
    i := i + 1
  return out

/-- A whole file. False only when the path cannot be opened; a read that fails (a directory) ends it. -/
def readFile (path : ByteArray) : IO (Bool × ByteArray) := do   -- C: util.c 77-91
  let cpath := path.push 0
  let fd ← Sys.syscall 2 (addr cpath + 24) 0 0 0 0 0
  if isErr fd then
    return (false, ByteArray.empty)
  let mut data := ByteArray.empty
  let mut going := true
  while going do
    let buf := ByteArray.emptyWithCapacity 65536
    let r ← Sys.syscall 0 fd (addr buf + 24) 65536 0 0 0
    if isErr r || r == 0 then
      going := false
    else
      Mem.store64 (addr buf + 8) r
      data := data ++ buf
  let _ ← Sys.syscall 3 fd 0 0 0 0 0
  return (true, data)

/-- Replaces the file: unlink, create with `mode` (the umask narrows it), write. False when it cannot be created. -/
def writeFile (path : ByteArray) (data : ByteArray) (mode : UInt64) : IO Bool := do   -- C: util.c 93-102
  let cpath := path.push 0
  let _ ← Sys.syscall 87 (addr cpath + 24) 0 0 0 0 0
  let fd ← Sys.syscall 2 (addr cpath + 24) 0x241 mode 0 0 0
  if isErr fd then
    return false
  writeAll fd data
  let _ ← Sys.syscall 3 fd 0 0 0 0 0
  return true

/-- To standard error, in one write. -/
def err (bytes : ByteArray) : IO Unit := writeAll 2 bytes

end LeancHost
