/-! The compiler's host when official Lean builds it (leanc never opens this file): the same four
functions as leanc/native/LeancHost.lean, with the same results in every situation the C compiler's
util.c tells apart. -/
namespace LeancHost

def pathOf (p : ByteArray) : System.FilePath := ⟨String.fromUTF8! p⟩

/-- The command line, the program's name first: `/proc/self/cmdline`, where a NUL ends each argument. -/
def args : IO (Array ByteArray) := do
  let s ← IO.FS.readBinFile "/proc/self/cmdline"
  let mut out : Array ByteArray := #[]
  let mut lo := 0
  for i in [0:s.size] do
    if s[i]! == 0 then
      out := out.push (s.extract lo i)
      lo := i + 1
  return out

/-- A whole file. False only when the path cannot be opened; a directory opens and reads as empty. -/
def readFile (path : ByteArray) : IO (Bool × ByteArray) := do
  let p := pathOf path
  if (← p.isDir) then return (true, ByteArray.empty)
  try
    let b ← IO.FS.readBinFile p
    return (true, b)
  catch _ => return (false, ByteArray.empty)

/-- The process's umask, from the line `Umask:` of /proc/self/status; 022 if there is none. -/
def umask : IO UInt32 := do
  let s ← try IO.FS.readBinFile "/proc/self/status" catch _ => pure ByteArray.empty
  let key := "\nUmask:".toUTF8
  let mut i := 0
  while i + key.size <= s.size do
    if s.extract i (i + key.size) == key then
      let mut v : UInt32 := 0
      let mut j := i + key.size
      while j < s.size && s[j]! != 10 do
        if s[j]! >= 48 && s[j]! <= 55 then v := v * 8 + (s[j]! - 48).toUInt32
        j := j + 1
      return v
    i := i + 1
  return 0o022

def rights (m : UInt32) : IO.AccessRight :=
  { read := m &&& 4 != 0, write := m &&& 2 != 0, execution := m &&& 1 != 0 }

/-- Replaces the file: remove, create, write, then the rights of `mode` less the umask. A file that
cannot be removed is written in place and keeps its rights. False when it cannot be created. -/
def writeFile (path : ByteArray) (data : ByteArray) (mode : UInt64) : IO Bool := do
  let p := pathOf path
  try IO.FS.removeFile p catch _ => pure ()
  let kept ← p.pathExists
  try
    IO.FS.writeBinFile p data
    if !kept then
      let m := mode.toUInt32 &&& ~~~ (← umask)
      IO.setAccessRights p { user := rights (m >>> 6), group := rights (m >>> 3), other := rights m }
    return true
  catch _ => return false

/-- To standard error, in one write. -/
def err (bytes : ByteArray) : IO Unit := do
  let h ← IO.getStderr
  h.write bytes
  h.flush

end LeancHost
