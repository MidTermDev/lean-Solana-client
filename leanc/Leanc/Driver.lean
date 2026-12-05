import Leanc.Inline
import Leanc.Prove
import Leanc.Elf
/-! The driver (C: main.c): the command line, module loading, the passes in order. -/
namespace Leanc

/-- The options, and what to do next: 0 go on, 2 print the usage text, 1 too many `-I`. The first
rule that matches an argument wins; the `-I` limit is tested after each argument. -/
def parseArgs (args : Array ByteArray) : Options × Nat := Id.run do   -- C: main.c 70-93
  let mut out := "a.out".toUTF8
  let mut input := ByteArray.empty
  let mut hasInput := false
  let mut dirs : Array ByteArray := Array.empty
  let mut verbose := false
  let mut map := ByteArray.empty
  let mut hasMap := false
  let mut unproven := ByteArray.empty
  let mut hasUnproven := false
  let mut proven : Array ByteArray := Array.empty
  let mut kernel : Array ByteArray := Array.empty
  let mut whole := false
  let mut keep := false
  let mut status := 0
  let mut i := 1
  while i < args.size && status == 0 do
    let a := args[i]!
    let next := i + 1 < args.size
    if a == "-o".toUTF8 && next then
      i := i + 1
      out := args[i]!
    else if a == "-I".toUTF8 && next then
      i := i + 1
      dirs := dirs.push args[i]!
    else if a.size > 2 && Bytes.starts a "-I".toUTF8 then
      dirs := dirs.push (a.extract 2 a.size)
    else if a == "-v".toUTF8 then
      verbose := true
    else if a == "-m".toUTF8 && next then
      i := i + 1
      map := args[i]!
      hasMap := true
    else if a == "--unproven".toUTF8 && next then
      i := i + 1
      unproven := args[i]!
      hasUnproven := true
    else if a == "--proven".toUTF8 && next && proven.size < 16 then
      i := i + 1
      proven := proven.push args[i]!
    else if a == "--keep-checks".toUTF8 then
      keep := true
    else if a == "--kernel".toUTF8 && next && kernel.size < 16 then
      i := i + 1
      kernel := kernel.push args[i]!
    else if a == "--whole".toUTF8 then
      whole := true
    else if Bytes.get0 a 0 == 45 then
      status := 2
    else
      input := a
      hasInput := true
    if status == 0 && dirs.size >= 30 then
      status := 1
    i := i + 1
  if status == 0 && !hasInput then
    status := 2
  return (⟨input, out, dirs, verbose, map, hasMap, unproven, hasUnproven, proven, kernel, whole, keep⟩, status)

def usage : ByteArray :=   -- C: main.c 56-68
  "leanc - a zero-dependency Lean 4 (subset) to x86-64 Linux compiler\n\nusage: leanc [options] Main.lean\n".toUTF8 ++
  "  -o FILE   output executable (default: a.out)\n".toUTF8 ++
  "  -I DIR    add a module search directory (the runtime Rt.lean must be on it)\n".toUTF8 ++
  "  -v        print statistics\n".toUTF8 ++
  "  -m FILE   write the address of every function to FILE (for reading a profile)\n".toUTF8 ++
  "  --proven PREFIX    fail unless every runtime check in the functions so named is proven never to fire\n".toUTF8 ++
  "  --unproven PREFIX  list the checks in the functions so named that are not (\"\" for all)\n".toUTF8 ++
  "  --kernel PREFIX    fail unless every bounds check in the functions so named carries a proof (a[i], a[i]'h) for Lean's kernel\n".toUTF8 ++
  "  --whole            prove across functions too: what callers pass and what is returned (slower)\n".toUTF8 ++
  "  --keep-checks      emit the proven checks all the same: one that fires is a wrong proof\n".toUTF8

/-- The text before the last `/` of a path, or `.`. -/
def dirOf (path : ByteArray) : ByteArray :=   -- C: main.c 17-20
  let slash := Bytes.rfind path 47
  if slash == 0 then ".".toUTF8 else path.extract 0 (slash - 1)

-- The loader's state beside `Prog`: the modules asked for so far (C's `loaded`), by name.
mutual
/-- Loads a module once: it is marked before it is searched, so a cycle of imports ends. -/
partial def loadModule (p0 : Prog) (ld0 : Array Name) (dirs : Array ByteArray) (name : Name) (who : ByteArray) : IO (Prog × Array Name) := do   -- C: main.c 24-45
  for l in ld0 do
    if l == name then
      return (p0, ld0)
  let ld := ld0.push name
  let mut rel := ByteArray.empty
  for c in p0.name name do
    rel := rel.push (if c == 46 then 47 else c)
  rel := rel ++ ".lean".toUTF8
  for d in dirs do
    let path := (d.push 47) ++ rel
    let (found, src) ← LeancHost.readFile path
    if found then
      let r ← loadFile p0 ld dirs path true src
      return r
  fatal (((Bytes.dec (who ++ ": cannot find module '".toUTF8 ++ p0.name name ++ "' (searched ".toUTF8) dirs.size) ++
    " include directories; add one with -I)".toUTF8))
  return (p0, ld)

/-- Parses a file, loads what it imports, then enters its declarations. The caller has read it
(C reads a module twice: once to find it, once here). -/
partial def loadFile (p0 : Prog) (ld0 : Array Name) (dirs : Array ByteArray) (path : ByteArray) (found : Bool) (src : ByteArray) : IO (Prog × Array Name) := do   -- C: main.c 47-54
  if !found then
    fatal ("cannot read '".toUTF8 ++ path ++ "'".toUTF8)
  let (p1, file) := p0.intern path
  let (p2, m) ← parseModule p1 file src
  let mut p := p2
  let mut ld := ld0
  for imp in m.imports do
    let (q, l) ← loadModule p ld dirs imp path
    p := q
    ld := l
  p ← addModule p m
  return (p, ld)
end

/-- `leanc: X proven never to fail: D of T (by Lean's kernel: K)`. -/
def statLine (b : ByteArray) (what : ByteArray) (pr : ProveOut) (k : Nat) : ByteArray :=   -- C: main.c 125-126
  let b := Bytes.dec (b ++ "leanc: ".toUTF8 ++ what ++ " proven never to fail: ".toUTF8) pr.done[k]!
  let b := Bytes.dec (b ++ " of ".toUTF8) pr.total[k]!
  Bytes.dec (b ++ " (by Lean's kernel: ".toUTF8) pr.byKernel[k]! ++ ")\n".toUTF8

/-- The whole compiler: the exit status. -/
def run (args : Array ByteArray) : IO UInt32 := do   -- C: main.c 70-130
  let (o, status) := parseArgs args
  if status == 2 then
    LeancHost.err usage
    return 2
  if status == 1 then
    fatal "too many -I directories".toUTF8
  let p := elabInit Prog.init
  if !K.ok p.names then
    fatal "internal: the keyword table and the K codes differ".toUTF8
  let dirs := o.incDirs.push (dirOf o.input)

  let (p, rt) := p.intern "Rt".toUTF8
  let (p, ld) ← loadModule p Array.empty dirs rt "leanc".toUTF8
  let (found, src) ← LeancHost.readFile o.input
  let (p, _ld) ← loadFile p ld dirs o.input found src

  let needed := #["Rt.alloc".toUTF8, "Rt.free".toUTF8, "Rt.panic".toUTF8, "Rt.panicMsg".toUTF8, "Rt.arrUnique".toUTF8,
    "Rt.baUnique".toUTF8, "Rt.objUnique".toUTF8, "Rt.arrNew".toUTF8, "Rt.arrPush".toUTF8, "Rt.baPush".toUTF8,
    "Rt.arrReplicate".toUTF8]
  let mut p := p
  for name in needed do
    let (q, _f) ← require p name
    p := q
  let mainFn := findFunc p "main".toUTF8
  if mainFn == 0 then
    fatal (o.input ++ ": no 'main' definition (expected `def main : IO Unit`)".toUTF8)
  let (q, _f) ← require p "main".toUTF8
  p := q
  if p.funcs[mainFn]!.ptypes.size != 0 then
    fatal (o.input ++ ": main must take no parameters (use Sys.args for the command line)".toUTF8)

  let mut i := 0
  while i < p.work.size do
    p ← elabFunc p p.work[i]!
    i := i + 1
  p ← finishDecls p
  let lv := Live.run p
  if lv.err.size != 0 then
    fatal lv.err

  let pr ← Prove.run p o
  if pr.missed != 0 then
    fatal (Bytes.dec ByteArray.empty pr.missed ++ " checks that had to be proven are not".toUTF8)

  let (elf, map) ← Gen.program p lv pr o mainFn
  let ok ← LeancHost.writeFile o.output elf 0x1ed
  if !ok then
    fatal ("cannot write '".toUTF8 ++ o.output ++ "'".toUTF8)
  if o.hasMap then
    let okMap ← LeancHost.writeFile o.map map 0x1a4
    if !okMap then
      fatal ("cannot write '".toUTF8 ++ o.map ++ "'".toUTF8)
  if o.verbose then
    let mut b := Bytes.dec ("leanc: ".toUTF8 ++ o.output ++ ": ".toUTF8) p.work.size
    b := Bytes.dec (b ++ " functions, ".toUTF8) p.gwork.size
    b := Bytes.dec (b ++ " constants, ".toUTF8) elf.size ++ " bytes\n".toUTF8
    b := statLine b "array accesses".toUTF8 pr 0
    b := statLine b "Nat operations".toUTF8 pr 1
    b := statLine b "Option.get!".toUTF8 pr 2
    b := statLine b "matches".toUTF8 pr 3
    b := statLine b "panic!".toUTF8 pr 4
    LeancHost.err b
  return 0

end Leanc
