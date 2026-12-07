import Leanc.Parse
import Leanc.Builtins
/-! Declarations, lazy types and signatures, lookup, the work queue (C: elab.c 102-417), and the small
constructors of expressions every later part of the elaborator uses. -/
namespace Leanc

-- ---------------------------------------------------------------- what a name resolves to
-- C's R_*.
def R.none : Nat := 0
def R.func : Nat := 1
def R.global : Nat := 2
def R.ctor : Nat := 3
def R.builtin : Nat := 4

/-- C's Ref, and the answer of every lookup by name: `kind` R.*, `id` the function, constant, type
declaration (R.ctor and the type lookups) or alias node, `tag` a constructor's, `bi` a builtin. -/
structure Ref where
  kind : Nat
  id : Nat
  tag : Nat
  bi : Builtin
  deriving Inhabited

def noRef : Ref := ⟨0, 0, 0, noBuiltin⟩

/-- C's Ctx: the body in hand, taken out of `Prog` while another one is elaborated. -/
structure Cx where
  decl : Nat
  scopeName : Array Name
  scopeVar : Array Nat
  nscope : Nat
  vars : Array Var
  block : Nat
  loopDepth : Nat
  deriving Inhabited

/-- The body in hand goes out, an empty one for declaration `decl` comes in. -/
def Prog.enterCx (p : Prog) (decl : Nat) : Prog × Cx :=
  let c : Cx := ⟨p.cxDecl, p.scopeName, p.scopeVar, p.nscope, p.vars, p.block, p.loopDepth⟩
  ({ p with cxDecl := decl, scopeName := Array.empty, scopeVar := Array.empty, nscope := 0, vars := Array.empty,
            block := 0, loopDepth := 0 }, c)

/-- The variables of the body in hand go out, the saved body comes back. -/
def Prog.leaveCx (p : Prog) (c : Cx) : Prog × Array Var :=
  let vs := p.vars
  ({ p with cxDecl := c.decl, scopeName := c.scopeName, scopeVar := c.scopeVar, nscope := c.nscope, vars := c.vars,
            block := c.block, loopDepth := c.loopDepth }, vs)

-- ---------------------------------------------------------------- expressions (C: elab.c 102-172)
/-- A new expression row: its id. -/
def Prog.addExpr (p : Prog) (x : Expr) : Prog × Nat :=
  let id := p.exprs.size
  (p.pushExpr x, id)

/-- A new variable of the body in hand: its id. -/
def Prog.addVar (p : Prog) (name : Name) (ty : Nat) (isMut : Bool) : Prog × Nat :=   -- C: elab.c 130-146
  let id := p.vars.size
  (p.newVar name ty isMut, id)

def Prog.isIo (p : Prog) (t : Nat) : Bool := p.tys[t]!.kind == TK.io
def Prog.kindOf (p : Prog) (t : Nat) : TK := p.tys[p.tyStrip t]!.kind
def Prog.exprTy (p : Prog) (e : Nat) : Nat := p.exprs[e]!.ty
/-- The kind of an expression's type, IO view taken off. -/
def Prog.eKind (p : Prog) (e : Nat) : TK := p.kindOf p.exprs[e]!.ty
def Prog.is (p : Prog) (n : Name) (s : ByteArray) : Bool := p.names.eqAt n s

def mkE (p : Prog) (kind : EK) (ty : Nat) (pos : Nat) : Expr :=   -- C: elab.c 102-108
  { noExpr with kind := kind, ty := ty, line := p.nodes[pos]!.line }

def Prog.mkInt (p : Prog) (v : UInt64) (t : Nat) (pos : Nat) : Prog × Nat :=   -- C: elab.c 110-115
  let bits := p.tyBits t
  let x := mkE p .int t pos
  p.addExpr { x with num := if bits >= 64 then v else v &&& ((1 <<< bits.toUInt64) - 1) }

def Prog.mkUnit (p : Prog) (pos : Nat) : Prog × Nat := p.addExpr (mkE p .unit T.unit pos)   -- C: elab.c 117

/-- An operation with `n` of the operands `a`, `b`, `c`. -/
def Prog.mkOp (p : Prog) (op : Op) (t : Nat) (pos : Nat) (n : Nat) (a b c : Nat) : Prog × Nat :=   -- C: elab.c 119-128
  let args := if n == 1 then #[a] else if n == 2 then #[a, b] else #[a, b, c]
  let x := mkE p .op t pos
  p.addExpr { x with op := op, args := args }

def Prog.mkLocal (p : Prog) (v : Nat) (pos : Nat) : Prog × Nat :=   -- C: elab.c 160-164
  let x := mkE p .loc p.vars[v]!.ty pos
  p.addExpr { x with var := v }

def Prog.mkLet (p : Prog) (v : Nat) (init body : Nat) (pos : Nat) : Prog × Nat :=   -- C: elab.c 166-172
  let x := mkE p .let_ p.exprs[body]!.ty pos
  p.addExpr { x with var := v, a := init, b := body }

/-- Puts a variable of the body in hand in scope. -/
def bindVar (p : Prog) (v : Nat) (pos : Nat) : IO Prog := do   -- C: elab.c 148-152
  if p.nscope == 1024 then
    errorAt p pos "too many nested variables".toUTF8
  return p.bind p.vars[v]!.name v

/-- The innermost variable in scope of that name: its id + 1, or 0. -/
def findLocal (p : Prog) (name : Name) : Nat := Id.run do   -- C: elab.c 154-158
  let mut i := p.nscope
  while i > 0 do
    i := i - 1
    if p.scopeName[i]! == name then
      return p.scopeVar[i]! + 1
  return 0

/-- As in Lean, a binding of a do block may not shadow a mutable variable of the same block: the names
bound from scope entry `mark` on are checked. -/
def noMutShadow (p : Prog) (mark : Nat) (pos : Nat) : IO Unit := do
  for i in [mark:p.nscope] do
    let v := findLocal { p with nscope := mark } p.scopeName[i]!
    if v > p.doVars && p.vars[v - 1]!.isMut then
      errorAt p pos ("mutable variable '".toUTF8 ++ p.name p.scopeName[i]! ++ "' cannot be shadowed".toUTF8)

-- ---------------------------------------------------------------- lookup by name
/-- C's try_ref: what a full name is, in C's order of precedence. -/
def tryRef (p : Prog) (full : ByteArray) : Ref :=   -- C: elab.c 627-641
  let nm := p.names.find full
  let over := builtinRow full
  if over != 0 && builtins[over - 1]!.over then ⟨R.builtin, 0, 0, builtins[over - 1]!⟩
  else if mapGet p.funcOf nm != 0 then ⟨R.func, mapGet p.funcOf nm, 0, noBuiltin⟩
  else if mapGet p.globalOf nm != 0 then ⟨R.global, mapGet p.globalOf nm, 0, noBuiltin⟩
  else if mapGet p.ctorDecl nm != 0 then ⟨R.ctor, mapGet p.ctorDecl nm, mapGet p.ctorTag nm, noBuiltin⟩
  else
    let b := lookupBuiltin full
    if b.kind != 0 then ⟨R.builtin, 0, 0, b⟩ else noRef

/-- One candidate of resolveScoped: `what` 0 a type declaration, 1 an alias, 2 a value (try_ref). -/
def tryFull (p : Prog) (what : Nat) (full : ByteArray) : Ref :=   -- C: elab.c 232-233, 627-641
  if what == 2 then tryRef p full
  else
    let r := mapGet (if what == 0 then p.declOf else p.aliasOf) (p.names.find full)
    if r != 0 then ⟨1, r, 0, noBuiltin⟩ else noRef

/-- What `name` is, seen from declaration `ctx`: its namespaces innermost first, the name itself, then
the namespaces opened, the last first. -/
def resolveScoped (p : Prog) (name : ByteArray) (ctx : Nat) (what : Nat) : Ref := Id.run do   -- C: elab.c 214-230
  let d := p.nodes[ctx]!
  let nsName := p.name d.ns
  if ctx != 0 && nsName.size > 0 then
    let mut ns := nsName
    repeat
      let r := tryFull p what ((ns.push 46) ++ name)
      if r.kind != 0 then
        return r
      let dot := Bytes.rfind ns 46
      if dot == 0 then
        break
      ns := ns.extract 0 (dot - 1)
  let r := tryFull p what name
  if r.kind != 0 then
    return r
  if ctx != 0 then
    let mut i := d.opens.size
    while i > 0 do
      i := i - 1
      let r := tryFull p what ((p.name d.opens[i]!).push 46 ++ name)
      if r.kind != 0 then
        return r
  return noRef

def resolveRef (p : Prog) (name : ByteArray) (ctx : Nat) : Ref := resolveScoped p name ctx 2   -- C: elab.c 643-647

def builtinType (p : Prog) (name : Name) : Nat :=   -- C: elab.c 237-250
  if p.is name "Nat".toUTF8 then T.nat
  else if p.is name "UInt8".toUTF8 then T.u8
  else if p.is name "UInt16".toUTF8 then T.u16
  else if p.is name "UInt32".toUTF8 then T.u32
  else if p.is name "UInt64".toUTF8 then T.u64
  else if p.is name "USize".toUTF8 then T.usize
  else if p.is name "Bool".toUTF8 then T.bool
  else if p.is name "Char".toUTF8 then T.chr
  else if p.is name "Unit".toUTF8 then T.unit
  else if p.is name "String".toUTF8 then T.str
  else if p.is name "ByteArray".toUTF8 then T.bytes
  else 0

-- ---------------------------------------------------------------- types
mutual
/-- The constructors of a declared type, its field types resolved, once. -/
partial def resolveDecl (p0 : Prog) (td : Nat) : IO Prog := do   -- C: elab.c 178-205
  let d0 := p0.decls[td]!
  if d0.resolved || d0.resolving then
    return p0
  let mut p := p0.setDecl td { d0 with resolving := true }
  let n := p.nodes[d0.node]!
  let mut ctors : Array Ctor := Array.empty
  if n.kind == NK.structDecl then
    let mut fs : Array Field := Array.empty
    for f in n.list do
      let (q, t) ← resolveType p p.nodes[f]!.ty d0.node false
      p := q
      fs := fs.push ⟨p.nodes[f]!.name, t, p.nodes[f]!.a⟩
    let (q, mk) := p.intern "mk".toUTF8
    p := q
    ctors := ctors.push ⟨mk, fs⟩
  else
    for c in [0:n.list.size] do
      let cn := p.nodes[n.list[c]!]!
      let mut fs : Array Field := Array.empty
      for f in cn.list do
        let (q, t) ← resolveType p p.nodes[f]!.ty d0.node false
        p := q
        fs := fs.push ⟨p.nodes[f]!.name, t, 0⟩
      ctors := ctors.push ⟨p.decls[td]!.ctors[c]!.name, fs⟩
  return p.setDecl td { p.decls[td]! with ctors := ctors, resolved := true }

/-- The type a type expression names, seen from declaration `ctx`. -/
partial def resolveType (p0 : Prog) (n : Nat) (ctx : Nat) (allowIo : Bool) : IO (Prog × Nat) := do   -- C: elab.c 252-273
  let x := p0.nodes[n]!
  if x.kind == NK.tyProd then
    -- C order: the right side first (gcc evaluates the arguments of ty_prod right to left)
    let (p, b) ← resolveType p0 x.b ctx false
    let (p, a) ← resolveType p x.a ctx false
    return p.tyProd a b
  if x.kind == NK.tyFun then
    errorAt p0 n "function types are not supported by leanc (first-order code only)".toUTF8
  if x.list.size == 1 then
    let r ← resolveTypeApp p0 n ctx allowIo
    return r
  let r := resolveScoped p0 (p0.name x.name) ctx 0
  if r.kind != 0 then
    let p ← resolveDecl p0 r.id
    return (p, p.decls[r.id]!.ty)
  let al := resolveScoped p0 (p0.name x.name) ctx 1
  if al.kind != 0 then
    let r ← resolveType p0 p0.nodes[al.id]!.ty al.id allowIo
    return r
  let t := builtinType p0 x.name
  if t == 0 then
    errorAt p0 n ("unknown type '".toUTF8 ++ p0.name x.name ++ "'".toUTF8)
  return (p0, t)

/-- A type constructor applied to one type: Vector, Array, Option, IO. -/
partial def resolveTypeApp (p0 : Prog) (n : Nat) (ctx : Nat) (allowIo : Bool) : IO (Prog × Nat) := do   -- C: elab.c 255-265
  let x := p0.nodes[n]!
  let mut p := p0
  if p.is x.name "Vector".toUTF8 then
    -- a Vector is an array whose length the proofs know: at run time, just the array (of bytes: a ByteArray)
    let (q, e) ← resolveType p x.list[0]! ctx false
    p := q
    if e == T.u8 then
      return (p, T.bytes)
  if p.is x.name "Array".toUTF8 || p.is x.name "Vector".toUTF8 then
    let (q, e) ← resolveType p x.list[0]! ctx false
    return q.tyArray e
  if p.is x.name "Option".toUTF8 then
    let (q, e) ← resolveType p x.list[0]! ctx false
    return q.tyOption e
  if p.is x.name "IO".toUTF8 then
    if !allowIo then
      errorAt p n "IO actions cannot be stored in data; IO is only allowed as a return type".toUTF8
    let (q, e) ← resolveType p x.list[0]! ctx false
    return q.tyIo e
  errorAt p n ("unsupported type constructor '".toUTF8 ++ p.name x.name ++ "'".toUTF8)
  return (p, 0)
end

/-- The type of a declaration, its constructors resolved. -/
def declType (p0 : Prog) (td : Nat) : IO (Prog × Nat) := do   -- C: elab.c 207-210
  let p ← resolveDecl p0 td
  return (p, p.decls[td]!.ty)

/-- The namespace of a type's methods. -/
def typeNs (p : Prog) (t0 : Nat) : ByteArray :=   -- C: elab.c 275-284
  let t := p.tyStrip t0
  match p.tys[t]!.kind with
  | .struct_ | .ind | .enum => p.name p.decls[p.tys[t]!.decl]!.name
  | .array => "Array".toUTF8
  | .option => "Option".toUTF8
  | .prod => "Prod".toUTF8
  | _ => p.tyName t

def tyEq (p : Prog) (a b : Nat) : Bool := p.tyStrip a == p.tyStrip b   -- C: elab.c 286

def checkType (p : Prog) (e : Nat) (expected : Nat) (pos : Nat) : IO Unit := do   -- C: elab.c 288-292
  if expected == 0 || p.eKind e == TK.never then
    return
  if !tyEq p p.exprs[e]!.ty expected then
    errorAt p pos ("type mismatch: expected ".toUTF8 ++ p.tyName (p.tyStrip expected) ++ ", got ".toUTF8 ++
      p.tyName (p.tyStrip p.exprs[e]!.ty))

-- ---------------------------------------------------------------- declarations
/-- A structure or an inductive type. -/
def addTypeDecl (p0 : Prog) (d : Nat) : IO Prog := do   -- C: elab.c 299-330
  let n := p0.nodes[d]!
  if mapGet p0.declOf n.name != 0 then
    errorAt p0 d ("duplicate type '".toUTF8 ++ p0.name n.name ++ "'".toUTF8)
  let td := p0.decls.size
  let ty := p0.tys.size
  let mut p := p0
  let mut ctors : Array Ctor := Array.empty
  let mut kind := TK.struct_
  if n.kind == NK.structDecl then
    let (q, nm) := p.intern (p.name n.name ++ ".mk".toUTF8)
    p := q.putCtor nm td 0
  else
    let mut boxed := false
    for c in [0:n.list.size] do
      let cn := p.nodes[n.list[c]!]!
      ctors := ctors.push ⟨cn.name, Array.empty⟩
      if cn.list.size != 0 then
        boxed := true
      let (q, nm) := p.intern ((p.name n.name).push 46 ++ p.name cn.name)
      p := q.putCtor nm td c
    kind := if boxed then TK.ind else TK.enum
  p := p.pushTy ⟨kind, 0, 0, 0, td, 0⟩
  p := p.pushDecl ⟨n.name, d, ctors, false, false, ty⟩
  return p.putDecl n.name td

/-- A function, or a constant (no parameters, not extern, not IO). -/
def addDef (p : Prog) (d : Nat) : IO Prog := do   -- C: elab.c 337-354
  let n := p.nodes[d]!
  let io := n.ty != 0 && p.nodes[n.ty]!.kind == NK.tyName && p.is p.nodes[n.ty]!.name "IO".toUTF8
  if n.list.size == 0 && n.ext == 0 && !io then
    if mapGet p.globalOf n.name != 0 then
      errorAt p d ("duplicate definition '".toUTF8 ++ p.name n.name ++ "'".toUTF8)
    let g := p.globals.size
    return (p.pushGlobal ⟨n.name, d, 0, 0, Array.empty, false, false, 0⟩).putGlobal n.name g
  if mapGet p.funcOf n.name != 0 then
    errorAt p d ("duplicate definition '".toUTF8 ++ p.name n.name ++ "'".toUTF8)
  let f := p.funcs.size
  return (p.pushFunc { noFunc with name := n.name, node := d, ext := n.ext }).putFunc n.name f

/-- Enters a module's declarations, after those of every module it imports. -/
def addModule (p : Prog) (m : Module) : IO Prog := do   -- C: elab.c 295-358
  let mut p := p
  for d in m.decls do
    let k := p.nodes[d]!.kind
    if k == NK.structDecl || k == NK.indDecl then
      p ← addTypeDecl p d
    else if k == NK.alias then
      p := p.putAlias p.nodes[d]!.name d
    else if k == NK.def_ then
      p ← addDef p d
  return p

-- ---------------------------------------------------------------- signatures and the work queue
/-- The intrinsic an extern symbol names, or 0. -/
def intrinsicOf (s : ByteArray) : UInt64 :=   -- C: elab.c 360-373
  if s == "leanc_syscall".toUTF8 then IN.syscall
  else if s == "leanc_load8".toUTF8 then IN.load8
  else if s == "leanc_load16".toUTF8 then IN.load16
  else if s == "leanc_load32".toUTF8 then IN.load32
  else if s == "leanc_load64".toUTF8 then IN.load64
  else if s == "leanc_store8".toUTF8 then IN.store8
  else if s == "leanc_store16".toUTF8 then IN.store16
  else if s == "leanc_store32".toUTF8 then IN.store32
  else if s == "leanc_store64".toUTF8 then IN.store64
  else if s == "leanc_copy".toUTF8 then IN.copy
  else if s == "leanc_fill".toUTF8 then IN.fill
  else if s == "leanc_memeq".toUTF8 then IN.memeq
  else if s == "leanc_cas32".toUTF8 then IN.cas32
  else if s == "leanc_cas64".toUTF8 then IN.cas64
  else if s == "leanc_xadd64".toUTF8 then IN.xadd64
  else if s == "leanc_xchg32".toUTF8 then IN.xchg32
  else if s == "leanc_pause".toUTF8 then IN.pause
  else if s == "leanc_rdtsc".toUTF8 then IN.rdtsc
  else if s == "leanc_ptr".toUTF8 then IN.ptr
  else if s == "leanc_ofptr".toUTF8 then IN.ofptr
  else if s == "leanc_forget".toUTF8 then IN.dropped
  else if s == "leanc_call".toUTF8 then IN.call
  else if s == "leanc_sha256".toUTF8 then IN.sha256
  else if s == "leanc_move".toUTF8 then IN.move
  else if s == "leanc_zerorun".toUTF8 then IN.zerorun
  else if s == "leanc_plainrun".toUTF8 then IN.plainrun
  else 0

/-- Parameter and result types of a function, once. -/
def resolveSig (p0 : Prog) (f : Nat) : IO Prog := do   -- C: elab.c 375-393
  let f0 := p0.funcs[f]!
  if f0.sigDone then
    return p0
  let mut p := p0.setFunc f { f0 with sigDone := true }
  let d := f0.node
  let mut ptypes : Array Nat := Array.empty
  let mut pnames : Array Name := Array.empty
  for prm in p.nodes[d]!.list do
    let (q, t) ← resolveType p p.nodes[prm]!.ty d false
    p := q
    ptypes := ptypes.push t
    pnames := pnames.push p.nodes[prm]!.name
  if p.nodes[d]!.ty == 0 then
    errorAt p d ("'".toUTF8 ++ p.name f0.name ++ "' needs an explicit return type".toUTF8)
  let (q, ret) ← resolveType p p.nodes[d]!.ty d true
  p := q
  let intrin := if f0.ext != 0 then (intrinsicOf (p.name f0.ext)).toNat else 0
  if f0.ext != 0 && intrin == 0 then
    errorAt p d ("unknown extern \"".toUTF8 ++ p.name f0.ext ++ "\": leanc only links its own leanc_* intrinsics".toUTF8)
  return p.setFunc f { p.funcs[f]! with ptypes := ptypes, pnames := pnames, ret := ret, intrin := intrin }

/-- The function of that name, or 0. -/
def findFunc (p : Prog) (name : ByteArray) : Nat :=   -- C: elab.c 395
  mapGet p.funcOf (p.names.find name)

/-- Puts a function in the work queue, once (an intrinsic has no body to compile). -/
def queue (p0 : Prog) (f : Nat) : IO Prog := do   -- C: elab.c 397-410
  if p0.funcs[f]!.queued then
    return p0
  let p ← resolveSig (p0.setFunc f { p0.funcs[f]! with queued := true }) f
  if p.funcs[f]!.intrin != 0 then
    return p
  return p.pushWork f

/-- Finds a function the generator calls by name and puts it in the work queue. -/
def require (p : Prog) (name : ByteArray) : IO (Prog × Nat) := do   -- C: elab.c 412-417
  let f := findFunc p name
  if f == 0 then
    fatal ("runtime function '".toUTF8 ++ name ++ "' is missing (is rt/Rt.lean on the include path?)".toUTF8)
  let p ← queue p f
  return (p, f)

end Leanc
