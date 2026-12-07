import Leanc.ElabDecl
/-! The elaborator's core: expressions, calls, methods, patterns, match, do (C: elab.c 649-1811).
Everything that numbers something (the work queue, variables, string literals, constants) happens in
C's order: sub-expressions are elaborated in the order elab.c does, and where C leaves the order to the
C compiler the seed's (gcc's) order is kept (`-- C order:`). -/
namespace Leanc

-- ---------------------------------------------------------------- small helpers (C: elab.c 655-691)
def opArgs (n : Nat) (a b c : Nat) : Array Nat :=
  if n == 1 then #[a] else if n == 2 then #[a, b] else #[a, b, c]

def elabErr (p : Prog) (n : Nat) (msg : ByteArray) : IO (Prog × Nat) := do
  errorAt p n msg
  return (p, 0)

/-- A call of a runtime function; the function joins the queue after the operands were elaborated. -/
def rtcall (p0 : Prog) (rt : ByteArray) (own : ByteArray) (ret : Nat) (pos : Nat) (n : Nat) (a b c : Nat) : IO (Prog × Nat) := do   -- C: elab.c 655-660
  let (p, f) ← require p0 rt
  let x := mkE p .op ret pos
  return p.addExpr { x with op := .rtcall, args := opArgs n a b c, fn := f, own := own }

def conv (p : Prog) (e : Nat) (to : Nat) (pos : Nat) : Prog × Nat :=   -- C: elab.c 662-666
  let x := p.exprs[e]!
  if tyEq p x.ty to then (p, e)
  else if x.kind == EK.int && p.tyBits to >= p.tyBits x.ty then p.mkInt x.num to pos
  else p.mkOp .conv to pos 1 e 0 0

def toStr (p0 : Prog) (e : Nat) (pos : Nat) : IO (Prog × Nat) := do   -- C: elab.c 668-675
  let t := p0.tyStrip p0.exprs[e]!.ty
  if t == T.str then
    return (p0, e)
  if p0.tyIsInt t then
    let (p, c) := conv p0 e T.u64 pos
    let r ← rtcall p "Rt.natToString".toUTF8 "o".toUTF8 T.str pos 1 c 0 0
    return r
  if t == T.bool then
    let r ← rtcall p0 "Rt.boolToString".toUTF8 "o".toUTF8 T.str pos 1 e 0 0
    return r
  if t == T.chr then
    let r ← rtcall p0 "Rt.strSingleton".toUTF8 "o".toUTF8 T.str pos 1 e 0 0
    return r
  elabErr p0 pos ("no string conversion for type ".toUTF8 ++ p0.tyName t)

def strAppend (p : Prog) (a b : Nat) (pos : Nat) : IO (Prog × Nat) :=   -- C: elab.c 677-679
  rtcall p "Rt.baAppend".toUTF8 "ob".toUTF8 p.exprs[a]!.ty pos 2 a b 0

def isArithSym (o : Name) : Bool :=
  o == K.plus || o == K.minus || o == K.star || o == K.slash || o == K.percent || o == K.shl || o == K.shr ||
    o == K.band || o == K.bor || o == K.bxor

partial def isLiteralish (p : Prog) (n : Nat) : Bool :=   -- C: elab.c 681-691
  let x := p.nodes[n]!
  if x.kind == NK.num then true
  else if x.kind == NK.unop && x.name != K.bang then isLiteralish p x.a
  else if x.kind == NK.binop && isArithSym x.name then isLiteralish p x.a && isLiteralish p x.b
  else false

/-- The operation of a binary operator's symbol; `.nil` for `++`, `&&` and the rest. -/
def binopOp (o : Name) : Op :=   -- C: elab.c 708-723
  if o == K.plus then .add
  else if o == K.minus then .sub
  else if o == K.star then .mul
  else if o == K.slash then .div
  else if o == K.percent then .mod
  else if o == K.band then .and
  else if o == K.bor then .or
  else if o == K.bxor then .xor
  else if o == K.shl then .shl
  else if o == K.shr then .shr
  else if o == K.beq || o == K.eq then .eq
  else if o == K.bne || o == K.uNe then .ne
  else if o == K.lt then .lt
  else if o == K.le || o == K.uLe then .le
  else if o == K.gt then .gt
  else if o == K.ge || o == K.uGe then .ge
  else .nil

def mkCtor (p : Prog) (t : Nat) (tag : Nat) (args : Array Nat) (pos : Nat) : Prog × Nat :=   -- C: elab.c 938-945
  if !p.tyIsPtr t then p.mkInt tag.toUInt64 t pos
  else
    let x := mkE p .ctor t pos
    p.addExpr { x with num := tag.toUInt64, args := args }

def appendAll (a0 : Array Nat) (b : Array Nat) : Array Nat := Id.run do
  let mut a := a0
  for x in b do
    a := a.push x
  return a

def seq2 (p : Prog) (a b : Nat) (pos : Nat) : Prog × Nat :=   -- C: elab.c 1385-1395
  let xa := p.exprs[a]!
  let xb := p.exprs[b]!
  let la := if xa.kind == EK.seq then xa.args else #[a]
  let lb := if xb.kind == EK.seq then xb.args else #[b]
  let x := mkE p .seq xb.ty pos
  p.addExpr { x with args := appendAll la lb }

/-- The longest prefix of a dotted name (its components end at `ends`) that names something, seen from
the body in hand: the number of its components, and what it names. -/
def longestRef (p : Prog) (name : ByteArray) (ends : Array Nat) : Nat × Ref := Id.run do   -- C: elab.c 1334-1346
  let nc := ends.size
  let mut k := nc
  while k >= 1 do
    let pre := if k < nc then name.extract 0 ends[k - 1]! else name
    let r := resolveRef p pre p.cxDecl
    if r.kind != R.none then
      return (k, r)
    k := k - 1
  return (0, noRef)

-- ---------------------------------------------------------------- patterns (C: elab.c 760-879)
def Prog.addPat (p : Prog) (x : Pat) : Prog × Nat :=
  let id := p.pats.size
  (p.pushPat x, id)

/-- The first constructor of that name: its tag + 1, or 0. -/
def ctorIndex (cs : Array Ctor) (name : Name) : Nat := Id.run do
  for i in [0:cs.size] do
    if cs[i]!.name == name then
      return i + 1
  return 0

/-- The last field of that name: its index + 1, or 0. -/
def fieldIndex (fs : Array Field) (name : Name) : Nat := Id.run do
  let mut r := 0
  for i in [0:fs.size] do
    if fs[i]!.name == name then
      r := i + 1
  return r

/-- The first field of that name: its index + 1, or 0. -/
def firstField (fs : Array Field) (name : Name) : Nat := Id.run do
  for i in [0:fs.size] do
    if fs[i]!.name == name then
      return i + 1
  return 0

/-- The constructor of that name of a type: its tag + 1, or 0. -/
def findCtor (p0 : Prog) (t0 : Nat) (name : Name) : IO (Prog × Nat) := do   -- C: elab.c 787-798
  let t := p0.tyStrip t0
  let k := p0.tys[t]!.kind
  if k == TK.option then
    return (p0, if p0.is name "none".toUTF8 then 1 else if p0.is name "some".toUTF8 then 2 else 0)
  if k == TK.bool then
    return (p0, if p0.is name "false".toUTF8 then 1 else if p0.is name "true".toUTF8 then 2 else 0)
  if k == TK.prod then
    return (p0, if p0.is name "mk".toUTF8 then 1 else 0)
  if k == TK.struct_ || k == TK.ind || k == TK.enum then
    let d := p0.tys[t]!.decl
    let p ← resolveDecl p0 d
    return (p, ctorIndex p.decls[d]!.ctors name)
  return (p0, 0)

/-- An identifier in pattern position as a constructor of `t` (stripped): its tag + 1, or 0. -/
def patCtor (p0 : Prog) (name : Name) (t : Nat) : IO (Prog × Nat) := do   -- C: elab.c 801-814
  let s := p0.name name
  let dot := Bytes.rfind s 46
  let (p, short) := if dot != 0 then p0.intern (s.extract dot s.size) else (p0, name)
  let (p, tag) ← findCtor p t short
  if tag == 0 then
    return (p, 0)
  if dot == 0 then
    -- a bare name: it must resolve to this constructor in scope
    let k := p.tys[t]!.kind
    if k == TK.option || k == TK.bool then
      return (p, tag)
    let r := resolveRef p s p.cxDecl
    if r.kind == R.ctor && p.decls[r.id]!.ty == t && r.tag + 1 == tag then
      return (p, tag)
    return (p, 0)
  return (p, tag)

partial def patIrrefutable (p : Prog) (x : Nat) : Bool := Id.run do   -- C: elab.c 871-879
  let pt := p.pats[x]!
  if pt.kind == PK.int then
    return false
  if pt.kind == PK.ctor then
    if p.tyNctors pt.ty != 1 then
      return false
    for s in pt.sub do
      if !patIrrefutable p s then
        return false
  return true

mutual
partial def ctorPat (p0 : Prog) (t : Nat) (tag : Nat) (sub : Array Nat) (pos : Nat) : IO (Prog × Nat) := do   -- C: elab.c 770-785
  if !p0.tyIsPtr t then   -- an enum, Bool
    if sub.size != 0 then
      errorAt p0 pos "constructor takes no arguments".toUTF8
    return p0.addPat ⟨.int, 0, tag.toUInt64, t, Array.empty⟩
  let nf := p0.tyCtorNfields t tag
  if sub.size != nf then
    errorAt p0 pos (Bytes.dec (Bytes.dec "constructor pattern has ".toUTF8 sub.size ++ " arguments, expected ".toUTF8) nf)
  let mut p := p0
  let mut subs : Array Nat := Array.empty
  for i in [0:nf] do
    let (q, s) ← elabPat p sub[i]! (p.tyCtorField t tag i)
    p := q
    subs := subs.push s
  return p.addPat ⟨.ctor, 0, tag.toUInt64, t, subs⟩

partial def tuplePat (p0 : Prog) (items : Array Nat) (start : Nat) (t0 : Nat) (pos : Nat) : IO (Prog × Nat) := do   -- C: elab.c 816-826
  let t := p0.tyStrip t0
  if items.size - start == 1 then
    let r ← elabPat p0 items[start]! t
    return r
  if p0.tys[t]!.kind != TK.prod then
    errorAt p0 pos ("tuple pattern used with non-tuple type ".toUTF8 ++ p0.tyName t)
  let (p, a) ← elabPat p0 items[start]! p0.tys[t]!.a
  let (p, b) ← tuplePat p items (start + 1) p.tys[t]!.b pos
  return p.addPat ⟨.ctor, 0, 0, t, #[a, b]⟩

partial def elabPatIdent (p0 : Prog) (n : Nat) (t : Nat) : IO (Prog × Nat) := do   -- C: elab.c 831-840
  let x := p0.nodes[n]!
  if p0.is x.name "_".toUTF8 then
    return p0.addPat ⟨.wild, 0, 0, t, Array.empty⟩
  let (p, tag) ← patCtor p0 x.name t
  if tag != 0 then
    let r ← ctorPat p t (tag - 1) Array.empty n
    return r
  if Bytes.rfind (p.name x.name) 46 != 0 then
    errorAt p n ("unknown constructor '".toUTF8 ++ p.name x.name ++ "' for type ".toUTF8 ++ p.tyName t)
  let (p, v) := p.addVar x.name t false
  let p ← bindVar p v n
  return p.addPat ⟨.var, v, 0, t, Array.empty⟩

partial def elabPatDot (p0 : Prog) (n : Nat) (t : Nat) : IO (Prog × Nat) := do   -- C: elab.c 841-845
  let x := p0.nodes[n]!
  let (p, tag) ← findCtor p0 t x.name
  if tag == 0 then
    errorAt p n ("type ".toUTF8 ++ p.tyName t ++ " has no constructor '".toUTF8 ++ p.name x.name ++ "'".toUTF8)
  let r ← ctorPat p t (tag - 1) Array.empty n
  return r

partial def elabPatApp (p0 : Prog) (n : Nat) (t : Nat) : IO (Prog × Nat) := do   -- C: elab.c 846-852
  let x := p0.nodes[n]!
  let h := p0.nodes[x.a]!
  let (p, tag) ← if h.kind == NK.ident then patCtor p0 h.name t
    else if h.kind == NK.dotid then findCtor p0 t h.name else pure (p0, 0)
  if tag == 0 then
    errorAt p n ("unknown constructor in pattern for type ".toUTF8 ++ p.tyName t)
  let r ← ctorPat p t (tag - 1) x.list n
  return r

partial def elabPatLit (p : Prog) (n : Nat) (t : Nat) : IO (Prog × Nat) := do   -- C: elab.c 853-859
  if !p.tyIsInt t && t != T.chr then
    errorAt p n ("literal pattern used with type ".toUTF8 ++ p.tyName t)
  return p.addPat ⟨.int, 0, p.nodes[n]!.num, t, Array.empty⟩

partial def elabPatAnon (p0 : Prog) (n : Nat) (t : Nat) : IO (Prog × Nat) := do   -- C: elab.c 861-866
  let x := p0.nodes[n]!
  let k := p0.tys[t]!.kind
  if k == TK.prod then
    let r ← tuplePat p0 x.list 0 t n
    return r
  if k != TK.struct_ then
    errorAt p0 n ("anonymous constructor pattern needs a structure type, got ".toUTF8 ++ p0.tyName t)
  let p ← resolveDecl p0 p0.tys[t]!.decl
  let r ← ctorPat p t 0 x.list n
  return r

partial def elabPat (p : Prog) (n : Nat) (t0 : Nat) : IO (Prog × Nat) := do   -- C: elab.c 828-869
  let t := p.tyStrip t0
  match p.nodes[n]!.kind with
  | .ident => elabPatIdent p n t
  | .dotid => elabPatDot p n t
  | .app => elabPatApp p n t
  | .num | .chr => elabPatLit p n t
  | .tuple => tuplePat p p.nodes[n]!.list 0 t n
  | .anon => elabPatAnon p n t
  | _ => elabErr p n "unsupported pattern".toUTF8
end

-- ---------------------------------------------------------------- the core
mutual
partial def elabArg (p0 : Prog) (n : Nat) (want : Nat) : IO (Prog × Nat) := do   -- C: elab.c 947-952
  let (p, e) ← elabExpr p0 n want
  checkType p e want n
  if p.isIo p.exprs[e]!.ty then
    errorAt p n "an IO action cannot be passed as a value here; bind its result with ← first".toUTF8
  return (p, e)

partial def elabCtorApp (p0 : Prog) (t : Nat) (tag : Nat) (args : Array Nat) (pos : Nat) : IO (Prog × Nat) := do   -- C: elab.c 954-960
  let nf := p0.tyCtorNfields t tag
  if args.size != nf then
    errorAt p0 pos (Bytes.dec (Bytes.dec "constructor expects ".toUTF8 nf ++ " arguments, got ".toUTF8) args.size)
  let mut p := p0
  let mut ea : Array Nat := Array.empty
  for i in [0:nf] do
    let (q, e) ← elabArg p args[i]! (p.tyCtorField t tag i)
    p := q
    ea := ea.push e
  return mkCtor p t tag ea pos

partial def elabTuple (p0 : Prog) (items : Array Nat) (start : Nat) (expected : Nat) (pos : Nat) : IO (Prog × Nat) := do   -- C: elab.c 962-971
  if items.size - start == 1 then
    let r ← elabExpr p0 items[start]! expected
    return r
  let t := if expected != 0 then p0.tyStrip expected else 0
  if t != 0 && p0.tys[t]!.kind != TK.prod then
    errorAt p0 pos ("tuple used where ".toUTF8 ++ p0.tyName t ++ " is expected".toUTF8)
  let (p, a) ← elabArg p0 items[start]! (if t != 0 then p0.tys[t]!.a else 0)
  let (p, b) ← elabTuple p items (start + 1) (if t != 0 then p.tys[t]!.b else 0) pos
  if t != 0 then
    checkType p b p.tys[t]!.b pos
  let (p, pt) := p.tyProd (p.tyStrip p.exprs[a]!.ty) (p.tyStrip p.exprs[b]!.ty)
  return mkCtor p pt 0 #[a, b] pos

/-- A field default, in the context of the structure's declaration: its namespace, and (C: by
emptying the scope's count, not the scope) none of the caller's variables. -/
partial def elabInDecl (p0 : Prog) (expr : Nat) (want : Nat) (decl : Nat) : IO (Prog × Nat) := do   -- C: elab.c 975-984
  let save := p0.cxDecl
  let nscope := p0.nscope
  -- C fault: the scope array is shared, so a default that binds a variable overwrites the caller's entries
  let (p, e) ← elabArg { p0 with cxDecl := decl, nscope := 0 } expr want
  return ({ p with cxDecl := save, nscope := nscope }, e)

partial def elabStruct (p0 : Prog) (n : Nat) (expected : Nat) : IO (Prog × Nat) := do   -- C: elab.c 986-1025
  let x := p0.nodes[n]!
  let mut p := p0
  let mut t := if expected != 0 then p.tyStrip expected else 0
  let mut base := 0
  if x.a != 0 then
    let (q, b) ← elabExpr p x.a t
    p := q
    base := b
    t := p.tyStrip p.exprs[b]!.ty
  if t == 0 || p.tys[t]!.kind != TK.struct_ then
    errorAt p n ("structure instance needs a known structure type".toUTF8 ++
      (if t != 0 then ", got ".toUTF8 ++ p.tyName t else ByteArray.empty))
  let d := p.tys[t]!.decl
  p ← resolveDecl p d
  let c := p.decls[d]!.ctors[0]!
  let mut vals : Array Nat := Array.replicate c.fields.size 0
  for f in x.list do
    let fname := p.nodes[f]!.name
    let idx := fieldIndex c.fields fname - 1
    if fieldIndex c.fields fname == 0 then
      errorAt p f ("structure ".toUTF8 ++ p.name p.decls[d]!.name ++ " has no field '".toUTF8 ++ p.name fname ++ "'".toUTF8)
    if vals[idx]! != 0 then
      errorAt p f ("field '".toUTF8 ++ p.name fname ++ "' given twice".toUTF8)
    let (q, v) ← elabArg p p.nodes[f]!.a c.fields[idx]!.ty
    p := q
    vals := vals.set! idx v
  if base != 0 then
    let mut args : Array Nat := Array.empty
    let mut fields : Array Nat := Array.empty
    for k in [0:vals.size] do
      if vals[k]! != 0 then
        fields := fields.push k
        args := args.push vals[k]!
    let e := mkE p .update t n
    return p.addExpr { e with a := base, args := args, fields := fields }
  for k in [0:vals.size] do
    if vals[k]! == 0 then
      if c.fields[k]!.dflt == 0 then
        errorAt p n ("missing field '".toUTF8 ++ p.name c.fields[k]!.name ++ "' of structure ".toUTF8 ++ p.name p.decls[d]!.name)
      let (q, v) ← elabInDecl p c.fields[k]!.dflt c.fields[k]!.ty p.decls[d]!.node
      p := q
      vals := vals.set! k v
  return mkCtor p t 0 vals n

partial def callFunc (p0 : Prog) (f : Nat) (first : Nat) (args : Array Nat) (pos : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1028-1055
  let mut p := p0
  p ← resolveSig p f
  let fr := p.funcs[f]!
  let total := args.size + (if first != 0 then 1 else 0)
  if total != fr.ptypes.size then
    errorAt p pos (Bytes.dec (Bytes.dec ("'".toUTF8 ++ p.name fr.name ++ "' expects ".toUTF8) fr.ptypes.size ++
      " arguments, got ".toUTF8) total ++ " (partial application is not supported)".toUTF8)
  let mut ea : Array Nat := Array.empty
  if first != 0 then
    checkType p first fr.ptypes[0]! pos
    ea := ea.push first
  for i in [0:args.size] do
    let (q, e) ← elabArg p args[i]! fr.ptypes[ea.size]!
    p := q
    ea := ea.push e
  if fr.intrin != 0 then
    let x := mkE p .op fr.ret pos
    return p.addExpr { x with op := .intrin, num2 := fr.intrin.toUInt64, args := ea }
  p ← queue p f
  let x := mkE p .call fr.ret pos
  return p.addExpr { x with fn := f, args := ea }

partial def arrayStatic (p0 : Prog) (which : ByteArray) (args : Array Nat) (expected : Nat) (pos : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1059-1076
  let t := if expected != 0 then p0.tyStrip expected else 0
  if which == "replicate".toUTF8 && t == T.bytes then   -- Vector.replicate n 0 as bytes
    if args.size != 2 || p0.nodes[args[1]!]!.kind != NK.num || p0.nodes[args[1]!]!.num != 0 then
      errorAt p0 pos "a Vector of bytes can only be made of zeros here".toUTF8
    let r ← applyBuiltin p0 (lookupBuiltin "Fast.zeroed".toUTF8) 0 #[args[0]!, args[0]!] t pos
    return r
  if which == "replicate".toUTF8 then
    if args.size != 2 then
      errorAt p0 pos "Array.replicate expects 2 arguments".toUTF8
    let (p, n) ← elabArg p0 args[0]! T.nat
    let (p, v) ← elabArg p args[1]! (if t != 0 && p.tys[t]!.kind == TK.array then p.tys[t]!.elem else 0)
    let (p, ta) := p.tyArray (p.tyStrip p.exprs[v]!.ty)
    return p.mkOp .arrReplicate ta pos 2 n v 0
  if t == 0 || p0.tys[t]!.kind != TK.array then
    errorAt p0 pos "cannot infer the element type of this empty array; add a type annotation".toUTF8
  let (p, cap) ← if which == "cap".toUTF8 then (if args.size == 1 then elabArg p0 args[0]! T.nat else pure (p0, 0))
    else pure (p0.mkInt 0 T.nat pos)
  if cap == 0 || (which == "empty".toUTF8 && args.size != 0) then
    errorAt p pos "wrong number of arguments".toUTF8
  return p.mkOp .arrEmpty t pos 1 cap 0 0

/-- The one argument of a special builtin. -/
partial def specialOne (p : Prog) (b : Builtin) (first : Nat) (args : Array Nat) (want : Nat) (pos : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1083-1087
  if args.size + (if first != 0 then 1 else 0) != 1 then
    errorAt p pos ("'".toUTF8 ++ b.name ++ "' expects 1 argument".toUTF8)
  if first != 0 then
    return (p, first)
  let r ← elabExpr p args[0]! want
  return r

partial def specialMinMax (p0 : Prog) (b : Builtin) (first : Nat) (args : Array Nat) (expected : Nat) (pos : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1140-1153
  if args.size != 2 || first != 0 then
    errorAt p0 pos ("'".toUTF8 ++ b.name ++ "' expects 2 arguments".toUTF8)
  let (p, x) ← elabExpr p0 args[0]! expected
  let (p, y) ← elabExpr p args[1]! p.exprs[x]!.ty
  checkType p y p.exprs[x]!.ty pos
  if !p.tyIsInt p.exprs[x]!.ty then
    errorAt p pos "min/max need integer arguments".toUTF8
  -- bind both to temporaries so each is evaluated once
  let (p, vx) := p.addVar 0 p.exprs[x]!.ty false
  let (p, vy) := p.addVar 0 p.exprs[y]!.ty false
  let (p, lx) := p.mkLocal vx pos
  let (p, ly) := p.mkLocal vy pos
  let (p, c) := p.mkOp .le T.bool pos 2 lx ly 0
  let isMin := b.arg == SP.min
  let (p, s1) := p.mkLocal (if isMin then vx else vy) pos
  let (p, s2) := p.mkLocal (if isMin then vy else vx) pos
  let sel := mkE p .ite (p.tyStrip p.exprs[x]!.ty) pos
  let (p, s) := p.addExpr { sel with a := c, b := s1, c := s2 }
  let (p, inner) := p.mkLet vy y s pos
  return p.mkLet vx x inner pos

partial def specialPanic (p0 : Prog) (msg : Nat) (pos : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1117-1119, 1124-1126
  let (p, f) ← require p0 "Rt.panicMsg".toUTF8
  let x := mkE p .op T.never pos
  return p.addExpr { x with op := .panic, args := #[msg], fn := f }

partial def applySpecial (p0 : Prog) (b : Builtin) (first : Nat) (args : Array Nat) (expected : Nat) (pos : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1080-1165
  let total := args.size + (if first != 0 then 1 else 0)
  let sp := b.arg
  if sp == SP.true || sp == SP.false then
    if total != 0 then
      errorAt p0 pos "Bool constant applied to arguments".toUTF8
    return p0.mkInt (if sp == SP.true then 1 else 0) T.bool pos
  if sp == SP.unit then
    return p0.mkUnit pos
  if sp == SP.not then
    let (p, one) ← specialOne p0 b first args T.bool pos
    checkType p one T.bool pos
    return p.mkOp .lnot T.bool pos 1 one 0 0
  if sp == SP.decide then
    let r ← specialOne p0 b first args T.bool pos
    return r
  if sp == SP.pure && total == 0 then
    return p0.mkUnit pos
  if sp == SP.pure || sp == SP.idrun then
    let r ← specialOne p0 b first args expected pos
    return r
  if sp == SP.tostring then
    let (p, one) ← specialOne p0 b first args 0 pos
    let r ← toStr p one pos
    return r
  if sp == SP.print then
    let (p, one) ← specialOne p0 b first args 0 pos
    -- C order: the argument's conversion, then the IO view of Unit, then the runtime function
    let (p, s) ← toStr p one pos
    let (p, io) := p.tyIo T.unit
    let r ← rtcall p b.rt "b".toUTF8 io pos 1 s 0 0
    return r
  if sp == SP.panic then
    let (p, one) ← specialOne p0 b first args T.str pos
    checkType p one T.str pos
    let r ← specialPanic p one pos
    return r
  if sp == SP.unreachable then
    let (p, id) := p0.internStr "unreachable code reached".toUTF8
    let x := mkE p .str T.str pos
    let (p, msg) := p.addExpr { x with num := id.toUInt64 }
    let r ← specialPanic p msg pos
    return r
  if sp == SP.some then
    let t := if expected != 0 then p0.tyStrip expected else 0
    let (p, one) ← specialOne p0 b first args (if t != 0 && p0.tys[t]!.kind == TK.option then p0.tys[t]!.elem else 0) pos
    let (p, ot) := p.tyOption (p.tyStrip p.exprs[one]!.ty)
    return mkCtor p ot 1 #[one] pos
  if sp == SP.none then
    let t := if expected != 0 then p0.tyStrip expected else 0
    if t == 0 || p0.tys[t]!.kind != TK.option then
      errorAt p0 pos "cannot infer the type of 'none'; add a type annotation".toUTF8
    return mkCtor p0 t 0 Array.empty pos
  if sp == SP.min || sp == SP.max then
    let r ← specialMinMax p0 b first args expected pos
    return r
  if sp == SP.conv then
    let (p, one) ← specialOne p0 b first args b.convFrom pos
    checkType p one b.convFrom pos
    return conv p one b.convTo pos
  if sp == SP.arrayStatic then
    if first != 0 then
      errorAt p0 pos "unexpected receiver".toUTF8
    let r ← arrayStatic p0 b.rt args expected pos
    return r
  elabErr p0 pos ("internal: unhandled builtin '".toUTF8 ++ b.name ++ "'".toUTF8)

/-- A builtin with a signature: operands by their codes, then the operation or the runtime call. -/
partial def applySig (p0 : Prog) (b : Builtin) (first : Nat) (args : Array Nat) (pos : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1167-1208
  let total := args.size + (if first != 0 then 1 else 0)
  let s := b.sig
  let mut p := p0
  let mut ea : Array Nat := Array.empty
  let mut own := ByteArray.empty
  let mut i := 0
  while i < s.size && s[i]! != 62 do
    if s[i]! != 38 then
      if ea.size >= total then
        errorAt p pos ("'".toUTF8 ++ b.name ++ "': too few arguments".toUTF8)
      let (q, want) ← sigType p s[i]!
      p := q
      if ea.size == 0 && first != 0 then
        checkType p first want pos
        ea := ea.push first
      else
        let (q2, e) ← elabArg p args[ea.size - (if first != 0 then 1 else 0)]! want
        p := q2
        ea := ea.push e
      own := own.push (if Bytes.get0 s (i + 1) == 38 then 98 else 111)
    i := i + 1
  if ea.size != total then
    errorAt p pos (Bytes.dec (Bytes.dec ("'".toUTF8 ++ b.name ++ "' expects ".toUTF8) ea.size ++ " arguments, got ".toUTF8) total)
  let (q, ret0) ← sigType p (Bytes.get0 s (i + 1)).toUInt8
  p := q
  -- IO builtins: everything under IO.*
  let (q, ret) := if Bytes.starts b.name "IO.".toUTF8 then p.tyIo ret0 else (p, ret0)
  p := q
  if b.kind == B.cast then
    return p.mkOp .cast ret pos 1 ea[0]! 0 0
  let x := { mkE p .op ret pos with args := ea }
  if b.kind == B.op then
    let (q, e) := p.addExpr { x with op := opOfCode b.arg, num2 := b.arg2.toUInt64 }
    p := q
    if b.arg == Op.code .baSet && b.name == "ByteArray.set".toUTF8 then
      p := p.setKernel e 1
    if b.arg == Op.code .baLe then
      let (q2, _f) ← require p "Rt.baLe".toUTF8
      p := q2
    if b.arg == Op.code .baPutLe || b.arg == Op.code .vec then
      let (q2, _f) ← require p "Rt.baUnique".toUTF8
      p := q2
    return (p, e)
  let (q2, f) ← require p b.rt
  return q2.addExpr { x with op := .rtcall, fn := f, own := own }

partial def applyBuiltin (p : Prog) (b : Builtin) (first : Nat) (args : Array Nat) (expected : Nat) (pos : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1078-1209
  if b.kind == B.special then
    let r ← applySpecial p b first args expected pos
    return r
  let r ← applySig p b first args pos
  return r

partial def applyRef (p0 : Prog) (r : Ref) (name : ByteArray) (first : Nat) (args0 : Array Nat) (expected : Nat) (pos : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1211-1249
  -- proofs have no run-time content: `by ...` arguments go, and so does whatever is passed for a proof parameter
  let mut mask : UInt64 := if r.kind == R.func then p0.nodes[p0.funcs[r.id]!.node]!.num else 0
  if r.kind == R.builtin then   -- a builtin that takes the place of a Lean definition takes its proofs too
    let lf := mapGet p0.funcOf (p0.names.find r.bi.name)
    if lf != 0 && p0.funcs[lf]!.node != 0 then
      mask := p0.nodes[p0.funcs[lf]!.node]!.num
  let mut args : Array Nat := Array.empty
  for i in [0:args0.size] do
    let place := i + (if first != 0 then 1 else 0)
    if !(p0.nodes[args0[i]!]!.kind == NK.proof || (place < 64 && ((mask >>> place.toUInt64) &&& 1) == 1)) then
      args := args.push args0[i]!
  if r.kind == R.builtin && r.bi.name == "ByteArray.set".toUTF8 && args.size == (if first != 0 then 3 else 4) then
    args := args.pop   -- b.set i v h
  if r.kind == R.func then
    let x ← callFunc p0 r.id first args pos
    return x
  if r.kind == R.builtin then
    let (p, e) ← applyBuiltin p0 r.bi first args expected pos
    -- a store or a vector operation whose definition asks for a proof of its bounds: checked by Lean's kernel
    let x := p.exprs[e]!
    if mask != 0 && x.kind == EK.op && (x.op == Op.vec || x.op == Op.baPutLe) then
      return (p.setKernel e 1, e)
    return (p, e)
  if r.kind == R.ctor then
    if first != 0 then
      errorAt p0 pos "constructor used as a method".toUTF8
    let (p, t) ← declType p0 r.id
    let x ← elabCtorApp p t r.tag args pos
    return x
  if r.kind == R.global then
    if args.size != 0 || first != 0 then
      errorAt p0 pos ("'".toUTF8 ++ name ++ "' is a constant and cannot be applied".toUTF8)
    let p ← elabGlobal p0 r.id
    let g := p.globals[r.id]!
    if p.exprs[g.init]!.kind == EK.int then
      return p.mkInt p.exprs[g.init]!.num g.ty pos
    let x := mkE p .glob g.ty pos
    return p.addExpr { x with glob := r.id }
  elabErr p0 pos ("unknown identifier '".toUTF8 ++ name ++ "'".toUTF8)

partial def proj (p : Prog) (base : Nat) (idx : Nat) (pos : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1251-1256
  let x := mkE p .proj (p.tyCtorField p.exprs[base]!.ty 0 idx) pos
  return p.addExpr { x with a := base, num := idx.toUInt64 }

partial def arrayMethod (p0 : Prog) (recv : Nat) (t : Nat) (name : ByteArray) (args : Array Nat) (pos : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1275-1294
  let elem := p0.tys[t]!.elem
  let nargs := args.size
  if name == "size".toUTF8 && nargs == 0 then
    return p0.mkOp .arrSize T.nat pos 1 recv 0 0
  if name == "push".toUTF8 && nargs == 1 then
    let (p, v) ← elabArg p0 args[0]! elem
    return p.mkOp .arrPush t pos 2 recv v 0
  if name == "get!".toUTF8 && nargs == 1 then
    let (p, i) ← elabArg p0 args[0]! T.nat
    return p.mkOp .arrGet elem pos 2 recv i 0
  if (name == "set!".toUTF8 && nargs == 2) || (name == "set".toUTF8 && (nargs == 2 || nargs == 3)) then
    let (p, i) ← elabArg p0 args[0]! T.nat
    let (p, v) ← elabArg p args[1]! elem
    let (p, e) := p.mkOp .arrSet t pos 3 recv i v
    -- `set` carries a proof (given, or found by the official toolchain)
    return (if name == "set".toUTF8 then p.setKernel e 1 else p, e)
  if name == "pop".toUTF8 && nargs == 0 then
    return p0.mkOp .arrPop t pos 1 recv 0 0
  if name == "toArray".toUTF8 && nargs == 0 then   -- a Vector's array
    return (p0, recv)
  if name == "isEmpty".toUTF8 && nargs == 0 then
    let (p, sz) := p0.mkOp .arrSize T.nat pos 1 recv 0 0
    let (p, z) := p.mkInt 0 T.nat pos
    return p.mkOp .eq T.bool pos 2 sz z 0
  elabErr p0 pos (Bytes.dec ("unsupported Array method '".toUTF8 ++ name ++ "' (with ".toUTF8) nargs ++ " arguments)".toUTF8)

partial def applyMethod (p0 : Prog) (recv : Nat) (name : ByteArray) (args : Array Nat) (expected : Nat) (pos : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1258-1309
  let t := p0.tyStrip p0.exprs[recv]!.ty
  if p0.isIo p0.exprs[recv]!.ty then
    errorAt p0 pos "cannot use the result of an IO action directly; bind it with ← first".toUTF8
  let k := p0.tys[t]!.kind
  if k == TK.prod then
    let idx := if name == "1".toUTF8 || name == "fst".toUTF8 then 0 else if name == "2".toUTF8 || name == "snd".toUTF8 then 1 else 2
    if idx == 2 || args.size != 0 then
      errorAt p0 pos ("unknown tuple projection '.".toUTF8 ++ name ++ "'".toUTF8)
    let r ← proj p0 recv idx pos
    return r
  let mut p := p0
  if k == TK.struct_ then
    p ← resolveDecl p p.tys[t]!.decl
    let fs := p.decls[p.tys[t]!.decl]!.ctors[0]!.fields
    -- C takes the first field of that name
    let i := firstField fs (p.names.find name)
    if i != 0 then
      if args.size != 0 then
        errorAt p pos ("field '".toUTF8 ++ name ++ "' is not a function".toUTF8)
      let r ← proj p recv (i - 1) pos
      return r
  if k == TK.array then
    let r ← arrayMethod p recv t name args pos
    return r
  if k == TK.option then
    if (name == "isSome".toUTF8 || name == "isNone".toUTF8) && args.size == 0 then
      let (q, tag) := p.mkOp .tag T.nat pos 1 recv 0 0
      let (q, v) := q.mkInt (if name == "isSome".toUTF8 then 1 else 0) T.nat pos
      return q.mkOp .eq T.bool pos 2 tag v 0
    if name == "get!".toUTF8 && args.size == 0 then
      return p.mkOp .optGet p.tys[t]!.elem pos 1 recv 0 0
    errorAt p pos ("unsupported Option method '".toUTF8 ++ name ++ "'".toUTF8)
  let full := (typeNs p t).push 46 ++ name
  let f := mapGet p.funcOf (p.names.find full)
  let r : Ref := if f != 0 then ⟨R.func, f, 0, noBuiltin⟩ else ⟨R.builtin, 0, 0, lookupBuiltin full⟩
  if r.kind == R.builtin && r.bi.kind == 0 then
    errorAt p pos ("type ".toUTF8 ++ p.tyName t ++ " has no field or method '".toUTF8 ++ name ++ "'".toUTF8)
  let x ← applyRef p r full recv args expected pos
  return x

/-- A dotted identifier: a local and its fields, or the longest pre that names something, then
methods on it; `args` go to the last component. -/
partial def elabIdentApp (p0 : Prog) (id : Nat) (args : Array Nat) (expected : Nat) (pos : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1313-1358
  let name := p0.name p0.nodes[id]!.name
  -- split into components
  let mut comps : Array ByteArray := Array.empty
  let mut ends : Array Nat := Array.empty
  let mut s := 0
  for i in [0:name.size + 1] do
    if i == name.size || name[i]! == 46 then
      if comps.size == 32 then
        errorAt p0 id "identifier too long".toUTF8
      comps := comps.push (name.extract s i)
      ends := ends.push i
      s := i + 1
  let nc := comps.size
  let mut p := p0
  let mut e := 0
  let mut used := 0
  let v := findLocal p (p.names.find comps[0]!)
  if v != 0 then
    let (q, l) := p.mkLocal (v - 1) id
    p := q
    e := l
    used := 1
  else
    -- the longest prefix that names something (a search: nothing is numbered by resolving a name)
    let (k, r) := longestRef p name ends
    if r.kind == R.none then
      errorAt p id ("unknown identifier '".toUTF8 ++ name ++ "'".toUTF8)
    if k == nc then
      let x ← applyRef p r name 0 args expected pos
      return x
    let (q, x) ← applyRef p r (name.extract 0 ends[k - 1]!) 0 Array.empty 0 pos
    p := q
    e := x
    used := k
  if used == nc then
    if args.size != 0 then
      errorAt p pos ("'".toUTF8 ++ name ++ "' is not a function".toUTF8)
    return (p, e)
  for i in [used:nc] do
    let last := i == nc - 1
    let (q, x) ← applyMethod p e comps[i]! (if last then args else Array.empty) (if last then expected else 0) pos
    p := q
    e := x
  return (p, e)

partial def elabDotApp (p0 : Prog) (head : Nat) (args : Array Nat) (expected : Nat) (pos : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1367-1379
  let h := p0.nodes[head]!
  let t := if expected != 0 then p0.tyStrip expected else 0
  if t == 0 then
    errorAt p0 head ("cannot resolve '.".toUTF8 ++ p0.name h.name ++ "' without an expected type".toUTF8)
  let (p, tag) ← findCtor p0 t h.name
  if tag != 0 then
    let x ← elabCtorApp p t (tag - 1) args pos
    return x
  let full := (typeNs p t).push 46 ++ p.name h.name
  let nm := p.names.find full
  let b := lookupBuiltin full
  let r : Ref := if mapGet p.funcOf nm != 0 then ⟨R.func, mapGet p.funcOf nm, 0, noBuiltin⟩
    else if mapGet p.globalOf nm != 0 then ⟨R.global, mapGet p.globalOf nm, 0, noBuiltin⟩
    else if b.kind != 0 then ⟨R.builtin, 0, 0, b⟩ else noRef
  if r.kind == R.none then
    errorAt p head ("type ".toUTF8 ++ p.tyName t ++ " has no constructor or function '".toUTF8 ++ p.name h.name ++ "'".toUTF8)
  let x ← applyRef p r full 0 args expected pos
  return x

partial def elabApp (p0 : Prog) (head : Nat) (args : Array Nat) (expected : Nat) (pos : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1360-1382
  let h := p0.nodes[head]!
  if h.kind == NK.ident then
    let r ← elabIdentApp p0 head args expected pos
    return r
  if h.kind == NK.field then
    let (p, recv) ← elabExpr p0 h.a 0
    let r ← applyMethod p recv (p.name h.name) args expected pos
    return r
  if h.kind == NK.dotid then
    let r ← elabDotApp p0 head args expected pos
    return r
  elabErr p0 pos "this expression cannot be applied to arguments".toUTF8

partial def elabBinop (p0 : Prog) (n : Nat) (expected : Nat) : IO (Prog × Nat) := do   -- C: elab.c 693-758
  let x := p0.nodes[n]!
  let o := x.name
  if o == K.and || o == K.uAnd || o == K.or || o == K.uOr then
    let (p, a) ← elabExpr p0 x.a T.bool
    let (p, b) ← elabExpr p x.b T.bool
    checkType p a T.bool x.a
    checkType p b T.bool x.b
    let isAnd := o == K.and || o == K.uAnd
    let (p, k) := p.mkInt (if isAnd then 0 else 1) T.bool n
    let e := mkE p .ite T.bool n
    return p.addExpr { e with a := a, b := if isAnd then b else k, c := if isAnd then k else b }
  let op := binopOp o
  let cmp := op.isCmp
  let want := if !cmp && expected != 0 && (p0.tyIsInt expected || p0.tyStrip expected == T.str || p0.tyStrip expected == T.bytes)
    then p0.tyStrip expected else 0
  let mut p := p0
  let mut a := 0
  let mut b := 0
  if isLiteralish p x.a && want == 0 then
    let (q, eb) ← elabExpr p x.b 0
    let (q, ea) ← elabExpr q x.a q.exprs[eb]!.ty
    p := q
    a := ea
    b := eb
  else
    let (q, ea) ← elabExpr p x.a want
    let (q, eb) ← elabExpr q x.b q.exprs[ea]!.ty
    p := q
    a := ea
    b := eb
  let t := if p.eKind a == TK.never then p.tyStrip p.exprs[b]!.ty else p.tyStrip p.exprs[a]!.ty
  checkType p b t x.b
  if o == K.append then
    if t != T.str && t != T.bytes then
      errorAt p n ("'++' is only supported on String and ByteArray, not ".toUTF8 ++ p.tyName t)
    let r ← strAppend p a b n
    return r
  if op == Op.nil then
    errorAt p n ("unsupported operator '".toUTF8 ++ p.name o ++ "'".toUTF8)
  if cmp then
    let eq := op == Op.eq || op == Op.ne
    if eq && (t == T.str || t == T.bytes) then
      let (q, e) ← rtcall p "Rt.baEq".toUTF8 "bb".toUTF8 T.bool n 2 a b 0
      return if op == Op.eq then (q, e) else q.mkOp .lnot T.bool n 1 e 0 0
    let scalar := !p.tyIsPtr t && p.tys[t]!.kind != TK.never
    if !scalar || (!eq && !p.tyIsInt t && t != T.chr) then
      errorAt p n ("operator '".toUTF8 ++ p.name o ++ "' is not supported on type ".toUTF8 ++ p.tyName t)
    return p.mkOp op T.bool n 2 a b 0
  if !p.tyIsInt t then
    errorAt p n ("operator '".toUTF8 ++ p.name o ++ "' needs an integer type, got ".toUTF8 ++ p.tyName t)
  return p.mkOp op t n 2 a b 0

-- ---- match
/-- A match over scrutinees already elaborated; `stmt`: the arms are statements (C's stmt_body, with
`tail`), otherwise terms (term_body). -/
partial def elabMatchCore (p0 : Prog) (pos : Nat) (scruts : Array Nat) (arms : Array Nat) (expected : Nat) (stmt tail : Bool) : IO (Prog × Nat) := do   -- C: elab.c 884-920, 925-929
  let ns := scruts.size
  let mut p := p0
  -- bind scrutinees to hidden variables
  let mut hv : Array Nat := Array.empty
  let mut margs : Array Nat := Array.empty
  for i in [0:ns] do
    let (q, v) := p.addVar 0 p.exprs[scruts[i]!]!.ty false
    let (q, l) := q.mkLocal v pos
    p := q
    hv := hv.push v
    margs := margs.push l
  let mut result := if expected != 0 then p.tyStrip expected else 0
  let mut out : Array Arm := Array.empty
  for an in arms do
    let ar := p.nodes[an]!
    if ar.list.size != ns then
      errorAt p an (Bytes.dec (Bytes.dec "match arm has ".toUTF8 ar.list.size ++ " patterns but there are ".toUTF8) ns ++
        " scrutinees".toUTF8)
    let mark := p.nscope
    let mut pats : Array Nat := Array.empty
    for i in [0:ns] do
      let (q, pt) ← elabPat p ar.list[i]! p.exprs[scruts[i]!]!.ty
      p := q
      pats := pats.push pt
    if stmt || p.nodes[pos]!.flag == 2 then
      noMutShadow p mark an
    let (q, body) ← if stmt && p.nodes[ar.a]!.kind == NK.do_ then
        elabStmts p p.nodes[ar.a]!.list 0 result tail ar.a
      else elabExpr p ar.a result
    p := q
    if result == 0 && p.eKind body != TK.never then
      result := p.tyStrip p.exprs[body]!.ty
    checkType p body result ar.a
    out := out.push ⟨pats, body⟩
    p := { p with nscope := mark }
  let m := mkE p .mtch (if result != 0 then result else T.never) pos
  let (q, e0) := p.addExpr { m with args := margs, arms := out }
  p := q
  let mut e := e0
  let mut i := ns
  while i > 0 do
    i := i - 1
    let (q2, l) := p.mkLet hv[i]! scruts[i]! e pos
    p := q2
    e := l
  return (p, e)

partial def elabMatch (p0 : Prog) (n : Nat) (expected : Nat) (stmt tail : Bool) : IO (Prog × Nat) := do   -- C: elab.c 931-935
  let x := p0.nodes[n]!
  let mut p := p0
  let mut scruts : Array Nat := Array.empty
  for s in x.list do
    let (q, e) ← elabExpr p s 0
    p := q
    scruts := scruts.push e
  let r ← elabMatchCore p n scruts x.list2 expected stmt tail
  return r

-- ---- do blocks
partial def elabLetInit (p0 : Prog) (n : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1397-1406
  let x := p0.nodes[n]!
  let (p, want) ← if x.ty != 0 then resolveType p0 x.ty p0.cxDecl false else pure (p0, 0)
  let (p, init) ← elabExpr p x.b want
  checkType p init want x.b
  if p.isIo p.exprs[init]!.ty && (x.flag &&& 2) == 0 then
    errorAt p n "this is an IO action; use `let x ← ...` to run it and bind its result".toUTF8
  let never := p.eKind init == TK.never
  if never && want == 0 then
    errorAt p n "cannot infer the type of this binding".toUTF8
  if want != 0 && never then
    return (p.setExpr init { p.exprs[init]! with ty := want }, init)
  return (p, init)

/-- A `let` with a destructuring pattern: its body (`termBody`, or the rest of the block) is
elaborated while the pattern's variables are bound. -/
partial def elabLetPat (p0 : Prog) (n : Nat) (init : Nat) (rest : Array Nat) (start : Nat) (expected : Nat) (tail : Bool) (termBody : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1409-1427
  let mark := p0.nscope
  let (p, pt) ← elabPat p0 p0.nodes[n]!.a p0.exprs[init]!.ty
  if !patIrrefutable p pt then
    errorAt p n "this pattern can fail; use match instead".toUTF8
  if termBody == 0 then
    noMutShadow p mark n
  let (p, body) ← if termBody != 0 then elabExpr p termBody expected else elabStmts p rest start expected tail n
  let p := { p with nscope := mark }
  let (p, hv) := p.addVar 0 p.exprs[init]!.ty false
  let (p, l) := p.mkLocal hv n
  let m := mkE p .mtch p.exprs[body]!.ty n
  let (p, e) := p.addExpr { m with args := #[l], arms := #[⟨#[pt], body⟩] }
  return p.mkLet hv init e n

partial def elabForRange (p0 : Prog) (n : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1434-1452
  let x := p0.nodes[n]!
  let it := p0.nodes[x.a]!
  let (p, lo) ← if it.a != 0 then elabArg p0 it.a T.nat else pure (p0.mkInt 0 T.nat n)
  let (p, hi) ← elabArg p it.b T.nat
  let (p, step) ← if it.c != 0 then elabArg p it.c T.nat else pure (p.mkInt 1 T.nat n)
  let (p, vhi) := p.addVar 0 T.nat false
  let (p, vi) := p.addVar 0 T.nat true
  let hasStep := p.exprs[step]!.kind != EK.int
  let (p, vstep) := if hasStep then p.addVar 0 T.nat false else (p, 0)
  let (p, v) := p.addVar x.name T.nat false
  let p ← bindVar p v n
  noMutShadow p (p.nscope - 1) n
  let bd := p.nodes[x.b]!
  let (p, body) ← elabStmts p bd.list 0 T.unit false x.b
  let (p, l1) := p.mkLocal vi n
  let (p, l2) := p.mkLocal vhi n
  let (p, cond) := p.mkOp .lt T.bool n 2 l1 l2 0
  let (p, l3) := p.mkLocal vi n
  let (p, lb) := p.mkLet v l3 body n
  let (p, l4) := p.mkLocal vi n
  let (p, l5) := if hasStep then p.mkLocal vstep n else (p, step)
  let (p, add) := p.mkOp .add T.nat n 2 l4 l5 0
  let inc := mkE p .assign T.unit n
  let (p, ic) := p.addExpr { inc with var := vi, a := add }
  let lp := mkE p .loop T.unit n
  let (p, loop) := p.addExpr { lp with a := cond, b := lb, c := ic }
  let (p, r) := p.mkLet vi lo loop n
  let (p, r) := if hasStep then p.mkLet vstep step r n else (p, r)
  return p.mkLet vhi hi r n

partial def elabForIn (p0 : Prog) (n : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1454-1474
  let x := p0.nodes[n]!
  let (p, coll) ← elabExpr p0 x.a 0
  let ct := p.tyStrip p.exprs[coll]!.ty
  let bytes := ct == T.bytes
  if p.tys[ct]!.kind != TK.array && !bytes then
    errorAt p x.a ("cannot iterate over ".toUTF8 ++ p.tyName ct ++ " (supported: ranges, Array, ByteArray)".toUTF8)
  let et := if bytes then T.u8 else p.tys[ct]!.elem
  let (p, vc) := p.addVar 0 ct false
  let (p, vi) := p.addVar 0 T.nat true
  let (p, vn) := p.addVar 0 T.nat false
  let (p, v) := p.addVar x.name et false
  let p ← bindVar p v n
  noMutShadow p (p.nscope - 1) n
  let bd := p.nodes[x.b]!
  let (p, body) ← elabStmts p bd.list 0 T.unit false x.b
  let (p, l1) := p.mkLocal vi n
  let (p, l2) := p.mkLocal vn n
  let (p, cond) := p.mkOp .lt T.bool n 2 l1 l2 0
  -- (in range by construction: the index runs below the size of an array nothing changes, as in Lean's own Array.forIn)
  let (p, l3) := p.mkLocal vc n
  let (p, l4) := p.mkLocal vi n
  let (p, get) := p.mkOp (if bytes then .baGet else .arrGet) et n 2 l3 l4 0
  let p := p.setKernel get 1
  let (p, lb) := p.mkLet v get body n
  let (p, l5) := p.mkLocal vi n
  let (p, one) := p.mkInt 1 T.nat n
  let (p, add) := p.mkOp .add T.nat n 2 l5 one 0
  let inc := mkE p .assign T.unit n
  let (p, ic) := p.addExpr { inc with var := vi, a := add }
  let lp := mkE p .loop T.unit n
  let (p, loop) := p.addExpr { lp with a := cond, b := lb, c := ic }
  let (p, l6) := p.mkLocal vc n
  let (p, size) := p.mkOp (if bytes then .baSize else .arrSize) T.nat n 1 l6 0 0
  let (p, z) := p.mkInt 0 T.nat n
  let (p, r) := p.mkLet vi z loop n
  let (p, r) := p.mkLet vn size r n
  return p.mkLet vc coll r n

partial def elabFor (p0 : Prog) (n : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1429-1479
  let mark := p0.nscope
  let depth := p0.loopDepth
  let p := { p0 with loopDepth := depth + 1 }
  let (p, r) ← if p.nodes[p.nodes[n]!.a]!.kind == NK.range then elabForRange p n else elabForIn p n
  return ({ p with loopDepth := p.loopDepth - 1, nscope := mark }, r)

partial def elabBlockSeq (p0 : Prog) (n : Nat) (expected : Nat) (tail : Bool) : IO (Prog × Nat) := do   -- C: elab.c 1481-1486
  let mark := p0.nscope
  let x := p0.nodes[n]!
  let (p, e) ← if x.kind == NK.do_ then elabStmts p0 x.list 0 expected tail n else elabExpr p0 n expected
  return ({ p with nscope := mark }, e)

partial def elabAssign (p0 : Prog) (n : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1491-1502
  let x := p0.nodes[n]!
  let v1 := findLocal p0 x.name
  if v1 == 0 then
    errorAt p0 n ("unknown variable '".toUTF8 ++ p0.name x.name ++ "'".toUTF8)
  let v := v1 - 1
  if !p0.vars[v]!.isMut then
    errorAt p0 n ("'".toUTF8 ++ p0.name x.name ++ "' is not mutable; declare it with `let mut`".toUTF8)
  let (p, rhs) ← elabExpr p0 x.a p0.vars[v]!.ty
  checkType p rhs p.vars[v]!.ty x.a
  if p.isIo p.exprs[rhs]!.ty && (x.flag &&& 2) == 0 then
    errorAt p n ("this is an IO action; use `".toUTF8 ++ p.name x.name ++ " ← ...`".toUTF8)
  let e := mkE p .assign T.unit n
  return p.addExpr { e with var := v, a := rhs }

partial def elabWhile (p0 : Prog) (n : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1504-1515
  let x := p0.nodes[n]!
  let (p, cond) ← if x.a != 0 then elabExpr p0 x.a T.bool else pure (p0, 0)
  if x.a != 0 then
    checkType p cond T.bool x.a
  let depth := p.loopDepth
  let (p, body) ← elabBlockSeq { p with loopDepth := depth + 1 } x.b T.unit false
  let p := { p with loopDepth := p.loopDepth - 1 }
  let lp := mkE p .loop T.unit n
  return p.addExpr { lp with a := cond, b := body }

partial def elabUnless (p0 : Prog) (n : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1516-1523
  let x := p0.nodes[n]!
  let (p, cond) ← elabExpr p0 x.a T.bool
  checkType p cond T.bool x.a
  let (p, u) := p.mkUnit n
  let (p, c) ← elabBlockSeq p x.b T.unit false
  let e := mkE p .ite T.unit n
  return p.addExpr { e with a := cond, b := u, c := c }

partial def elabIfStmt (p0 : Prog) (n : Nat) (expected : Nat) (tail : Bool) : IO (Prog × Nat) := do   -- C: elab.c 1524-1545
  let x := p0.nodes[n]!
  let (p, cond) ← elabExpr p0 x.a T.bool
  checkType p cond T.bool x.a
  let tl := tail && x.c != 0
  let mut want := if tl then expected else T.unit
  let (p, b) ← elabBlockSeq p x.b want tl
  if want == 0 && p.eKind b != TK.never then
    want := p.tyStrip p.exprs[b]!.ty
  let (p, c) ← if x.c != 0 then elabBlockSeq p x.c want tail else pure (p.mkUnit n)
  if want == 0 && p.eKind c != TK.never then
    want := p.tyStrip p.exprs[c]!.ty
  let bn := p.eKind b == TK.never
  let cn := p.eKind c == TK.never
  let mut ty := T.unit
  if x.c == 0 then
    -- `if c then return x` falls through to the following statements
    if !bn then
      checkType p b T.unit x.b
  else
    ty := if bn && cn then T.never else if want != 0 then want else T.unit
    if !bn then
      checkType p b ty x.b
    if !cn then
      checkType p c ty x.c
  let e := mkE p .ite ty n
  return p.addExpr { e with a := cond, b := b, c := c }

partial def elabReturn (p0 : Prog) (n : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1553-1562
  let blk := p0.block
  if blk == 0 then
    errorAt p0 n "'return' outside of a do block".toUTF8
  if p0.action != 0 then
    errorAt p0 n "leanc does not support 'return' inside a nested action `(← ...)`".toUTF8
  let x := p0.nodes[n]!
  let (p, a) ← if x.a != 0 then elabExpr p0 x.a p0.exprs[blk]!.ty else pure (p0.mkUnit n)
  let bx := p.exprs[blk]!
  let p := if bx.ty == 0 && p.eKind a != TK.never then p.setExpr blk { bx with ty := p.tyStrip p.exprs[a]!.ty } else p
  checkType p a p.exprs[blk]!.ty n
  let e := mkE p .ret T.never n
  return p.addExpr { e with block := blk, a := a }

partial def elabBreak (p : Prog) (n : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1563-1567
  let brk := p.nodes[n]!.kind == NK.brk
  if p.loopDepth == 0 then
    errorAt p n ("'".toUTF8 ++ (if brk then "break".toUTF8 else "continue".toUTF8) ++ "' outside of a loop".toUTF8)
  if p.loopDepth < p.action then   -- a loop outside the action
    errorAt p n ("leanc does not support '".toUTF8 ++ (if brk then "break".toUTF8 else "continue".toUTF8) ++
      "' inside a nested action `(← ...)`".toUTF8)
  return p.addExpr (mkE p (if brk then .brk else .cont) T.never n)

/-- One statement that is not a `let` (those scope over the rest of the block). -/
partial def elabStmt (p : Prog) (n : Nat) (expected : Nat) (tail : Bool) : IO (Prog × Nat) := do   -- C: elab.c 1489-1571
  let x := p.nodes[n]!
  match x.kind with
  | .assign => elabAssign p n
  | .for_ => elabFor p n
  | .while_ | .repeat_ => elabWhile p n
  | .unless_ => elabUnless p n
  | .ite => if x.flag == 1 then elabIfStmt p n expected tail else elabExpr p n (if tail then expected else T.unit)
  | .mtch => elabMatch p n (if tail then expected else T.unit) (x.flag == 1) tail
  | .ret => elabReturn p n
  | .brk | .cont => elabBreak p n
  | .do_ => elabBlockSeq p n expected tail
  | _ => elabExpr p n (if tail then expected else T.unit)

/-- A `let` statement: the rest of the block is its body. -/
partial def elabStmtsLet (p0 : Prog) (list : Array Nat) (start : Nat) (expected : Nat) (tail : Bool) : IO (Prog × Nat) := do   -- C: elab.c 1577-1586
  let s := list[start]!
  let x := p0.nodes[s]!
  let (p, init) ← elabLetInit p0 s
  if x.a != 0 then
    let r ← elabLetPat p s init list (start + 1) expected tail 0
    return r
  let mark := p.nscope
  let (p, v) := p.addVar x.name p.exprs[init]!.ty ((x.flag &&& 1) != 0)
  let p ← if p.is x.name "_".toUTF8 then pure p else bindVar p v s
  noMutShadow p mark s
  let (p, body) ← elabStmts p list (start + 1) expected tail s
  let p := { p with nscope := mark }
  return p.mkLet v init body s

partial def elabStmts (p0 : Prog) (list : Array Nat) (start : Nat) (expected : Nat) (tail : Bool) (pos : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1573-1597
  if start >= list.size then
    return p0.mkUnit pos
  let s := list[start]!
  let last := start + 1 == list.size
  if p0.nodes[s]!.kind == NK.let_ && p0.nodes[s]!.c == 0 then
    let r ← elabStmtsLet p0 list start expected tail
    return r
  let (p, e) ← elabStmt p0 s expected (tail && last)
  if last then
    if !tail && p.eKind e != TK.never then
      checkType p e T.unit s
    return (p, e)
  let t := p.tyStrip p.exprs[e]!.ty
  if p.tys[t]!.kind != TK.unit && p.tys[t]!.kind != TK.never then
    errorAt p s ("this statement produces a ".toUTF8 ++ p.tyName t ++ " that is discarded; bind it with `let _ ← ...`".toUTF8)
  let (p, rest) ← elabStmts p list (start + 1) expected tail s
  return seq2 p e rest s

/-- A term-level `do`: the one maker of a block, the target of its `return`s. -/
partial def elabDo (p0 : Prog) (n : Nat) (expected : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1599-1613
  let bt := if expected != 0 then p0.tyStrip expected else 0
  let (p, blk) := p0.addExpr (mkE p0 .block bt n)
  let saveBlock := p.block
  let saveDepth := p.loopDepth
  let saveVars := p.doVars
  let mark := p.nscope
  let list := p.nodes[n]!.list
  let (p, a) ← elabStmts { p with block := blk, loopDepth := 0, doVars := p.vars.size, action := 0 } list 0 bt true n
  let mut ty := p.exprs[blk]!.ty
  if ty == 0 then
    ty := p.tyStrip p.exprs[a]!.ty
  if p.eKind a != TK.never && p.kindOf ty != TK.unit then
    checkType p a ty n
  if p.tys[ty]!.kind == TK.never then
    ty := T.unit
  let p := p.setExpr blk { p.exprs[blk]! with ty := ty, a := a }
  return ({ p with block := saveBlock, loopDepth := saveDepth, doVars := saveVars, action := p0.action, nscope := mark }, blk)

-- ---- expressions
partial def elabNum (p : Prog) (n : Nat) (expected : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1617-1621
  let t := if expected != 0 && (p.tyIsInt expected || p.tyStrip expected == T.chr) then p.tyStrip expected else T.nat
  return p.mkInt p.nodes[n]!.num (if t == T.chr then T.nat else t) n

partial def elabStr (p0 : Prog) (n : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1623-1627
  let (p, id) := p0.internStr p0.nodes[n]!.str
  let e := mkE p .str T.str n
  return p.addExpr { e with num := id.toUInt64 }

partial def elabInterp (p0 : Prog) (n : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1628-1639
  let mut p := p0
  let mut acc := 0
  for part in p0.nodes[n]!.list do
    let (q, e) ← elabExpr p part 0
    let (q, s) ← toStr q e part
    let (q, a) ← if acc != 0 then strAppend q acc s n else pure (q, s)
    p := q
    acc := a
  if acc == 0 then
    let (q, id) := p.internStr ByteArray.empty
    let e := mkE q .str T.str n
    return q.addExpr { e with num := id.toUInt64 }
  return (p, acc)

partial def elabIndex (p0 : Prog) (n : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1644-1656
  let x := p0.nodes[n]!
  let (p, a) ← elabExpr p0 x.a 0
  let t := p.tyStrip p.exprs[a]!.ty
  let (p, i0) ← elabExpr p x.b T.nat
  if !p.tyIsInt p.exprs[i0]!.ty then
    errorAt p x.b ("index must be a Nat or USize, got ".toUTF8 ++ p.tyName p.exprs[i0]!.ty)
  let (p, i) := conv p i0 T.nat n
  if p.tys[t]!.kind != TK.array && t != T.bytes then
    errorAt p n ("cannot index into ".toUTF8 ++ p.tyName t)
  let (p, e) := if p.tys[t]!.kind == TK.array then p.mkOp .arrGet p.tys[t]!.elem n 2 a i 0 else p.mkOp .baGet T.u8 n 2 a i 0
  -- a[i] and a[i]'h: the source proves the index in range
  return (if x.flag == 107 then p.setKernel e 1 else p, e)

partial def elabUnop (p0 : Prog) (n : Nat) (expected : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1658-1673
  let x := p0.nodes[n]!
  if x.name == K.bang then
    let (p, a) ← elabExpr p0 x.a T.bool
    checkType p a T.bool x.a
    return p.mkOp .lnot T.bool n 1 a 0 0
  let (p, a) ← elabExpr p0 x.a (if expected != 0 && p0.tyIsInt expected then p0.tyStrip expected else 0)
  let t := p.tyStrip p.exprs[a]!.ty
  if !p.tyIsInt t then
    errorAt p n ("operator '".toUTF8 ++ p.name x.name ++ "' needs an integer type".toUTF8)
  if x.name == K.bnot then
    if t == T.nat then
      errorAt p n "'~~~' is not defined on Nat".toUTF8
    return p.mkOp .not t n 1 a 0 0
  if t == T.nat then
    errorAt p n "unary minus is not defined on Nat".toUTF8
  let (p, z) := p.mkInt 0 t n
  return p.mkOp .sub t n 2 z a 0

partial def elabIf (p0 : Prog) (n : Nat) (expected : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1674-1691
  let x := p0.nodes[n]!
  if x.flag == 1 then
    let r ← elabStmt p0 n expected true
    return r
  let (p, a) ← elabExpr p0 x.a T.bool
  checkType p a T.bool x.a
  let e := mkE p .ite 0 n
  if expected == 0 && isLiteralish p x.b then
    let (p, c) ← elabExpr p x.c 0
    let (p, b) ← elabExpr p x.b p.exprs[c]!.ty
    return p.addExpr { e with ty := p.exprs[c]!.ty, a := a, b := b, c := c }
  let (p, b) ← elabExpr p x.b expected
  let bn := p.eKind b == TK.never
  let (p, c) ← elabExpr p x.c (if bn then expected else p.exprs[b]!.ty)
  if !bn then
    checkType p c p.exprs[b]!.ty x.c
  return p.addExpr { e with ty := if bn then p.exprs[c]!.ty else p.exprs[b]!.ty, a := a, b := b, c := c }

partial def elabMatchExpr (p : Prog) (n : Nat) (expected : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1692-1698
  let stmt := p.nodes[n]!.flag == 1
  let r ← elabMatch p n expected stmt stmt
  return r

partial def elabLet (p0 : Prog) (n : Nat) (expected : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1699-1709
  let x := p0.nodes[n]!
  let (p, init) ← elabLetInit p0 n
  if x.c == 0 then
    errorAt p n "'let' without a body is only allowed inside a do block".toUTF8
  if x.a != 0 then
    let r ← elabLetPat p n init Array.empty 0 expected false x.c
    return r
  let mark := p.nscope
  let (p, v) := p.addVar x.name p.exprs[init]!.ty false
  let p ← if p.is x.name "_".toUTF8 then pure p else bindVar p v n
  let (p, body) ← elabExpr p x.c expected
  let p := { p with nscope := mark }
  return p.mkLet v init body n

partial def elabAnon (p0 : Prog) (n : Nat) (expected : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1712-1720
  let x := p0.nodes[n]!
  let t := if expected != 0 then p0.tyStrip expected else 0
  if t == 0 then
    errorAt p0 n "anonymous constructor ⟨...⟩ needs a known expected type".toUTF8
  let k := p0.tys[t]!.kind
  if k == TK.prod then
    let r ← elabTuple p0 x.list 0 t n
    return r
  if k == TK.array && x.list.size == 2 then   -- ⟨array, proof of its length⟩: a Vector
    let r ← elabExpr p0 x.list[0]! t
    return r
  if k != TK.struct_ then
    errorAt p0 n ("anonymous constructor used where ".toUTF8 ++ p0.tyName t ++ " is expected".toUTF8)
  let p ← resolveDecl p0 p0.tys[t]!.decl
  let r ← elabCtorApp p t 0 x.list n
  return r

partial def elabArrLit (p0 : Prog) (n : Nat) (expected : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1722-1735
  let t := if expected != 0 then p0.tyStrip expected else 0
  let mut et := if t != 0 && p0.tys[t]!.kind == TK.array then p0.tys[t]!.elem else 0
  let mut p := p0
  let mut args : Array Nat := Array.empty
  for item in p0.nodes[n]!.list do
    let (q, e) ← elabArg p item et
    p := q
    args := args.push e
    if et == 0 then
      et := p.tyStrip p.exprs[e]!.ty
  if et == 0 then
    errorAt p n "cannot infer the element type of #[]; add a type annotation".toUTF8
  let (q, ta) := p.tyArray et
  let e := mkE q .arrLit ta n
  return q.addExpr { e with args := args }

partial def elabAscribe (p0 : Prog) (n : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1736-1741
  let x := p0.nodes[n]!
  let (p, t) ← resolveType p0 x.ty p0.cxDecl true
  let (p, e) ← elabExpr p x.a t
  checkType p e t n
  return (p, e)

partial def elabNested (p0 : Prog) (n : Nat) (expected : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1742-1748
  let (p, e) ← elabExpr { p0 with action := p0.loopDepth + 1 } p0.nodes[n]!.a expected
  let p := { p with action := p0.action }
  if !p.isIo p.exprs[e]!.ty then
    return (p, e)
  -- running the action here yields its plain result
  let (p, v) := p.addVar 0 p.exprs[e]!.ty false
  let (p, l) := p.mkLocal v n
  return p.mkLet v e l n

partial def elabStmtExpr (p : Prog) (n : Nat) (expected : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1750-1753
  if p.block == 0 then
    errorAt p n "statement outside of a do block".toUTF8
  let r ← elabStmt p n expected false
  return r

partial def elabExpr (p : Prog) (n : Nat) (expected : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1615-1756
  let x := p.nodes[n]!
  match x.kind with
  | .num => elabNum p n expected
  | .chr => return p.mkInt x.num T.chr n
  | .str => elabStr p n
  | .interp => elabInterp p n
  | .unit => return p.mkUnit n
  | .proof => elabErr p n "a proof where a value is expected".toUTF8
  | .ident | .field | .dotid => elabApp p n Array.empty expected n
  | .app => elabApp p x.a x.list expected n
  | .index => elabIndex p n
  | .binop => elabBinop p n expected
  | .unop => elabUnop p n expected
  | .ite => elabIf p n expected
  | .mtch => elabMatchExpr p n expected
  | .let_ => elabLet p n expected
  | .do_ => if x.flag == 1 then elabBlockSeq p n expected true else elabDo p n expected
  | .struct_ => elabStruct p n expected
  | .anon => elabAnon p n expected
  | .tuple => elabTuple p x.list 0 expected n
  | .arrLit => elabArrLit p n expected
  | .ascribe => elabAscribe p n
  | .nested => elabNested p n expected
  | .range => elabErr p n "ranges can only be used in `for x in [a:b]`".toUTF8
  | .assign | .for_ | .while_ | .repeat_ | .unless_ | .ret | .brk | .cont => elabStmtExpr p n expected
  | _ => elabErr p n "unsupported expression".toUTF8

/-- A constant's initialiser, once, at its first reference (inside the body that refers to it). -/
partial def elabGlobal (p0 : Prog) (g : Nat) : IO Prog := do   -- C: elab.c 1782-1811
  let g0 := p0.globals[g]!
  if g0.compiled then
    if g0.ty == 0 then
      errorAt p0 g0.node ("constant '".toUTF8 ++ p0.name g0.name ++ "' is defined in terms of itself".toUTF8)
    return p0
  let p := p0.setGlobal g { g0 with compiled := true }
  let (p, c) := p.enterCx g0.node
  let d := p.nodes[g0.node]!
  if d.ty == 0 then
    errorAt p g0.node ("'".toUTF8 ++ p.name g0.name ++ "' needs an explicit type".toUTF8)
  let (p, t) ← resolveType p d.ty g0.node false
  let (p, init) ← elabExpr p d.a t
  checkType p init t d.a
  let (p, vs) := p.leaveCx c
  let p := p.setGlobal g { p.globals[g]! with init := init, ty := t, vars := vs }
  if p.exprs[init]!.kind == EK.int then   -- inlined at every use: no storage, no initialiser
    return p
  let n := p.nglobals
  let p := p.setGlobal g { p.globals[g]! with stored := true, index := n }
  let p := { p with nglobals := n + 1 }
  return p.pushGwork g
end

/-- Elaborates the body of a queued function; what it calls joins `Prog.work`. -/
def elabFunc (p : Prog) (f : Nat) : IO Prog := do   -- C: elab.c 1759-1780
  if p.funcs[f]!.compiled then
    return p
  let p ← resolveSig (p.setFunc f { p.funcs[f]! with compiled := true }) f
  let fr := p.funcs[f]!
  let (q, c) := p.enterCx fr.node
  let mut p := q
  for i in [0:fr.ptypes.size] do
    let (q2, v) := p.addVar fr.pnames[i]! fr.ptypes[i]! false
    p := q2.setVar v { q2.vars[v]! with isParam := true, slot := i }
    p ← bindVar p v fr.node
  let ret := p.tyStrip fr.ret
  let a := p.nodes[fr.node]!.a
  let (q, body) ← elabExpr p a ret
  p := q
  if p.tys[ret]!.kind != TK.unit || p.eKind body != TK.never then
    checkType p body ret a
  let (q, vs) := p.leaveCx c
  return q.setFunc f { q.funcs[f]! with body := body, vars := vs }

end Leanc
