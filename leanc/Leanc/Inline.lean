import Leanc.Elab
/-! Constant folding and inlining of `@[inline]` helpers (C: elab.c 1813-1970). The last pass that
changes `Prog`: bodies are rewritten in place, in `work` order then `gwork` order, so a call to an
inline function earlier in `work` clones its body already rewritten, one later its body as elaborated. -/
namespace Leanc

/-- The value of an operation on two constants, and whether it is folded at all. -/
def foldOp (op : Op) (nat : Bool) (bits a b : UInt64) : Bool × UInt64 :=   -- C: elab.c 1827-1854
  match op with
  | .add => if nat && a + b < a then (false, 0) else (true, a + b)
  | .sub => (true, if nat then (if a >= b then a - b else 0) else a - b)
  | .mul => if nat && a != 0 && b > 0xFFFFFFFFFFFFFFFF / a then (false, 0) else (true, a * b)
  | .and => (true, a &&& b)
  | .or => (true, a ||| b)
  | .xor => (true, a ^^^ b)
  | .shr => (true, if nat then (if b >= 64 then 0 else a >>> b) else a >>> (b % bits))
  | .shl =>
    if nat then (if b >= 64 || (b != 0 && (a >>> (64 - b)) != 0) then (false, 0) else (true, a <<< b))
    else (true, a <<< (b % bits))
  | .conv => (true, a)
  | _ => (false, 0)

def allInt (p : Prog) (args : Array Nat) : Bool := Id.run do
  for a in args do
    if p.exprs[a]!.kind != EK.int then
      return false
  return true

/-- An operation with one or two constant operands as a constant. -/
def fold (p : Prog) (e : Nat) : Prog × Nat :=   -- C: elab.c 1819-1860
  let x := p.exprs[e]!
  if x.kind != EK.op || x.args.size < 1 || x.args.size > 2 || !allInt p x.args then (p, e)
  else
    let t := p.tyStrip x.ty
    let ta := p.tyStrip p.exprs[x.args[0]!]!.ty
    let a := p.exprs[x.args[0]!]!.num
    let b := if x.args.size == 2 then p.exprs[x.args[1]!]!.num else 0
    let (ok, r) := foldOp x.op (p.tys[ta]!.kind == TK.nat) (p.tyBits ta).toUInt64 a b
    if !ok then (p, e)
    else
      let rb := p.tyBits t
      p.addExpr { mkE p .int t 0 with line := x.line, num := if rb >= 64 then r else r &&& ((1 <<< rb.toUInt64) - 1) }

def inlineKind (k : EK) : Bool :=
  match k with
  | .int | .str | .loc | .glob | .call | .op | .ctor | .proj | .ite | .let_ | .arrLit | .unit => true
  | _ => false

/-- A body made only of expressions (no block, match, loop, assignment, sequence, update, return). -/
partial def inlineOk (p : Prog) (e : Nat) : Bool := Id.run do   -- C: elab.c 1867-1878
  if e == 0 then
    return true
  let x := p.exprs[e]!
  if !inlineKind x.kind || !inlineOk p x.a || !inlineOk p x.b || !inlineOk p x.c then
    return false
  for a in x.args do
    if !inlineOk p a then
      return false
  return true

/-- The last place of `v` in `xs` + 1, or 0. (A search that changes no state: official Lean copies the
state's tables when a loop changes a state it does not carry, and so in every such search below.) -/
def lastIndex (xs : Array Nat) (v : Nat) : Nat := Id.run do
  let mut i := xs.size
  while i > 0 do
    if xs[i - 1]! == v then
      return i
    i := i - 1
  return 0

/-- A copy of row `src` with its kernel byte (C copies the whole expression). -/
def Prog.copyRow (p0 : Prog) (src : Nat) (x : Expr) : Prog × Nat :=
  let k := p0.kernel[src]!
  let id := p0.exprs.size
  let p := p0.pushExpr x
  (if k != 0 then p.setKernel id k else p, id)

/-- A copy of a callee's body: variable `subFrom[i]` of the callee (`fv` its variables) becomes a copy
of `subTo[i]`, searched from the top; each `let` gets a new variable of the body in hand. -/
partial def clone (p0 : Prog) (fv : Array Var) (e : Nat) (subFrom subTo : Array Nat) : IO (Prog × Nat) := do   -- C: elab.c 1880-1913
  if e == 0 then
    return (p0, 0)
  let x := p0.exprs[e]!
  if x.kind == EK.loc then
    let i := lastIndex subFrom x.var
    if i == 0 then
      fatal "internal: inliner met a free variable".toUTF8
    return p0.copyRow subTo[i - 1]! p0.exprs[subTo[i - 1]!]!
  if x.kind == EK.let_ then
    let (p, a) ← clone p0 fv x.a subFrom subTo
    let v := fv[x.var]!
    let (p, nv) := p.addVar v.name v.ty v.isMut
    if subFrom.size == 256 then
      fatal "inliner: too many bindings".toUTF8
    let (p, l) := p.mkLocal nv 0
    let (p, b) ← clone p fv x.b (subFrom.push x.var) (subTo.push l)
    return p.copyRow e { x with a := a, var := nv, b := b }
  let (p, a) ← clone p0 fv x.a subFrom subTo
  let (p, b) ← clone p fv x.b subFrom subTo
  let (p, c) ← clone p fv x.c subFrom subTo
  let mut q := p
  let mut args : Array Nat := Array.empty
  for y in x.args do
    let (q2, r) ← clone q fv y subFrom subTo
    q := q2
    args := args.push r
  let (p2, r) := q.copyRow e { x with a := a, b := b, c := c, args := args }
  return fold p2 r

mutual
/-- A call of an `@[inline]` function with a body made of expressions, at depth below 6 and with at most
32 parameters: the callee's body, its parameters bound to the arguments (literals and scalar locals
are copied where they are used, other arguments go to temporaries bound in order). -/
partial def inlineCall (p0 : Prog) (cur : Nat) (e : Nat) (depth : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1923-1952
  let x := p0.exprs[e]!
  let f := x.fn
  let fr := p0.funcs[f]!
  if (p0.nodes[fr.node]!.flag &&& 4) == 0 || fr.body == 0 || !inlineOk p0 fr.body then
    return (p0, e)
  if fr.ptypes.size > 32 then
    return (p0, e)
  let mut p := p0
  let mut subFrom : Array Nat := Array.empty
  let mut subTo : Array Nat := Array.empty
  let mut temps : Array Nat := Array.empty
  let mut inits : Array Nat := Array.empty
  for i in [0:fr.ptypes.size] do
    let a := x.args[i]!
    let ax := p.exprs[a]!
    subFrom := subFrom.push i
    if ax.kind == EK.int || (ax.kind == EK.loc && !p.tyIsPtr ax.ty) then
      subTo := subTo.push a
    else
      let (q, t) := p.addVar 0 fr.ptypes[i]! false
      let (q, l) := q.mkLocal t 0
      p := q
      temps := temps.push t
      inits := inits.push a
      subTo := subTo.push l
  -- the callee in hand (a recursive @[inline]) has its variables in Prog.vars
  let fv := if f == cur then p.vars else fr.vars
  let (q, c) ← clone p fv fr.body subFrom subTo
  let (q, b) ← inlineExpr q cur c (depth + 1)
  p := q
  let mut body := b
  let mut i := temps.size
  while i > 0 do
    i := i - 1
    let l := mkE p .let_ p.exprs[body]!.ty 0
    let (q2, r) := p.addExpr { l with line := x.line, var := temps[i]!, a := inits[i]!, b := body }
    p := q2
    body := r
  return (p, body)

/-- Folds and inlines inside out, rewriting the expressions in place. -/
partial def inlineExpr (p0 : Prog) (cur : Nat) (e : Nat) (depth : Nat) : IO (Prog × Nat) := do   -- C: elab.c 1915-1953
  if e == 0 then
    return (p0, 0)
  let x0 := p0.exprs[e]!
  let mut p := p0
  let (q, a) ← inlineExpr p cur x0.a depth
  p := if a != x0.a then q.setExpr e { q.exprs[e]! with a := a } else q
  let (q, b) ← inlineExpr p cur x0.b depth
  p := if b != x0.b then q.setExpr e { q.exprs[e]! with b := b } else q
  let (q, c) ← inlineExpr p cur x0.c depth
  p := if c != x0.c then q.setExpr e { q.exprs[e]! with c := c } else q
  for i in [0:x0.args.size] do
    let y := p.exprs[e]!.args[i]!
    let (q2, r) ← inlineExpr p cur y depth
    p := if r != y then q2.setExpr e { q2.exprs[e]! with args := q2.exprs[e]!.args.set! i r } else q2
  for i in [0:x0.arms.size] do
    let y := p.exprs[e]!.arms[i]!
    let (q2, r) ← inlineExpr p cur y.body depth
    p := if r != y.body then q2.setExpr e { q2.exprs[e]! with arms := q2.exprs[e]!.arms.set! i ⟨y.pats, r⟩ } else q2
  if x0.kind != EK.call || depth >= 6 then
    return fold p e
  let r ← inlineCall p cur e depth
  return r
end

/-- One function's body, its new variables appended to its own. -/
def inlineFunc (p0 : Prog) (f : Nat) : IO Prog := do   -- C: elab.c 1955-1965
  let fr := p0.funcs[f]!
  let body := fr.body
  let vs := fr.vars
  let p := p0.setFunc f { fr with vars := Array.empty }
  let (p, b) ← inlineExpr { p with vars := vs } f body 0
  let vs := p.vars
  let p := { p with vars := Array.empty }
  return p.setFunc f { p.funcs[f]! with body := b, vars := vs }

def inlineGlobal (p0 : Prog) (g : Nat) : IO Prog := do   -- C: elab.c 1955-1965
  let gr := p0.globals[g]!
  let init := gr.init
  let vs := gr.vars
  let p := p0.setGlobal g { gr with vars := Array.empty }
  let (p, b) ← inlineExpr { p with vars := vs } 0 init 0
  let vs := p.vars
  let p := { p with vars := Array.empty }
  return p.setGlobal g { p.globals[g]! with init := b, vars := vs }

def finishDecls (p : Prog) : IO Prog := do   -- C: elab.c 1967-1970
  let nw := p.work.size
  let ng := p.gwork.size
  let mut p := p
  for i in [0:nw] do
    p ← inlineFunc p p.work[i]!
  for i in [0:ng] do
    p ← inlineGlobal p p.gwork[i]!
  return p

end Leanc
