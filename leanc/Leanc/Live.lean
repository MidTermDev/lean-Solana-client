import Leanc.Ir
/-! Liveness: which read of a variable is its last. Pure; its one error is returned.

A read of a local of pointer type normally copies the reference; when the variable is not live after
the read, the reference is handed over instead (a move). The walk goes backward over each body with
the set of variables live after the node, and leaves the set live before it. A set is one byte a
variable of the body. Within one operation the deferred
operands (locals, literals, borrowed paths of pointer type) are read after the others: this contract
is shared with the generator through `opModes`, `operandDeferred` and `isPath`. -/
namespace Leanc

/-- The state of the pass: the set in hand and the result so far. -/
structure Lv where
  live : ByteArray       -- one byte a variable of the body: 1 = live
  move : ByteArray       -- per expression: this read hands the value over
  err : ByteArray        -- the first error; empty: none
  deriving Inhabited

/-- What encloses the node walked. Read only. -/
structure LvCx where
  brk : ByteArray        -- the innermost loop of the block: live after it
  cont : ByteArray       -- live before its post-step
  blocks : Array Nat     -- the enclosing blocks, innermost last
  afters : Array ByteArray   -- live after each
  deriving Inhabited

/-- A set with nothing in it, for `n` variables. -/
def Live.zeros (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for _ in [0:n] do
    b := b.push 0
  return b

def Live.union (d0 : ByteArray) (s : ByteArray) : ByteArray := Id.run do
  let mut d := d0
  for i in [0:d.size] do
    if Bytes.get0 s i != 0 then
      if h : i < d.size then
        d := d.set i 1
  return d

def Live.subset (a : ByteArray) (b : ByteArray) : Bool := Id.run do
  for h : i in [0:a.size] do
    have : i < a.size := h.upper
    if a[i] != 0 && Bytes.get0 b i == 0 then
      return false
  return true

def Lv.has (s : Lv) (v : Nat) : Bool := Bytes.get0 s.live v != 0

def Lv.add (s : Lv) (v : Nat) : Lv :=
  let l := s.live
  let s := { s with live := ByteArray.empty }
  { s with live := if h : v < l.size then l.set v 1 else l }

def Lv.del (s : Lv) (v : Nat) : Lv :=
  let l := s.live
  let s := { s with live := ByteArray.empty }
  { s with live := if h : v < l.size then l.set v 0 else l }

/-- The set in hand becomes `l`. -/
def Lv.setLive (s : Lv) (l : ByteArray) : Lv := { s with live := l }

/-- The set in hand united with `b`. -/
def Lv.unite (s : Lv) (b : ByteArray) : Lv :=
  let l := s.live
  let s := { s with live := ByteArray.empty }
  { s with live := Live.union l b }

def Lv.setMove (s : Lv) (e : Nat) (m : Bool) : Lv :=
  let mv := s.move
  let s := { s with move := ByteArray.empty }
  { s with move := if h : e < mv.size then mv.set e (if m then 1 else 0) else mv }

/-- The first error wins. -/
def Lv.fail (s : Lv) (msg : ByteArray) : Lv :=
  if s.err.size != 0 then s else { s with err := msg }

/-- The expression under every projection. -/
def Live.leaf (p : Prog) (e0 : Nat) : Nat := Id.run do
  let mut e := e0
  while (p.expr e).kind == EK.proj do
    e := (p.expr e).a
  return e

/-- A path is a chain of field projections rooted at a local or a constant: it can be read borrowed,
the root keeps everything alive. -/
def Live.isPath (p : Prog) (e : Nat) : Bool :=
  let k := (p.expr (Live.leaf p e)).kind
  k == EK.loc || k == EK.glob

/-- The variable a path starts from is live; a constant has none. -/
def Lv.addRoot (s : Lv) (p : Prog) (e : Nat) : Lv :=
  let x := p.expr (Live.leaf p e)
  if x.kind == EK.loc then s.add x.var else s

/-- The operations that borrow their first operand. -/
def Live.borrowsFirst (o : Op) : Bool :=
  match o with
  | .arrGet | .arrSize | .baGet | .baSize | .tag | .optGet | .panic | .baLe => true
  | _ => false

/-- How an operation takes each operand: one byte an argument, 'o' consumed, 'b' borrowed. -/
def Live.opModes (p : Prog) (e : Nat) : ByteArray := Id.run do
  let x := p.expr e
  let n := x.args.size
  let mut m := ByteArray.empty
  for _ in [0:n] do
    m := m.push 111
  if x.kind != EK.op then
    return m
  if Live.borrowsFirst x.op && n > 0 then
    if h : 0 < m.size then m := m.set 0 98
  else if x.op == Op.arrReplicate && n > 1 then
    if h : 1 < m.size then m := m.set 1 98
  else if x.op == Op.rtcall then
    for i in [0:n] do
      if h : i < m.size then m := m.set i (Bytes.get0 x.own i).toUInt8
  else if x.op == Op.intrin && x.num2 == IN.ptr && n > 0 then
    if h : 0 < m.size then m := m.set 0 98
  return m

/-- An operand whose read waits until the operation itself runs. -/
def Live.operandDeferred (p : Prog) (a : Nat) (mode : UInt8) : Bool :=
  let x := p.expr a
  if x.kind == EK.loc || x.kind == EK.int || x.kind == EK.str then true
  else mode == 98 && Live.isPath p a && p.tyIsPtr x.ty

/-- Every variable the pattern binds is not live before it. -/
partial def Lv.unbind (s0 : Lv) (p : Prog) (q : Nat) : Lv := Id.run do
  let x := p.pat q
  let mut s := s0
  if x.kind == PK.var then
    s := s.del x.var
  for c in x.sub do
    s := s.unbind p c
  return s

mutual

/-- The backward image of: the compound operands in order, then the deferred ones in order, then
the operation (when the borrowed deferred ones are looked at). -/
partial def Lv.operands (s0 : Lv) (p : Prog) (cx : LvCx) (args : Array Nat) (modes : ByteArray) : Lv := Id.run do
  let mut s := s0
  for h : k in [0:args.size] do
    have : k < args.size := h.upper
    let i := args.size - 1 - k
    let a := args[i]
    let md := (Bytes.get0 modes i).toUInt8
    if Live.operandDeferred p a md && md == 98 then
      s := s.addRoot p a
      if (p.expr a).kind == EK.loc then
        s := s.setMove a false
  for h : k in [0:args.size] do
    have : k < args.size := h.upper
    let i := args.size - 1 - k
    let a := args[i]
    let md := (Bytes.get0 modes i).toUInt8
    if Live.operandDeferred p a md && md != 98 then
      let x := p.expr a
      if x.kind == EK.loc then
        let m := p.tyIsPtr x.ty && !s.has x.var
        s := (s.setMove a m).add x.var
  for h : k in [0:args.size] do
    have : k < args.size := h.upper
    let i := args.size - 1 - k
    if !Live.operandDeferred p args[i] (Bytes.get0 modes i).toUInt8 then
      s := s.walk p cx args[i]
  return s

/-- `live` is the set live after `e`; it becomes the set live before it. -/
partial def Lv.walk (s : Lv) (p : Prog) (cx : LvCx) (e : Nat) : Lv :=
  match (p.expr e).kind with
  | .int | .str | .unit | .glob => s
  | .loc => s.walkLocal p e
  | .call | .ctor | .arrLit | .op => s.operands p cx (p.expr e).args (Live.opModes p e)
  | .proj => s.walkProj p cx e
  | .update => s.walkUpdate p cx e
  | .ite => s.walkIf p cx e
  | .let_ => s.walkLet p cx e
  | .seq => s.walkSeq p cx e
  | .assign => s.walkAssign p cx e
  | .loop => s.walkLoop p cx e
  | .brk => s.setLive cx.brk
  | .cont => s.setLive cx.cont
  | .ret => s.walkReturn p cx e
  | .block => s.walkBlock p cx e
  | .mtch => s.walkMatch p cx e
  | .nil => s.fail (Bytes.dec "internal: liveness: unknown node ".toUTF8 (EK.code .nil))

partial def Lv.walkLocal (s : Lv) (p : Prog) (e : Nat) : Lv :=
  let x := p.expr e
  let m := p.tyIsPtr x.ty && !s.has x.var
  (s.setMove e m).add x.var

/-- A projection out of a path never moves its root. -/
partial def Lv.walkProj (s : Lv) (p : Prog) (cx : LvCx) (e : Nat) : Lv :=
  let a := (p.expr e).a
  if Live.isPath p a then
    (s.addRoot p a).setMove (Live.leaf p a) false
  else
    s.walk p cx a

/-- The new field values, then the base last, all consumed. -/
partial def Lv.walkUpdate (s : Lv) (p : Prog) (cx : LvCx) (e : Nat) : Lv := Id.run do
  let x := p.expr e
  if x.args.size + 1 >= 63 then
    return s.fail "too many fields in structure update".toUTF8
  let mut m := ByteArray.empty
  for _ in [0:x.args.size + 1] do
    m := m.push 111
  return s.operands p cx (x.args.push x.a) m

partial def Lv.walkIf (s0 : Lv) (p : Prog) (cx : LvCx) (e : Nat) : Lv :=
  let x := p.expr e
  let l := s0.live
  let s := s0.walk p cx x.b
  let lb := s.live
  let s := (s.setLive l).walk p cx x.c
  (s.unite lb).walk p cx x.a

partial def Lv.walkLet (s : Lv) (p : Prog) (cx : LvCx) (e : Nat) : Lv :=
  let x := p.expr e
  ((s.walk p cx x.b).del x.var).walk p cx x.a

partial def Lv.walkSeq (s0 : Lv) (p : Prog) (cx : LvCx) (e : Nat) : Lv := Id.run do
  let args := (p.expr e).args
  let mut s := s0
  for h : k in [0:args.size] do
    have : k < args.size := h.upper
    s := s.walk p cx args[args.size - 1 - k]
  return s

partial def Lv.walkAssign (s : Lv) (p : Prog) (cx : LvCx) (e : Nat) : Lv :=
  let x := p.expr e
  (s.del x.var).walk p cx x.a

/-- `a` the condition or 0, `b` the body, `c` the post-step or 0; runs cond, body, post, cond, ...
The set at the head starts as the set after the loop, even with no condition, and grows until a round
adds nothing; the moves of the last round stand. -/
partial def Lv.walkLoop (s0 : Lv) (p : Prog) (cx : LvCx) (e : Nat) : Lv := Id.run do
  let x := p.expr e
  let after := s0.live
  let mut head := after
  let mut s := s0
  let mut go := true
  while go do
    s := s.setLive head
    if x.c != 0 then
      s := s.walk p cx x.c
    let lp := s.live
    s := s.walk p ⟨after, lp, cx.blocks, cx.afters⟩ x.b
    if x.a != 0 then
      s := (s.unite after).walk p cx x.a
    if Live.subset s.live head then
      go := false
    else
      head := Live.union head s.live
  return s.setLive head

partial def Lv.walkReturn (s : Lv) (p : Prog) (cx : LvCx) (e : Nat) : Lv := Id.run do
  let x := p.expr e
  let mut k := 0   -- one past the innermost block it leaves
  for h : j in [0:cx.blocks.size] do
    have : j < cx.blocks.size := h.upper
    if cx.blocks[j] == x.block then
      k := j + 1
  if h : 0 < k ∧ k ≤ cx.afters.size then
    return (s.setLive cx.afters[k - 1]).walk p cx x.a
  return s.fail "internal: return target not found".toUTF8

/-- A block hides the enclosing loops: break and continue cannot cross it. -/
partial def Lv.walkBlock (s : Lv) (p : Prog) (cx : LvCx) (e : Nat) : Lv :=
  s.walk p ⟨ByteArray.empty, ByteArray.empty, cx.blocks.push e, cx.afters.push s.live⟩ (p.expr e).a

/-- The scrutinees are locals of hidden variables: read borrowed, never moved. -/
partial def Lv.walkMatch (s0 : Lv) (p : Prog) (cx : LvCx) (e : Nat) : Lv := Id.run do
  let x := p.expr e
  let l := s0.live
  let mut acc := Live.zeros l.size
  let mut s := s0
  for arm in x.arms do
    s := (s.setLive l).walk p cx arm.body
    for q in arm.pats do
      s := s.unbind p q
    acc := Live.union acc s.live
  s := s.setLive acc
  for a in x.args do
    s := (s.setMove a false).add (p.expr a).var
  return s

end

/-- Every variable some read of the body moves. -/
partial def Live.markMoved (p : Prog) (move : ByteArray) (moved0 : ByteArray) (e : Nat) : ByteArray := Id.run do
  if e == 0 then
    return moved0
  let x := p.expr e
  let mut moved := moved0
  if x.kind == EK.loc && Bytes.get0 move e != 0 then
    if h : x.var < moved.size then
      moved := moved.set x.var 1
  moved := Live.markMoved p move moved x.a
  moved := Live.markMoved p move moved x.b
  moved := Live.markMoved p move moved x.c
  for a in x.args do
    moved := Live.markMoved p move moved a
  for arm in x.arms do
    moved := Live.markMoved p move moved arm.body
  return moved

/-- One body, from nothing live after it; `live` is left with the set live at its entry. -/
def Lv.func (s : Lv) (p : Prog) (body : Nat) (nvars : Nat) : Lv :=
  (s.setLive (Live.zeros nvars)).walk p ⟨ByteArray.empty, ByteArray.empty, Array.empty, Array.empty⟩ body

/-- Every queued function, then every constant. -/
def Live.run (p : Prog) : LiveOut := Id.run do
  let mut s : Lv := ⟨ByteArray.empty, Live.zeros p.exprs.size, ByteArray.empty⟩
  let mut fn : Array ByteArray := Array.empty
  for _ in [0:p.funcs.size] do
    fn := fn.push ByteArray.empty
  let mut gl : Array ByteArray := Array.empty
  for _ in [0:p.globals.size] do
    gl := gl.push ByteArray.empty
  for f in p.work do
    let x := p.func f
    s := s.func p x.body x.vars.size
    if s.err.size != 0 then
      return ⟨s.move, fn, gl, s.err⟩
    if h : f < fn.size then
      fn := fn.set f (Live.markMoved p s.move (Live.zeros x.vars.size) x.body)
  for g in p.gwork do
    let x := p.glob g
    s := s.func p x.init x.vars.size
    if s.err.size != 0 then
      return ⟨s.move, fn, gl, s.err⟩
    if h : g < gl.size then
      gl := gl.set g (Live.markMoved p s.move (Live.zeros x.vars.size) x.init)
  return ⟨s.move, fn, gl, ByteArray.empty⟩

end Leanc
