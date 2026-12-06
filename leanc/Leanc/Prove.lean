import Leanc.ProveBase
/-! The prover's walk, the tally and the pass (C: prove.c 594-614, 808-1286, 1344-1424).

Each body is walked the way it runs (`Pv.run`, C's `run`): a walk gives the value of the expression and
`Lin.no` when control does not come out of it. Marks go to `Pv.safe`; the last walk of a body is the one
that counts (`clear` at the start of every walk). The whole-program prover (`--whole`: contracts, kept
fields, rounds; prove.c 426-591, 1288-1341, 1385-1420) walks every function again until no claim
changes. -/
namespace Leanc

/-- `n` more of C's arena units (112 bytes), or the prover's limit. -/
def Pv.alloc (pv : Pv) (n : Nat) : IO Pv := do   -- C: prove.c 594-598
  if pv.asp + n > 2097152 then
    fatal "leanc: a function too deeply nested to prove its checks".toUTF8
  return { pv with asp := pv.asp + n }

/-- What C's arena holds for a list of the body's variables (`scan_start`, prove.c 681). -/
def Pv.scanUnits (pv : Pv) : Nat := pv.vars.size * 8 / 112 + 1

/-- The values of the variables `vs`, set aside (C: save_some, prove.c 915-922). -/
def Pv.saveSome (pv : Pv) (vs : Array Nat) : Array UInt64 := Id.run do
  let mut m : Array UInt64 := Array.empty
  for i in [0:vs.size] do
    m := Lin.put m i (pv.curGet vs[i]!)
  return m

def Pv.restoreSome (pv0 : Pv) (vs : Array Nat) (m : Array UInt64) : Pv := Id.run do
  let mut pv := pv0
  for i in [0:vs.size] do
    pv := pv.curSet vs[i]! (Lin.get m i)
  return pv

/-- Every variable of `vs` gets a new atom (C: prove.c 1020, 1052, 1163). -/
def Pv.refresh (pv0 : Pv) (p : Prog) (vs : Array Nat) : Pv := Id.run do
  let mut pv := pv0
  for v in vs do
    let (q, a) := pv.fresh p pv.vars[v]!.ty
    pv := q.curSet v (Lin.atom a)
  return pv

/-- The value of a literal, a constant or a variable (C: prove.c 1109-1118). -/
def Pv.leaf (pv : Pv) (p : Prog) (e : Nat) : Pv × Array UInt64 :=
  let x := p.exprs[e]!
  if x.kind == EK.loc then (pv, pv.curGet x.var)
  else if x.kind == EK.int && x.num < Lin.big then (pv, Lin.const x.num)
  else if x.kind == EK.unit then (pv, Lin.const 0)
  else if x.kind == EK.int then
    let (q, a) := pv.term A.str x.num x.ty.toUInt64 Array.empty Array.empty Lin.inf
    (q, Lin.atom a)
  else if x.kind == EK.str then
    let (q, a) := pv.term A.str x.num 0 Array.empty Array.empty Lin.inf
    (q, Lin.atom a)
  else
    let g := (x.glob + 0x100000000).toUInt64
    let (q, a) := pv.term A.glob 0 g Array.empty Array.empty (Pv.typeUb p x.ty)
    if !q.created then (q, Lin.atom a)
    else   -- a new constant's atom is held to what is kept of it
      let (q2, f) := q.fieldClaims p g 0xffffffffffffffff 0 x.ty
      (q2.keep p a f, Lin.atom a)

/-- Where the two branches of an `if` meet (C: prove.c 950-987): a variable (or the value, k = 0) left
with two values gets a new atom; what each branch knew of its own value against the other's becomes a
fact. `st`, `se`: the branches' facts; `mt`, `me`: the values of `vs` they left. -/
def Pv.join (pv0 : Pv) (p : Prog) (e : Nat) (c vb vc : Array UInt64) (vs : Array Nat) (st mt se me : Array UInt64) (f0 : Nat) : Pv × Array UInt64 := Id.run do
  let rt := p.tyStrip p.exprs[e]!.ty
  let mut pv := pv0
  let mut out := Lin.const 0
  let mut xs : Array UInt64 := Array.empty   -- the two branches' measures of each difference
  let mut js : Array UInt64 := Array.empty   -- the measure of the new value
  let mut nd := 0
  for k in [0:vs.size + 1] do
    let x := if k == 0 then vb else Lin.get mt (k - 1)
    let y := if k == 0 then vc else Lin.get me (k - 1)
    let ty := if k == 0 then rt else pv.vars[vs[k - 1]!]!.ty
    let isBool := k == 0 && p.tys[rt]!.kind == TK.bool
    let mut jl := x
    if !Lin.eq x 0 y 0 then
      if isBool then
        -- C order: c, then x, then y (left to right, as gcc and clang evaluate the compound literal)
        let (q, ac) := pv.atomOf c
        let (q2, ax) := q.atomOf x
        let (q3, ay) := q2.atomOf y
        let (q4, j) := q3.term A.ite 0 0 #[ac, ax, ay] Array.empty 1
        pv := q4
        jl := Lin.atom j
      else
        let (q, j) := pv.fresh p ty
        pv := q
        jl := Lin.atom j
    if k == 0 then
      out := jl
    else
      pv := pv.curSet vs[k - 1]! jl
    if Lin.eq x 0 y 0 then
      continue
    let (q, mx) := pv.measure p ty x
    pv := q
    if !Lin.ok mx 0 then
      continue
    let (q2, my) := pv.measure p ty y
    let (q3, mj) := q2.measure p ty jl
    pv := q3
    if !isBool && Lin.plain mj then   -- it lies within what either branch gave
      let t := mj[2]!
      let hx := Lin.ub pv.terms mx 0
      let hy := Lin.ub pv.terms my 0
      let lx := Lin.lb pv.terms mx 0
      let ly := Lin.lb pv.terms my 0
      let hi := if I64.lt hy hx then hx else hy
      let lo := if I64.lt lx ly then lx else ly
      if I64.lt hi (pv.tw t 6) then
        pv := pv.tset t 6 hi
      if I64.lt (pv.tw t 7) lo then
        pv := pv.tset t 7 lo
    xs := Lin.put (Lin.put xs (2 * nd) mx) (2 * nd + 1) my
    js := Lin.put js nd mj
    nd := nd + 1
  let mut known : Array Bool := Array.empty
  for _ in [0:4 * nd] do
    known := known.push false
  if nd > 0 then
    for side in [0:2] do
      pv := pv.again (if side == 0 then st else se)
      for i in [0:nd] do
        let mine := Lin.get xs (2 * i + side)
        let other := Lin.get xs (2 * i + 1 - side)
        let (q, k0) := pv.proveLe mine other 0
        let (q2, k1) := q.proveLe other mine 0
        pv := q2
        known := (known.set! (4 * i + 2 * side) k0).set! (4 * i + 2 * side + 1) k1
      pv := pv.pop f0
  for i in [0:nd] do
    for side in [0:2] do
      let other := Lin.get xs (2 * i + 1 - side)
      if known[4 * i + 2 * side]! then
        pv := pv.factLe (Lin.get js i) other 0
      if known[4 * i + 2 * side + 1]! then
        pv := pv.factLe other (Lin.get js i) 0
  return (pv, out)

/-- Whether the arms of a match take every value (C: prove.c 1078-1091). -/
def Pv.total (p : Prog) (e : Nat) : Bool := Id.run do
  let x := p.exprs[e]!
  let last := x.arms[x.arms.size - 1]!
  let mut total := true
  for pt in last.pats do
    total := total && Pv.irrefutable p pt
  if !total && last.pats.size == 1 then   -- or every constructor has an arm that takes all of it
    let mut seen : UInt64 := 0
    for arm in x.arms do
      let pat := p.pats[arm.pats[0]!]!
      let mut all := pat.kind == PK.int || pat.kind == PK.ctor
      for s in pat.sub do
        all := all && Pv.irrefutable p s
      if all && pat.num < 64 then
        seen := seen ||| ((1 : UInt64) <<< pat.num)
    let nc := p.tyNctors p.pats[last.pats[0]!]!.ty
    total := nc > 0 && nc < 64 && seen == ((1 : UInt64) <<< nc.toUInt64) - 1
  return total

/-- Argument `i`'s value (C: `v[i]`, a constant 0 past the arguments). -/
def Pv.argV (vs : Array UInt64) (i : Nat) : Array UInt64 := if i * 18 < vs.size then Lin.get vs i else Lin.const 0

/-- The atoms of the first `n` arguments (at most 3: C's `op_term`). -/
def Pv.firstAts (ats : Array UInt64) (n : Nat) : Array UInt64 := Id.run do
  let mut a : Array UInt64 := Array.empty
  for i in [0:n] do
    if i < 3 then
      a := a.push (if i < ats.size then ats[i]! else 0)
  return a

def Pv.opConv (pv : Pv) (p : Prog) (t t0 : Nat) (v0 : Array UInt64) (at0 : UInt64) : Pv × Array UInt64 :=   -- C: prove.c 824-830
  if p.tyBits t >= p.tyBits t0 || I64.le (Lin.ub pv.terms v0 0) (Pv.typeUb p t) then (pv, v0)
  else
    let (q, x) := pv.opTerm p (Op.n .conv) t #[at0]
    if q.created then (q.defLe x (Lin.atom x) v0 0, Lin.atom x) else (q, Lin.atom x)

/-- An array read or write: proven, or proven by Lean's kernel and then known. -/
def Pv.opIndex (pv0 : Pv) (p : Prog) (e : Nat) (v1 : Array UInt64) (ats : Array UInt64) : Pv × Array UInt64 :=   -- C: prove.c 832-836
  let x := p.exprs[e]!
  let at0 := if ats.size > 0 then ats[0]! else 0
  let kern := p.kernel[e]! != 0
  let (pv, ok) :=
    if kern then (pv0, true)
    else
      let (q, s) := pv0.sizeOf p at0
      q.proveLe v1 s 0xffffffffffffffff
  let pv := pv.mark p e ok
  let pv :=   -- the source proves it, and Lean's kernel checked the proof
    if kern then
      let (q, s) := pv.sizeOf p at0
      q.factLe v1 s 0xffffffffffffffff
    else pv
  let (pv, a) := pv.opTerm p (Op.n x.op) x.ty (Pv.firstAts ats x.args.size)
  (pv, Lin.atom a)

/-- The sizes of the byte arrays the runtime's functions give (C: prove.c 862-889); `size` is the
result's size, `s0` its first argument's. -/
def Pv.rtSize (pv0 : Pv) (p : Prog) (e : Nat) (f : ByteArray) (size s0 : Array UInt64) (vs ats : Array UInt64) : Pv := Id.run do
  let x := p.exprs[e]!
  let v1 := Pv.argV vs 1
  let v2 := Pv.argV vs 2
  let mut pv := pv0
  let mut r := Lin.no
  if f == "Rt.baEmpty".toUTF8 || f == "Rt.baNew".toUTF8 then
    r := Lin.const 0
  else if f == "Rt.baZeroed".toUTF8 then
    r := Pv.argV vs 0
  else if f == "Rt.baPush16".toUTF8 || f == "Rt.baPush32".toUTF8 || f == "Rt.baPush64".toUTF8 then
    let w : UInt64 := if f == "Rt.baPush16".toUTF8 then 2 else if f == "Rt.baPush32".toUTF8 then 4 else 8
    r := s0.set! 0 (s0[0]! + w)
  else if f == "Rt.baPushZeros".toUTF8 then
    r := Lin.add s0 1 v1 1
  else if f == "Rt.baAppend".toUTF8 && Pv.isArr p p.exprs[x.args[1]!]!.ty then
    let (q, s1) := pv.sizeOf p (if ats.size > 1 then ats[1]! else 0)
    pv := q
    r := Lin.add s0 1 s1 1
  else if f == "Rt.baExtract".toUTF8 then   -- the bytes from v1 up to v2, as far as there are any
    pv := pv.factLe size s0 0
    let (q, ok) := pv.proveLe v1 v2 0
    pv := q
    if !ok then
      return pv
    r := Lin.sub v2 v1 0
    if !Lin.ok r 0 then
      return pv
    let (q2, ok2) := pv.proveLe v2 s0 0
    pv := q2
    if !ok2 then
      return pv.factLe size r 0
  else if f == "Rt.baCopySlice".toUTF8 && x.args.size == 5 then
    let (q, s2) := pv.sizeOf p (if ats.size > 2 then ats[2]! else 0)
    pv := q
    let v3 := Pv.argV vs 3
    let v4 := Pv.argV vs 4
    let fin := Lin.add v3 1 v4 1
    if !Lin.ok fin 0 then
      return pv
    let (q2, ok) := pv.proveLe v3 s2 0
    pv := q2
    if !ok then
      return pv
    r := Lin.add v1 1 v4 1
    if !Lin.ok r 0 then
      return pv
    let (q3, sa) := pv.sizeOf p (if ats.size > 0 then ats[0]! else 0)
    let (q4, ok2) := q3.proveLe r sa 0
    pv := q4
    if !ok2 then
      return pv
    let (q5, ok3) := pv.proveLe fin s2 0
    pv := q5
    if ok3 then
      r := s2
    else
      let (q6, ok4) := pv.proveLe s2 fin 0
      pv := q6
      if !ok4 then
        return pv
      r := fin
  if !Lin.ok r 0 then
    return pv
  return (pv.factLe size r 0).factLe r size 0

/-- A runtime call, an intrinsic, `cpu`, `mulHi`: nothing is known of the result, but the runtime's
functions on byte arrays give arrays of known sizes. -/
def Pv.opCall (pv0 : Pv) (p : Prog) (e : Nat) (vs ats : Array UInt64) : Pv × Array UInt64 :=   -- C: prove.c 855-890
  let x := p.exprs[e]!
  let (pv, a) := pv0.fresh p x.ty
  let pv := pv.openType p x.ty
  let f := if x.op == Op.rtcall then p.names.get p.funcs[x.fn]!.name else ByteArray.empty
  let fromArr := x.args.size > 0 && Pv.isArr p p.exprs[x.args[0]!]!.ty
  if !Pv.isArr p x.ty || (!fromArr && f != "Rt.baZeroed".toUTF8 && f != "Rt.baNew".toUTF8 && f != "Rt.baEmpty".toUTF8) then
    (pv, Lin.atom a)
  else
    let (pv, size) := pv.sizeOf p a
    let (pv, s0) := if fromArr then pv.sizeOf p (if ats.size > 0 then ats[0]! else 0) else (pv, Lin.const 0)
    (pv.rtSize p e f size s0 vs ats, Lin.atom a)

/-- A vector operation: the slots it names must lie in the array. -/
def Pv.opVec (pv0 : Pv) (p : Prog) (e : Nat) (ats : Array UInt64) : Pv × Array UInt64 := Id.run do   -- C: prove.c 891-900
  let x := p.exprs[e]!
  let w := x.num2
  let mut n := x.args.size - 1
  if w == V.set32 || w == V.ror32 || w == V.srl64 || w == V.sll64 || w == V.xorror32 || w == V.shuf128 then
    n := n - 1
  let mut last : UInt64 := 0
  for i in [1:n + 1] do
    let y := p.exprs[x.args[i]!]!
    if y.kind == EK.int && y.num > last then
      last := y.num
  let at0 := if ats.size > 0 then ats[0]! else 0
  let mut pv := pv0
  let mut ok := false
  if last <= 4096 then
    let (q, s) := pv.sizeOf p at0
    let (q2, k) := q.proveLe (Lin.const (64 * (last + 1))) s 0
    pv := q2
    ok := k
  pv := pv.mark p e ok
  let (q, a) := pv.term A.op (Op.n .vec) (e + 0x200000000).toUInt64 #[at0] Array.empty Lin.inf   -- the array, as long as it was
  return (q, Lin.atom a)

def Pv.opPutLe (pv0 : Pv) (p : Prog) (e : Nat) (v1 : Array UInt64) (ats : Array UInt64) : Pv × Array UInt64 :=   -- C: prove.c 837-840
  let x := p.exprs[e]!
  let (pv, s) := pv0.sizeOf p (if ats.size > 0 then ats[0]! else 0)
  let (pv, ok) := pv.proveLe v1 s (0 - x.num2)
  let pv := pv.mark p e ok
  let (pv, a) := pv.opTerm p (Op.n .baPutLe) x.ty (Pv.firstAts ats 3)
  (pv, Lin.atom a)

def Pv.opLe (pv0 : Pv) (p : Prog) (e : Nat) (ats : Array UInt64) : Pv × Array UInt64 :=   -- C: prove.c 841-844
  let x := p.exprs[e]!
  let a0 := if ats.size > 0 then ats[0]! else 0
  let a1 := if ats.size > 1 then ats[1]! else 0
  let (pv, a) := pv0.opTerm p (Op.n .baLe) x.ty #[a0, a1, x.num2]
  if pv.created && x.num2 < 8 then (pv.tset a 6 (((1 : UInt64) <<< (8 * x.num2)) - 1), Lin.atom a) else (pv, Lin.atom a)

def Pv.opOptGet (pv0 : Pv) (p : Prog) (e : Nat) (at0 : UInt64) : Pv × Array UInt64 :=   -- C: prove.c 845-850
  let pv := pv0.mark p e (pv0.tw at0 0 == A.ctor && pv0.tw at0 1 == 1)
  pv.proj at0 0 1 p p.exprs[e]!.ty (if p.exprs[e]!.args.size > 0 then p.exprs[p.exprs[e]!.args[0]!]!.ty else p.exprs[e]!.ty)

def Pv.opPanic (pv0 : Pv) (p : Prog) (e : Nat) : Pv × Array UInt64 :=   -- C: prove.c 851-853
  let (pv, u) := pv0.unreachable
  (pv.mark p e u, Lin.no)

def Pv.opOther (pv0 : Pv) (p : Prog) (e : Nat) (ats : Array UInt64) : Pv × Array UInt64 :=   -- C: prove.c 907-910
  let x := p.exprs[e]!
  let (pv, a) := if x.args.size > 3 then pv0.fresh p x.ty else pv0.opTerm p (Op.n x.op) x.ty (Pv.firstAts ats x.args.size)
  (pv, Lin.atom a)

/-- A comparison: of numbers, the operation's atom; of anything else, nothing is known. -/
def Pv.opCmp (pv0 : Pv) (p : Prog) (e : Nat) (t0 : Nat) (ats : Array UInt64) : Pv × Array UInt64 :=   -- C: prove.c 901-906
  let x := p.exprs[e]!
  if x.op != Op.lnot && p.tyIsPtr t0 then
    let (pv, a) := pv0.fresh p x.ty
    (pv, Lin.atom a)
  else pv0.opOther p e ats

/-- What an operation gives, its operands walked: `vs` their values (the first five), `ats` their
atoms (the first eight). `Lin.no` after `panic!`. -/
def Pv.opValue (pv0 : Pv) (p : Prog) (e : Nat) (vs ats : Array UInt64) : Pv × Array UInt64 :=   -- C: prove.c 818-911
  let x := p.exprs[e]!
  let v0 := Pv.argV vs 0
  let v1 := Pv.argV vs 1
  let at0 := if ats.size > 0 then ats[0]! else 0
  let t0 := if x.args.size > 0 then p.exprs[x.args[0]!]!.ty else x.ty
  match x.op with
  | .add | .sub | .mul | .div | .mod | .and | .or | .xor | .shl | .shr => pv0.arith p e (Op.n x.op) v0 v1
  | .conv => pv0.opConv p x.ty t0 v0 at0
  | .arrSize | .baSize => pv0.sizeOf p at0
  | .arrGet | .baGet | .arrSet | .baSet => pv0.opIndex p e v1 ats
  | .baPutLe => pv0.opPutLe p e v1 ats
  | .baLe => pv0.opLe p e ats
  | .optGet => pv0.opOptGet p e at0
  | .panic => pv0.opPanic p e
  | .hot => (pv0, v0)
  | .intrin | .rtcall | .cpu | .mulHi => pv0.opCall p e vs ats
  | .vec => pv0.opVec p e ats
  | .lnot | .eq | .ne | .lt | .le | .gt | .ge => pv0.opCmp p e t0 ats
  | _ => pv0.opOther p e ats


/-- A `break`: a candidate that does not hold here does not hold where the loop is left. -/
def Pv.runBreak (pv0 : Pv) (p : Prog) : Pv × Array UInt64 := Id.run do   -- C: prove.c 1136-1139
  let mut pv := pv0
  let fr := pv.loop - 1
  if pv.lw fr 3 != 0 then
    let c0 := pv.lw fr 1
    for i in [c0:c0 + pv.lw fr 2] do
      if pv.cw i 3 != 0 then
        let (q, ok) := pv.candHolds p i
        pv := q
        if !ok then
          pv := pv.cset i 4 0
  return (pv, Lin.no)

def Pv.runBad (pv : Pv) (p : Prog) (e : Nat) : IO (Pv × Array UInt64) := do   -- C: prove.c 1211
  fatal (Bytes.dec "internal: prove: unknown node ".toUTF8 (EK.code p.exprs[e]!.kind))
  return (pv, Lin.no)

/-- A loop's frame, its candidates `c0 ..` made by `guess`. -/
def Pv.pushFrame (pv0 : Pv) (e c0 nc : Nat) : Pv := Id.run do
  let fr := pv0.nlp
  let a0 := pv0.lps
  let pv := { pv0 with lps := Array.empty }
  let mut a := a0
  while a.size < fr * 5 + 5 do
    a := a.push 0
  a := (((a.set! (fr * 5) e).set! (fr * 5 + 1) c0).set! (fr * 5 + 2) nc).set! (fr * 5 + 3) 0
  return { pv with lps := a.set! (fr * 5 + 4) 0, nlp := fr + 1 }

def Pv.popFrame (pv : Pv) (fr c0 : Nat) : Pv := { pv with nlp := fr, ncand := c0 }

mutual

/-- Walks `e`: its value, `Lin.no` when control does not come out of it. -/
partial def Pv.run (pv : Pv) (p : Prog) (e : Nat) : IO (Pv × Array UInt64) := do   -- C: prove.c 1105-1212
  match p.exprs[e]!.kind with
  | .int | .str | .unit | .glob | .loc => return pv.leaf p e
  | .let_ => pv.runLet p e
  | .assign => pv.runAssign p e
  | .seq => pv.runSeq p e
  | .ite => pv.runIf p e
  | .loop => pv.runLoop p e
  | .mtch => pv.runMatch p e
  | .brk => return pv.runBreak p
  | .cont => pv.runCont p
  | .ret => pv.runRet p e
  | .block => pv.runBlock p e
  | .call => pv.runCall p e
  | .ctor | .arrLit => pv.runCtor p e
  | .proj => pv.runProj p e
  | .update => pv.runUpdate p e
  | .op => pv.runOp p e
  | _ => pv.runBad p e

partial def Pv.runLet (pv0 : Pv) (p : Prog) (e : Nat) : IO (Pv × Array UInt64) := do   -- C: prove.c 1119-1124
  let x := p.exprs[e]!
  let (pv, v) ← pv0.run p x.a
  if Lin.isNo v then
    return (pv, v)
  let pv := pv.curSet x.var v
  let (pv, out) ← pv.run p x.b
  if Lin.isNo out then
    return (pv, out)
  return (pv.curSet x.var (Lin.const 0), out)

partial def Pv.runAssign (pv0 : Pv) (p : Prog) (e : Nat) : IO (Pv × Array UInt64) := do   -- C: prove.c 1125-1128
  let x := p.exprs[e]!
  let (pv, v) ← pv0.run p x.a
  if Lin.isNo v then
    return (pv, v)
  return (pv.curSet x.var v, Lin.const 0)

partial def Pv.runSeq (pv0 : Pv) (p : Prog) (e : Nat) : IO (Pv × Array UInt64) := do   -- C: prove.c 1129-1132
  let mut pv := pv0
  let mut out := Lin.const 0
  for a in p.exprs[e]!.args do
    let (q, v) ← pv.run p a
    pv := q
    out := v
    if Lin.isNo v then
      return (pv, v)
  return (pv, out)

partial def Pv.runIf (pv0 : Pv) (p : Prog) (e : Nat) : IO (Pv × Array UInt64) := do   -- C: prove.c 924-990
  let x := p.exprs[e]!
  let (pv1, c) ← pv0.run p x.a
  if Lin.isNo c then
    return (pv1, c)
  let f0 := pv1.nfacts
  let a0 := pv1.asp
  let vs := (Sc.of p pv1.vars.size 0 x.b x.c 0).vars   -- only what the branches assign can differ after them
  let pv2 ← pv1.alloc pv1.scanUnits
  let pv3 ← pv2.alloc (vs.size + 1)
  let m0 := pv3.saveSome vs
  let pv4 := pv3.assume c true
  let (pv5, vb) ← pv4.run p x.b
  if Lin.isNo vb then   -- only the other branch goes on
    let pv6 := ((pv5.pop f0).restoreSome vs m0).assume c false
    let pv7 := { pv6 with asp := a0 }
    if x.c != 0 then
      let r ← pv7.run p x.c
      return r
    return (pv7, Lin.const 0)
  let pv6 ← pv5.alloc (pv5.nfacts - f0)
  let st := pv6.segment f0
  let pv7 ← pv6.alloc (vs.size + 1)
  let mt := pv7.saveSome vs
  let mut pv := ((pv7.pop f0).restoreSome vs m0).assume c false
  let mut vc := Lin.const 0
  if x.c != 0 then
    let (q, v) ← pv.run p x.c
    pv := q
    vc := v
    if Lin.isNo v then   -- only the then-branch goes on: its facts stay
      pv := ((pv.pop f0).again st).restoreSome vs mt
      return ({ pv with asp := a0 }, vb)
  pv ← pv.alloc (pv.nfacts - f0)
  let se := pv.segment f0
  pv ← pv.alloc (vs.size + 1)
  let me := pv.saveSome vs
  pv := pv.pop f0
  pv ← pv.alloc (2 * vs.size + 2)
  pv ← pv.alloc (vs.size + 1)
  pv ← pv.alloc (vs.size / 4 + 2)
  let (q, out) := pv.join p e c vb vc vs st mt se me f0
  return ({ q with asp := a0 }, out)

/-- A loop is walked with guessed invariants until a turn drops none, then once more recording. -/
partial def Pv.runLoop (pv0 : Pv) (p : Prog) (e : Nat) : IO (Pv × Array UInt64) := do   -- C: prove.c 992-1058
  let x := p.exprs[e]!
  let a0 := pv0.asp
  let f0 := pv0.nfacts
  let sc := Sc.of p pv0.vars.size 0 x.a x.b x.c
  let vs := sc.vars
  let pv1 ← pv0.alloc pv0.scanUnits
  let pv2 ← pv1.alloc ((3 * vs.size + 32) * 144 / 112 + 1)
  let c0 := pv2.ncand
  let pv3 := pv2.guess p vs
  let fr := pv3.nlp
  let up := pv3.loop
  let pv4 := pv3.pushFrame e c0 (pv3.ncand - c0)
  let mut pv ← pv4.alloc pv4.vars.size
  let m0 := pv.cur
  let rec0 := pv.recording
  let mut mh := m0
  let mut fh := f0
  let mut ends := true
  while true do   -- the last time round is the one that counts
    pv := { pv with recording := pv.lw fr 3 != 0 && rec0, cur := m0 }
    pv := ((pv.pop f0).refresh p vs).loopTop p fr
    pv ← pv.alloc pv.vars.size
    mh := pv.cur
    fh := pv.nfacts
    pv := pv.lset fr 4 0
    pv := { pv with loop := fr + 1 }
    ends := true
    if x.a != 0 then
      let (q, c) ← pv.run p x.a
      pv := q
      ends := !Lin.isNo c
      if ends then
        pv := pv.assume c true
    if ends then
      let (q, v) ← pv.run p x.b
      pv := q
      if !Lin.isNo v then
        let mut post := true
        if x.c != 0 then
          let (q2, v2) ← pv.run p x.c
          pv := q2
          post := !Lin.isNo v2
        if post then
          pv := pv.turnEnd p fr
    pv := { pv with loop := up }
    if pv.lw fr 3 != 0 then
      break
    if pv.lw fr 4 == 0 then
      pv := pv.lset fr 3 1
  pv := { pv with recording := rec0 }
  if !sc.brk then   -- left only where the condition fails, with what was true at the top
    if x.a == 0 || !ends then
      return (pv.popFrame fr c0, Lin.no)
    pv := { pv with cur := mh }
    pv := pv.pop fh
    pv := { pv with recording := false }
    let (q, c) ← pv.run p x.a
    pv := { q with recording := rec0 }
    pv := pv.assume c false
  else   -- or from a break: what held at every one of them and at the top
    pv := { pv with cur := m0 }
    pv := (pv.pop f0).refresh p vs
    for i in [c0:c0 + pv.lw fr 2] do
      if pv.cw i 3 != 0 && pv.cw i 4 != 0 then
        let (q, row) := pv.candRow p i
        pv := if Lin.ok row 0 then q.fact row else q
  pv := pv.popFrame fr c0
  return ({ pv with asp := a0 }, Lin.const 0)

/-- A match: no join; a variable or a value that differs between the arms that come out is new. -/
partial def Pv.runMatch (pv0 : Pv) (p : Prog) (e : Nat) : IO (Pv × Array UInt64) := do   -- C: prove.c 1060-1102
  let x := p.exprs[e]!
  let f0 := pv0.nfacts
  let a0 := pv0.asp
  let mut pv ← pv0.alloc pv0.vars.size
  let m0 := pv.cur
  let mut fell := 0
  let mut differ := false
  let mut seg : Array UInt64 := Array.empty
  let mut m1 : Array UInt64 := Array.empty
  let mut v1 := Lin.const 0
  for arm in x.arms do
    pv := { pv with cur := m0 }
    pv := pv.pop f0
    for i in [0:arm.pats.size] do
      pv := pv.bind p arm.pats[i]! (pv.curGet p.exprs[x.args[i]!]!.var)
    let (q, v) ← pv.run p arm.body
    pv := q
    for pt in arm.pats do
      pv := pv.unbind p pt
    if Lin.isNo v then
      continue
    fell := fell + 1
    if fell == 1 then
      pv ← pv.alloc (pv.nfacts - f0)
      seg := pv.segment f0
      pv ← pv.alloc pv.vars.size
      m1 := pv.cur
      v1 := v
    else
      for i in [0:pv.vars.size] do
        if !Lin.eq m1 (i * 18) pv.cur (i * 18) then   -- two values: nothing is known
          m1 := m1.set! (i * 18 + 1) 10
      if !Lin.eq v 0 v1 0 then
        differ := true
  pv := pv.mark p e (Pv.total p e)
  pv := pv.pop f0
  if fell == 0 then
    return (pv, Lin.no)
  pv := { pv with cur := m1 }
  if fell == 1 then
    pv := pv.again seg
  for i in [0:pv.vars.size] do
    if pv.cur[i * 18 + 1]! == 10 then
      let (q, a) := pv.fresh p pv.vars[i]!.ty
      pv := q.curSet i (Lin.atom a)
  let mut out := v1
  if differ then
    let (q, a) := pv.fresh p x.ty
    pv := q
    out := Lin.atom a
  return ({ pv with asp := a0 }, out)

partial def Pv.runCont (pv0 : Pv) (p : Prog) : IO (Pv × Array UInt64) := do   -- C: prove.c 1140-1147
  let f := pv0.nfacts
  let a0 := pv0.asp
  let mut pv ← pv0.alloc pv0.vars.size
  let m := pv.cur
  let fr := pv.loop - 1
  let post := p.exprs[pv.lw fr 0]!.c
  let mut ok := true
  if post != 0 then
    let (q, v) ← pv.run p post
    pv := q
    ok := !Lin.isNo v
  if ok then
    pv := pv.turnEnd p fr
  pv := { pv with cur := m }
  pv := pv.pop f
  return ({ pv with asp := a0 }, Lin.no)

partial def Pv.runRet (pv0 : Pv) (p : Prog) (e : Nat) : IO (Pv × Array UInt64) := do   -- C: prove.c 1148-1150
  let (pv, v) ← pv0.run p p.exprs[e]!.a
  if !Lin.isNo v && p.exprs[e]!.block == pv.top then
    return (pv.leave p v, Lin.no)
  return (pv, Lin.no)

/-- A term-level `do` block. One left by a `return` keeps the facts of the path walked last (C fault
B1 of notes/prover.md 12). -/
partial def Pv.runBlock (pv0 : Pv) (p : Prog) (e : Nat) : IO (Pv × Array UInt64) := do   -- C: prove.c 1151-1168
  let x := p.exprs[e]!
  let a0 := pv0.asp
  let l := pv0.loop
  let pv1 ← pv0.alloc pv0.scanUnits
  let sc := Sc.of p pv1.vars.size e x.a 0 0
  let pv2 := { pv1 with loop := 0 }
  let (q, v) ← pv2.run p x.a
  let mut pv := { q with loop := l }
  let mut out := v
  if e != pv.top && sc.ret then   -- left from several places: nothing is known of what it changed or of its value
    -- C fault: the facts of the path walked last stay (B1)
    pv := pv.refresh p sc.vars
    let (q2, a) := pv.fresh p x.ty
    pv := q2
    out := Lin.atom a
  if e == pv.top && !Lin.isNo v then
    pv := pv.leave p v
  if sc.ret && Lin.isNo out then
    out := Lin.const 0
  return ({ pv with asp := a0 }, out)

partial def Pv.runCall (pv0 : Pv) (p : Prog) (e : Nat) : IO (Pv × Array UInt64) := do   -- C: prove.c 1169-1184
  let x := p.exprs[e]!
  let a0 := pv0.asp
  let mut pv ← pv0.alloc (x.args.size + 1)
  let np := x.args.size
  let mut ms : Array UInt64 := Array.replicate ((np + 1) * 18) (0 : UInt64)
  for i in [0:np] do
    let a := x.args[i]!
    let (q, v) ← pv.run p a
    pv := q
    if Lin.isNo v then
      return (pv, v)
    let (q2, m) := pv.measure p p.exprs[a]!.ty v
    pv := q2
    if Lin.ok m 0 then
      ms := Lin.put ms i m
  let (q, r) := pv.fresh p x.ty
  pv := q
  let f := x.fn
  if pv.ctw f 0 != 0 && np == p.funcs[f]!.ptypes.size then   -- the callee's contract
    let (q2, cnt) := pv.claimsCheck (pv.ctw f 1).toNat (pv.ctw f 2).toNat ms
    pv := q2.ctset f 5 (q2.ctw f 5 + cnt)
    if pv.ctw f 4 != 0 then
      let (q3, m) := pv.measure p x.ty (Lin.atom r)
      pv := q3
      if Lin.ok m 0 then
        pv := pv.claimsAssume (pv.ctw f 3).toNat (pv.ctw f 4).toNat (Lin.put ms np m)
  else
    pv := pv.openType p x.ty
  return ({ pv with asp := a0 }, Lin.atom r)

partial def Pv.runCtor (pv0 : Pv) (p : Prog) (e : Nat) : IO (Pv × Array UInt64) := do   -- C: prove.c 1185-1195
  let x := p.exprs[e]!
  let a0 := pv0.asp
  let mut pv ← pv0.alloc (x.args.size / 16 + 1)
  let mut ats : Array UInt64 := Array.empty
  for i in [0:x.args.size] do
    let a := x.args[i]!
    let (q, v) ← pv.run p a
    pv := q
    if Lin.isNo v then
      return (pv, v)
    let (q2, t) := pv.atomOf v
    pv := q2
    ats := ats.push t
    if x.kind == EK.ctor then   -- a constructor's field is held to what is kept of it
      pv := pv.fieldCheck p x.ty.toUInt64 x.num i.toUInt64 p.exprs[a]!.ty v
  let kind := if x.kind == EK.ctor then A.ctor else A.arrlit
  let (q, t) := pv.term kind x.num x.ty.toUInt64 ats Array.empty Lin.inf
  return ({ q with asp := a0 }, Lin.atom t)

partial def Pv.runProj (pv0 : Pv) (p : Prog) (e : Nat) : IO (Pv × Array UInt64) := do   -- C: prove.c 1196-1199
  let x := p.exprs[e]!
  let (pv, v) ← pv0.run p x.a
  if Lin.isNo v then
    return (pv, v)
  let (pv, a) := pv.atomOf v
  return pv.proj a x.num x.num2 p x.ty p.exprs[x.a]!.ty

partial def Pv.runUpdate (pv0 : Pv) (p : Prog) (e : Nat) : IO (Pv × Array UInt64) := do   -- C: prove.c 1200-1208
  let x := p.exprs[e]!
  let (pv1, v0) ← pv0.run p x.a
  if Lin.isNo v0 then
    return (pv1, v0)
  let mut pv := pv1
  let mut out := v0
  for i in [0:x.args.size] do
    let (q, v) ← pv.run p x.args[i]!
    pv := q
    if Lin.isNo v then
      return (pv, v)
    pv := pv.fieldCheck p x.ty.toUInt64 0 x.fields[i]!.toUInt64 p.exprs[x.args[i]!]!.ty v
    -- C order: out, then the value (left to right, as gcc and clang evaluate the compound literal)
    let (q2, ao) := pv.atomOf out
    let (q3, av) := q2.atomOf v
    let (q4, u) := q3.term A.upd x.fields[i]!.toUInt64 0 #[ao, av] Array.empty Lin.inf
    pv := q4
    out := Lin.atom u
  return (pv, out)

/-- An operation: every operand is walked, and its atom made, before anything else. -/
partial def Pv.runOp (pv0 : Pv) (p : Prog) (e : Nat) : IO (Pv × Array UInt64) := do   -- C: prove.c 808-818
  let x := p.exprs[e]!
  let mut pv := pv0
  let mut vs : Array UInt64 := Array.empty
  let mut ats : Array UInt64 := Array.empty
  for i in [0:x.args.size] do
    let (q, v) ← pv.run p x.args[i]!
    pv := q
    if Lin.isNo v then
      return (pv, v)
    if i < 5 then
      vs := Lin.put vs i v
    if i < 8 then
      let (q2, a) := pv.atomOf v
      pv := q2
      ats := ats.push a
  return pv.opValue p e vs ats

end

-- ---------------------------------------------------------------- bodies, outcome (prove.c 1214-1424)
partial def Prove.clear (p : Prog) (s0 : ByteArray) (e : Nat) : ByteArray := Id.run do   -- C: prove.c 1261-1267
  if e == 0 then
    return s0
  let x := p.exprs[e]!
  let mut s := Prove.clear p (Prove.clear p (Prove.clear p (s0.set! e 0) x.a) x.b) x.c
  for a in x.args do
    s := Prove.clear p s a
  for arm in x.arms do
    s := Prove.clear p s arm.body
  return s

/-- The debug build's `ptrace:PREFIX`: on for a walk of a function or constant so named. -/
def Pv.trStart (pv0 : Pv) (on : Bool) (pre : ByteArray) (name : ByteArray) : Pv :=
  let pv := { pv0 with trOn := on && Bytes.starts name pre }
  pv.trLine (("w ".toUTF8 ++ name).push 10)

/-- One walk of a function's body (`f`) or of a constant's initialiser (`g`). -/
def Pv.walk (pv0 : Pv) (p : Prog) (f : Nat) (body : Nat) (vars : Array Var) (g : Nat) : IO Pv := do   -- C: prove.c 1269-1286
  let top := if p.exprs[body]!.kind == EK.block then body else 0
  let row0 : Array UInt64 := Array.replicate 12 (0 : UInt64)
  let chains : Array UInt64 := Array.replicate 4096 (0 : UInt64)
  let cur : Array UInt64 := Array.replicate (vars.size * 18) (0 : UInt64)
  let pv1 := { pv0 with terms := row0, buckets := chains, pool := Array.empty, lins := Array.empty, defs := Array.empty }
  let pv1 := { pv1 with nfacts := 0, dead := 0, asp := 0, vars := vars, cur := cur, curf := f, curg := g, top := top }
  let pv1 := { pv1 with walkId := pv1.walkId + 1 }
  let mut pv ← pv1.alloc (vars.size + 1)
  --T:pt let l ← Dbg.list
  --T:pt pv := pv.trStart (Dbg.find l "ptrace:".toUTF8 true != 0) (Dbg.value l "ptrace:".toUTF8) (p.names.get (if f != 0 then p.funcs[f]!.name else p.globals[g]!.name))
  let np := if f != 0 then p.funcs[f]!.ptypes.size else 0
  pv ← pv.alloc (np + 1)
  let mut pm : Array UInt64 := Array.replicate ((np + 1) * 18) (0 : UInt64)
  for i in [0:vars.size] do
    if vars[i]!.isParam then
      let (q, a) := pv.fresh p vars[i]!.ty
      pv := q.curSet i (Lin.atom a)
      if f != 0 then   -- the parameters' measures (an array's size gets its atom here)
        let (q2, m) := pv.measure p vars[i]!.ty (pv.curGet i)
        pv := q2
        pm := Lin.put pm vars[i]!.slot (if Lin.ok m 0 then m else Lin.const 0)
  pv := { pv with pm := pm }
  if f != 0 && pv.ctw f 0 != 0 then
    pv := pv.claimsAssume (pv.ctw f 1).toNat (pv.ctw f 2).toNat pm
  let s := pv.safe
  pv := { pv with safe := ByteArray.empty, loop := 0, recording := true }
  pv := { pv with safe := Prove.clear p s body }
  let (q, out) ← pv.run p body
  pv := q
  if !Lin.isNo out && top == 0 then
    pv := pv.leave p out
  --T:pt Dbg.out pv.tr
  --T:pt pv := { pv with tr := ByteArray.empty }
  return pv

def Prove.cat (a0 : Array UInt64) (b : Array UInt64) : Array UInt64 := Id.run do
  let mut a := a0
  for w in b do
    a := a.push w
  return a

/-- Function `f`'s claims about its arguments (at most 64) and its result (at most 32). -/
def Pv.contract (pv0 : Pv) (p : Prog) (f : Nat) : Pv := Id.run do   -- C: prove.c 1302-1341
  let fn := p.funcs[f]!
  let np := fn.ptypes.size
  let rt := fn.ret
  let m1 : UInt64 := 0xffffffffffffffff
  let mut pv := pv0
  let pre0 := pv.cl.size / 13
  let mut pre : Array UInt64 := Array.empty   -- 9 words a claim: kind n slots ks c
  for i in [0:np] do
    let t := fn.ptypes[i]!
    let iw := i.toUInt64
    if Pv.isArr p t then
      pre := Prove.cat pre #[Cl.lo, 1, iw, 0, 0, 1, 0, 0, 0, Cl.hi, 1, iw, 0, 0, m1, 0, 0, 0]
    if !p.tyIsInt t then
      continue
    if Pv.typeUb p t == Lin.inf then
      pre := Prove.cat pre #[Cl.ladder, 1, iw, 0, 0, m1, 0, 0, 15]
    for j in [0:np] do
      if !Pv.isArr p fn.ptypes[j]! then
        continue
      let jw := j.toUInt64
      pre := Prove.cat pre #[Cl.rel, 2, jw, iw, 0, 1, m1, 0, m1, Cl.rel, 2, jw, iw, 0, 1, m1, 0, 0]   -- an index into it, a place in it
      for r in [i + 1:np] do
        if p.tyIsInt fn.ptypes[r]! then   -- a stretch of it
          pre := Prove.cat pre #[Cl.rel, 3, jw, iw, r.toUInt64, 1, m1, m1, 0]
  let mut post : Array UInt64 := Array.empty
  let nw := np.toUInt64
  if p.tyIsInt rt then
    if Pv.typeUb p rt == Lin.inf then
      post := Prove.cat post #[Cl.ladder, 1, nw, 0, 0, m1, 0, 0, 15]
    for j in [0:np] do
      let a := Pv.isArr p fn.ptypes[j]!
      if a then
        post := Prove.cat post #[Cl.rel, 2, j.toUInt64, nw, 0, 1, m1, 0, m1]
      if a || p.tyIsInt fn.ptypes[j]! then
        post := Prove.cat post #[Cl.rel, 2, j.toUInt64, nw, 0, 1, m1, 0, 0]
  else if Pv.isArr p rt then
    post := Prove.cat post #[Cl.lo, 1, nw, 0, 0, 1, 0, 0, 0, Cl.hi, 1, nw, 0, 0, m1, 0, 0, 0]
    for j in [0:np] do
      if Pv.isArr p fn.ptypes[j]! || p.tyIsInt fn.ptypes[j]! then
        post := Prove.cat post #[Cl.rel, 2, nw, j.toUInt64, 0, 1, m1, 0, 0, Cl.rel, 2, j.toUInt64, nw, 0, 1, m1, 0, 0]
  let npre := if pre.size / 9 < 64 then pre.size / 9 else 64
  let npost := if post.size / 9 < 32 then post.size / 9 else 32
  for k in [0:npre + npost] do
    let w := if k < npre then pre else post
    let o := (if k < npre then k else k - npre) * 9
    pv := pv.putClaim (pre0 + k) w[o]! w[o + 1]! w[o + 2]! w[o + 3]! w[o + 4]! w[o + 5]! w[o + 6]! w[o + 7]! w[o + 8]!
  let nm := p.names.get fn.name
  let npre2 := if nm == "main".toUTF8 || Bytes.starts nm "Rt.".toUTF8 then 0 else npre
  pv := ((pv.ctset f 0 1).ctset f 1 pre0.toUInt64).ctset f 2 npre2.toUInt64
  return (pv.ctset f 3 (pre0 + npre).toUInt64).ctset f 4 npost.toUInt64

/-- The functions `e` calls go to the callee list of `f` (0: none, for a constant's initialiser); one
reached other than by a call can be handed anything, so nothing is claimed of its arguments. -/
partial def Pv.callees (pv0 : Pv) (p : Prog) (f : Nat) (e : Nat) : Pv := Id.run do   -- C: prove.c 1290-1300
  if e == 0 then
    return pv0
  let x := p.exprs[e]!
  let mut pv := pv0
  if x.fn != 0 && x.kind != EK.call && pv.ctw x.fn 0 != 0 then
    pv := pv.ctset x.fn 2 0
  if x.fn != 0 && x.kind == EK.call && f != 0 then
    let cs := pv.calls
    pv := { pv with calls := Array.empty }
    pv := { pv with calls := cs.push x.fn.toUInt64 }
    pv := pv.ctset f 10 (pv.ctw f 10 + 1)
  pv := ((pv.callees p f x.a).callees p f x.b).callees p f x.c
  for a in x.args do
    pv := pv.callees p f a
  for arm in x.arms do
    pv := pv.callees p f arm.body
  return pv

partial def Prove.belowIndex (p : Prog) (k0 : ByteArray) (e : Nat) : ByteArray :=   -- C: prove.c 1357-1361
  let x := p.exprs[e]!
  if x.kind != EK.op || p.tys[p.tyStrip x.ty]!.kind != TK.nat || (x.op != Op.add && x.op != Op.mul) then k0
  else Prove.belowIndex p (Prove.belowIndex p (k0.set! e 1) (x.argAt 0)) (x.argAt 1)

/-- Inside an index Lean's kernel proved below an array's size, every sum and product on the way down
is at most the index. -/
partial def Prove.kernelSums (p : Prog) (k0 : ByteArray) (e : Nat) : ByteArray := Id.run do   -- C: prove.c 1362-1369
  if e == 0 then
    return k0
  let x := p.exprs[e]!
  let mut k := k0
  if x.kind == EK.op && k[e]! != 0 && (x.op == Op.arrGet || x.op == Op.baGet || x.op == Op.arrSet || x.op == Op.baSet) then
    k := Prove.belowIndex p k (x.argAt 1)
  k := Prove.kernelSums p (Prove.kernelSums p (Prove.kernelSums p k x.a) x.b) x.c
  for a in x.args do
    k := Prove.kernelSums p k a
  for arm in x.arms do
    k := Prove.kernelSums p k arm.body
  return k

/-- The functions code can still reach once inlining is done. -/
partial def Prove.reach (p : Prog) (r0 : ByteArray) (e : Nat) : ByteArray := Id.run do   -- C: prove.c 1344-1353
  if e == 0 then
    return r0
  let x := p.exprs[e]!
  let mut r := r0
  if x.fn != 0 && r[x.fn]! == 0 then
    r := Prove.reach p (r.set! x.fn 1) p.funcs[x.fn]!.body
  r := Prove.reach p (Prove.reach p (Prove.reach p r x.a) x.b) x.c
  for a in x.args do
    r := Prove.reach p r a
  for arm in x.arms do
    r := Prove.reach p r arm.body
  return r

def Prove.opKind (p : Prog) (x : Expr) : Nat :=   -- C: prove.c 1219-1224
  match x.op with
  | .arrGet | .baGet | .arrSet | .baSet | .baPutLe | .vec => 0
  | .add | .mul | .shl => if p.tys[p.tyStrip x.ty]!.kind == TK.nat then 1 else 5
  | .optGet => 2
  | .panic => 4
  | _ => 5

/-- The class of check of a node (C's -1 is 5). -/
def Prove.checkKind (p : Prog) (x : Expr) : Nat :=   -- C: prove.c 1215-1226
  if x.kind == EK.mtch then 3 else if x.kind != EK.op then 5 else Prove.opKind p x

def Prove.kindName (k : Nat) : ByteArray :=   -- C: prove.c 1227
  if k == 0 then "index within bounds".toUTF8 else if k == 1 then "Nat within 64 bits".toUTF8
  else if k == 2 then "Option.get! on some".toUTF8 else if k == 3 then "match complete".toUTF8
  else "panic! not reached".toUTF8

def Prove.bump (a : Array Nat) (k : Nat) : Array Nat := a.set! k (a[k]! + 1)

def Prove.anyPrefix (name : ByteArray) (pres : Array ByteArray) : Bool := Id.run do
  for pre in pres do
    if Bytes.starts name pre then
      return true
  return false

/-- The counters and the lines of one check of class `k`. -/
def Prove.tallyOne (po0 : ProveOut) (p : Prog) (o : Options) (e k : Nat) (name file : ByteArray) : IO ProveOut := do   -- C: prove.c 1232-1255
  let tt := po0.total
  let mut po := { po0 with total := Array.empty }
  po := { po with total := Prove.bump tt k }
  let safe := po.safe[e]!
  if k == 3 && safe == 1 then   -- Lean refuses a match that misses a case, and its kernel checks the match it builds
    let kb := po.kernel
    po := { po with kernel := ByteArray.empty }
    po := { po with kernel := kb.set! e 1 }
  let kern := po.kernel[e]! != 0
  if kern then
    let b := po.byKernel
    po := { po with byKernel := Array.empty }
    po := { po with byKernel := Prove.bump b k }
  let pos := Bytes.dec (file.push 58) p.exprs[e]!.line
  let tail := Prove.kindName k ++ " (in ".toUTF8 ++ name ++ ")\n".toUTF8
  if k <= 1 && !kern && Prove.anyPrefix name o.kernel && (k == 0 || safe != 1) then   -- a bound Lean's kernel should have checked, or a sum leanc could not show
    po := { po with missed := po.missed + 1 }
    LeancHost.err (pos ++ ": not proven by Lean's kernel: ".toUTF8 ++ tail)
  if safe == 1 || kern then
    let d := po.done
    po := { po with done := Array.empty }
    po := { po with done := Prove.bump d k }
  else
    let must := Prove.anyPrefix name o.proven
    if must then
      po := { po with missed := po.missed + 1 }
    if must || (o.hasUnproven && Bytes.starts name o.unproven) then
      LeancHost.err (pos ++ ": not proven: ".toUTF8 ++ tail)
  return po

partial def Prove.tally (po0 : ProveOut) (p : Prog) (o : Options) (e : Nat) (name file : ByteArray) : IO ProveOut := do   -- C: prove.c 1229-1259
  if e == 0 then
    return po0
  let x := p.exprs[e]!
  let k := Prove.checkKind p x
  let mut po := po0
  if k < 5 then
    po ← Prove.tallyOne po p o e k name file
  po ← Prove.tally po p o x.a name file
  po ← Prove.tally po p o x.b name file
  po ← Prove.tally po p o x.c name file
  for a in x.args do
    po ← Prove.tally po p o a name file
  for arm in x.arms do
    po ← Prove.tally po p o arm.body name file
  return po

def Prove.fileOf (p : Prog) (node : Nat) : ByteArray :=
  if node != 0 then p.names.get p.nodes[node]!.file else ByteArray.empty

/-- The sum of the post-claim versions of `f`'s callees, and of the versions of what its last walk
read of kept fields and constants (C: prove.c 1404-1407). -/
def Pv.seen (pv : Pv) (f : Nat) : UInt64 × UInt64 := Id.run do
  let mut sum : UInt64 := 0
  let mut kept : UInt64 := 0
  let k0 := (pv.ctw f 11).toNat
  for k in [k0:k0 + (pv.ctw f 12).toNat] do
    kept := kept + pv.kw pv.kl[k]!.toNat 4
  let c0 := (pv.ctw f 9).toNat
  for k in [c0:c0 + (pv.ctw f 10).toNat] do
    let c := pv.calls[k]!.toNat
    if pv.ctw c 0 != 0 then
      sum := sum + pv.ctw c 6
  return (sum, kept)

/-- The whole-program prover: contracts, then rounds of walks until no claim changes, twice (C:
prove.c 1385-1415). The walks and the rounds. -/
def Prove.rounds (pv0 : Pv) (p : Prog) : IO (Pv × Nat × Nat) := do
  let mut pv := pv0
  for f in p.work do
    if p.funcs[f]!.body != 0 then
      pv := pv.contract p f
  for f in p.work do
    if p.funcs[f]!.body != 0 then
      pv := pv.ctset f 9 (pv.calls.size).toUInt64
      pv := pv.callees p f p.funcs[f]!.body
  for g in p.gwork do
    pv := pv.callees p 0 p.globals[g]!.init
  let mut before : UInt64 := 0xffffffffffffffff
  let mut nwalks := 0
  let mut nrounds := 0
  while true do
    if before == pv.bumps then   -- the sizes have settled: now every claim is held to every caller and return
      if pv.strict then
        break
      pv := { pv with strict := true }
      for f in p.work do
        if p.funcs[f]!.body != 0 then
          pv := pv.ctset f 14 0
    before := pv.bumps
    nrounds := nrounds + 1
    for f in p.work do
      let fn := p.funcs[f]!
      if fn.body == 0 then
        continue
      let (sum, kept) := pv.seen f
      let pre := pv.ctw f 5
      if pv.ctw f 14 != 0 && pre == pv.ctw f 7 && sum == pv.ctw f 8 && kept == pv.ctw f 13 then
        continue
      pv := ((pv.ctset f 11 (pv.kl.size).toUInt64).ctset f 12 0).ctset f 13 0
      --T if (← Dbg.on "walks".toUTF8) then Dbg.out (Bytes.dec ("walk round=".toUTF8) nrounds ++ (if pv.strict then " strict=1 ".toUTF8 else " strict=0 ".toUTF8) ++ p.names.get fn.name ++ "\n".toUTF8)
      pv ← pv.walk p f fn.body fn.vars 0
      nwalks := nwalks + 1
      pv := ((pv.ctset f 14 1).ctset f 7 pre).ctset f 8 sum
    for g in p.gwork do
      let gl := p.globals[g]!
      pv ← pv.walk p 0 gl.init gl.vars g
  return (pv, nwalks, nrounds)

/-- Marks the runtime checks that can never fire; writes the `not proven` lines and the walk line. -/
def Prove.run (p : Prog) (o : Options) : IO ProveOut := do   -- C: prove.c 1371-1424
  let mut kern := p.kernel
  for f in p.work do
    kern := Prove.kernelSums p kern p.funcs[f]!.body
  for g in p.gwork do
    kern := Prove.kernelSums p kern p.globals[g]!.init
  let mut reached := Live.zeros p.funcs.size
  for f in p.work do
    let nm := p.names.get p.funcs[f]!.name
    if reached[f]! == 0 && (nm == "main".toUTF8 || Bytes.starts nm "Rt.".toUTF8) then
      reached := Prove.reach p (reached.set! f 1) p.funcs[f]!.body
  for g in p.gwork do
    reached := Prove.reach p reached p.globals[g]!.init
  let mut pv := Pv.init p.exprs.size p.funcs.size o.whole
  if !o.whole then
    for f in p.work do   -- each function by itself, once
      let fn := p.funcs[f]!
      if fn.body != 0 then
        pv ← pv.walk p f fn.body fn.vars 0
    for g in p.gwork do
      let gl := p.globals[g]!
      pv ← pv.walk p 0 gl.init gl.vars g
  let mut nwalks := 0
  let mut nrounds := 0
  if o.whole then
    let (q, w, r) ← Prove.rounds pv p
    pv := q
    nwalks := w
    nrounds := r
  --T if (← Dbg.on "walks".toUTF8) then Dbg.out (Bytes.dec (Bytes.dec "== walks total=".toUTF8 nwalks ++ " rounds=".toUTF8) nrounds ++ "\n".toUTF8)
  if o.verbose && o.whole then
    let b := Bytes.dec (Bytes.dec "leanc: prover: ".toUTF8 nwalks ++ " walks of ".toUTF8) p.work.size
    LeancHost.err (Bytes.dec (b ++ " functions in ".toUTF8) nrounds ++ " rounds\n".toUTF8)
  let zeros : Array Nat := #[0, 0, 0, 0, 0]
  let mut po : ProveOut := ⟨pv.safe, kern, reached, zeros, zeros, zeros, 0⟩
  for f in p.work do   -- a function every use of which was inlined has no code that runs
    let fn := p.funcs[f]!
    if fn.body != 0 && reached[f]! != 0 then
      po ← Prove.tally po p o fn.body (p.names.get fn.name) (Prove.fileOf p fn.node)
  for g in p.gwork do
    let gl := p.globals[g]!
    po ← Prove.tally po p o gl.init (p.names.get gl.name) (Prove.fileOf p gl.node)
  return po

end Leanc
