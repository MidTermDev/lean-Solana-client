import Leanc.Lin
import Leanc.Live
/-! The prover's state and what the walk asks of it (C: prove.c 38-80, 149-255, 328-424, 594-806):
atoms, facts, `gather` and `prove`, conditions, measures, arithmetic, fields and patterns, the loop
candidates, `scan`. Pure: each function takes the state `Pv` and gives it back.

`Pv` is C's statics as flat tables (plan 4.5). An atom is 12 words of `terms` (`kind num ptr nargs args
lin ub lb def ndef head next`, row 0 unused). A form is 18 words (`Lin.lean`): an array of its own when
it is a value, at `18 · i` of `lins`, `defs`, `facts`, `cur`. A form with `n = 10` (`Lin.no`) is no form:
a walk that does not come out, a value with no measure, a variable that two arms of a `match` leave with
two values (C: `n = -1`). C's `Term.ptr` is a type id, a constant's id + 2^32 or an expression's id +
2^33. C's arena is only counted (`asp`, in its units of 112 bytes), for its limit; what C keeps there is
an array of its own here. -/
namespace Leanc

def A.fresh : UInt64 := 1   -- C: A_FRESH … A_ITE, the kinds of atom
def A.lin : UInt64 := 2
def A.glob : UInt64 := 3
def A.str : UInt64 := 4
def A.size : UInt64 := 5
def A.proj : UInt64 := 6
def A.upd : UInt64 := 7
def A.ctor : UInt64 := 8
def A.arrlit : UInt64 := 9
def A.op : UInt64 := 10
def A.ite : UInt64 := 11

/-- C's `OP_*` number, as an A_OP atom keeps it. -/
def Op.n (o : Op) : UInt64 := (Op.code o).toUInt64

def Lin.no : Array UInt64 := (Lin.const 0).set! 1 10
def Lin.isNo (l : Array UInt64) : Bool := l[1]! == 10
/-- A single atom with coefficient 1 and no constant. -/
def Lin.plain (l : Array UInt64) : Bool := l[1]! == 1 && l[10]! == 1 && l[0]! == 0

/-- The form at word `off` of a table, as a value of its own. -/
def Lin.getAt (a : Array UInt64) (off : Nat) : Array UInt64 := Lin.copy (Array.replicate 18 (0 : UInt64)) 0 a off
def Lin.get (a : Array UInt64) (i : Nat) : Array UInt64 := Lin.getAt a (i * 18)

/-- The form `l` written at `18 · i` of a table, which grows to hold it. -/
def Lin.put (a0 : Array UInt64) (i : Nat) (l : Array UInt64) : Array UInt64 := Id.run do
  let mut a := a0
  while a.size < i * 18 + 18 do
    a := a.push (0 : UInt64)
  return Lin.copy a (i * 18) l 0

/-- The prover's state (C: the statics of prove.c). -/
structure Pv where
  terms : Array UInt64     -- 12 words an atom: kind num ptr nargs args lin ub lb def ndef head next
  buckets : Array UInt64   -- 4096 chains through `next` of the atoms that are looked up (not A_FRESH)
  pool : Array UInt64      -- the atoms' arguments
  lins : Array UInt64      -- the forms of the A_LIN atoms
  defs : Array UInt64      -- rows that hold of an atom wherever it is met
  facts : Array UInt64     -- the rows true on the path walked; the first `nfacts` hold
  nfacts : Nat
  links : Array UInt64     -- 8 words a fact: for each of its atoms, the next older fact with it + 1
  dead : Nat               -- index + 1 of a fact that cannot hold; 0 none
  r0 : Array UInt64        -- the elimination's two buffers (C: rows)
  r1 : Array UInt64
  stamp : Array UInt64     -- gather: the call that last took each fact
  now : UInt64
  asp : Nat                -- what C's arena holds, in its units
  cur : Array UInt64       -- the value of every variable of the body, a form each
  vars : Array Var         -- the body's variables (read only)
  recording : Bool         -- marks are written
  created : Bool           -- the last `term` made a new atom
  safe : ByteArray         -- per expression: 0, 1 proven, 2 not proven
  top : Nat                -- the body when it is a block: a return to it leaves the function
  curf : Nat               -- the function walked, or the constant; 0 none
  curg : Nat
  loop : Nat               -- the innermost loop walked: its frame + 1; 0 none
  lps : Array Nat          -- 5 words a loop frame: expression, first candidate, candidates, last, dropped
  nlp : Nat
  cands : Array UInt64     -- 25 words a candidate: kind v u+1 live exits konst raised, then its base
  ncand : Nat
  tr : ByteArray           -- the debug build's trace (ptrace); the product never writes it
  trOn : Bool
  whole : Bool             -- the whole-program prover (C: opt_whole); the fields below are its own
  strict : Bool            -- every claim is held to every caller and return (C: strict)
  bumps : UInt64           -- claims changed so far
  walkId : UInt64          -- walks so far, of functions and constants
  pm : Array UInt64        -- the parameters' measures, then the result's: a form each
  cl : Array UInt64        -- 13 words a claim: kind n slot0..2 k0..2 c live set level tries
  kp : Array UInt64        -- 8 words a kept row (row 0 unused): t tag field n ver stamp next claim
  kb : Array UInt64        -- 1024 chains through `next` of the kept rows
  ct : Array UInt64        -- 15 words a function: has preAt npre postAt npost preVer postVer
                           -- seenPre seenSum callAt ncall keptAt nkept seenKept walked
  calls : Array UInt64     -- the callee lists, one stretch a function
  kl : Array UInt64        -- the kept lists of the last walks, one stretch a function
  opened : Array UInt64    -- types whose values also come from outside the program
  deriving Inhabited

def Pv.init (nexprs nfuncs : Nat) (whole : Bool) : Pv :=
  ⟨Array.empty, Array.replicate 4096 (0 : UInt64), Array.empty, Array.empty, Array.empty, Array.empty, 0,
   Array.empty, 0, Array.replicate Lin.bufWords (0 : UInt64), Array.replicate Lin.bufWords (0 : UInt64),
   Array.empty, 0, 0, Array.empty, Array.empty, false, false, Live.zeros nexprs, 0, 0, 0, 0, Array.empty, 0,
   Array.empty, 0, ByteArray.empty, false, whole, false, 0, 0, Array.empty, Array.empty,
   Array.replicate 8 (0 : UInt64), Array.replicate 1024 (0 : UInt64), Array.replicate (nfuncs * 15) (0 : UInt64),
   Array.empty, Array.empty, Array.empty⟩

def Pv.tw (pv : Pv) (t : UInt64) (w : Nat) : UInt64 := pv.terms[t.toNat * 12 + w]!

def Pv.tset (pv0 : Pv) (t : UInt64) (w : Nat) (v : UInt64) : Pv :=
  let a := pv0.terms
  let pv := { pv0 with terms := Array.empty }
  { pv with terms := a.set! (t.toNat * 12 + w) v }

/-- Argument `i` of atom `t` (0 past its arguments). -/
def Pv.arg (pv : Pv) (t : UInt64) (i : Nat) : UInt64 :=
  if i < (pv.tw t 3).toNat then pv.pool[(pv.tw t 4).toNat + i]! else 0

def Pv.curGet (pv : Pv) (v : Nat) : Array UInt64 := Lin.get pv.cur v

def Pv.curSet (pv0 : Pv) (v : Nat) (l : Array UInt64) : Pv :=
  let a := pv0.cur
  let pv := { pv0 with cur := Array.empty }
  { pv with cur := Lin.copy a (v * 18) l 0 }

def Pv.setSafe (pv0 : Pv) (e : Nat) (v : UInt8) : Pv :=
  let a := pv0.safe
  let pv := { pv0 with safe := ByteArray.empty }
  { pv with safe := a.set! e v }

def Pv.clw (pv : Pv) (i : Nat) (w : Nat) : UInt64 := pv.cl[i * 13 + w]!

def Pv.clset (pv0 : Pv) (i : Nat) (w : Nat) (v : UInt64) : Pv :=
  let a := pv0.cl
  let pv := { pv0 with cl := Array.empty }
  { pv with cl := a.set! (i * 13 + w) v }

def Pv.kw (pv : Pv) (f : Nat) (w : Nat) : UInt64 := pv.kp[f * 8 + w]!

def Pv.kset (pv0 : Pv) (f : Nat) (w : Nat) (v : UInt64) : Pv :=
  let a := pv0.kp
  let pv := { pv0 with kp := Array.empty }
  { pv with kp := a.set! (f * 8 + w) v }

def Pv.ctw (pv : Pv) (f : Nat) (w : Nat) : UInt64 := pv.ct[f * 15 + w]!

def Pv.ctset (pv0 : Pv) (f : Nat) (w : Nat) (v : UInt64) : Pv :=
  let a := pv0.ct
  let pv := { pv0 with ct := Array.empty }
  { pv with ct := a.set! (f * 15 + w) v }

def Pv.cw (pv : Pv) (i : Nat) (w : Nat) : UInt64 := pv.cands[i * 25 + w]!

def Pv.cset (pv0 : Pv) (i : Nat) (w : Nat) (v : UInt64) : Pv :=
  let a := pv0.cands
  let pv := { pv0 with cands := Array.empty }
  { pv with cands := a.set! (i * 25 + w) v }

def Pv.lw (pv : Pv) (fr : Nat) (w : Nat) : Nat := pv.lps[fr * 5 + w]!

def Pv.lset (pv0 : Pv) (fr : Nat) (w : Nat) (v : Nat) : Pv :=
  let a := pv0.lps
  let pv := { pv0 with lps := Array.empty }
  { pv with lps := a.set! (fr * 5 + w) v }

-- ---------------------------------------------------------------- the debug build's trace (EXPORT.md 6)
def Pv.trForm (b : ByteArray) (l : Array UInt64) : ByteArray := Id.run do
  let mut o := Bytes.dec ((Bytes.dec (b.push 32) l[0]!.toNat).push 32) l[1]!.toNat
  for j in [0:Lin.len l 0] do
    o := Bytes.dec ((Bytes.dec (o.push 32) l[2 + j]!.toNat).push 32) l[10 + j]!.toNat
  return o

def Pv.trLine (pv0 : Pv) (b : ByteArray) : Pv :=
  if !pv0.trOn then pv0
  else
    let t := pv0.tr
    let pv := { pv0 with tr := ByteArray.empty }
    { pv with tr := t ++ b }

def Pv.trAtom (pv : Pv) (t : UInt64) : Pv := Id.run do
  if !pv.trOn then
    return pv
  let mut b := Bytes.dec ("a ".toUTF8) t.toNat
  for w in [0:3] do
    b := Bytes.dec (b.push 32) (if w == 2 then pv.tw t 6 else pv.tw t w).toNat
  b := Bytes.dec (b.push 32) (pv.tw t 3).toNat
  for i in [0:(pv.tw t 3).toNat] do
    b := Bytes.dec (b.push 32) (pv.arg t i).toNat
  if pv.tw t 0 == A.lin then
    b := Pv.trForm b (Lin.get pv.lins (pv.tw t 5).toNat)
  else
    b := b ++ " 0 0".toUTF8
  return pv.trLine (b.push 10)

-- ---------------------------------------------------------------- atoms (prove.c 149-231)
/-- The atom of this key: the one made before or a new one (`created`); an A_FRESH atom is always new.
`lin`: the form of an A_LIN atom, empty for any other kind. -/
def Pv.term (pv0 : Pv) (kind num ptr : UInt64) (args : Array UInt64) (lin : Array UInt64) (ub : UInt64) : Pv × UInt64 := Id.run do   -- C: prove.c 150-181
  let mut h : UInt64 := ((kind * 0x9E3779B97F4A7C15) ^^^ (num * 0xC2B2AE3D27D4EB4F)) ^^^ ptr
  for a in args do
    h := h * 1000003 + a
  if lin.size != 0 then
    h := h ^^^ lin[0]!
    for j in [0:Lin.len lin 0] do
      h := h * 31 + lin[2 + j]! * 7 + lin[10 + j]!
  let b := ((h ^^^ (h >>> 31)) &&& 4095).toNat
  let mut pv := { pv0 with created := false }
  if kind != A.fresh then
    let mut t := pv.buckets[b]!
    while t != 0 do
      let o := t.toNat * 12
      if pv.terms[o]! == kind && pv.terms[o + 1]! == num && pv.terms[o + 2]! == ptr && pv.terms[o + 3]!.toNat == args.size then
        let base := pv.terms[o + 4]!.toNat
        let mut same := true
        for i in [0:args.size] do
          if pv.pool[base + i]! != args[i]! then
            same := false
            break
        if same && lin.size != 0 then
          same := Lin.eq pv.lins (pv.terms[o + 5]!.toNat * 18) lin 0
        if same then
          return (pv, t)
      t := pv.terms[o + 11]!
  let id := (pv.terms.size / 12).toUInt64
  let ts := pv.terms
  let pl := pv.pool
  let ls := pv.lins
  let bk := pv.buckets
  pv := { pv with terms := Array.empty, pool := Array.empty, lins := Array.empty, buckets := Array.empty }
  let linAt : UInt64 := if lin.size != 0 then (ls.size / 18).toUInt64 else 0
  let next : UInt64 := if kind != A.fresh then bk[b]! else 0
  let mut t2 := ts.push kind
  t2 := t2.push num
  t2 := t2.push ptr
  t2 := t2.push args.size.toUInt64
  t2 := t2.push pl.size.toUInt64
  t2 := t2.push linAt
  t2 := t2.push ub
  t2 := t2.push 0
  t2 := t2.push (pv.defs.size / 18).toUInt64
  t2 := t2.push 0
  t2 := t2.push 0
  t2 := t2.push next
  let mut p2 := pl
  for a in args do
    p2 := p2.push a
  let mut l2 := ls
  if lin.size != 0 then
    for w in lin do
      l2 := l2.push w
  let b2 := if kind != A.fresh then bk.set! b id else bk
  pv := { pv with terms := t2, pool := p2, lins := l2, buckets := b2, created := true }
  --T:pt pv := pv.trAtom id
  return (pv, id)

/-- A row that holds of the atom just made, wherever it is met. -/
def Pv.addDef (pv0 : Pv) (t : UInt64) (row : Array UInt64) : Pv :=   -- C: prove.c 183-187
  let ds := pv0.defs
  let pv := { pv0 with defs := Array.empty }
  let pv := { pv with defs := Lin.put ds (ds.size / 18) row }
  pv.tset t 9 (pv.tw t 9 + 1)

/-- `a <= b + c` of atom `t`, when it can be written. -/
def Pv.defLe (pv : Pv) (t : UInt64) (a b : Array UInt64) (c : UInt64) : Pv :=   -- C: prove.c 188-191
  let r := Lin.sub b a c
  if Lin.ok r 0 then pv.addDef t r else pv

def Pv.typeUb (p : Prog) (t0 : Nat) : UInt64 :=   -- C: prove.c 193-198
  let t := p.tyStrip t0
  let k := p.tys[t]!.kind
  if k.isPtr || k == TK.nat || k == TK.enum then Lin.inf
  else
    let b := p.tyBits t
    if b >= 63 then Lin.inf else ((1 : UInt64) <<< b.toUInt64) - 1

def Pv.fresh (pv : Pv) (p : Prog) (t : Nat) : Pv × UInt64 :=   -- C: prove.c 199
  pv.term A.fresh 0 0 Array.empty Array.empty (Pv.typeUb p t)

def Pv.linOf (pv : Pv) (a : UInt64) : Array UInt64 :=   -- C: prove.c 200
  if pv.tw a 0 == A.lin then Lin.get pv.lins (pv.tw a 5).toNat else Lin.atom a

def Pv.atomOf (pv0 : Pv) (l : Array UInt64) : Pv × UInt64 :=   -- C: prove.c 201-206
  if Lin.plain l then (pv0, l[2]!)
  else
    let ub := Lin.ub pv0.terms l 0
    let (pv, t) := pv0.term A.lin 0 0 Array.empty l ub
    if pv.created then ((pv.defLe t (Lin.atom t) l 0).defLe t l (Lin.atom t) 0, t) else (pv, t)

def Pv.opTerm (pv : Pv) (p : Prog) (op : UInt64) (t : Nat) (args : Array UInt64) : Pv × UInt64 :=   -- C: prove.c 207-210
  pv.term A.op op (p.tyStrip t).toUInt64 args Array.empty (Pv.typeUb p t)

/-- The element count of the array a constant holds when its initialiser is an array literal; else 0. -/
def Pv.globLit (p : Prog) (ptr : UInt64) : Nat :=
  let init := p.globals[(ptr - 0x100000000).toNat]!.init
  if init != 0 && p.exprs[init]!.kind == EK.arrLit then p.exprs[init]!.args.size + 1 else 0

/-- The size of the array atom `a` stands for. -/
partial def Pv.sizeOf (pv0 : Pv) (p : Prog) (a : UInt64) : Pv × Array UInt64 :=   -- C: prove.c 212-231
  let kind := pv0.tw a 0
  let num := pv0.tw a 1
  let a0 := pv0.arg a 0
  if kind == A.op && (num == Op.n .arrSet || num == Op.n .baSet || num == Op.n .baPutLe || num == Op.n .vec) then
    pv0.sizeOf p a0
  else if kind == A.op && (num == Op.n .arrPush || num == Op.n .baPush) then
    let (pv, s) := pv0.sizeOf p a0
    (pv, s.set! 0 (s[0]! + 1))
  else if kind == A.op && num == Op.n .arrEmpty then (pv0, Lin.const 0)
  else if kind == A.op && num == Op.n .arrReplicate then (pv0, pv0.linOf a0)
  else if kind == A.op && num == Op.n .cast && pv0.tw a0 0 == A.str && pv0.tw a0 2 == 0 then
    (pv0, Lin.const p.strs[(pv0.tw a0 1).toNat]!.size.toUInt64)
  else if kind == A.arrlit then (pv0, Lin.const (pv0.tw a 3))
  else if kind == A.glob && Pv.globLit p (pv0.tw a 2) != 0 then
    (pv0, Lin.const (Pv.globLit p (pv0.tw a 2) - 1).toUInt64)
  else
    let (pv, s) := pv0.term A.size 0 0 #[a] Array.empty 0x800000000000   -- nothing larger fits in memory
    (pv, Lin.atom s)

-- ---------------------------------------------------------------- facts (prove.c 233-255)
def Pv.trFact (pv : Pv) (i : Nat) (l : Array UInt64) : Pv :=
  if pv.trOn then pv.trLine ((Pv.trForm (Bytes.dec "f ".toUTF8 i) l).push 10) else pv

def Pv.fact (pv0 : Pv) (l : Array UInt64) : Pv := Id.run do   -- C: prove.c 234-244
  let n := Lin.len l 0
  let mut pv := pv0
  if n == 0 then
    if !I64.isNeg l[0]! then
      return pv
    if pv.dead == 0 then
      pv := { pv with dead := pv.nfacts + 1 }
  let i := pv.nfacts
  let fs := pv.facts
  let ls := pv.links
  let ts := pv.terms
  pv := { pv with facts := Array.empty, links := Array.empty, terms := Array.empty }
  let mut ls2 := ls
  while ls2.size < i * 8 + 8 do
    ls2 := ls2.push (0 : UInt64)
  let mut ts2 := ts
  for j in [0:n] do
    let o := l[2 + j]!.toNat * 12 + 10
    ls2 := ls2.set! (i * 8 + j) ts2[o]!
    ts2 := ts2.set! o (i * 8 + j + 1).toUInt64
  pv := { pv with facts := Lin.put fs i l, links := ls2, terms := ts2, nfacts := i + 1 }
  --T:pt pv := pv.trFact i l
  return pv

/-- `a <= b + c`, when it can be written. -/
def Pv.factLe (pv : Pv) (a b : Array UInt64) (c : UInt64) : Pv :=   -- C: prove.c 245-248
  let r := Lin.sub b a c
  if Lin.ok r 0 then pv.fact r else pv

def Pv.pop (pv0 : Pv) (upto : Nat) : Pv := Id.run do   -- C: prove.c 249-255
  let ts0 := pv0.terms
  let mut pv := { pv0 with terms := Array.empty }
  let mut ts := ts0
  let mut n := pv.nfacts
  while n > upto do
    n := n - 1
    let k := Lin.len pv.facts (n * 18)
    for jj in [0:k] do
      let j := k - 1 - jj
      ts := ts.set! (pv.facts[n * 18 + 2 + j]!.toNat * 12 + 10) pv.links[n * 8 + j]!
  pv := { pv with terms := ts, nfacts := n }
  if pv.dead > n then
    pv := { pv with dead := 0 }
  return pv

/-- The facts from `from0` on, set aside (C: segment, without the arena). -/
def Pv.segment (pv : Pv) (from0 : Nat) : Array UInt64 := Id.run do   -- C: prove.c 605-610
  let mut s : Array UInt64 := Array.empty
  for i in [from0:pv.nfacts] do
    s := Lin.put s (i - from0) (Lin.get pv.facts i)
  return s

def Pv.again (pv0 : Pv) (s : Array UInt64) : Pv := Id.run do   -- C: prove.c 611-613
  let mut pv := pv0
  for i in [0:s.size / 18] do
    pv := pv.fact (Lin.get s i)
  return pv

-- ---------------------------------------------------------------- gather, prove (prove.c 328-382)
/-- Fills the rows of `r0` from `n0` on with what is known of the atoms of `seed` and of the atoms those
are related to; the number of rows. -/
def Pv.gather (pv0 : Pv) (seed : Array UInt64) (n0 : Nat) : Pv × Nat := Id.run do   -- C: prove.c 329-362
  let rows0 := pv0.r0
  let st0 := pv0.stamp
  let pv := { pv0 with r0 := Array.empty, stamp := Array.empty, now := pv0.now + 1 }
  let now := pv.now
  let mut st := st0
  while st.size < pv.nfacts do
    st := st.push (0 : UInt64)
  let mut rows := rows0
  let mut n := n0
  let mut atoms : Array UInt64 := Array.empty
  for j in [0:Lin.len seed 0] do
    atoms := atoms.push seed[2 + j]!
  let mut done := 0
  for _ in [0:6] do
    let stop := atoms.size
    while done < stop && n < 100 do
      let a := atoms[done]!
      let o := a.toNat * 12
      let ub := pv.terms[o + 6]!
      let lb := pv.terms[o + 7]!
      rows := ((rows.set! (n * 18) (0 - lb)).set! (n * 18 + 1) 1).set! (n * 18 + 2) a
      rows := rows.set! (n * 18 + 10) 1
      n := n + 1
      if ub != Lin.inf then
        rows := ((rows.set! (n * 18) ub).set! (n * 18 + 1) 1).set! (n * 18 + 2) a
        rows := rows.set! (n * 18 + 10) 0xffffffffffffffff
        n := n + 1
      let nd := pv.terms[o + 9]!.toNat
      let d0 := pv.terms[o + 8]!.toNat
      let mut d := 0
      let mut h := pv.terms[o + 10]!.toNat
      while (d < nd || h != 0) && n < 100 do
        let mut take := true
        let mut ofFact := false
        let mut li := 0
        if d < nd then
          li := d0 + d
          d := d + 1
        else
          let f := (h - 1) / 8
          h := pv.links[h - 1]!.toNat
          if st[f]! == now then
            take := false
          else
            st := st.set! f now
            ofFact := true
            li := f
        if take then
          let tab := if ofFact then pv.facts else pv.defs
          rows := Lin.copy rows (n * 18) tab (li * 18)
          n := n + 1
          for j in [0:Lin.len tab (li * 18)] do
            let x := tab[li * 18 + 2 + j]!
            let mut seen := false
            for y in atoms do
              if y == x then
                seen := true
                break
            if !seen && atoms.size < 64 then
              atoms := atoms.push x
      done := done + 1
  while done < atoms.size && n < 100 do
    let a := atoms[done]!
    rows := ((rows.set! (n * 18) 0).set! (n * 18 + 1) 1).set! (n * 18 + 2) a
    rows := rows.set! (n * 18 + 10) 1
    n := n + 1
    done := done + 1
  return ({ pv with r0 := rows, stamp := st }, n)

/-- `refute` of the `n` rows of `r0`. -/
def Pv.refute (pv0 : Pv) (n : Nat) : Pv × Bool :=
  let a := pv0.r0
  let b := pv0.r1
  let pv := { pv0 with r0 := Array.empty, r1 := Array.empty }
  let (ok, x, y) := Lin.refute a b n
  ({ pv with r0 := x, r1 := y }, ok)

def Pv.trProve (pv : Pv) (v : Bool) (goal : Array UInt64) : Pv :=
  if pv.trOn then pv.trLine ((Pv.trForm (if v then "p 1".toUTF8 else "p 0".toUTF8) goal).push 10) else pv

/-- Whether `goal >= 0` on every path that reaches here. -/
def Pv.prove (pv0 : Pv) (goal : Array UInt64) : Pv × Bool := Id.run do   -- C: prove.c 365-371
  let mut pv := pv0
  let mut v := false
  if pv.dead != 0 then
    v := true
  else if goal[1]! == 0 then
    v := !I64.isNeg goal[0]!
  else
    let r := pv.r0
    pv := { pv with r0 := Array.empty }
    let r2 := Lin.addTo r 0 goal 0 0xffffffffffffffff (Lin.const 0xffffffffffffffff) 0 1
    pv := { pv with r0 := r2 }
    if r2[1]! <= 8 then
      let (q, n) := pv.gather goal 1
      let (q2, ok) := q.refute n
      pv := q2
      v := ok
  --T:pt pv := pv.trProve v goal
  return (pv, v)

/-- `a <= b + c` on every path that reaches here. -/
def Pv.proveLe (pv : Pv) (a b : Array UInt64) (c : UInt64) : Pv × Bool :=   -- C: prove.c 372-375
  let r := Lin.sub b a c
  if Lin.ok r 0 then pv.prove r else (pv, false)

/-- Whether no path reaches here: the newest facts contradict what else is known. -/
def Pv.unreachable (pv0 : Pv) : Pv × Bool := Id.run do   -- C: prove.c 377-382
  if pv0.dead != 0 then
    return (pv0, true)
  let mut pv := pv0
  let nf := pv.nfacts
  for i in [0:3] do
    if i < nf then
      let (q, n) := pv.gather (Lin.get pv.facts (nf - 1 - i)) 0
      let (q2, ok) := q.refute n
      pv := q2
      if ok then
        return (pv, true)
  return (pv, false)

-- ---------------------------------------------------------------- conditions (prove.c 384-424)
/-- `x` is `a - b` cut off at zero: once it is known to be at least 1, it is `a - b`. -/
def Pv.exactSub (pv0 : Pv) (x : Array UInt64) : Pv :=   -- C: prove.c 385-392
  if !Lin.plain x then pv0
  else
    let t := x[2]!
    if pv0.tw t 0 == A.op && pv0.tw t 1 == Op.n .sub && pv0.tw t 2 == T.nat.toUInt64 && pv0.tw t 3 == 2 then
      let (pv, ok) := pv0.proveLe (Lin.const 1) x 0
      let r := Lin.sub (pv.linOf (pv.arg t 0)) (pv.linOf (pv.arg t 1)) 0
      if ok && Lin.ok r 0 then pv.factLe x r 0 else pv
    else pv0

/-- The comparison that is true when `op` is false; 0 for an operation that is not one. -/
def Pv.flip (op : UInt64) : UInt64 :=
  if op == Op.n .lt then Op.n .ge else if op == Op.n .ge then Op.n .lt
  else if op == Op.n .le then Op.n .gt else if op == Op.n .gt then Op.n .le
  else if op == Op.n .eq then Op.n .ne else if op == Op.n .ne then Op.n .eq else 0

/-- What a condition's being true (or false) says. -/
partial def Pv.assume (pv0 : Pv) (v : Array UInt64) (truth : Bool) : Pv :=   -- C: prove.c 395-424
  if v[1]! == 0 then
    if (v[0]! != 0) != truth then pv0.fact (Lin.const 0xffffffffffffffff) else pv0
  else if !Lin.plain v then pv0
  else
    let t := v[2]!
    let kind := pv0.tw t 0
    if kind == A.ite then
      let c := pv0.linOf (pv0.arg t 0)
      let x := pv0.linOf (pv0.arg t 1)
      let y := pv0.linOf (pv0.arg t 2)
      if x[1]! == 0 && (x[0]! != 0) != truth then (pv0.assume c false).assume y truth
      else if y[1]! == 0 && (y[0]! != 0) != truth then (pv0.assume c true).assume x truth
      else pv0
    else if kind != A.op then pv0
    else
      let a := if pv0.tw t 3 > 0 then pv0.linOf (pv0.arg t 0) else Lin.const 0   -- C reads past its arguments
      let b := if pv0.tw t 3 > 1 then pv0.linOf (pv0.arg t 1) else Lin.const 0
      let op0 := pv0.tw t 1
      if op0 == Op.n .lnot then pv0.assume a (!truth)
      else
        let op := if truth then op0 else Pv.flip op0
        let m1 : UInt64 := 0xffffffffffffffff
        let pv :=
          if op == Op.n .lt then pv0.factLe a b m1
          else if op == Op.n .le then pv0.factLe a b 0
          else if op == Op.n .gt then pv0.factLe b a m1
          else if op == Op.n .ge then pv0.factLe b a 0
          else if op == Op.n .eq then (pv0.factLe a b 0).factLe b a 0
          else if op == Op.n .ne && b[1]! == 0 && b[0]! == 0 then pv0.factLe (Lin.const 1) a 0
          else if op == Op.n .ne && a[1]! == 0 && a[0]! == 0 then pv0.factLe (Lin.const 1) b 0
          else pv0
        if op != 0 then (pv.exactSub a).exactSub b else pv

-- ---------------------------------------------------------------- measures, marks (prove.c 615-627)
def Pv.isArr (p : Prog) (t : Nat) : Bool :=   -- C: prove.c 616
  let k := p.tys[p.tyStrip t]!.kind
  k == TK.array || k == TK.bytes

/-- What is compared of a value where two paths meet: the number, or an array's size; `Lin.no` for
any other value. -/
def Pv.measure (pv0 : Pv) (p : Prog) (t : Nat) (v : Array UInt64) : Pv × Array UInt64 :=   -- C: prove.c 618-623
  if Pv.isArr p t then
    let (pv, a) := pv0.atomOf v
    pv.sizeOf p a
  else if !p.tyIsPtr t then (pv0, v)
  else (pv0, Lin.no)

def Pv.mark (pv : Pv) (p : Prog) (e : Nat) (ok : Bool) : Pv :=   -- C: prove.c 625-627
  if !pv.recording then pv
  else
    let v : UInt8 := if !ok then 2 else if pv.safe[e]! == 2 then 2 else 1
    let pv := pv.setSafe e v
    --T:pt let pv := pv.trLine ((Bytes.dec (Bytes.dec "k ".toUTF8 p.exprs[e]!.line ++ (if ok then " 1 ".toUTF8 else " 0 ".toUTF8)) v.toNat).push 10)
    pv

-- ---------------------------------------------------------------- contracts, kept fields (prove.c 426-591)
def Cl.rel : UInt64 := 1      -- C: K_REL … K_HI, the kinds of claim
def Cl.ladder : UInt64 := 2
def Cl.lo : UInt64 := 3
def Cl.hi : UInt64 := 4

/-- The rungs of a ladder claim (C: ladder). -/
def Cl.rung (i : UInt64) : UInt64 :=
  if i == 0 then 15 else if i == 1 then 255 else if i == 2 then 65535 else if i == 3 then 0xffffffff else 0x1000000000000

/-- Claim `i` written (live), the table grown to hold it. -/
def Pv.putClaim (pv0 : Pv) (i : Nat) (kind n s0 s1 s2 k0 k1 k2 c : UInt64) : Pv := Id.run do
  let a0 := pv0.cl
  let pv := { pv0 with cl := Array.empty }
  let mut a := a0
  while a.size < i * 13 + 13 do
    a := a.push (0 : UInt64)
  let o := i * 13
  a := (((a.set! o kind).set! (o + 1) n).set! (o + 2) s0).set! (o + 3) s1
  a := (((a.set! (o + 4) s2).set! (o + 5) k0).set! (o + 6) k1).set! (o + 7) k2
  a := (((a.set! (o + 8) c).set! (o + 9) 1).set! (o + 10) 0).set! (o + 11) 0
  return { pv with cl := a.set! (o + 12) 0 }

/-- The row claim `i` says of the measures `m`; no form when it says nothing yet. -/
def Pv.claimRow (pv : Pv) (i : Nat) (m : Array UInt64) : Array UInt64 := Id.run do   -- C: prove.c 466-472
  let kind := pv.clw i 0
  if pv.clw i 9 == 0 || ((kind == Cl.lo || kind == Cl.hi) && pv.clw i 10 == 0) then
    return Lin.no
  let mut row := Lin.const (if kind == Cl.lo then 0 - pv.clw i 8 else pv.clw i 8)
  for j in [0:(pv.clw i 1).toNat] do
    row := Lin.add row 1 (Lin.get m (pv.clw i (2 + j)).toNat) (pv.clw i (5 + j))
    if !Lin.ok row 0 then
      return Lin.no
  return row

/-- `v >= b` (lo) or `v <= b`. -/
def Pv.provable (pv : Pv) (lo : Bool) (v : Array UInt64) (b : UInt64) : Pv × Bool :=
  if lo then pv.proveLe (Lin.const b) v 0 else pv.proveLe v (Lin.const b) 0

/-- An unset size claim `i` of `v`: the best bound that can be shown, by halving; true when the
search stops at once, with nothing changed (C: the `break` of prove.c 492). -/
def Pv.halve (pv0 : Pv) (i : Nat) (v : Array UInt64) : Pv × Bool := Id.run do   -- C: prove.c 488-500
  let lo := pv0.clw i 0 == Cl.lo
  let mut yes : UInt64 := if lo then 1 else 0x1000000
  let mut no : UInt64 := if lo then 0x1000000 else 0xffffffffffffffff
  let (q, ok) := pv0.provable lo v yes
  let mut pv := q
  if !ok then
    if !pv.strict then
      return (pv, true)
    pv := pv.clset i 9 0
  while pv.clw i 9 != 0 && I64.lt 1 (if lo then no - yes else yes - no) do
    let mid := yes + I64.div (no - yes) 2
    let (q2, ok2) := pv.provable lo v mid
    pv := q2
    if ok2 then
      yes := mid
    else
      no := mid
  return ((pv.clset i 8 yes).clset i 10 1, false)

/-- Holds claims `at ..` to the measures `m`: one that cannot be shown is weakened or dropped. The
number of changes (C adds them to `*ver`). -/
def Pv.claimsCheck (pv0 : Pv) (at0 n : Nat) (m : Array UInt64) : Pv × UInt64 := Id.run do   -- C: prove.c 474-507
  let mut pv := pv0
  let mut cnt : UInt64 := 0
  for i in [at0:at0 + n] do
    let v := Lin.get m (pv.clw i 2).toNat
    let kind := pv.clw i 0
    let sized := kind == Cl.lo || kind == Cl.hi
    while pv.clw i 9 != 0 do
      if sized && v[1]! == 0 then   -- a size that is known: the bound is moved to take it in
        let c := pv.clw i 8
        if pv.clw i 10 == 0 || (if kind == Cl.lo then I64.lt v[0]! c else I64.lt c v[0]!) then
          pv := { ((pv.clset i 8 v[0]!).clset i 10 1) with bumps := pv.bumps + 1 }
          cnt := cnt + 1
        break
      let row := pv.claimRow i m
      if Lin.ok row 0 then
        let (q, ok) := pv.prove row
        pv := q
        if ok then
          break
      if pv.strict && sized && pv.clw i 10 != 0 then   -- found while less was known: once more
        let tries := pv.clw i 12
        pv := pv.clset i 12 (tries + 1)
        if tries == 0 then
          pv := pv.clset i 10 0
      let unset := sized && pv.clw i 10 == 0
      if !pv.strict && !unset then   -- while bounds are still being found, nothing is given up
        break
      if kind == Cl.ladder && pv.clw i 11 < 4 then
        let lv := pv.clw i 11 + 1
        pv := (pv.clset i 11 lv).clset i 8 (Cl.rung lv)
      else if unset then
        let (q, stop) := pv.halve i v
        pv := q
        if stop then
          break
      else
        pv := pv.clset i 9 0
      pv := { pv with bumps := pv.bumps + 1 }
      cnt := cnt + 1
  return (pv, cnt)

/-- Relies on claims `at ..` of the measures `m`; while sizes are being found, only on size bounds. -/
def Pv.claimsAssume (pv0 : Pv) (at0 n : Nat) (m : Array UInt64) : Pv := Id.run do   -- C: prove.c 511-526
  let mut pv := pv0
  for i in [at0:at0 + n] do
    let kind := pv.clw i 0
    if !(pv.strict || kind == Cl.lo || kind == Cl.hi) then
      continue
    let row := pv.claimRow i m
    if !Lin.ok row 0 then
      continue
    let v := Lin.get m (pv.clw i 2).toNat
    if pv.clw i 1 != 1 || v[1]! != 1 || v[10]! != 1 || v[0]! != 0 then
      pv := pv.fact row
      continue
    let t := v[2]!   -- a bound of the value itself, which then holds wherever the value goes
    let c := pv.clw i 8
    if kind == Cl.lo && I64.lt (pv.tw t 7) c then
      pv := pv.tset t 7 c
    if kind != Cl.lo && I64.lt c (pv.tw t 6) then
      pv := pv.tset t 6 c
  return pv

/-- The kept row of field `field` of constructor `tag` of type `t` (tag -1: `t` is a constant, its id
+ 2^32); 0 without `--whole`, where nothing is kept. The function walked now depends on it. -/
def Pv.fieldClaims (pv0 : Pv) (p : Prog) (t0 tag field : UInt64) (ft : Nat) : Pv × Nat := Id.run do   -- C: prove.c 540-561
  if !pv0.whole then
    return (pv0, 0)
  let t := if tag != 0xffffffffffffffff then (p.tyStrip t0.toNat).toUInt64 else t0
  let h := ((t * 31 + tag * 7 + field) &&& 1023).toNat
  let mut f := pv0.kb[h]!.toNat
  while f != 0 && !(pv0.kw f 0 == t && pv0.kw f 1 == tag && pv0.kw f 2 == field) do
    f := (pv0.kw f 6).toNat
  let made := f == 0
  let mut pv := pv0
  if made then
    f := pv.kp.size / 8
    let c0 := pv.cl.size / 13
    let ks := pv.kp
    let bs := pv.kb
    pv := { pv with kp := Array.empty, kb := Array.empty }
    let mut k := ks
    for w in #[t, tag, field, 0, 0, 0, bs[h]!, c0.toUInt64] do
      k := k.push w
    pv := { pv with kp := k, kb := bs.set! h f.toUInt64 }
    pv := (pv.putClaim c0 0 0 0 0 0 0 0 0 0).putClaim (c0 + 1) 0 0 0 0 0 0 0 0 0
    pv := (pv.clset c0 9 0).clset (c0 + 1) 9 0
  let cf := pv.curf
  if cf != 0 && pv.ctw cf 0 != 0 && pv.kw f 5 != pv.walkId then   -- the function now depends on what is kept of this
    pv := pv.kset f 5 pv.walkId
    let ls := pv.kl
    pv := { pv with kl := Array.empty }
    pv := { pv with kl := ls.push f.toUInt64 }
    pv := (pv.ctset cf 12 (pv.ctw cf 12 + 1)).ctset cf 13 (pv.ctw cf 13 + pv.kw f 4)
  if !made then
    return (pv, f)
  for o in pv.opened do
    if o == t then
      return (pv, f)
  let c0 := (pv.kw f 7).toNat
  let m1 : UInt64 := 0xffffffffffffffff
  if Pv.isArr p ft then
    pv := ((pv.putClaim c0 Cl.lo 1 0 0 0 1 0 0 0).putClaim (c0 + 1) Cl.hi 1 0 0 0 m1 0 0 0).kset f 3 2
  else if p.tyIsInt ft && Pv.typeUb p ft == Lin.inf then
    pv := (pv.putClaim c0 Cl.ladder 1 0 0 0 m1 0 0 15).kset f 3 1
  return (pv, f)

/-- Values of type `t` also come from outside the program: nothing is claimed of their fields. -/
partial def Pv.openType (pv0 : Pv) (p : Prog) (t0 : Nat) : Pv := Id.run do   -- C: prove.c 563-577
  let t := p.tyStrip t0
  let x := p.tys[t]!
  if !pv0.whole || !x.kind.isPtr || x.kind == TK.str || x.kind == TK.bytes || pv0.opened.size == 512 then
    return pv0
  for o in pv0.opened do
    if o == t.toUInt64 then
      return pv0
  let os := pv0.opened
  let mut pv := { pv0 with opened := Array.empty }
  pv := { pv with opened := os.push t.toUInt64 }
  for f in [1:pv.kp.size / 8] do
    if pv.kw f 0 == t.toUInt64 && pv.kw f 3 != 0 then
      pv := { ((pv.kset f 3 0).kset f 4 (pv.kw f 4 + 1)) with bumps := pv.bumps + 1 }
  if x.kind == TK.array || x.kind == TK.option then
    return pv.openType p x.elem
  if x.kind == TK.prod then
    return (pv.openType p x.a).openType p x.b
  for c in [0:p.tyNctors t] do
    for k in [0:p.tyCtorNfields t c] do
      pv := pv.openType p (p.tyCtorField t c k)
  return pv

/-- A value of the structure is made with `v` in the field. -/
def Pv.fieldCheck (pv0 : Pv) (p : Prog) (t tag field : UInt64) (ft : Nat) (v : Array UInt64) : Pv :=   -- C: prove.c 579-583
  let (pv, f) := pv0.fieldClaims p t tag field ft
  if pv.kw f 3 == 0 then pv
  else
    let (q, m) := pv.measure p ft v
    if !Lin.ok m 0 then q
    else
      let (q2, cnt) := q.claimsCheck (q.kw f 7).toNat (q.kw f 3).toNat m
      q2.kset f 4 (q2.kw f 4 + cnt)

/-- The body returns `v`. -/
def Pv.leave (pv0 : Pv) (p : Prog) (v : Array UInt64) : Pv :=   -- C: prove.c 586-591
  let g := pv0.curg
  let pv := if g != 0 then pv0.fieldCheck p (g + 0x100000000).toUInt64 0xffffffffffffffff 0 p.globals[g]!.ty v else pv0
  let f := pv.curf
  if f == 0 || pv.ctw f 0 == 0 || pv.ctw f 4 == 0 then pv
  else
    let (q, m) := pv.measure p p.funcs[f]!.ret v
    if !Lin.ok m 0 then q
    else
      let ms := q.pm
      let q := { q with pm := Array.empty }
      let q := { q with pm := Lin.put ms p.funcs[f]!.ptypes.size m }
      let (q2, cnt) := q.claimsCheck (q.ctw f 3).toNat (q.ctw f 4).toNat q.pm
      q2.ctset f 6 (q2.ctw f 6 + cnt)

/-- The atom `x` just made is a field (or a constant) of which kept row `f` is kept true. -/
def Pv.keep (pv0 : Pv) (p : Prog) (x : UInt64) (f : Nat) : Pv := Id.run do   -- C: prove.c 689-697
  let n := pv0.kw f 3
  let c0 := (pv0.kw f 7).toNat
  let mut pv := pv0
  if n == 1 && pv.clw c0 9 != 0 then
    pv := pv.tset x 6 (pv.clw c0 8)
  if n != 2 then
    return pv
  let (q, size) := pv.sizeOf p x
  pv := q
  if size[1]! != 1 || !pv.created then
    return pv
  let s := size[2]!
  if pv.clw (c0 + 1) 9 != 0 && pv.clw (c0 + 1) 10 != 0 then
    pv := pv.tset s 6 (pv.clw (c0 + 1) 8)
  if pv.clw c0 9 != 0 && pv.clw c0 10 != 0 && I64.lt (pv.tw s 7) (pv.clw c0 8) then
    pv := pv.tset s 7 (pv.clw c0 8)
  return pv

-- ---------------------------------------------------------------- fields, patterns (prove.c 688-730)
/-- Field `field` of constructor `tag` of the value atom `a` stands for (`t` the field's type, `of` the
structure's); a new atom is held to what is kept of the field. -/
def Pv.proj (pv0 : Pv) (a0 : UInt64) (field tag : UInt64) (p : Prog) (t of : Nat) : Pv × Array UInt64 := Id.run do   -- C: prove.c 699-712
  let mut a := a0
  for _ in [0:pv0.terms.size] do
    let k := pv0.tw a 0
    if k == A.upd then
      if pv0.tw a 1 == field then
        return (pv0, pv0.linOf (pv0.arg a 1))
      a := pv0.arg a 0
    else if k == A.ctor && pv0.tw a 1 == tag && field < pv0.tw a 3 then
      return (pv0, pv0.linOf (pv0.arg a field.toNat))
    else
      break
  let (pv, x) := pv0.term A.proj ((field <<< 8) ||| tag) 0 #[a] Array.empty (Pv.typeUb p t)
  if !pv.created then
    return (pv, Lin.atom x)
  let (q, f) := pv.fieldClaims p of.toUInt64 tag field t
  return (q.keep p x f, Lin.atom x)

partial def Pv.bind (pv0 : Pv) (p : Prog) (pat : Nat) (v : Array UInt64) : Pv := Id.run do   -- C: prove.c 714-719
  let x := p.pats[pat]!
  let mut pv := pv0
  if x.kind == PK.var then
    pv := pv.curSet x.var v
  else if x.kind == PK.int then
    pv := (pv.factLe v (Lin.const x.num) 0).factLe (Lin.const x.num) v 0
  else if x.kind == PK.ctor then
    for k in [0:x.sub.size] do
      let (q, a) := pv.atomOf v
      let (q2, f) := q.proj a k.toUInt64 x.num p p.pats[x.sub[k]!]!.ty x.ty
      pv := q2.bind p x.sub[k]! f
  return pv

partial def Pv.unbind (pv0 : Pv) (p : Prog) (pat : Nat) : Pv := Id.run do   -- C: prove.c 720-723
  let x := p.pats[pat]!
  let mut pv := pv0
  if x.kind == PK.var then
    pv := pv.curSet x.var (Lin.const 0)
  for s in x.sub do
    pv := pv.unbind p s
  return pv

partial def Pv.irrefutable (p : Prog) (pat : Nat) : Bool := Id.run do   -- C: prove.c 724-730
  let x := p.pats[pat]!
  if x.kind == PK.int then
    return false
  if x.kind == PK.ctor && p.tyNctors x.ty > 1 then
    return false
  for s in x.sub do
    if !Pv.irrefutable p s then
      return false
  return true

-- ---------------------------------------------------------------- arithmetic (prove.c 732-806)
/-- Whether `r <= max`, tried first against smaller bounds. -/
def Pv.below (pv0 : Pv) (r : Array UInt64) (max : UInt64) : Pv × Bool :=   -- C: prove.c 734-738
  if I64.le (Lin.ub pv0.terms r 0) max then (pv0, true)
  else
    let (pv1, ok1) := if I64.lt 0x100000000 max then pv0.proveLe r (Lin.const 0x100000000) 0 else (pv0, false)
    if ok1 then (pv1, true)
    else
      let (pv2, ok2) := if I64.lt 0x800000000000 max then pv1.proveLe r (Lin.const 0x800000000000) 0 else (pv1, false)
      if ok2 then (pv2, true) else pv2.proveLe r (Lin.const max) 0

/-- A bound of a value: its atoms' bounds, or the first of `steps` the facts show (INF: none). -/
def Pv.bound (pv0 : Pv) (v : Array UInt64) (steps : Array UInt64) : Pv × UInt64 := Id.run do   -- C: prove.c 740-745
  let mut u := Lin.ub pv0.terms v 0
  let mut pv := pv0
  for s in steps do
    if u != Lin.inf then
      break
    let (q, ok) := pv.proveLe v (Lin.const s) 0
    pv := q
    if ok then
      u := s
  return (pv, u)

/-- The A_OP atom of `a op b` (C: `op_term(op, t, atom_of(a), atom_of(b), 0, 2)`; only `b` can make an
A_LIN atom there, so the order of the two is not seen). -/
def Pv.binTerm (pv0 : Pv) (p : Prog) (t : Nat) (op : UInt64) (a b : Array UInt64) : Pv × UInt64 :=
  let (pv, x1) := pv0.atomOf a
  let (pv, x2) := pv.atomOf b
  pv.opTerm p op t #[x1, x2]

/-- The last step of `arith` (C: prove.c 804-805), also where case (1) falls through. -/
def Pv.arithEnd (pv0 : Pv) (p : Prog) (t : Nat) (nat : Bool) (op : UInt64) (a b : Array UInt64) : Pv × Array UInt64 :=
  let (pv, x) := if nat && (op == Op.n .add || op == Op.n .mul) then pv0.fresh p t else pv0.binTerm p t op a b
  (pv, Lin.atom x)

/-- Case (2) of `arith`: a product or a shift whose factors are not known. -/
def Pv.arithMul (pv0 : Pv) (p : Prog) (e : Nat) (t : Nat) (nat : Bool) (max : UInt64) (op : UInt64) (a b : Array UInt64) : Pv × Array UInt64 :=   -- C: prove.c 763-769
  let sizes : Array UInt64 := #[255, 65535, 0xffffffff, 0x1000000000000]
  let counts : Array UInt64 := #[7, 15, 31, 47, 61]
  let (pv, ua) := if nat then pv0.bound a sizes else (pv0, Lin.ub pv0.terms a 0)
  let (pv, ub) := if !nat then (pv, Lin.ub pv.terms b 0) else if op == Op.n .mul then pv.bound b sizes else pv.bound b counts
  let isMul := op == Op.n .mul
  let k := if isMul then ub else if I64.lt ub 62 then (1 : UInt64) <<< ub else 0
  let fits := ua != Lin.inf && (if isMul then ub != Lin.inf else I64.lt ub 62) && I64.mulOk ua k && I64.le (ua * k) max
  let pv := if nat then pv.mark p e fits else pv
  let (pv, x) := pv.binTerm p t op a b
  -- C fault: the bound may come from this path's facts but is stored on the shared atom (B2)
  let pv := if fits && pv.created then pv.tset x 6 (ua * k) else pv
  (pv, Lin.atom x)

/-- Case (3) of `arith`: a subtraction. -/
def Pv.arithSub (pv0 : Pv) (p : Prog) (t : Nat) (nat : Bool) (a b : Array UInt64) : Pv × Array UInt64 :=   -- C: prove.c 770-776
  if b[1]! == 0 && b[0]! == 0 then (pv0, a)
  else
    let r := Lin.sub a b 0
    let (pv, ok) := if Lin.ok r 0 then pv0.prove r else (pv0, false)
    if ok then (pv, r)
    else
      let (pv, x) := pv.binTerm p t (Op.n .sub) a b
      let r2 := Lin.add b 1 (Lin.atom x) 1
      if pv.created && nat && Lin.ok r2 0 then   -- truncated: a - b <= x <= a
        let pv := (pv.defLe x (Lin.atom x) a 0).defLe x a r2 0
        (pv.tset x 6 (Lin.ub pv.terms a 0), Lin.atom x)
      else (pv, Lin.atom x)

/-- Case (4) of `arith`: a quotient or a remainder by a known number above 0. -/
def Pv.arithDivK (pv0 : Pv) (p : Prog) (t : Nat) (op : UInt64) (a b : Array UInt64) : Pv × Array UInt64 :=   -- C: prove.c 777-787
  let bc := b[0]!
  if a[1]! == 0 then (pv0, Lin.const (if op == Op.n .div then I64.div a[0]! bc else I64.mod a[0]! bc))
  else if op == Op.n .mod && I64.lt (Lin.ub pv0.terms a 0) bc then (pv0, a)
  else
    let (pv, x) := pv0.binTerm p t op a b
    let q := Lin.atom x
    let made := pv.created
    let pv := if made && op == Op.n .mod then (pv.defLe x q a 0).tset x 6 (bc - 1) else pv
    let bq := Lin.add q bc q 0
    if made && op == Op.n .div && Lin.ok bq 0 then
      let pv := (pv.defLe x bq a 0).defLe x a bq (bc - 1)
      let la := Lin.ub pv.terms a 0
      (pv.tset x 6 (if la == Lin.inf then Lin.inf else I64.div la bc), q)
    else (pv, q)

/-- Cases (5) and (6) of `arith`: other quotients and remainders, a shift right, and, or, xor. -/
def Pv.arithBits (pv0 : Pv) (p : Prog) (t : Nat) (op : UInt64) (a b : Array UInt64) : Pv × Array UInt64 := Id.run do   -- C: prove.c 788-803
  let (pv1, x) := pv0.binTerm p t op a b
  let mut pv := pv1
  let la := Lin.ub pv.terms a 0
  let lb := Lin.ub pv.terms b 0
  if op == Op.n .or || op == Op.n .xor then
    let u := if I64.lt lb la then la else lb
    let mut q : UInt64 := 1
    for _ in [0:64] do
      if !(I64.le q u && I64.lt q Lin.big) then
        break
      q := q <<< 1
    if pv.created && I64.lt u Lin.big && I64.lt (q - 1) (pv.tw x 6) then
      pv := pv.tset x 6 (q - 1)
    return (pv, Lin.atom x)
  if pv.created then
    pv := (pv.defLe x (Lin.atom x) a 0).tset x 6 la   -- x / 0 = 0 and x % 0 = x in Lean
    if op == Op.n .and then
      pv := (pv.defLe x (Lin.atom x) b 0).tset x 6 (if I64.lt la lb then la else lb)
  if op == Op.n .mod then
    let (q, ok) := pv.proveLe (Lin.const 1) b 0
    pv := if ok then q.factLe (Lin.atom x) b 0xffffffffffffffff else q
  return (pv, Lin.atom x)

/-- The value of an operation on numbers; `e` is marked where it is on Nat and can leave 64 bits. -/
def Pv.arith (pv0 : Pv) (p : Prog) (e : Nat) (op0 : UInt64) (a : Array UInt64) (b0 : Array UInt64) : Pv × Array UInt64 := Id.run do   -- C: prove.c 749-806
  let t := p.tyStrip p.exprs[e]!.ty
  let nat := p.tys[t]!.kind == TK.nat
  let bits := p.tyBits t
  let max : UInt64 := if bits >= 63 then Lin.big else ((1 : UInt64) <<< bits.toUInt64) - 1
  let mut op := op0
  let mut b := b0
  let bc := b0[0]!
  let known := b0[1]! == 0 && !I64.isNeg bc && (I64.lt bc 62 || !nat)   -- a shift by a known count
  let k : UInt64 := if nat then bc else bc % bits.toUInt64
  if known && k < 62 then
    if op == Op.n .shl then
      op := Op.n .mul
      b := Lin.const ((1 : UInt64) <<< k)
    if op == Op.n .shr then
      op := Op.n .div
      b := Lin.const ((1 : UInt64) <<< k)
  if op == Op.n .add || (op == Op.n .mul && (a[1]! == 0 || b[1]! == 0)) then
    let r := if op == Op.n .add then Lin.add a 1 b 1 else if a[1]! == 0 then Lin.add b a[0]! b 0 else Lin.add a b[0]! a 0
    let ok := Lin.ok r 0
    let mut pv := pv0
    let mut fits := ok && I64.le (Lin.ub pv.terms r 0) max
    if ok && !fits && nat then
      let (q, f) := pv.below r max
      pv := q
      fits := f
    if nat then
      pv := pv.mark p e fits
    if ok && (nat || fits) then   -- an operation on Nat that goes on did not wrap
      return (pv, r)
    return pv.arithEnd p t nat op a b
  if op == Op.n .mul || op == Op.n .shl then
    return pv0.arithMul p e t nat max op a b
  if op == Op.n .sub then
    return pv0.arithSub p t nat a b
  if (op == Op.n .div || op == Op.n .mod) && b[1]! == 0 && I64.lt 0 b[0]! then
    return pv0.arithDivK p t op a b
  return pv0.arithBits p t op a b

-- ---------------------------------------------------------------- loop candidates (prove.c 629-663)
/-- The row candidate `i` says at this point; no form when a measure or a sum cannot be made. -/
def Pv.candRow (pv0 : Pv) (p : Prog) (i : Nat) : Pv × Array UInt64 :=   -- C: prove.c 646-651
  let vi := (pv0.cw i 1).toNat
  let (pv, v) := pv0.measure p pv0.vars[vi]!.ty (pv0.curGet vi)
  if !Lin.ok v 0 then (pv, Lin.no)
  else
    let u1 := (pv.cw i 2).toNat
    let (pv, v2) :=
      if u1 == 0 then (pv, v)
      else
        let (q, u) := pv.measure p pv.vars[u1 - 1]!.ty (pv.curGet (u1 - 1))
        if Lin.ok u 0 then (q, Lin.add v 1 u 0xffffffffffffffff) else (q, Lin.no)
    if !Lin.ok v2 0 then (pv, Lin.no)
    else
      let base := Lin.getAt pv.cands (i * 25 + 7)
      if pv.cw i 0 != 0 then (pv, Lin.add v2 0xffffffffffffffff base 1)
      else (pv, Lin.add v2 1 base 0xffffffffffffffff)

/-- Whether candidate `i` is live and holds here. -/
def Pv.candHolds (pv0 : Pv) (p : Prog) (i : Nat) : Pv × Bool :=
  if pv0.cw i 3 == 0 then (pv0, false)
  else
    let (pv, row) := pv0.candRow p i
    if Lin.ok row 0 then pv.prove row else (pv, false)

/-- At the end of a turn of loop frame `fr`: the guesses that do not hold here are dropped. -/
def Pv.turnEnd (pv0 : Pv) (p : Prog) (fr : Nat) : Pv := Id.run do   -- C: prove.c 653-663
  let mut pv := pv0
  let c0 := pv.lw fr 1
  for i in [c0:c0 + pv.lw fr 2] do
    if pv.cw i 3 == 0 then
      continue
    let (q, ok) := pv.candHolds p i
    pv := q
    if ok then
      continue
    let u := Lin.ub pv.terms (pv.curGet (pv.cw i 1).toNat) 0
    let konst := pv.cw i 5 != 0
    let raised := pv.cw i 6
    if konst then
      pv := pv.cset i 6 (raised + 1)
    if konst && raised == 0 && u != Lin.inf && I64.lt (pv.cw i 7) u then
      pv := pv.cset i 7 u
    else
      pv := pv.cset i 3 0
    pv := pv.lset fr 4 1
  return pv

/-- A candidate at the top of the candidate stack: live, holding at the exits so far. -/
def Pv.addCand (pv0 : Pv) (kind v u1 : Nat) (base : Array UInt64) (konst : Bool) : Pv := Id.run do
  let i := pv0.ncand
  let cs := pv0.cands
  let pv := { pv0 with cands := Array.empty }
  let mut a := cs
  while a.size < i * 25 + 25 do
    a := a.push (0 : UInt64)
  a := ((a.set! (i * 25) kind.toUInt64).set! (i * 25 + 1) v.toUInt64).set! (i * 25 + 2) u1.toUInt64
  a := ((a.set! (i * 25 + 3) 1).set! (i * 25 + 4) 1).set! (i * 25 + 5) (if konst then 1 else 0)
  a := a.set! (i * 25 + 6) 0
  return { pv with cands := Lin.copy a (i * 25 + 7) base 0, ncand := i + 1 }

/-- The guessed invariants of a loop that assigns `vs` (C: prove.c 999-1012). -/
def Pv.guess (pv0 : Pv) (p : Prog) (vs : Array Nat) : Pv := Id.run do
  let mut pv := pv0
  let mut nums : Array Nat := Array.empty
  for v in vs do
    let ty := pv.vars[v]!.ty
    let (q, base) := pv.measure p ty (pv.curGet v)
    pv := q
    if !Lin.ok base 0 then
      continue
    pv := (pv.addCand 0 v 0 base false).addCand 1 v 0 base false
    let ub := Lin.ub pv.terms base 0
    if !Pv.isArr p ty && ub != Lin.inf then
      pv := pv.addCand 1 v 0 (Lin.const ub) true
    if nums.size < 6 then
      nums := nums.push v
  for i in [0:nums.size] do
    for j in [i + 1:nums.size] do
      let vi := nums[i]!
      let vj := nums[j]!
      let (q, base) := pv.measure p pv.vars[vi]!.ty (pv.curGet vi)
      let (q2, other) := q.measure p q.vars[vj]!.ty (q.curGet vj)
      pv := q2
      let d := Lin.add base 1 other 0xffffffffffffffff
      if Lin.ok d 0 then
        pv := (pv.addCand 0 vi (vj + 1) d false).addCand 1 vi (vj + 1) d false
  return pv

/-- At the top of every turn: what the value was before the loop bounds it, and the candidates'
rows (C: prove.c 1021-1031). -/
def Pv.loopTop (pv0 : Pv) (p : Prog) (fr : Nat) : Pv := Id.run do
  let mut pv := pv0
  let c0 := pv.lw fr 1
  for i in [c0:c0 + pv.lw fr 2] do
    if pv.cw i 3 == 0 then
      continue
    let vi := (pv.cw i 1).toNat
    let (q, mv) := pv.measure p pv.vars[vi]!.ty (pv.curGet vi)
    pv := q
    if !Lin.ok mv 0 then
      continue
    if Lin.plain mv && pv.cw i 2 == 0 then
      let t := mv[2]!
      let base := Lin.getAt pv.cands (i * 25 + 7)
      let lo := Lin.lb pv.terms base 0
      let hi := Lin.ub pv.terms base 0
      if pv.cw i 0 == 0 && I64.lt (pv.tw t 7) lo then
        pv := pv.tset t 7 lo
      if pv.cw i 0 == 1 && I64.lt hi (pv.tw t 6) then
        pv := pv.tset t 6 hi
    if pv.cw i 5 == 0 then
      let (q2, x) := pv.candRow p i
      pv := if Lin.ok x 0 then q2.fact x else q2
  return pv

-- ---------------------------------------------------------------- scan (prove.c 665-684)
/-- What `scan` finds: the variables assigned, in the order first met, and whether the code returns to
the block asked about or breaks out of the loop it is the body of (C: scan_vars, scan_ret, scan_brk). -/
structure Sc where
  vars : Array Nat
  seen : ByteArray
  ret : Bool
  brk : Bool
  deriving Inhabited

partial def Sc.walk (s0 : Sc) (p : Prog) (blk : Nat) (e : Nat) (depth : Nat) : Sc := Id.run do   -- C: prove.c 670-679
  if e == 0 then
    return s0
  let x := p.exprs[e]!
  let mut s := s0
  if x.kind == EK.assign && s.seen[x.var]! == 0 then
    let sn := s.seen
    let vs := s.vars
    s := { s with seen := ByteArray.empty, vars := Array.empty }
    s := { s with seen := sn.set! x.var 1, vars := vs.push x.var }
  if x.kind == EK.ret && x.block == blk then
    s := { s with ret := true }
  if x.kind == EK.brk && depth == 0 then
    s := { s with brk := true }
  let d := if x.kind == EK.loop then depth + 1 else depth
  s := ((s.walk p blk x.a d).walk p blk x.b d).walk p blk x.c d
  for a in x.args do
    s := s.walk p blk a d
  for arm in x.arms do
    s := s.walk p blk arm.body d
  return s

/-- The variables `a`, `b` and `c` assign; whether they return to `blk`, whether they break. -/
def Sc.of (p : Prog) (nvars : Nat) (blk a b c : Nat) : Sc :=
  let s : Sc := ⟨Array.empty, Live.zeros nvars, false, false⟩
  ((s.walk p blk a 0).walk p blk b 0).walk p blk c 0

end Leanc
