import Leanc.Base
/-! Linear forms and elimination, the prover's kernel. Pure and total.

A form is 18 words of an `Array UInt64` from an offset: `c, n, at0..7, k0..7`, the value
`c + k0·atom(at0) + …` with `n <= 8` atoms in rising order and no coefficient 0; as a fact or a row it
says that the value is `>= 0`. Signed numbers are `UInt64` in two's complement (`I64.*`). A form that
could not be made has `n = 9`. An atom is 12 words of the prover's table `terms`, its upper bound at 6
and its lower bound at 7.

The elimination keeps its rows in `r`, of `Lin.rowWords` words: the rows it is given, then those each
round makes (at most 160 a round, for 48 rounds). Its scratch `o`, of `Lin.bufWords` words, lists the
rows of a round (two lists of 168, used in turn), then holds the round's own tables. -/
namespace Leanc

def Lin.inf : UInt64 := 0x7fffffffffffffff   -- an upper bound not known
def Lin.big : UInt64 := 0x4000000000000000
def Lin.rowWords : Nat := 141264             -- (168 + 48 · 160) · 18
def Lin.bufWords : Nat := 1955               -- 2 · 168 + 2 · 96 + 4 · 160 + 18 + 256 + 512 + 1

def Lin.const (c : UInt64) : Array UInt64 := (Array.replicate 18 (0 : UInt64)).set! 0 c

def Lin.atom (a : UInt64) : Array UInt64 :=
  let l := (Array.replicate 18 (0 : UInt64)).set! 1 1
  (l.set! 2 a).set! 10 1

def Lin.ok (l : Array UInt64) (i : Nat) : Bool := l[i + 1]! <= 8

/-- The number of atoms of the form at `i`; 0 for one that could not be made. -/
@[inline] def Lin.len (l : Array UInt64) (i : Nat) : Nat :=
  let n := l[i + 1]!
  if n > 8 then 0 else n.toNat

def Lin.eq (a : Array UInt64) (ia : Nat) (b : Array UInt64) (ib : Nat) : Bool := Id.run do
  if a[ia]! != b[ib]! || a[ia + 1]! != b[ib + 1]! then
    return false
  let n := a[ia + 1]!
  for j in [0:(if n > 8 then 0 else n.toNat)] do   -- n = 9: a form that could not be made
    if a[ia + 2 + j]! != b[ib + 2 + j]! || a[ia + 10 + j]! != b[ib + 10 + j]! then
      return false
  return true

/-- The form at `s` of `src` copied to `d` of `w` (the words past `n` are not read). -/
def Lin.copy (w0 : Array UInt64) (d : Nat) (src : Array UInt64) (s : Nat) : Array UInt64 := Id.run do
  let mut w := (w0.set! d src[s]!).set! (d + 1) src[s + 1]!
  for j in [0:Lin.len src s] do
    w := w.set! (d + 2 + j) src[s + 2 + j]!
    w := w.set! (d + 10 + j) src[s + 10 + j]!
  return w

/-- `ka·a + kb·b`, the forms at `ia` of `a` and `ib` of `b`, written at `d` of `w`, which is another
array than `a` and `b`; `n = 9` there when a number leaves 64 signed bits or a ninth atom is needed. -/
def Lin.addTo (w0 : Array UInt64) (d : Nat) (a : Array UInt64) (ia : Nat) (ka : UInt64)
    (b : Array UInt64) (ib : Nat) (kb : UInt64) : Array UInt64 := Id.run do
  let mut w := w0.set! (d + 1) 9
  let ac := a[ia]!
  let bc := b[ib]!
  if !(I64.mulOk ac ka && I64.mulOk bc kb && I64.addOk (ac * ka) (bc * kb)) then
    return w
  let an := a[ia + 1]!.toNat
  let bn := b[ib + 1]!.toNat
  let mut i := 0
  let mut j := 0
  let mut n := 0
  for _ in [0:an + bn] do   -- each turn takes a term of a or of b
    if i >= an && j >= bn then
      break
    let mut x : UInt64 := 0
    let mut k : UInt64 := 0
    if j >= bn || (i < an && a[ia + 2 + i]! < b[ib + 2 + j]!) then
      x := a[ia + 2 + i]!
      let u := a[ia + 10 + i]!
      if !I64.mulOk u ka then
        return w
      k := u * ka
      i := i + 1
    else if i >= an || b[ib + 2 + j]! < a[ia + 2 + i]! then
      x := b[ib + 2 + j]!
      let v := b[ib + 10 + j]!
      if !I64.mulOk v kb then
        return w
      k := v * kb
      j := j + 1
    else
      x := a[ia + 2 + i]!
      let u := a[ia + 10 + i]!
      let v := b[ib + 10 + j]!
      if !(I64.mulOk u ka && I64.mulOk v kb && I64.addOk (u * ka) (v * kb)) then
        return w
      k := u * ka + v * kb
      i := i + 1
      j := j + 1
    if k != 0 then
      if n == 8 then
        return w
      w := w.set! (d + 2 + n) x
      w := w.set! (d + 10 + n) k
      n := n + 1
  w := w.set! d (ac * ka + bc * kb)
  return w.set! (d + 1) n.toUInt64

/-- `ka·a + kb·b` as a form of its own. -/
def Lin.add (a : Array UInt64) (ka : UInt64) (b : Array UInt64) (kb : UInt64) : Array UInt64 :=
  Lin.addTo (Array.replicate 18 (0 : UInt64)) 0 a 0 ka b 0 kb

/-- `a - b + c`. -/
def Lin.sub (a : Array UInt64) (b : Array UInt64) (c : UInt64) : Array UInt64 :=
  let r := Lin.add a 1 b 0xffffffffffffffff
  if Lin.ok r 0 then Lin.add r 1 (Lin.const c) 1 else r

/-- The least value of the form at `i` of `l` from the bounds of its atoms; `-INF` when not known. -/
def Lin.lb (terms : Array UInt64) (l : Array UInt64) (i : Nat) : UInt64 := Id.run do
  let mut s := l[i]!
  for j in [0:l[i + 1]!.toNat] do
    let k := l[i + 10 + j]!
    let t := l[i + 2 + j]!.toNat * 12
    let b := if I64.lt 0 k then terms[t + 7]! else terms[t + 6]!
    if b == Lin.inf || !I64.mulOk b k || !I64.addOk s (b * k) then
      return 0 - Lin.inf
    s := s + b * k
  return s

/-- The greatest value of the form, atoms with a negative coefficient taken as 0; `INF` when not known. -/
def Lin.ub (terms : Array UInt64) (l : Array UInt64) (i : Nat) : UInt64 := Id.run do
  let mut s := l[i]!
  for j in [0:l[i + 1]!.toNat] do
    let k := l[i + 10 + j]!
    if I64.lt 0 k then
      let u := terms[l[i + 2 + j]!.toNat * 12 + 6]!
      if u == Lin.inf || !I64.mulOk u k || !I64.addOk s (u * k) then
        return Lin.inf
      s := s + u * k
  return if I64.isNeg s then 0 else s

def Lin.gcd (a0 b0 : UInt64) : UInt64 := Id.run do
  let mut a := I64.abs a0
  let mut b := I64.abs b0
  for _ in [0:128] do   -- Euclid ends within 95 steps on 64-bit numbers
    if b == 0 then
      break
    let t := I64.mod a b
    a := b
    b := t
  return a

/-- The row at `d` of `o` divided by the gcd of its coefficients, the constant rounded down. -/
def Lin.norm (o0 : Array UInt64) (d : Nat) : Array UInt64 := Id.run do
  let mut o := o0
  let tn := o[d + 1]!.toNat
  let mut g : UInt64 := 0
  for j in [0:tn] do
    g := Lin.gcd g o[d + 10 + j]!
    if g == 1 then   -- it stays 1
      break
  if !I64.lt 1 g then
    return o
  for j in [0:tn] do
    o := o.set! (d + 10 + j) (I64.div o[d + 10 + j]! g)
  let c := o[d]!
  if !I64.isNeg c then
    return o.set! d (c / g)
  if I64.lt c (0 - Lin.big) then
    return o.set! d (I64.div c g)
  return o.set! d (0 - I64.div (0 - c + g - 1) g)

/-- In the table of rows at 1442 of `o` (512 slots, `gen · 2^16 + row` for this round's, a row of `r`):
512 when a row there equals the form at `d` of `q`, else the free slot for it. -/
def Lin.slot (o : Array UInt64) (gen : UInt64) (r : Array UInt64) (q : Array UInt64) (d : Nat) : Nat := Id.run do
  let mut h := q[d]! * 0x9E3779B97F4A7C15 + q[d + 1]!
  for j in [0:Lin.len q d] do
    h := (h ^^^ q[d + 2 + j]!) * 0x9E3779B97F4A7C15 + q[d + 10 + j]!
  let mut s := (h >>> 55).toNat
  for _ in [0:512] do
    let v := o[1442 + s]!
    if v >>> 16 != gen then
      return s
    if Lin.eq r ((v &&& 65535).toNat * 18) q d then
      return 512
    s := (s + 1) % 512
  return 512

/-- One round of `refute` over the `n` rows of `r` listed at `cur` of `o`: 0 when the rows have no
solution, 1 when nothing more can be told, `m + 2` when the next round has the `m` rows listed at
`168 - cur`. The new rows go to `r` from row `top`, which is given back. -/
def Lin.round (r0 : Array UInt64) (o0 : Array UInt64) (n : Nat) (cur : Nat) (top0 : Nat) :
    Nat × Nat × Array UInt64 × Array UInt64 := Id.run do
  let mut r := r0
  let mut o := o0   -- scratch: atoms 336, their slots 432, ip 528, in 688, kp 848, kn 1008, a new row 1168
  let nxt := 168 - cur
  let gen := o[1954]! + 1   -- the slots of the tables at 1186 and 1442 that hold an older `gen` are free
  o := o.set! 1954 gen
  let mut na := 0   -- an atom's slot holds `gen · 2^24 + pos · 2^16 + neg · 2^8 + id`, pos and neg its counts
  for i in [0:n] do
    let ri := o[cur + i]!.toNat * 18
    let rn := r[ri + 1]!.toNat
    if rn == 0 && I64.isNeg r[ri]! then
      return (0, top0, r, o)
    for j in [0:rn] do
      let x := r[ri + 2 + j]!
      let mut s := (x &&& 255).toNat   -- open addressing: an empty slot is met within 97 probes
      let mut v : UInt64 := 0
      for _ in [0:97] do
        v := o[1186 + s]!
        if v >>> 24 != gen || o[336 + (v &&& 255).toNat]! == x then
          break
        s := (s + 1) % 256
      if v >>> 24 != gen && na < 96 then
        v := (gen <<< 24) ||| na.toUInt64
        o := o.set! (336 + na) x
        o := o.set! (432 + na) s.toUInt64
        na := na + 1
      if v >>> 24 == gen then
        o := o.set! (1186 + s) (v + if I64.lt 0 r[ri + 10 + j]! then 65536 else 256)
  if na == 0 then
    return (1, top0, r, o)
  let mut best := 0
  let mut bc : UInt64 := 0
  for a in [0:na] do
    let v := o[1186 + o[432 + a]!.toNat]!
    let p := (v >>> 16) &&& 255
    let q := (v >>> 8) &&& 255
    if a == 0 || I64.lt (p * q - p - q) bc then
      best := a
      bc := p * q - p - q
  let x := o[336 + best]!
  let mut m := 0
  let mut np := 0
  let mut nn := 0
  for i in [0:n] do
    let ri := o[cur + i]!.toNat * 18
    let mut k : UInt64 := 0
    for j in [0:r[ri + 1]!.toNat] do
      if r[ri + 2 + j]! == x then
        k := r[ri + 10 + j]!
    if k == 0 then
      o := o.set! (nxt + m) o[cur + i]!
      m := m + 1
    else if I64.lt 0 k then
      o := o.set! (528 + np) ri.toUInt64
      o := o.set! (848 + np) k
      np := np + 1
    else
      o := o.set! (688 + nn) ri.toUInt64
      o := o.set! (1008 + nn) (0 - k)
      nn := nn + 1
  let hashed := np * nn >= 16   -- many pairs: their rows are looked up in the table, not compared with each
  if hashed then
    for i in [0:m] do
      let sl := Lin.slot o gen r r (o[nxt + i]!.toNat * 18)
      if sl < 512 then
        o := o.set! (1442 + sl) ((gen <<< 16) ||| o[nxt + i]!)
  let mut top := top0
  for p in [0:np] do
    for q in [0:nn] do
      let kp := o[848 + p]!
      let kq := o[1008 + q]!
      let g0 := Lin.gcd kq kp
      let ip := o[528 + p]!.toNat
      let iq := o[688 + q]!.toNat
      o := Lin.addTo o 1168 r ip (I64.div kq g0) r iq (I64.div kp g0)
      if o[1169]! <= 8 then
        o := Lin.norm o 1168
        if o[1169]! == 0 then
          if I64.isNeg o[1168]! then
            return (0, top, r, o)
        else
          let mut dup := false
          let mut sl := 0
          if hashed then
            sl := Lin.slot o gen r o 1168
            dup := sl == 512
          else
            let c := o[1168]!
            for i in [0:m] do
              let ri := o[nxt + i]!.toNat * 18
              if r[ri]! == c && Lin.eq r ri o 1168 then
                dup := true
                break
          if !dup then
            if m >= 160 then
              return (1, top, r, o)
            r := Lin.copy r (top * 18) o 1168
            o := o.set! (nxt + m) top.toUInt64
            if hashed then
              o := o.set! (1442 + sl) ((gen <<< 16) ||| top.toUInt64)
            top := top + 1
            m := m + 1
  return (m + 2, top, r, o)

/-- Whether the `n` rows at the start of `r` (each `>= 0`) have no solution: Fourier-Motzkin
elimination, at most 48 rounds. Gives back `r` and the scratch `o`. -/
def Lin.refute (r0 : Array UInt64) (o0 : Array UInt64) (n0 : Nat) : Bool × Array UInt64 × Array UInt64 := Id.run do
  let mut r := r0
  let mut o := o0
  for i in [0:n0] do
    o := o.set! i i.toUInt64
  let mut n := n0
  let mut cur := 0
  let mut top := n0
  for _ in [0:48] do
    let (k, t, r1, o1) := Lin.round r o n cur top
    r := r1
    o := o1
    if k < 2 then
      return (k == 0, r, o)
    n := k - 2
    cur := 168 - cur
    top := t
  return (false, r, o)

end Leanc
