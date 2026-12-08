import Leanc.Base
/-! Linear forms and elimination, the prover's kernel. Pure and total.

A form is 18 words of an `Array UInt64` from an offset: `c, n, at0..7, k0..7`, the value
`c + k0·atom(at0) + …` with `n <= 8` atoms in rising order and no coefficient 0; as a fact or a row it
says that the value is `>= 0`. Signed numbers are `UInt64` in two's complement (`I64.*`). A form that
could not be made has `n = 9`. An atom is 12 words of the prover's table `terms`, its upper bound at 6
and its lower bound at 7.

The elimination keeps its rows in `r`, of `Lin.rowWords` words: the rows it is given, then those each
round makes (at most 160 a round, for 48 rounds). Its scratch `o`, of `Lin.bufWords` words, lists the
rows of a round (two lists of 168, used in turn), then holds the round's own tables.

Every index is proven for Lean's kernel: a function checks the offsets it is given against the sizes once
(`18 ≤ a.size ∧ ia ≤ a.size - 18`), and where they do not hold it answers what claims nothing: no form,
an unknown bound, no slot, no refutation. `addTo` and `norm` work in a `Vector`, whose size the proofs
know. -/
namespace Leanc

def Lin.inf : UInt64 := 0x7fffffffffffffff   -- an upper bound not known
def Lin.big : UInt64 := 0x4000000000000000
def Lin.rowWords : Nat := 141264             -- (168 + 48 · 160) · 18
def Lin.bufWords : Nat := 1955               -- 2 · 168 + 2 · 96 + 4 · 160 + 18 + 256 + 512 + 1

def Lin.const (c : UInt64) : Array UInt64 := (Array.replicate 18 (0 : UInt64)).set 0 c

def Lin.atom (a : UInt64) : Array UInt64 :=
  (((Array.replicate 18 (0 : UInt64)).set 1 1).set 2 a).set 10 1

/-- Whether the form at `i` was made; false where there is none. -/
@[inline] def Lin.ok (l : Array UInt64) (i : Nat) : Bool :=
  if h : i < l.size - 1 then l[i + 1] <= 8 else false

/-- The number of atoms of the form at `i`; 0 for one that could not be made. -/
@[inline] def Lin.len (l : Array UInt64) (i : Nat) : Nat :=
  if h : i < l.size - 1 then
    let n := l[i + 1].toNat
    if n > 8 then 0 else n
  else 0

theorem Lin.len_le (l : Array UInt64) (i : Nat) : Lin.len l i ≤ 8 := by
  unfold Lin.len; split
  · dsimp only; split <;> omega
  · omega

/-- Below 256: an index of the round's tables. -/
theorem Lin.low8 (v : UInt64) : (v &&& 255).toNat < 256 := by
  rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

def Lin.eq (a : Array UInt64) (ia : Nat) (b : Array UInt64) (ib : Nat) : Bool := Id.run do
  if h : 18 ≤ a.size ∧ ia ≤ a.size - 18 ∧ 18 ≤ b.size ∧ ib ≤ b.size - 18 then
    if a[ia] != b[ib] || a[ia + 1] != b[ib + 1] then
      return false
    let n := a[ia + 1].toNat
    if hn : n ≤ 8 then   -- n = 9: a form that could not be made
      for hj : j in [0:n] do
        have : j < n := hj.upper
        if a[ia + 2 + j] != b[ib + 2 + j] || a[ia + 10 + j] != b[ib + 10 + j] then
          return false
    return true
  return false

/-- The form at `s` of `src` copied to `d` of `w` (the words past `n` are not read); no form (`n = 10`)
when `src` has none there. -/
def Lin.copy (w0 : Array UInt64) (d : Nat) (src : Array UInt64) (s : Nat) : Array UInt64 := Id.run do
  if hw : 18 ≤ w0.size ∧ d ≤ w0.size - 18 then
    let mut w : Vector UInt64 w0.size := ⟨w0, rfl⟩
    if h : 18 ≤ src.size ∧ s ≤ src.size - 18 then
      w := (w.set d src[s]).set (d + 1) src[s + 1]
      let n := src[s + 1].toNat
      if hn : n ≤ 8 then
        for hj : j in [0:n] do
          have : j < n := hj.upper
          w := (w.set (d + 2 + j) src[s + 2 + j]).set (d + 10 + j) src[s + 10 + j]
    else
      w := w.set (d + 1) 10
    return w.toArray
  return w0

/-- `ka·a + kb·b`, the forms at `ia` of `a` and `ib` of `b`, written at `d` of `w`; `n = 9` there when a
number leaves 64 signed bits, a ninth atom is needed, or `a` or `b` has no form there. -/
def Lin.addTo {m : Nat} (w0 : Vector UInt64 m) (d : Nat) (a : Array UInt64) (ia : Nat) (ka : UInt64)
    (b : Array UInt64) (ib : Nat) (kb : UInt64) : Vector UInt64 m := Id.run do
  if hw : 18 ≤ w0.size ∧ d ≤ w0.size - 18 then
    have : 18 ≤ m ∧ d ≤ m - 18 := hw
    let mut w := w0.set (d + 1) 9
    if h : 18 ≤ a.size ∧ ia ≤ a.size - 18 ∧ 18 ≤ b.size ∧ ib ≤ b.size - 18 then
      let ac := a[ia]
      let bc := b[ib]
      if !(I64.mulOk ac ka && I64.mulOk bc kb && I64.addOk (ac * ka) (bc * kb)) then
        return w
      let an := a[ia + 1].toNat
      let bn := b[ib + 1].toNat
      if hn : an ≤ 8 ∧ bn ≤ 8 then
        let mut i := 0
        let mut j := 0
        let mut n := 0
        for _ in [0:16] do   -- each turn takes the least atom of a and b, of one or of both
          let mut x : UInt64 := 0
          let mut k : UInt64 := 0
          let mut ta := false   -- a's term is taken
          let mut tb := false
          if hi : i < an then
            if hj : j < bn then
              let xa := a[ia + 2 + i]
              let xb := b[ib + 2 + j]
              ta := xa <= xb
              tb := xb <= xa
            else
              ta := true
          else if hj : j < bn then
            tb := true
          else
            break
          if hi : ta ∧ i < an then
            x := a[ia + 2 + i]
            let u := a[ia + 10 + i]
            if !I64.mulOk u ka then
              return w
            k := u * ka
            i := i + 1
          if hj : tb ∧ j < bn then
            x := b[ib + 2 + j]
            let v := b[ib + 10 + j]
            if !(I64.mulOk v kb && I64.addOk k (v * kb)) then
              return w
            k := k + v * kb
            j := j + 1
          if k != 0 then
            if hn : n < 8 then
              w := (w.set (d + 2 + n) x).set (d + 10 + n) k
              n := n + 1
            else
              return w
        w := w.set d (ac * ka + bc * kb)
        return w.set (d + 1) n.toUInt64
    return w
  return w0

/-- `ka·a + kb·b` as a form of its own. -/
def Lin.add (a : Array UInt64) (ka : UInt64) (b : Array UInt64) (kb : UInt64) : Array UInt64 :=
  (Lin.addTo (Vector.replicate 18 (0 : UInt64)) 0 a 0 ka b 0 kb).toArray

/-- `a - b + c`. -/
def Lin.sub (a : Array UInt64) (b : Array UInt64) (c : UInt64) : Array UInt64 :=
  let r := Lin.add a 1 b 0xffffffffffffffff
  if Lin.ok r 0 then Lin.add r 1 (Lin.const c) 1 else r

/-- The least value of the form at `i` of `l` from the bounds of its atoms; `-INF` when not known. -/
def Lin.lb (terms : Array UInt64) (l : Array UInt64) (i : Nat) : UInt64 := Id.run do
  if h : 18 ≤ l.size ∧ i ≤ l.size - 18 ∧ Lin.ok l i then
    let mut s := l[i]
    for hj : j in [0:Lin.len l i] do
      have : j < 8 := Nat.lt_of_lt_of_le hj.upper (Lin.len_le l i)
      let k := l[i + 10 + j]
      let t := (l[i + 2 + j] * 12).toNat
      if ht : t < terms.size - 7 then
        let b := if I64.lt 0 k then terms[t + 7] else terms[t + 6]
        if b == Lin.inf || !I64.mulOk b k || !I64.addOk s (b * k) then
          return 0 - Lin.inf
        s := s + b * k
      else
        return 0 - Lin.inf
    return s
  return 0 - Lin.inf

/-- The greatest value of the form, atoms with a negative coefficient taken as 0; `INF` when not known. -/
def Lin.ub (terms : Array UInt64) (l : Array UInt64) (i : Nat) : UInt64 := Id.run do
  if h : 18 ≤ l.size ∧ i ≤ l.size - 18 ∧ Lin.ok l i then
    let mut s := l[i]
    for hj : j in [0:Lin.len l i] do
      have : j < 8 := Nat.lt_of_lt_of_le hj.upper (Lin.len_le l i)
      let k := l[i + 10 + j]
      if I64.lt 0 k then
        let t := (l[i + 2 + j] * 12).toNat
        if ht : t < terms.size - 6 then
          let u := terms[t + 6]
          if u == Lin.inf || !I64.mulOk u k || !I64.addOk s (u * k) then
            return Lin.inf
          s := s + u * k
        else
          return Lin.inf
    return if I64.isNeg s then 0 else s
  return Lin.inf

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
def Lin.norm {m : Nat} (o0 : Vector UInt64 m) (d : Nat) : Vector UInt64 m := Id.run do
  if h : 18 ≤ o0.size ∧ d ≤ o0.size - 18 then
    have : 18 ≤ m ∧ d ≤ m - 18 := h
    let tn := o0[d + 1].toNat
    if hn : tn ≤ 8 then
      let mut g : UInt64 := 0
      for hj : j in [0:tn] do
        have : j < tn := hj.upper
        g := Lin.gcd g o0[d + 10 + j]
        if g == 1 then   -- it stays 1
          break
      if !I64.lt 1 g then
        return o0
      let mut o := o0
      for hj : j in [0:tn] do
        have : j < tn := hj.upper
        o := o.set (d + 10 + j) (I64.div o[d + 10 + j] g)
      let c := o[d]
      if !I64.isNeg c then
        return o.set d (c / g)
      if I64.lt c (0 - Lin.big) then
        return o.set d (I64.div c g)
      return o.set d (0 - I64.div (0 - c + g - 1) g)
  return o0

/-- In the table of rows at 1442 of `o` (512 slots, `gen · 2^16 + row` for this round's, a row of `r`):
512 when a row there equals the form at `d` of `q`, else the free slot for it. -/
def Lin.slot {m : Nat} (o : Vector UInt64 m) (gen : UInt64) (r : Array UInt64) (q : Array UInt64) (d : Nat) : Nat := Id.run do
  if h : Lin.bufWords ≤ o.size ∧ 18 ≤ q.size ∧ d ≤ q.size - 18 then
    have : 1955 ≤ o.size := h.1
    let mut x := q[d] * 0x9E3779B97F4A7C15 + q[d + 1]
    for hj : j in [0:Lin.len q d] do
      have : j < 8 := Nat.lt_of_lt_of_le hj.upper (Lin.len_le q d)
      x := (x ^^^ q[d + 2 + j]) * 0x9E3779B97F4A7C15 + q[d + 10 + j]
    let mut s := (x >>> 55).toNat
    for _ in [0:512] do
      if hs : s < 512 then
        let v := o[1442 + s]
        if v >>> 16 != gen then
          return s
        if Lin.eq r ((v &&& 65535) * 18).toNat q d then
          return 512
        s := (s + 1) % 512
  return 512

/-- One round of `refute` over the `n` rows of `r` listed at `cur` of `o`: 0 when the rows have no
solution, 1 when nothing more can be told, `m + 2` when the next round has the `m` rows listed at
`168 - cur`. The new rows go to `r` from row `top`, which is given back. -/
def Lin.round {mo : Nat} (r0 : Array UInt64) (o0 : Vector UInt64 mo) (n : Nat) (cur : Nat) (top0 : Nat) :
    Nat × Nat × Array UInt64 × Vector UInt64 mo := Id.run do
  if hsz : 1955 ≤ o0.size ∧ n ≤ 168 ∧ cur ≤ 168 then   -- 1955: Lin.bufWords
    have : 1955 ≤ mo := hsz.1
    let mut r := r0
    let mut o := o0   -- scratch: atoms 336, their slots 432, ip 528, in 688, kp 848, kn 1008, a new row 1168
    let nxt := 168 - cur
    let gen := o[1954] + 1   -- the slots of the tables at 1186 and 1442 that hold an older `gen` are free
    o := o.set 1954 gen
    let mut na := 0   -- an atom's slot holds `gen · 2^24 + pos · 2^16 + neg · 2^8 + id`, pos and neg its counts
    for hi : i in [0:n] do
      have : i < n := hi.upper
      let ri := (o[cur + i] * 18).toNat
      if hr : 18 ≤ r.size ∧ ri ≤ r.size - 18 then
        let rn := r[ri + 1].toNat
        if hn : rn ≤ 8 then
          if rn == 0 && I64.isNeg r[ri] then
            return (0, top0, r, o)
          for hj : j in [0:rn] do
            have : j < rn := hj.upper
            let x := r[ri + 2 + j]
            let mut s := (x &&& 255).toNat   -- open addressing: an empty slot is met within 97 probes
            let mut v : UInt64 := 0
            for _ in [0:97] do
              if hs : s < 256 then
                v := o[1186 + s]
                if v >>> 24 != gen || o[336 + (v &&& 255).toNat]'(by have := Lin.low8 v; omega) == x then
                  break
                s := (s + 1) % 256
            if hs : s < 256 then
              if hn : v >>> 24 != gen ∧ na < 96 then
                v := (gen <<< 24) ||| na.toUInt64
                o := (o.set (336 + na) x).set (432 + na) s.toUInt64
                na := na + 1
              if v >>> 24 == gen then
                o := o.set (1186 + s) (v + if I64.lt 0 r[ri + 10 + j] then 65536 else 256)
        else
          return (1, top0, r, o)
      else
        return (1, top0, r, o)
    if na == 0 then
      return (1, top0, r, o)
    else
      let mut x : UInt64 := 0   -- the atom eliminated
      let mut bc : UInt64 := 0
      for ha : a in [0:min na 96] do
        have : a < 96 := Nat.lt_of_lt_of_le ha.upper (Nat.min_le_right ..)
        let v := o[1186 + (o[432 + a] &&& 255).toNat]'(by have := Lin.low8 o[432 + a]; omega)
        let p := (v >>> 16) &&& 255
        let q := (v >>> 8) &&& 255
        if a == 0 || I64.lt (p * q - p - q) bc then
          x := o[336 + a]
          bc := p * q - p - q
      let mut m := 0
      let mut np := 0
      let mut nn := 0
      for hi : i in [0:n] do
        have : i < n := hi.upper
        let ri := (o[cur + i] * 18).toNat
        if hr : 18 ≤ r.size ∧ ri ≤ r.size - 18 ∧ m < 168 ∧ np < 160 ∧ nn < 160 then
          let mut k : UInt64 := 0
          for hj : j in [0:Lin.len r ri] do
            have : j < 8 := Nat.lt_of_lt_of_le hj.upper (Lin.len_le r ri)
            if r[ri + 2 + j] == x then
              k := r[ri + 10 + j]
          if k == 0 then
            o := o.set (nxt + m) o[cur + i]
            m := m + 1
          else if I64.lt 0 k then
            o := (o.set (528 + np) ri.toUInt64).set (848 + np) k
            np := np + 1
          else
            o := (o.set (688 + nn) ri.toUInt64).set (1008 + nn) (0 - k)
            nn := nn + 1
        else
          return (1, top0, r, o)
      let pn := min np 160
      let qn := min nn 160
      let hashed := pn * qn >= 16   -- many pairs: their rows are looked up in the table, not compared with each
      if hashed then
        for hi : i in [0:min m 168] do
          have : i < 168 := Nat.lt_of_lt_of_le hi.upper (Nat.min_le_right ..)
          let sl := Lin.slot o gen r r (o[nxt + i] * 18).toNat
          if hs : sl < 512 then
            o := o.set (1442 + sl) ((gen <<< 16) ||| o[nxt + i])
      let mut top := top0
      for hp : p in [0:pn] do
        have : p < 160 := Nat.lt_of_lt_of_le hp.upper (Nat.min_le_right ..)
        for hq : q in [0:qn] do
          have : q < 160 := Nat.lt_of_lt_of_le hq.upper (Nat.min_le_right ..)
          let kp := o[848 + p]
          let kq := o[1008 + q]
          let g0 := Lin.gcd kq kp
          let ip := o[528 + p].toNat
          let iq := o[688 + q].toNat
          o := Lin.addTo o 1168 r ip (I64.div kq g0) r iq (I64.div kp g0)
          if o[1169] <= 8 then
            o := Lin.norm o 1168
            if o[1169] == 0 then
              if I64.isNeg o[1168] then
                return (0, top, r, o)
            else
              let mut dup := false
              let mut sl := 0
              if hashed then
                sl := Lin.slot o gen r o.toArray 1168
                dup := sl == 512
              else
                let c := o[1168]
                for hi : i in [0:min m 168] do
                  have : i < 168 := Nat.lt_of_lt_of_le hi.upper (Nat.min_le_right ..)
                  let ri := (o[nxt + i] * 18).toNat
                  if hr : ri < r.size then
                    if r[ri] == c && Lin.eq r ri o.toArray 1168 then
                      dup := true
                      break
              if !dup then
                if hm : m < 160 ∧ top < r.size / 18 then
                  r := Lin.copy r (top * 18) o.toArray 1168
                  o := o.set (nxt + m) top.toUInt64
                  if hs : hashed ∧ sl < 512 then
                    o := o.set (1442 + sl) ((gen <<< 16) ||| top.toUInt64)
                  top := top + 1
                  m := m + 1
                else
                  return (1, top, r, o)
      return (min m 168 + 2, top, r, o)
  return (1, top0, r0, o0)

/-- Whether the `n` rows at the start of `r` (each `>= 0`) have no solution: Fourier-Motzkin
elimination, at most 48 rounds. Gives back `r` and the scratch `o`. -/
def Lin.refute (r0 : Array UInt64) (o0 : Array UInt64) (n0 : Nat) : Bool × Array UInt64 × Array UInt64 := Id.run do
  if h : Lin.bufWords ≤ o0.size ∧ n0 ≤ 168 then
    have : 1955 ≤ o0.size := h.1
    let mut r := r0
    let mut o : Vector UInt64 o0.size := ⟨o0, rfl⟩
    for hi : i in [0:n0] do
      have : i < n0 := hi.upper
      o := o.set i i.toUInt64
    let mut n := n0
    let mut cur := 0
    let mut top := n0
    for _ in [0:48] do
      let (k, t, r1, o1) := Lin.round r o n cur top
      r := r1
      o := o1
      if k < 2 then
        return (k == 0, r, o.toArray)
      n := k - 2
      cur := 168 - cur
      top := t
    return (false, r, o.toArray)
  return (false, r0, o0)

end Leanc
