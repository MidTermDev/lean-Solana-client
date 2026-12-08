import LeancHost
/-! Bytes and text, signed numbers, the name table, the keyword and symbol codes, fatal errors.
Everything here but the two error functions is pure and total. -/
namespace Leanc

-- ---------------------------------------------------------------- bytes and text
/-- Byte `i`, or 0 outside the buffer. -/
def Bytes.get0 (b : ByteArray) (i : Nat) : UInt64 :=
  if h : i < b.size then b[i].toUInt64 else 0

@[simp] theorem Bytes.size_set (b : ByteArray) (i : Nat) (v : UInt8) (h : i < b.size) : (b.set i v h).size = b.size := by
  cases b; simp [ByteArray.set, ByteArray.size]

def Bytes.starts (s : ByteArray) (pre : ByteArray) : Bool := Id.run do
  if h : pre.size ≤ s.size then
    for hi : i in [0:pre.size] do
      have : i < pre.size := hi.upper
      if s[i] != pre[i] then
        return false
    return true
  else
    return false

/-- Element `i`, or 0 outside the array. -/
def Nats.get0 (a : Array Nat) (i : Nat) : Nat :=
  if h : i < a.size then a[i] else 0

/-- One past the last place of byte `c` in `s`, or 0 if there is none. -/
def Bytes.rfind (s : ByteArray) (c : UInt8) : Nat := Id.run do
  let mut r := 0
  for h : i in [0:s.size] do
    have : i < s.size := h.upper
    if s[i] == c then
      r := i + 1
  return r

/-- `%u`: decimal. -/
def Bytes.dec (b0 : ByteArray) (v0 : Nat) : ByteArray := Id.run do
  let v := v0.toUInt64
  let mut d : UInt64 := 1
  for _i in [0:19] do
    if v / d >= 10 then
      d := d * 10
  let mut b := b0
  for _i in [0:20] do
    b := b.push (48 + v / d % 10).toUInt8
    if d < 10 then
      break
    d := d / 10
  return b

/-- `%ld` of a signed number held in two's complement. -/
def Bytes.int (b : ByteArray) (v : UInt64) : ByteArray :=
  if v >= 0x8000000000000000 then Bytes.dec (b.push 45) (0 - v).toNat else Bytes.dec b v.toNat

/-- `%lx`: lower-case hexadecimal, no padding. -/
def Bytes.hex (b0 : ByteArray) (v : UInt64) : ByteArray := Id.run do
  let mut b := b0
  let mut seen := false
  for i in [0:16] do
    let d := (v >>> (60 - 4 * i).toUInt64) &&& 15
    if d != 0 || i == 15 then
      seen := true
    if seen then
      b := b.push (if d < 10 then 48 + d else 87 + d).toUInt8
  return b

/-- The text of the dumps: `\` and `"` behind a backslash, other printable ASCII as it is, the rest `\xNN`. -/
def Bytes.quoted (b0 : ByteArray) (s : ByteArray) : ByteArray := Id.run do
  let mut b := b0.push 34
  for c in s do
    if c == 34 || c == 92 then
      b := (b.push 92).push c
    else if c >= 32 && c <= 126 then
      b := b.push c
    else
      let hi := c >>> 4
      let lo := c &&& 15
      b := ((b.push 92).push 120).push (if hi < 10 then 48 + hi else 87 + hi)
      b := b.push (if lo < 10 then 48 + lo else 87 + lo)
  return b.push 34

/-- Bytes from hexadecimal text; anything that is not a digit separates. -/
def unhex (s : ByteArray) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  let mut hi : UInt8 := 0
  let mut half := false
  for c in s do
    let mut d : UInt8 := 255
    if c >= 48 && c <= 57 then
      d := c - 48
    else if c >= 97 && c <= 102 then
      d := c - 87
    else if c >= 65 && c <= 70 then
      d := c - 55
    if d != 255 then
      if half then
        b := b.push (hi * 16 + d)
      hi := d
      half := !half
  return b

-- ---------------------------------------------------------------- signed 64-bit numbers, as UInt64 in two's complement
@[inline] def I64.isNeg (a : UInt64) : Bool := a >= 0x8000000000000000
@[inline] def I64.lt (a b : UInt64) : Bool := (a ^^^ 0x8000000000000000) < (b ^^^ 0x8000000000000000)
@[inline] def I64.le (a b : UInt64) : Bool := (a ^^^ 0x8000000000000000) <= (b ^^^ 0x8000000000000000)
@[inline] def I64.neg (a : UInt64) : UInt64 := 0 - a
@[inline] def I64.abs (a : UInt64) : UInt64 := if I64.isNeg a then 0 - a else a

/-- `a + b` stays in 64 signed bits. -/
@[inline] def I64.addOk (a b : UInt64) : Bool := ((a ^^^ (a + b)) &&& (b ^^^ (a + b))) < 0x8000000000000000

/-- `a * b` stays in 64 signed bits. -/
@[inline] def I64.mulOk (a b : UInt64) : Bool :=
  let x := I64.abs a
  let y := I64.abs b
  if x < 0x80000000 && y < 0x80000000 then true
  else if x != 0 && x * y / x != y then false
  else if I64.isNeg a != I64.isNeg b then x * y <= 0x8000000000000000
  else x * y < 0x8000000000000000

/-- `a / b`, towards zero. By zero: 0. -/
@[inline] def I64.div (a b : UInt64) : UInt64 :=
  let q := I64.abs a / I64.abs b
  if I64.isNeg a != I64.isNeg b then 0 - q else q

/-- `a % b`, of the sign of `a`. By zero: `a`. -/
@[inline] def I64.mod (a b : UInt64) : UInt64 :=
  let r := I64.abs a % I64.abs b
  if I64.isNeg a then 0 - r else r

-- ---------------------------------------------------------------- names
abbrev Name := Nat      -- an interned string: 0 = none, 1 = the empty string

structure Names where
  bytes : ByteArray      -- every name, end to end
  offs : Array Nat       -- name i is bytes[offs[i] : offs[i+1]]
  slots : Array Nat      -- open addressing on FNV-1a; id + 1, 0 = free; size a power of two
  deriving Inhabited

def Names.hash (b : ByteArray) : UInt64 := Id.run do
  let mut h : UInt64 := 0xcbf29ce484222325
  for x in b do
    h := (h ^^^ x.toUInt64) * 0x100000001b3
  return h

def Names.eqAt (nm : Names) (id : Nat) (b : ByteArray) : Bool := Id.run do
  if h : id < nm.offs.size - 1 then
    let lo := nm.offs[id]
    let hi := nm.offs[id + 1]'(by omega)
    if h2 : lo ≤ hi ∧ hi ≤ nm.bytes.size ∧ hi - lo = b.size then
      for hj : i in [0:b.size] do
        have : i < b.size := hj.upper
        if nm.bytes[lo + i] != b[i] then
          return false
      return true
  return false

/-- The id of `b`, or 0 if it was never interned. Reads only. -/
def Names.find (nm : Names) (b : ByteArray) : Nat := Id.run do
  let mask := nm.slots.size - 1
  let mut i := (Names.hash b).toNat % nm.slots.size
  for _k in [0:nm.slots.size] do
    if h : i < nm.slots.size then
      let v := nm.slots[i]
      if v == 0 then
        return 0
      if nm.eqAt (v - 1) b then
        return v - 1
      i := (i + 1) &&& mask
    else
      return 0
  return 0

/-- A name that `find` did not find: the next id. -/
def Names.add (nm : Names) (b : ByteArray) : Names × Nat := Id.run do
  let ⟨bytes, offs, slots⟩ := nm
  let id := offs.size - 1
  let mut slots := slots
  if 2 * (id + 1) >= slots.size then
    let n := 2 * slots.size
    let mut s2 : Array Nat := Array.replicate n 0
    for v in slots do
      if hv : v != 0 ∧ v < offs.size then
        let lo := offs[v - 1]
        let hi := offs[v]
        let mut h : UInt64 := 0xcbf29ce484222325
        if hb : hi ≤ bytes.size then
          for hj : j in [lo:hi] do
            have : j < hi := hj.upper
            h := (h ^^^ bytes[j].toUInt64) * 0x100000001b3
        let mut i := h.toNat % n
        for _k in [0:n] do
          if hn : i < s2.size then
            if s2[i] == 0 then
              break
            i := (i + 1) &&& (n - 1)
        if hn : i < s2.size then
          s2 := s2.set i v
    slots := s2
  let mut i := (Names.hash b).toNat % slots.size
  for _k in [0:slots.size] do
    if hn : i < slots.size then
      if slots[i] == 0 then
        break
      i := (i + 1) &&& (slots.size - 1)
  let all := bytes ++ b
  return (⟨all, offs.push all.size, if hn : i < slots.size then slots.set i (id + 1) else slots⟩, id)

def Names.intern (nm : Names) (b : ByteArray) : Names × Nat :=
  let found := nm.find b
  if found != 0 then (nm, found) else nm.add b

/-- The text of a name; of name 0, nothing. -/
def Names.get (nm : Names) (id : Nat) : ByteArray :=
  if h : id < nm.offs.size - 1 then nm.bytes.extract (nm.offs[id]'(by omega)) (nm.offs[id + 1]'(by omega)) else ByteArray.empty

/-- Interns the words of `s`, which one space separates. -/
def Names.addWords (nm0 : Names) (s : ByteArray) : Names := Id.run do
  let mut nm := nm0
  let mut lo := 0
  for i in [0:s.size + 1] do
    if i == s.size || Bytes.get0 s i == 32 then
      let (q, _id) := nm.intern (s.extract lo i)
      nm := q
      lo := i + 1
  return nm

/-- The table every compile starts from: the empty string, then the keywords and symbols, so that their
ids are the constants `K.*` below. -/
def Names.init : Names :=
  let (nm, _id) := Names.intern ⟨ByteArray.empty, #[0, 0], Array.replicate 16 0⟩ ByteArray.empty
  let nm := nm.addWords "def partial private protected structure inductive where namespace end open import if then else match with let mut do for in while return break continue fun theorem instance abbrev opaque deriving unless repeat mutual section example unsafe noncomputable extends class set_option attribute universe variable export macro syntax lemma axiom at have show from by".toUTF8
  nm.addWords "<<< >>> &&& ||| ^^^ ~~~ |>. := => -> <- && || == != <= >= ++ :: .. #v[ #[ |> <| ← → ⟨ ⟩ × ≠ ≤ ≥ ∧ ∨ ¬ ↔ ∈ ∣ ↦ ( ) [ ] { } , : ; | @ # + - * / % < > = ! . ? ^ $ &".toUTF8

-- Keywords: the word and an underscore. Symbols: a name each.
def K.def_ : Nat := 2
def K.partial_ : Nat := 3
def K.private_ : Nat := 4
def K.protected_ : Nat := 5
def K.structure_ : Nat := 6
def K.inductive_ : Nat := 7
def K.where_ : Nat := 8
def K.namespace_ : Nat := 9
def K.end_ : Nat := 10
def K.open_ : Nat := 11
def K.import_ : Nat := 12
def K.if_ : Nat := 13
def K.then_ : Nat := 14
def K.else_ : Nat := 15
def K.match_ : Nat := 16
def K.with_ : Nat := 17
def K.let_ : Nat := 18
def K.mut_ : Nat := 19
def K.do_ : Nat := 20
def K.for_ : Nat := 21
def K.in_ : Nat := 22
def K.while_ : Nat := 23
def K.return_ : Nat := 24
def K.break_ : Nat := 25
def K.continue_ : Nat := 26
def K.fun_ : Nat := 27
def K.theorem_ : Nat := 28
def K.instance_ : Nat := 29
def K.abbrev_ : Nat := 30
def K.opaque_ : Nat := 31
def K.deriving_ : Nat := 32
def K.unless_ : Nat := 33
def K.repeat_ : Nat := 34
def K.mutual_ : Nat := 35
def K.section_ : Nat := 36
def K.example_ : Nat := 37
def K.unsafe_ : Nat := 38
def K.noncomputable_ : Nat := 39
def K.extends_ : Nat := 40
def K.class_ : Nat := 41
def K.set_option_ : Nat := 42
def K.attribute_ : Nat := 43
def K.universe_ : Nat := 44
def K.variable_ : Nat := 45
def K.export_ : Nat := 46
def K.macro_ : Nat := 47
def K.syntax_ : Nat := 48
def K.lemma_ : Nat := 49
def K.axiom_ : Nat := 50
def K.at_ : Nat := 51
def K.have_ : Nat := 52
def K.show_ : Nat := 53
def K.from_ : Nat := 54
def K.by_ : Nat := 55
def K.shl : Nat := 56           -- <<<
def K.shr : Nat := 57           -- >>>
def K.band : Nat := 58          -- &&&
def K.bor : Nat := 59           -- |||
def K.bxor : Nat := 60          -- ^^^
def K.bnot : Nat := 61          -- ~~~
def K.pipeDot : Nat := 62       -- |>.
def K.assign : Nat := 63        -- :=
def K.darrow : Nat := 64        -- =>
def K.arrow : Nat := 65         -- ->
def K.larrow : Nat := 66        -- <-
def K.and : Nat := 67           -- &&
def K.or : Nat := 68            -- ||
def K.beq : Nat := 69           -- ==
def K.bne : Nat := 70           -- !=
def K.le : Nat := 71            -- <=
def K.ge : Nat := 72            -- >=
def K.append : Nat := 73        -- ++
def K.cons : Nat := 74          -- ::
def K.dotdot : Nat := 75        -- ..
def K.hashV : Nat := 76         -- #v[
def K.hashBracket : Nat := 77   -- #[
def K.pipe : Nat := 78          -- |>
def K.lpipe : Nat := 79         -- <|
def K.uLarrow : Nat := 80       -- ←
def K.uArrow : Nat := 81        -- →
def K.langle : Nat := 82        -- ⟨
def K.rangle : Nat := 83        -- ⟩
def K.times : Nat := 84         -- ×
def K.uNe : Nat := 85           -- ≠
def K.uLe : Nat := 86           -- ≤
def K.uGe : Nat := 87           -- ≥
def K.uAnd : Nat := 88          -- ∧
def K.uOr : Nat := 89           -- ∨
def K.uNot : Nat := 90          -- ¬
def K.iff : Nat := 91           -- ↔
def K.mem : Nat := 92           -- ∈
def K.dvd : Nat := 93           -- ∣
def K.mapsto : Nat := 94        -- ↦
def K.lparen : Nat := 95        -- (
def K.rparen : Nat := 96        -- )
def K.lbracket : Nat := 97      -- [
def K.rbracket : Nat := 98      -- ]
def K.lbrace : Nat := 99        -- {
def K.rbrace : Nat := 100       -- }
def K.comma : Nat := 101        -- ,
def K.colon : Nat := 102        -- :
def K.semi : Nat := 103         -- ;
def K.bar : Nat := 104          -- |
def K.atSign : Nat := 105       -- @
def K.hash : Nat := 106         -- #
def K.plus : Nat := 107         -- +
def K.minus : Nat := 108        -- -
def K.star : Nat := 109         -- *
def K.slash : Nat := 110        -- /
def K.percent : Nat := 111      -- %
def K.lt : Nat := 112           -- <
def K.gt : Nat := 113           -- >
def K.eq : Nat := 114           -- =
def K.bang : Nat := 115         -- !
def K.dot : Nat := 116          -- .
def K.question : Nat := 117     -- ?
def K.caret : Nat := 118        -- ^
def K.dollar : Nat := 119       -- $
def K.amp : Nat := 120          -- &
def K.count : Nat := 121        -- the first id after the two tables

/-- The start-up check: the table and the constants agree at the end of each half. -/
def K.ok (nm : Names) : Bool :=
  nm.offs.size == K.count + 1 && nm.find "by".toUTF8 == K.by_ && nm.find "&".toUTF8 == K.amp

-- ---------------------------------------------------------------- errors: one write, exit 1
def fatal (msg : ByteArray) : IO Unit := do
  LeancHost.err ("leanc: error: ".toUTF8 ++ msg ++ "\n".toUTF8)
  IO.Process.exit 1

def fatalAt (file : ByteArray) (line col : Nat) (msg : ByteArray) : IO Unit := do
  let b := Bytes.dec ((Bytes.dec (file ++ ":".toUTF8) line).push 58) col
  LeancHost.err (b ++ ": error: ".toUTF8 ++ msg ++ "\n".toUTF8)
  IO.Process.exit 1

end Leanc
