import Leanc.Syntax
/-! The lexer. Pure: it returns at its first error and its callers raise it. It reads the buffer in
place through `Bytes.get0`, so a window sees the bytes after it (0 past the end). The keyword and symbol
tables are the first names of `Names.init`: keywords are ids `K.def_ .. K.by_`, symbols `K.shl .. K.amp`. -/
namespace Leanc

/-- Where the lexer stands; the first error stops it. -/
structure Lx where
  pos : Nat
  line : Nat
  col : Nat
  err : ByteArray        -- empty: no error
  errLine : Nat
  errCol : Nat
  deriving Inhabited

def Lex.isIdStart (c : UInt64) : Bool := (c >= 97 && c <= 122) || (c >= 65 && c <= 90) || c == 95
def Lex.isDigit (c : UInt64) : Bool := c >= 48 && c <= 57
def Lex.isIdChar (c : UInt64) : Bool := Lex.isIdStart c || Lex.isDigit c || c == 39

/-- The first symbol of the table whose bytes stand at `pos` and end by `stop`, or 0. -/
def Lex.symAt (nm : Names) (buf : ByteArray) (pos stop : Nat) : Nat := Id.run do
  for id in [K.shl:K.count] do
    let lo := nm.offs[id]!
    let n := nm.offs[id + 1]! - lo
    if pos + n <= stop then
      let mut same := true
      for i in [0:n] do
        if same && Bytes.get0 buf (pos + i) != nm.bytes[lo + i]!.toUInt64 then
          same := false
      if same then
        return id
  return 0

def Lex.isUnicodeLetter (nm : Names) (buf : ByteArray) (pos stop : Nat) : Bool :=
  Bytes.get0 buf pos >= 0x80 && Lex.symAt nm buf pos stop == 0

def Lex.advance (s0 : Lx) (buf : ByteArray) (n : Nat) : Lx := Id.run do
  let mut s := s0
  for _i in [0:n] do
    let c := Bytes.get0 buf s.pos
    if c == 10 then
      s := { s with pos := s.pos + 1, line := s.line + 1, col := 0 }
    else if (c &&& 0xC0) != 0x80 then
      s := { s with pos := s.pos + 1, col := s.col + 1 }
    else
      s := { s with pos := s.pos + 1 }
  return s

/-- The error at `line:col`, unless one was met before. -/
def Lex.fail (s : Lx) (line col : Nat) (msg : ByteArray) : Lx :=
  if s.err.size != 0 then s else { s with err := msg, errLine := line, errCol := col }

/-- The value of a hexadecimal digit; 16 for any other byte. -/
def Lex.hexval (c : UInt64) : UInt64 :=
  if c >= 48 && c <= 57 then c - 48
  else if c >= 97 && c <= 102 then c - 87
  else if c >= 65 && c <= 70 then c - 55
  else 16

/-- A continuation byte: six bits of `v` under `10`. -/
def Lex.cont (b : ByteArray) (v : UInt32) : ByteArray := b.push ((v &&& 0x3F) ||| 0x80).toUInt8

def Lex.putUtf8 (b : ByteArray) (cp : UInt32) : ByteArray :=
  if cp < 0x80 then b.push cp.toUInt8
  else if cp < 0x800 then Lex.cont (b.push ((cp >>> 6) ||| 0xC0).toUInt8) cp
  else if cp < 0x10000 then Lex.cont (Lex.cont (b.push ((cp >>> 12) ||| 0xE0).toUInt8) (cp >>> 6)) cp
  else Lex.cont (Lex.cont (Lex.cont (b.push ((cp >>> 18) ||| 0xF0).toUInt8) (cp >>> 12)) (cp >>> 6)) cp

/-- `\x` and `\u{…}`, after the letter. -/
def Lex.readHexEscape (s0 : Lx) (buf : ByteArray) (u : Bool) : Lx × UInt32 := Id.run do
  let mut s := s0
  if !u then
    let a := Lex.hexval (Bytes.get0 buf s.pos)
    let b := Lex.hexval (Bytes.get0 buf (s.pos + 1))
    if a >= 16 || b >= 16 then
      return (Lex.fail s s.line s.col "bad \\x escape".toUTF8, 0)
    return (Lex.advance s buf 2, (a * 16 + b).toUInt32)
  if Bytes.get0 buf s.pos != 123 then
    return (Lex.fail s s.line s.col "bad \\u escape".toUTF8, 0)
  s := Lex.advance s buf 1
  let mut v : UInt32 := 0
  while Lex.hexval (Bytes.get0 buf s.pos) < 16 do
    v := v * 16 + (Lex.hexval (Bytes.get0 buf s.pos)).toUInt32
    s := Lex.advance s buf 1
  if Bytes.get0 buf s.pos != 125 then
    return (Lex.fail s s.line s.col "bad \\u escape".toUTF8, 0)
  return (Lex.advance s buf 1, v)

/-- One escape, after the backslash: a code point. -/
def Lex.readEscape (s0 : Lx) (buf : ByteArray) : Lx × UInt32 :=
  let c := Bytes.get0 buf s0.pos
  let s := Lex.advance s0 buf 1
  if c == 110 then (s, 10)
  else if c == 116 then (s, 9)
  else if c == 114 then (s, 13)
  else if c == 48 then (s, 0)
  else if c == 92 then (s, 92)
  else if c == 34 then (s, 34)
  else if c == 39 then (s, 39)
  else if c == 123 then (s, 123)
  else if c == 120 then Lex.readHexEscape s buf false
  else if c == 117 then Lex.readHexEscape s buf true
  else (Lex.fail s s.line s.col ((("unknown escape '\\".toUTF8).push c.toUInt8).push 39), 0)

def Lex.readCodepoint (s : Lx) (buf : ByteArray) : Lx × UInt32 := Id.run do
  let c := Bytes.get0 buf s.pos
  let n : Nat := if c < 0x80 then 1 else if c < 0xE0 then 2 else if c < 0xF0 then 3 else 4
  let mut cp : UInt32 := if n == 1 then c.toUInt32 else c.toUInt32 &&& (0xFF >>> (n + 1).toUInt32)
  for i in [1:n] do
    cp := (cp <<< 6) ||| (Bytes.get0 buf (s.pos + i) &&& 0x3F).toUInt32
  return (Lex.advance s buf n, cp)

def Lex.blockComment (s0 : Lx) (buf : ByteArray) (stop : Nat) : Lx := Id.run do
  let mut s := s0
  let mut depth : Nat := 0
  repeat
    if s.pos + 1 >= stop then
      return Lex.fail s s0.line s0.col "unterminated comment".toUTF8
    let a := Bytes.get0 buf s.pos
    let b := Bytes.get0 buf (s.pos + 1)
    if a == 47 && b == 45 then
      depth := depth + 1
      s := Lex.advance s buf 2
    else if a == 45 && b == 47 then
      depth := depth - 1
      s := Lex.advance s buf 2
    else
      s := Lex.advance s buf 1
    if depth == 0 then
      break
  return s

/-- `s!"…"` from its `s`: the raw body. The brace depth is signed, so it is two's complement. -/
def Lex.interp (s0 : Lx) (buf : ByteArray) (stop : Nat) : Lx × ByteArray := Id.run do
  let mut s := Lex.advance s0 buf 3
  let start := s.pos
  let mut depth : UInt64 := 0
  while s.pos < stop && (Bytes.get0 buf s.pos != 34 || I64.lt 0 depth) do
    let c := Bytes.get0 buf s.pos
    if c == 92 && depth == 0 then
      s := Lex.advance s buf 1
    else if c == 123 then
      depth := depth + 1
    else if c == 125 then
      depth := depth - 1
    s := Lex.advance s buf 1
  if s.pos >= stop then
    return (Lex.fail s s0.line s0.col "unterminated string".toUTF8, ByteArray.empty)
  let body := buf.extract start s.pos
  return (Lex.advance s buf 1, body)

/-- Past one `!` or `?` that ends a name (not one of `!=`, `?=`). -/
def Lex.bang (s : Lx) (buf : ByteArray) (stop : Nat) : Lx :=
  let c := Bytes.get0 buf s.pos
  if s.pos < stop && (c == 33 || c == 63) && !(s.pos + 1 < stop && Bytes.get0 buf (s.pos + 1) == 61) then
    Lex.advance s buf 1
  else s

/-- An identifier, dotted components and one `!` or `?` each included; its text is `buf[s0.pos:result.pos]`. -/
def Lex.ident (nm : Names) (s0 : Lx) (buf : ByteArray) (stop : Nat) : Lx := Id.run do
  let mut s := s0
  repeat
    while s.pos < stop && (Lex.isIdChar (Bytes.get0 buf s.pos) || Lex.isUnicodeLetter nm buf s.pos stop) do
      s := Lex.advance s buf 1
    s := Lex.bang s buf stop
    let d := Bytes.get0 buf (s.pos + 1)
    if s.pos + 1 < stop && Bytes.get0 buf s.pos == 46 && (Lex.isIdStart d || Lex.isUnicodeLetter nm buf (s.pos + 1) stop) then
      s := Lex.advance s buf 1
    else
      break
  return s

def Lex.number (s0 : Lx) (buf : ByteArray) (stop : Nat) : Lx × UInt64 := Id.run do
  let c1 := if s0.pos + 1 < stop then Bytes.get0 buf (s0.pos + 1) else 0
  let zero := Bytes.get0 buf s0.pos == 48
  let mut s := s0
  let mut v : UInt64 := 0
  if zero && (c1 == 120 || c1 == 88) then
    s := Lex.advance s buf 2
    while s.pos < stop && (Lex.hexval (Bytes.get0 buf s.pos) < 16 || Bytes.get0 buf s.pos == 95) do
      if Bytes.get0 buf s.pos != 95 then
        v := v * 16 + Lex.hexval (Bytes.get0 buf s.pos)
      s := Lex.advance s buf 1
  else if zero && (c1 == 98 || c1 == 66) then
    s := Lex.advance s buf 2
    while s.pos < stop && (Bytes.get0 buf s.pos == 48 || Bytes.get0 buf s.pos == 49 || Bytes.get0 buf s.pos == 95) do
      if Bytes.get0 buf s.pos != 95 then
        v := v * 2 + (Bytes.get0 buf s.pos - 48)
      s := Lex.advance s buf 1
  else
    while s.pos < stop && (Lex.isDigit (Bytes.get0 buf s.pos) || Bytes.get0 buf s.pos == 95) do
      if Bytes.get0 buf s.pos != 95 then
        let d := Bytes.get0 buf s.pos - 48
        if v > (0xFFFFFFFFFFFFFFFF - d) / 10 then
          return (Lex.fail s s0.line s0.col "integer literal does not fit in 64 bits".toUTF8, 0)
        v := v * 10 + d
      s := Lex.advance s buf 1
  return (s, v)

/-- A string literal from its quote: the unescaped bytes. -/
def Lex.string (s0 : Lx) (buf : ByteArray) (stop : Nat) : Lx × ByteArray := Id.run do
  let mut s := Lex.advance s0 buf 1
  let mut b := ByteArray.empty
  while s.pos < stop && Bytes.get0 buf s.pos != 34 && s.err.size == 0 do
    if Bytes.get0 buf s.pos == 92 then
      s := Lex.advance s buf 1
      if Bytes.get0 buf s.pos == 10 then
        s := Lex.advance s buf 1
        while Bytes.get0 buf s.pos == 32 || Bytes.get0 buf s.pos == 9 do
          s := Lex.advance s buf 1
      else
        let (q, cp) := Lex.readEscape s buf
        s := q
        b := Lex.putUtf8 b cp
    else
      b := b.push (Bytes.get0 buf s.pos).toUInt8
      s := Lex.advance s buf 1
  if s.pos >= stop then
    return (Lex.fail s s0.line s0.col "unterminated string".toUTF8, b)
  return (Lex.advance s buf 1, b)

/-- A character literal from its quote: the code point. -/
def Lex.char (s0 : Lx) (buf : ByteArray) : Lx × UInt32 := Id.run do
  let mut s := Lex.advance s0 buf 1
  let mut cp : UInt32 := 0
  if Bytes.get0 buf s.pos == 92 then
    let (q, v) := Lex.readEscape (Lex.advance s buf 1) buf
    s := q
    cp := v
  else
    let (q, v) := Lex.readCodepoint s buf
    s := q
    cp := v
  if Bytes.get0 buf s.pos != 39 then
    return (Lex.fail s s0.line s0.col "bad character literal".toUTF8, cp)
  return (Lex.advance s buf 1, cp)

/-- `.name` from its dot: one component, ASCII only; its text is `buf[s0.pos + 1:result.pos]`. -/
def Lex.dotIdent (s0 : Lx) (buf : ByteArray) (stop : Nat) : Lx := Id.run do
  let mut s := Lex.advance s0 buf 1
  while s.pos < stop && Lex.isIdChar (Bytes.get0 buf s.pos) do
    s := Lex.advance s buf 1
  return Lex.bang s buf stop

def Lex.dotNumber (s0 : Lx) (buf : ByteArray) (stop : Nat) : Lx × UInt64 := Id.run do
  let mut s := Lex.advance s0 buf 1
  let mut v : UInt64 := 0
  while s.pos < stop && Lex.isDigit (Bytes.get0 buf s.pos) do
    v := v * 10 + (Bytes.get0 buf s.pos - 48)
    s := Lex.advance s buf 1
  return (s, v)

/-- The tokens of `buf[start:stop]`, read in place; `line0`, `col0`: where its first byte stands. -/
def lex (nm : Names) (file : Name) (buf : ByteArray) (start stop line0 col0 : Nat) : LexOut := Id.run do
  let mut names := nm
  let mut s : Lx := ⟨start, line0, col0, ByteArray.empty, 0, 0⟩
  let mut toks : Array Token := Array.empty
  let mut space := true
  while s.pos < stop && s.err.size == 0 do
    let c := Bytes.get0 buf s.pos
    let c1 := if s.pos + 1 < stop then Bytes.get0 buf (s.pos + 1) else 0
    if c == 32 || c == 9 || c == 10 || c == 13 then
      s := Lex.advance s buf 1
      space := true
    else if c == 45 && c1 == 45 then
      while s.pos < stop && Bytes.get0 buf s.pos != 10 do
        s := Lex.advance s buf 1
      space := true
    else if c == 47 && c1 == 45 then
      s := Lex.blockComment s buf stop
      space := true
    else
      let t : Token := ⟨.eof, 0, 0, ByteArray.empty, s.line, s.col, space⟩
      let p0 := s.pos
      if c == 115 && c1 == 33 && s.pos + 2 < stop && Bytes.get0 buf (s.pos + 2) == 34 then
        let (q, body) := Lex.interp s buf stop
        s := q
        toks := toks.push { t with kind := .interp, str := body }
      else if Lex.isIdStart c || Lex.isUnicodeLetter names buf s.pos stop then
        s := Lex.ident names s buf stop
        let (q, id) := names.intern (buf.extract p0 s.pos)
        names := q
        toks := toks.push { t with kind := (if id >= K.def_ && id <= K.by_ then Tok.kw else Tok.ident), text := id }
      else if Lex.isDigit c then
        let (q, v) := Lex.number s buf stop
        s := q
        toks := toks.push { t with kind := .num, num := v }
      else if c == 34 then
        let (q, b) := Lex.string s buf stop
        s := q
        toks := toks.push { t with kind := .str, str := b }
      else if c == 39 && !space && toks.size > 0 && toks[toks.size - 1]!.kind == Tok.sym && toks[toks.size - 1]!.text == K.rbracket then
        s := Lex.advance s buf 1
        let (q, id) := names.intern "'".toUTF8
        names := q
        toks := toks.push { t with kind := .sym, text := id }
      else if c == 39 then
        let (q, v) := Lex.char s buf
        s := q
        toks := toks.push { t with kind := .chr, num := v.toUInt64 }
      else if c == 46 && Lex.isIdStart c1 then
        s := Lex.dotIdent s buf stop
        let (q, id) := names.intern (buf.extract (p0 + 1) s.pos)
        names := q
        toks := toks.push { t with kind := .dotid, text := id }
      else if c == 46 && Lex.isDigit c1 && !space then
        let (q, v) := Lex.dotNumber s buf stop
        s := q
        toks := toks.push { t with kind := .dotnum, num := v }
      else
        let id := Lex.symAt names buf s.pos stop
        if id == 0 then
          s := Lex.fail s s.line s.col (Bytes.hex "unexpected character (byte 0x".toUTF8 c ++ ")".toUTF8)
        else
          toks := toks.push { t with kind := .sym, text := id }
          s := Lex.advance s buf (names.offs[id + 1]! - names.offs[id]!)
      space := false
  toks := toks.push ⟨.eof, 0, 0, ByteArray.empty, s.line, 0, true⟩
  return ⟨names, toks, s.err, s.errLine, s.errCol⟩

end Leanc
