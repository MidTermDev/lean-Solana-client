import Leanc.Lex
import Leanc.Ir
/-! The parser (C: parse.c): one module's text to syntax nodes in `Prog.nodes`. In `IO`: the first error
is written and the compiler exits, as C's `fatal_at`.

C's `P` is two values here. `Ps` is the threaded state: the node and name tables taken out of `Prog`, the
place in the tokens, and what declarations are stamped with. `Pcx` is read only: the tokens, and the two
flags C saves and restores around a region (`pos_col`, `no_do`), which so are parameters. `Pcx.lim` is
C's `pos_col + 1`: a token continues an expression only at a column `>= lim`; 0 inside brackets (C: -1).
A node is pushed once its children are known (ids are not output: plan 5, rule 6). -/
namespace Leanc

structure Ps where
  nodes : Array Node
  names : Names
  pos : Nat
  file : Name
  ns : Name              -- the namespace, 1 (the empty name) at the top
  opens : Array Name     -- the namespaces open here
  deriving Inhabited

structure Pcx where
  toks : Array Token
  lim : Nat
  noDo : Bool            -- `do` may not start a trailing argument (for/while/unless headers)
  deriving Inhabited

def Ps.peek (s : Ps) (cx : Pcx) : Token := cx.toks[s.pos]!   -- C: parse.c 29
def Ps.peek2 (s : Ps) (cx : Pcx) : Token :=   -- C: parse.c 30
  if (s.peek cx).kind == Tok.eof then s.peek cx else cx.toks[s.pos + 1]!
def Ps.next (s : Ps) (cx : Pcx) : Ps :=   -- C: parse.c 31-35
  if (s.peek cx).kind == Tok.eof then s else { s with pos := s.pos + 1 }
def tokIs (t : Token) (k : Tok) (id : Name) : Bool := t.kind == k && t.text == id   -- C: parse.c 36
def Ps.isSym (s : Ps) (cx : Pcx) (id : Name) : Bool := tokIs (s.peek cx) .sym id   -- C: parse.c 37
def Ps.isKw (s : Ps) (cx : Pcx) (id : Name) : Bool := tokIs (s.peek cx) .kw id   -- C: parse.c 38

def Ps.node (s : Ps) (k : NK) (t : Token) : Node :=   -- C: parse.c 83-90
  { noNode with kind := k, file := s.file, line := t.line, col := t.col }

/-- A declaration's node also carries the namespace and the opens. -/
def Ps.stamp (s : Ps) (k : NK) (t : Token) : Node :=   -- C: parse.c 892-896
  { noNode with kind := k, file := s.file, line := t.line, col := t.col, ns := s.ns, opens := s.opens }

def Ps.push (s : Ps) (n : Node) : Ps × Nat :=
  let ⟨nodes, names, pos, file, ns, opens⟩ := s
  let id := nodes.size
  (⟨nodes.push n, names, pos, file, ns, opens⟩, id)

def Ps.set (s : Ps) (i : Nat) (n : Node) : Ps :=
  let ⟨nodes, names, pos, file, ns, opens⟩ := s
  ⟨nodes.set! i n, names, pos, file, ns, opens⟩

def Ps.intern (s : Ps) (b : ByteArray) : Ps × Nat :=
  let ⟨nodes, names, pos, file, ns, opens⟩ := s
  let (nm, id) := names.intern b
  (⟨nodes, nm, pos, file, ns, opens⟩, id)

def Ps.addOpen (s : Ps) (o : Name) : Ps :=
  let ⟨nodes, names, pos, file, ns, opens⟩ := s
  ⟨nodes, names, pos, file, ns, opens.push o⟩

/-- The opens back to the first `n`. -/
def Ps.dropOpens (s : Ps) (n : Nat) : Ps := Id.run do
  let ⟨nodes, names, pos, file, ns, opens0⟩ := s
  let mut opens := opens0
  while opens.size > n do
    opens := opens.pop
  return ⟨nodes, names, pos, file, ns, opens⟩

def Ps.text (s : Ps) (id : Name) (b : ByteArray) : Bool := s.names.eqAt id b

/-- The tokens of `buf[start:stop]`; the lexer's error is raised here, as C's lexer raises it. -/
def Ps.lexAt (s : Ps) (buf : ByteArray) (start stop line0 col0 : Nat) : IO (Ps × Array Token) := do   -- C: lex.c 142, 346-352
  let ⟨nodes, names, pos, file, ns, opens⟩ := s
  let lo := lex names file buf start stop line0 col0
  if lo.err.size != 0 then
    fatalAt (lo.names.get file) lo.errLine lo.errCol lo.err
  let ⟨nm, toks, _e, _l, _c⟩ := lo
  return (⟨nodes, nm, pos, file, ns, opens⟩, toks)

def Ps.desc (s : Ps) (t : Token) : ByteArray :=   -- C: parse.c 40-50
  if t.kind == Tok.eof then "end of file".toUTF8
  else if t.kind == Tok.num then "number".toUTF8
  else if t.kind == Tok.str || t.kind == Tok.interp then "string".toUTF8
  else if t.kind == Tok.chr then "character".toUTF8
  else if t.kind == Tok.dotid then ".".toUTF8 ++ s.names.get t.text
  else if t.kind == Tok.dotnum then "tuple projection".toUTF8
  else ("'".toUTF8 ++ s.names.get t.text).push 39

def Ps.err (s : Ps) (t : Token) (msg : ByteArray) : IO Unit :=   -- C: parse.c 52-54
  fatalAt (s.names.get s.file) t.line t.col (msg ++ " (at ".toUTF8 ++ s.desc t ++ ")".toUTF8)

def Ps.expectSym (s : Ps) (cx : Pcx) (id : Name) : IO Ps := do   -- C: parse.c 70-73
  if !s.isSym cx id then
    s.err (s.peek cx) (("expected '".toUTF8 ++ s.names.get id).push 39)
  return s.next cx

def Ps.expectKw (s : Ps) (cx : Pcx) (id : Name) : IO Ps := do   -- C: parse.c 74-77
  if !s.isKw cx id then
    s.err (s.peek cx) (("expected '".toUTF8 ++ s.names.get id).push 39)
  return s.next cx

def Ps.expectIdent (s : Ps) (cx : Pcx) : IO (Ps × Name) := do   -- C: parse.c 78-81
  let t := s.peek cx
  if t.kind != Tok.ident then
    s.err t "expected identifier".toUTF8
  return (s.next cx, t.text)

-- ---------------------------------------------------------------- types
def isGenericType (s : Ps) (name : Name) : Bool :=   -- C: parse.c 113-115
  s.text name "Array".toUTF8 || s.text name "Option".toUTF8 || s.text name "IO".toUTF8 || s.text name "List".toUTF8

mutual
partial def parseTypeAtom (s : Ps) (cx : Pcx) : IO (Ps × Nat) := do   -- C: parse.c 117-132
  let t := s.peek cx
  if s.isSym cx K.lparen then
    let (s, n) ← parseType (s.next cx) { cx with lim := 0 }
    let s ← s.expectSym cx K.rparen
    return (s, n)
  if t.kind != Tok.ident then
    s.err t "expected a type".toUTF8
  let s := s.next cx
  return s.push { s.node .tyName t with name := t.text }

partial def parseType (s0 : Ps) (cx : Pcx) : IO (Ps × Nat) := do   -- C: parse.c 134-173
  let (s1, n) ← parseTypeAtom s0 cx
  let x := s1.nodes[n]!
  let mut s := s1
  if x.kind == NK.tyName && x.list.size == 0 && s.text x.name "Vector".toUTF8 then
    let (q, arg) ← parseTypeAtom s cx
    s := q.set n { x with list := #[arg] }
    let len := s.peek cx   -- the length: a number, a name, or an expression in parentheses
    s := s.next cx
    if tokIs len .sym K.lparen then
      let mut depth : Nat := 1
      while depth != 0 && (s.peek cx).kind != Tok.eof do
        let u := s.peek cx
        s := s.next cx
        if tokIs u .sym K.lparen then
          depth := depth + 1
        else if tokIs u .sym K.rparen then
          depth := depth - 1
    return (s, n)
  if x.kind == NK.tyName && x.list.size == 0 && isGenericType s x.name then
    let (q, arg) ← parseTypeAtom s cx
    s := q.set n { x with list := #[arg] }
  let t := s.peek cx
  if s.isSym cx K.times then
    let (q, b) ← parseType (s.next cx) cx
    return q.push { q.node .tyProd t with a := n, b := b }
  if s.isSym cx K.uArrow || s.isSym cx K.arrow then
    let (q, b) ← parseType (s.next cx) cx
    return q.push { q.node .tyFun t with a := n, b := b }
  return (s, n)
end

-- ---------------------------------------------------------------- expressions: helpers
/-- The precedence of a binary operator, 0 if the symbol is none (all are left-associative). -/
def binPrec (o : Name) : Nat :=   -- C: parse.c 176-188
  if o == K.or || o == K.uOr then 30
  else if o == K.and || o == K.uAnd then 35
  else if o == K.beq || o == K.bne || o == K.uNe || o == K.lt || o == K.gt || o == K.le || o == K.uLe
    || o == K.ge || o == K.uGe || o == K.eq then 50
  else if o == K.bor then 55
  else if o == K.bxor then 58
  else if o == K.band then 60
  else if o == K.append || o == K.plus || o == K.minus then 65
  else if o == K.star || o == K.slash || o == K.percent then 70
  else if o == K.shl || o == K.shr then 75
  else 0

def canStartArg (cx : Pcx) (t : Token) : Bool :=   -- C: parse.c 190-201
  if t.kind == Tok.ident || t.kind == Tok.num || t.kind == Tok.str || t.kind == Tok.chr || t.kind == Tok.interp then true
  else if t.kind == Tok.dotid then t.space
  else if t.kind == Tok.kw then t.text == K.do_ && !cx.noDo
  else if t.kind == Tok.sym then
    t.text == K.lparen || t.text == K.langle || t.text == K.hashBracket || t.text == K.hashV || t.text == K.lbrace
      || (t.text == K.lbracket && t.space)
  else false

def isOpen (t : Token) : Bool :=   -- C: parse.c 315
  t.kind == Tok.sym && (t.text == K.lparen || t.text == K.lbracket || t.text == K.lbrace || t.text == K.langle)
def isClose (t : Token) : Bool :=   -- C: parse.c 316
  t.kind == Tok.sym && (t.text == K.rparen || t.text == K.rbracket || t.text == K.rbrace || t.text == K.rangle)

/-- Skips a proof up to the bracket that closes what it is in, or a comma, or the first token on a
later line at a column `< lim` (0: no such limit; C: `col` = `lim - 1`, -1 for none). -/
def skipProof (s0 : Ps) (cx : Pcx) (line lim : Nat) : Ps := Id.run do   -- C: parse.c 320-328
  let mut s := s0
  let mut depth : Nat := 0
  repeat
    let t := s.peek cx
    if t.kind == Tok.eof then
      return s
    if depth == 0 && (isClose t || tokIs t .sym K.comma || (t.line > line && t.col < lim)) then
      return s
    if isOpen t then
      depth := depth + 1
    else if isClose t then
      depth := depth - 1
    s := s.next cx
  return s

/-- Whether the binder type ahead, up to its `)`, is a proposition. -/
def propAhead (s : Ps) (cx : Pcx) : Bool := Id.run do   -- C: parse.c 331-344
  let mut depth : Nat := 0
  let mut i := s.pos
  while cx.toks[i]!.kind != Tok.eof do
    let t := cx.toks[i]!
    let o := t.text
    if isOpen t then
      depth := depth + 1
    else if isClose t then
      if depth == 0 then
        return false
      depth := depth - 1
    else if depth == 0 && t.kind == Tok.sym && (o == K.eq || o == K.lt || o == K.uLe || o == K.gt || o == K.uGe
        || o == K.uNe || o == K.uAnd || o == K.uOr || o == K.uNot || o == K.iff || o == K.mem || o == K.dvd) then
      return true
    else if depth == 0 && t.kind == Tok.sym && o == K.assign then
      return false
    i := i + 1
  return false

def skipFactName (s : Ps) (cx : Pcx) : Ps :=   -- C: parse.c 347-349
  if (s.peek cx).kind == Tok.ident && tokIs (s.peek2 cx) .sym K.colon then (s.next cx).next cx else s

/-- A literal, a name or `.name`: one token. -/
def parseLeaf (s0 : Ps) (cx : Pcx) (t : Token) : Ps × Nat :=   -- C: parse.c 354-385
  let s := s0.next cx
  if t.kind == Tok.num then s.push { s.node .num t with num := t.num }
  else if t.kind == Tok.chr then s.push { s.node .chr t with num := t.num }
  else if t.kind == Tok.str then s.push { s.node .str t with str := t.str }
  else if t.kind == Tok.ident then s.push { s.node .ident t with name := t.text }
  else s.push { s.node .dotid t with name := t.text }

/-- `by …` as an argument: erased. -/
def parseBy (s0 : Ps) (cx : Pcx) (t : Token) : Ps × Nat :=   -- C: parse.c 387-392
  let x := s0.node .proof t
  let (s, n) := (s0.next cx).push x
  (skipProof s cx t.line (if cx.lim > 0 then cx.lim else t.col + 1), n)

def blockEnd (s : Ps) (cx : Pcx) : Bool :=   -- C: parse.c 702-712
  let t := s.peek cx
  let o := t.text
  if t.kind == Tok.eof then true
  else if t.kind == Tok.kw then o == K.else_ || o == K.then_ || o == K.with_ || o == K.deriving_ || o == K.end_
  else if t.kind == Tok.sym then
    o == K.rparen || o == K.rbracket || o == K.rbrace || o == K.rangle || o == K.comma || o == K.bar
  else false

-- ---------------------------------------------------------------- expressions and do blocks
mutual
/-- `s!"…"`: its literal pieces and holes, each lexed again at the position of the string token. -/
partial def parseInterp (s0 : Ps) (t : Token) : IO (Ps × Nat) := do   -- C: parse.c 203-250
  let body := t.str
  let len := body.size
  let mut s := s0
  let mut parts : Array Nat := Array.empty
  let mut lit := ByteArray.empty
  let mut i := 0
  while i <= len do
    if i == len || body[i]! == 123 then
      if lit.size != 0 then
        let q := ((ByteArray.empty.push 34) ++ lit).push 34
        let (s1, toks) ← s.lexAt q 0 q.size t.line t.col
        let (s2, sn) := s1.push { s1.node .str t with str := toks[0]!.str }
        s := s2
        parts := parts.push sn
        lit := ByteArray.empty
      if i == len then
        break
      let mut depth : Nat := 1
      let mut j := i + 1
      while j < len && depth > 0 do
        if body[j]! == 123 then
          depth := depth + 1
        if body[j]! == 125 then
          depth := depth - 1
        j := j + 1
      if depth != 0 then
        fatalAt (s.names.get s.file) t.line t.col "unbalanced '{' in interpolated string".toUTF8
      let (s3, toks) ← s.lexAt body (i + 1) (j - 1) t.line t.col
      let sub : Pcx := ⟨toks, 0, false⟩
      let back := s3.pos
      let (s4, e) ← parseExpr { s3 with pos := 0 } sub 0
      if (s4.peek sub).kind != Tok.eof then
        s4.err (s4.peek sub) "unexpected token in interpolation".toUTF8
      s := { s4 with pos := back }
      parts := parts.push e
      i := j
    else
      if body[i]! == 92 && i + 1 < len then
        lit := lit.push body[i]!
        i := i + 1
      lit := lit.push body[i]!
      i := i + 1
  return s.push { s.node .interp t with list := parts }

partial def parseMatch (s0 : Ps) (cx : Pcx) (inDo elem : Bool) : IO (Ps × Nat) := do   -- C: parse.c 252-288
  let t := s0.peek cx
  let mut s ← s0.expectKw cx K.match_
  let mut scr : Array Nat := Array.empty
  repeat
    let (q, e) ← parseExpr s cx 0
    s := q
    scr := scr.push e
    if !s.isSym cx K.comma then
      break
    s := s.next cx
  s ← s.expectKw cx K.with_
  let mut arms : Array Nat := Array.empty
  let col := (s.peek cx).col   -- as in Lean, an arm left of the first one ends the match
  while s.isSym cx K.bar && (s.peek cx).col >= col do
    let mut alts : Array Nat := Array.empty   -- each alternative an arm with only its patterns
    while s.isSym cx K.bar do
      s := s.next cx
      let pt := s.peek cx
      let mut pats : Array Nat := Array.empty
      repeat
        let (q, e) ← parseExpr s cx 80
        s := q
        pats := pats.push e
        if !s.isSym cx K.comma then
          break
        s := s.next cx
      let (q, arm) := s.push { s.node .arm pt with list := pats }
      s := q
      alts := alts.push arm
      if s.isSym cx K.darrow then
        break
    let arrow := s.peek cx
    s ← s.expectSym cx K.darrow
    let mut body := 0
    if inDo then
      let (q, b) ← parseBlock s cx arrow
      s := q
      body := b
    else
      let (q, b) ← parseTerm s cx elem
      s := q
      body := b
    for arm in alts do
      s := s.set arm { s.nodes[arm]! with a := body }
      arms := arms.push arm
  if arms.size == 0 then
    s.err (s.peek cx) "expected match alternatives".toUTF8
  return s.push { s.node .mtch t with list := scr, list2 := arms }

/-- `let [mut] (name | pattern) [: T] (:= | ←) value`; the body is the caller's. -/
partial def parseLetHead (s0 : Ps) (cx0 : Pcx) (stmt : Bool) : IO (Ps × Nat) := do   -- C: parse.c 291-312
  let t := s0.peek cx0
  let cx := { cx0 with lim := t.col + 1 }
  let mut s ← s0.expectKw cx0 K.let_
  let mut x := s.node .let_ t
  if s.isKw cx K.mut_ then
    s := s.next cx
    x := { x with flag := 1 }
  if s.isSym cx K.lparen || s.isSym cx K.langle then
    let (q, a) ← parseExpr s cx 80
    s := q
    x := { x with a := a }
  else
    let (q, nm) ← s.expectIdent cx
    s := q
    x := { x with name := nm }
  if s.isSym cx K.colon then
    let (q, ty) ← parseType (s.next cx) cx
    s := q
    x := { x with ty := ty }
  let arrow := s.isSym cx K.uLarrow || s.isSym cx K.larrow
  if arrow then
    s := s.next cx
    x := { x with flag := x.flag + 2 }
  else
    s ← s.expectSym cx K.assign
  let (q, b) ← parseTerm s cx (arrow && stmt)   -- a term `let y ← do ...` (leanc's own) keeps its block
  return q.push { x with b := b }

/-- `have …` and then the term it is for: no node of its own. -/
partial def parseHave (s0 : Ps) (cx : Pcx) (t : Token) : IO (Ps × Nat) := do   -- C: parse.c 393-398
  let s := skipProof (s0.next cx) cx t.line (t.col + 1)
  let s := if s.isSym cx K.semi then s.next cx else s
  let r ← parseExpr s cx 0
  return r

partial def parseIfTerm (s0 : Ps) (cx : Pcx) (t : Token) (elem : Bool) : IO (Ps × Nat) := do   -- C: parse.c 399-409
  let s := skipFactName (s0.next cx) cx
  let (s, a) ← parseExpr s cx 0
  let s ← s.expectKw cx K.then_
  let (s, b) ← parseTerm s cx elem
  let s ← s.expectKw cx K.else_
  let (s, c) ← parseTerm s cx elem
  return s.push { s.node .ite t with a := a, b := b, c := c }

/-- A term; with `elem`, the right of `←` (or a branch or arm of an `if` or `match` there), where, as in
Lean, a `do` belongs to the enclosing do block (flag 1: its `return`, `break` and `continue` are that block's,
and its bindings may not shadow that block's mutable variables), and so do a `match`'s patterns (flag 2). -/
partial def parseTerm (s : Ps) (cx : Pcx) (elem : Bool) : IO (Ps × Nat) := do
  let t := s.peek cx
  if elem && s.isKw cx K.do_ then
    let (q, b) ← parseBlock (s.next cx) cx t
    return (q.set b { q.nodes[b]! with flag := 1 }, b)
  if elem && s.isKw cx K.if_ then
    let r ← parseIfTerm s cx t true
    return r
  if elem && s.isKw cx K.match_ then
    let (q, m) ← parseMatch s cx false true
    return (q.set m { q.nodes[m]! with flag := 2 }, m)
  let r ← parseExpr s cx 0
  return r

partial def parseLetTerm (s0 : Ps) (cx : Pcx) : IO (Ps × Nat) := do   -- C: parse.c 411-416
  let (s, n) ← parseLetHead s0 cx false
  let s := if s.isSym cx K.semi then s.next cx else s
  let (s, c) ← parseExpr s cx 0
  return (s.set n { s.nodes[n]! with c := c }, n)

partial def parseParen (s0 : Ps) (cx0 : Pcx) (t : Token) : IO (Ps × Nat) := do   -- C: parse.c 426-461
  let cx := { cx0 with lim := 0, noDo := false }
  let s := s0.next cx
  if s.isSym cx K.rparen then
    let x := s.node .unit t
    return (s.next cx).push x
  if s.isSym cx K.uLarrow || s.isSym cx K.larrow then
    let (s, a) ← parseTerm (s.next cx) cx true
    let s ← s.expectSym cx K.rparen
    return s.push { s.node .nested t with a := a }
  let (s, e) ← parseExpr s cx 0
  if s.isSym cx K.colon then
    let (s, ty) ← parseType (s.next cx) cx
    let s ← s.expectSym cx K.rparen
    return s.push { s.node .ascribe t with a := e, ty := ty }
  if s.isSym cx K.comma then
    let r ← parseTuple s cx t e
    return r
  let s ← s.expectSym cx K.rparen
  return (s, e)

partial def parseTuple (s0 : Ps) (cx : Pcx) (t : Token) (e : Nat) : IO (Ps × Nat) := do   -- C: parse.c 445-452
  let mut s := s0
  let mut items : Array Nat := #[e]
  while s.isSym cx K.comma do
    let (q, x) ← parseExpr (s.next cx) cx 0
    s := q
    items := items.push x
  s ← s.expectSym cx K.rparen
  return s.push { s.node .tuple t with list := items }

/-- `⟨…⟩`, `#[…]`, `#v[…]` (a Vector: an array at run time). -/
partial def parseItems (s0 : Ps) (cx0 : Pcx) (t : Token) : IO (Ps × Nat) := do   -- C: parse.c 462-481
  let cx := { cx0 with lim := 0, noDo := false }
  let anon := t.text == K.langle
  let close := if anon then K.rangle else K.rbracket
  let mut s := s0.next cx
  let mut items : Array Nat := Array.empty
  if !s.isSym cx close then
    repeat
      let (q, x) ← parseExpr s cx 0
      s := q
      items := items.push x
      if !s.isSym cx K.comma then
        break
      s := s.next cx
  s ← s.expectSym cx close
  return s.push { s.node (if anon then NK.anon else NK.arrLit) t with list := items }

/-- A range `[a:b]`, `[:b]`, `[a:b:c]`. -/
partial def parseRange (s0 : Ps) (cx0 : Pcx) (t : Token) : IO (Ps × Nat) := do   -- C: parse.c 482-496
  let cx := { cx0 with lim := 0, noDo := false }
  let mut s := s0.next cx
  let mut a := 0
  if !s.isSym cx K.colon then
    let (q, x) ← parseExpr s cx 0
    s := q
    a := x
  if !s.isSym cx K.colon then
    s.err (s.peek cx) "list literals are not supported; expected a range [a:b]".toUTF8
  let (q, b) ← parseExpr (s.next cx) cx 0
  s := q
  let mut c := 0
  if s.isSym cx K.colon then
    let (q2, x) ← parseExpr (s.next cx) cx 0
    s := q2
    c := x
  s ← s.expectSym cx K.rbracket
  return s.push { s.node .range t with a := a, b := b, c := c }

/-- A structure instance `{ x := e, y }`, `{ s with … }`. -/
partial def parseStructInst (s0 : Ps) (cx0 : Pcx) (t : Token) : IO (Ps × Nat) := do   -- C: parse.c 497-530
  let cx := { cx0 with lim := 0, noDo := false }
  let mut s := s0.next cx
  let mut base := 0
  let mut fields : Array Nat := Array.empty
  if !s.isSym cx K.rbrace then
    let u := s.peek2 cx
    let plain := (s.peek cx).kind == Tok.ident && (tokIs u .sym K.assign || tokIs u .sym K.comma || tokIs u .sym K.rbrace)
    if !plain then
      let (q, x) ← parseExpr s cx 0
      s ← q.expectKw cx K.with_
      base := x
    while !s.isSym cx K.rbrace do
      let ft := s.peek cx
      let (q, nm) ← s.expectIdent cx
      s := q
      let mut v := 0
      if s.isSym cx K.assign then
        let (q2, x) ← parseExpr (s.next cx) cx 0
        s := q2
        v := x
      else   -- the abbreviation { x } == { x := x }
        let (q2, x) := s.push { s.node .ident ft with name := nm }
        s := q2
        v := x
      let (q3, f) := s.push { s.node .fieldInit ft with name := nm, a := v }
      s := q3
      fields := fields.push f
      if !s.isSym cx K.comma then
        break
      s := s.next cx
  s ← s.expectSym cx K.rbrace
  return s.push { s.node .struct_ t with a := base, list := fields }

/-- An operator before its operand: `!`, `¬`, `~~~`, `-`; or a nested action `← e`. -/
partial def parsePrefix (s0 : Ps) (cx : Pcx) (t : Token) (k : NK) (name : Name) (prec : Nat) : IO (Ps × Nat) := do   -- C: parse.c 531-557
  let (s, a) ← parseExpr (s0.next cx) cx prec
  return s.push { s.node k t with name := name, a := a }

partial def parsePrimary (s : Ps) (cx : Pcx) : IO (Ps × Nat) := do   -- C: parse.c 351-563
  let t := s.peek cx
  let o := t.text
  if t.kind == Tok.interp then
    let r ← parseInterp (s.next cx) t
    return r
  if t.kind == Tok.num || t.kind == Tok.chr || t.kind == Tok.str || t.kind == Tok.ident || t.kind == Tok.dotid then
    return parseLeaf s cx t
  if t.kind == Tok.kw then
    if o == K.by_ then
      return parseBy s cx t
    if o == K.have_ then
      let r ← parseHave s cx t
      return r
    if o == K.if_ then
      let r ← parseIfTerm s cx t false
      return r
    if o == K.match_ then
      let r ← parseMatch s cx false false
      return r
    if o == K.let_ then
      let r ← parseLetTerm s cx
      return r
    if o == K.do_ then
      let r ← parseBlock (s.next cx) cx t
      return r
    if o == K.fun_ then
      s.err t "lambdas are not supported by leanc yet".toUTF8
  if t.kind == Tok.sym then
    if o == K.lparen then
      let r ← parseParen s cx t
      return r
    if o == K.langle || o == K.hashBracket || o == K.hashV then
      let r ← parseItems s cx t
      return r
    if o == K.lbracket then
      let r ← parseRange s cx t
      return r
    if o == K.lbrace then
      let r ← parseStructInst s cx t
      return r
    if o == K.uLarrow || o == K.larrow then
      let r ← parsePrefix s cx t .nested 0 0
      return r
    if o == K.bang || o == K.uNot then
      let r ← parsePrefix s cx t .unop K.bang 40
      return r
    if o == K.bnot then
      let r ← parsePrefix s cx t .unop o 1000
      return r
    if o == K.minus then
      let r ← parsePrefix s cx t .unop o 75
      return r
  s.err t "expected an expression".toUTF8
  return (s, 0)

/-- `a[i]`, then `!`, or `'h` (a proof that `i` is in range, erased). -/
partial def parseIndex (s0 : Ps) (cx0 : Pcx) (n : Nat) (t : Token) : IO (Ps × Nat) := do   -- C: parse.c 583-613
  let cx := { cx0 with lim := 0, noDo := false }
  let (q, b) ← parseExpr (s0.next cx) cx 0
  let mut s ← q.expectSym cx K.rbracket
  let mut flag := 107   -- 'k': the official toolchain proves the index in range
  let u := s.peek cx0
  if !u.space && s.isSym cx0 K.bang then
    s := s.next cx0
    flag := 33
  else if u.kind == Tok.sym && s.text u.text "'".toUTF8 then
    s := s.next cx0
    let h := s.peek cx0
    s := s.next cx0
    if isOpen h then
      s := (skipProof s cx0 h.line 0).next cx0
    else
      while ((s.peek cx0).kind == Tok.dotid || (s.peek cx0).kind == Tok.dotnum) && !(s.peek cx0).space do
        s := s.next cx0
  return s.push { s.node .index t with a := n, b := b, flag := flag }

/-- A primary and the postfix operators written against it: `.field`, `.1`, `[i]`. -/
partial def parsePostfix (s0 : Ps) (cx : Pcx) : IO (Ps × Nat) := do   -- C: parse.c 566-619
  let (s1, n0) ← parsePrimary s0 cx
  let mut s := s1
  let mut n := n0
  repeat
    let t := s.peek cx
    if t.space then
      break
    if t.kind == Tok.dotid then
      let x := { s.node .field t with a := n, name := t.text }
      let (q, f) := (s.next cx).push x
      s := q
      n := f
    else if t.kind == Tok.dotnum then
      let (q, nm) := (s.next cx).intern (Bytes.dec ByteArray.empty t.num.toNat)
      let (q2, f) := q.push { q.node .field t with a := n, name := nm }
      s := q2
      n := f
    else if tokIs t .sym K.lbracket then
      let (q, ix) ← parseIndex s cx n t
      s := q
      n := ix
    else
      break
  return (s, n)

partial def parseApp (s0 : Ps) (cx : Pcx) : IO (Ps × Nat) := do   -- C: parse.c 621-640
  let t := s0.peek cx
  let (s1, head) ← parsePostfix s0 cx
  let mut s := s1
  let mut args : Array Nat := Array.empty
  repeat
    let a := s.peek cx
    if !canStartArg cx a || a.col < cx.lim then
      break
    if a.kind == Tok.kw then   -- a trailing `do` block
      let (q, x) ← parsePrimary s cx
      s := q
      args := args.push x
      break
    let (q, x) ← parsePostfix s cx
    s := q
    args := args.push x
  if args.size == 0 then
    return (s, head)
  return s.push { s.node .app t with a := head, list := args }

/-- `e |>.f args`: `lhs` is `e`, the current token `|>.`. -/
partial def parsePipeField (s0 : Ps) (cx : Pcx) (lhs : Nat) : IO (Ps × Nat) := do   -- C: parse.c 647-666
  let ft := s0.peek2 cx
  let (q, nm) ← (s0.next cx).expectIdent cx
  let (q1, f) := q.push { q.node .field ft with a := lhs, name := nm }
  let mut s := q1
  let mut args : Array Nat := Array.empty
  while canStartArg cx (s.peek cx) && (s.peek cx).col >= cx.lim && (s.peek cx).kind != Tok.kw do
    let (q2, x) ← parsePostfix s cx
    s := q2
    args := args.push x
  if args.size == 0 then
    return (s, f)
  return s.push { s.node .app ft with a := f, list := args }

partial def parseExpr (s0 : Ps) (cx : Pcx) (minprec : Nat) : IO (Ps × Nat) := do   -- C: parse.c 642-699
  let mut s := s0
  let mut lhs := 0
  if minprec >= 1000 then
    let (q, x) ← parsePostfix s cx
    s := q
    lhs := x
  else
    let (q, x) ← parseApp s cx
    s := q
    lhs := x
  repeat
    let t := s.peek cx
    if t.kind != Tok.sym || t.col < cx.lim then
      break
    if minprec == 0 && t.text == K.pipeDot then
      let (q, x) ← parsePipeField s cx lhs
      s := q
      lhs := x
      continue
    if minprec <= 10 && (t.text == K.lpipe || t.text == K.dollar) then
      let (q, arg) ← parseExpr (s.next cx) cx 10
      s := q
      let x := s.nodes[lhs]!
      if x.kind == NK.app then   -- C fault: the argument joins the application on the left, `(f a) <| b` too
        s := s.set lhs { x with list := x.list.push arg }
      else
        let (q2, app) := s.push { s.node .app t with a := lhs, list := #[arg] }
        s := q2
        lhs := app
      continue
    let prec := binPrec t.text
    if prec == 0 || prec < minprec then
      break
    let (q, rhs) ← parseExpr (s.next cx) cx (prec + 1)
    let (q2, b) := q.push { q.node .binop t with name := t.text, a := lhs, b := rhs }
    s := q2
    lhs := b
  return (s, lhs)

/-- A do block: one statement if it starts on the line of `intro`, else the statements in its column. -/
partial def parseBlock (s0 : Ps) (cx0 : Pcx) (intro : Token) : IO (Ps × Nat) := do   -- C: parse.c 714-732
  let first := s0.peek cx0
  let cx := { cx0 with noDo := false }
  let mut s := s0
  let mut stmts : Array Nat := Array.empty
  if first.line == intro.line then
    let (q, x) ← parseStmt s cx
    s := q
    stmts := stmts.push x
  else
    let col := first.col
    if col < cx.lim && cx.lim > 0 && col == 0 then
      s.err first "expected an indented block".toUTF8
    while !blockEnd s cx && (s.peek cx).col == col do
      let (q, x) ← parseStmt s cx
      s := q
      stmts := stmts.push x
    if stmts.size == 0 then
      s.err first "expected a statement".toUTF8
  return s.push { s.node .do_ first with list := stmts }

partial def parseCond (s : Ps) (cx : Pcx) : IO (Ps × Nat) := do   -- C: parse.c 734-740
  let r ← parseExpr s { cx with noDo := true } 0
  return r

/-- A statement `if`: `col` is the column an `else` must reach to belong to it; a chain of `else if`
shares the column of its first `if`. -/
partial def parseDoIf (s0 : Ps) (cx : Pcx) (col : Nat) : IO (Ps × Nat) := do   -- C: parse.c 744-765
  let t := s0.peek cx
  let s1 ← s0.expectKw cx K.if_
  let (s2, a) ← parseExpr (skipFactName s1 cx) cx 0
  let th := s2.peek cx
  let s3 ← s2.expectKw cx K.then_
  let (s4, b) ← parseBlock s3 cx th
  let mut s := s4
  let mut c := 0
  if s.isKw cx K.else_ && (s.peek cx).col >= col then
    let el := s.peek cx
    s := s.next cx
    let u := s.peek cx
    if s.isKw cx K.if_ && u.line == el.line then
      let (q, inner) ← parseDoIf s cx col
      let (q2, blk) := q.push { q.node .do_ u with list := #[inner] }
      s := q2
      c := blk
    else
      let (q, x) ← parseBlock s cx el
      s := q
      c := x
  return s.push { s.node .ite t with flag := 1, a := a, b := b, c := c }

/-- `for`, `while`, `unless`: a header, `do`, a block. -/
partial def parseLoop (s0 : Ps) (cx : Pcx) (t : Token) : IO (Ps × Nat) := do   -- C: parse.c 775-800
  let k := if t.text == K.for_ then NK.for_ else if t.text == K.while_ then NK.while_ else NK.unless_
  let mut s := s0.next cx
  let mut nm := 0
  if t.text != K.unless_ then
    s := skipFactName s cx
  if t.text == K.for_ then
    let (q, x) ← s.expectIdent cx
    s ← q.expectKw cx K.in_
    nm := x
  let (q, a) ← parseCond s cx
  let d := q.peek cx
  s ← q.expectKw cx K.do_
  let (q2, b) ← parseBlock s cx d
  return q2.push { q2.node k t with name := nm, a := a, b := b }

/-- A statement that starts with a keyword; 0 (and nothing read) for a keyword with no statement form. -/
partial def parseStmtKw (s : Ps) (cx : Pcx) (t : Token) : IO (Ps × Nat) := do   -- C: parse.c 773-821
  let o := t.text
  if o == K.let_ then
    let r ← parseLetHead s cx true
    return r
  if o == K.for_ || o == K.while_ || o == K.unless_ then
    let r ← parseLoop s cx t
    return r
  if o == K.repeat_ then
    let (q, b) ← parseBlock (s.next cx) cx t
    return q.push { q.node .repeat_ t with b := b }
  if o == K.if_ then
    let r ← parseDoIf s cx t.col
    return r
  if o == K.match_ then
    let (q, n) ← parseMatch s cx true false
    return (q.set n { q.nodes[n]! with flag := 1 }, n)
  if o == K.return_ then
    let q := s.next cx
    if (q.peek cx).line == t.line && !blockEnd q cx then
      let (q2, a) ← parseExpr q cx 0
      return q2.push { q2.node .ret t with a := a }
    return q.push (q.node .ret t)
  if o == K.have_ then   -- a fact for the proofs that follow: erased
    let x := s.node .unit t
    return (skipProof (s.next cx) cx t.line (t.col + 1)).push x
  if o == K.break_ then
    let x := s.node .brk t
    return (s.next cx).push x
  if o == K.continue_ then
    let x := s.node .cont t
    return (s.next cx).push x
  return (s, 0)

partial def parseStmt (s0 : Ps) (cx0 : Pcx) : IO (Ps × Nat) := do   -- C: parse.c 767-837
  let t := s0.peek cx0
  let cx := { cx0 with lim := t.col + 1 }
  let u := s0.peek2 cx
  let mut s := s0
  let mut n := 0
  if t.kind == Tok.kw then
    let (q, x) ← parseStmtKw s cx t
    s := q
    n := x
  else if t.kind == Tok.ident && (tokIs u .sym K.assign || tokIs u .sym K.uLarrow || tokIs u .sym K.larrow) then
    let q := (s.next cx).next cx
    let arrow := !tokIs u .sym K.assign
    let (q2, a) ← parseTerm q cx arrow
    let (q3, x) := q2.push { q2.node .assign t with name := t.text, a := a, flag := (if arrow then 2 else 0) }
    s := q3
    n := x
  if n == 0 then
    let (q, x) ← parseExpr s cx 0
    s := q
    n := x
  if s.isSym cx K.semi then
    s := s.next cx
  return (s, n)
end

-- ---------------------------------------------------------------- declarations
/-- A declared name inside the namespace; `_root_.` leaves it (only inside one). -/
def Ps.qualify (s : Ps) (name : Name) : Ps × Name :=   -- C: parse.c 840-844
  let b := s.names.get name
  if s.ns == 1 then (s, name)
  else if Bytes.starts b "_root_.".toUTF8 then s.intern (b.extract 7 b.size)
  else s.intern ((s.names.get s.ns).push 46 ++ b)

/-- To the next token at column 0. -/
def skipCommand (s0 : Ps) (cx : Pcx) : Ps := Id.run do   -- C: parse.c 846-851
  let mut s := s0.next cx
  while (s.peek cx).kind != Tok.eof && (s.peek cx).col != 0 do
    s := s.next cx
  return s

/-- Binders `(a b : T)`; a proposition's names get flag 8 and no type; `{…}` binders vanish. -/
def parseParams (s0 : Ps) (cx : Pcx) : IO (Ps × Array Nat) := do   -- C: parse.c 853-890
  let mut s := s0
  let mut out : Array Nat := Array.empty
  while s.isSym cx K.lparen || s.isSym cx K.lbrace do
    if s.isSym cx K.lbrace then   -- {n : Nat}: an implicit argument, for types and proofs only
      let t := s.peek cx
      s ← (skipProof (s.next cx) cx t.line 0).expectSym cx K.rbrace
      continue
    s := s.next cx
    let mut names : Array Token := Array.empty
    while (s.peek cx).kind == Tok.ident do
      names := names.push (s.peek cx)
      s := s.next cx
    if names.size == 0 then
      s.err (s.peek cx) "expected parameter name".toUTF8
    s ← s.expectSym cx K.colon
    let mut ty := 0
    let mut flag := 0
    if propAhead s cx then   -- a proof: checked by the official toolchain, erased here
      s ← (skipProof s cx (s.peek cx).line 0).expectSym cx K.rparen
      flag := 8
    else
      if s.isSym cx K.atSign then   -- borrow annotation (x : @& T)
        s := s.next cx
      if s.isSym cx K.amp then
        s := s.next cx
      let (q, x) ← parseType s cx
      s ← q.expectSym cx K.rparen
      ty := x
    for nt in names do
      let (q, prm) := s.push { s.node .param nt with name := nt.text, ty := ty, flag := flag }
      s := q
      out := out.push prm
  if s.isSym cx K.lbrace || s.isSym cx K.lbracket then
    s.err (s.peek cx) "implicit and instance binders are not supported by leanc (functions must be monomorphic)".toUTF8
  return (s, out)

/-- `def`, `abbrev`, `opaque` at its keyword `t`, with what the attributes before it left. -/
def parseDef (s0 : Ps) (cx : Pcx) (t : Token) (ext : Name) (inl : Bool) : IO (Ps × Nat) := do   -- C: parse.c 977-1015
  let kw := t.text
  let (q, nm0) ← (s0.next cx).expectIdent cx
  let (q1, nm) := q.qualify nm0
  let (q2, params) ← parseParams q1 cx
  let mut s := q2
  let mut list : Array Nat := Array.empty
  let mut mask : UInt64 := 0
  let one : UInt64 := 1
  for i in [0:params.size] do   -- proofs are taken out; num marks where they were
    if s.nodes[params[i]!]!.flag == 8 then
      if i < 64 then
        mask := mask ||| (one <<< i.toUInt64)
    else
      list := list.push params[i]!
  let mut ty := 0
  if s.isSym cx K.colon then
    let (q3, x) ← parseType (s.next cx) cx
    s := q3
    ty := x
  let mut d := { s.stamp .def_ t with name := nm, list := list, num := mask, ty := ty, ext := ext, flag := (if inl then 4 else 0) }
  let isAlias := params.size == 0 && ((ty != 0 && s.nodes[ty]!.kind == NK.tyName && s.text s.nodes[ty]!.name "Type".toUTF8)
    || (ty == 0 && kw == K.abbrev_))
  if kw == K.opaque_ then
    if ext == 0 then
      fatalAt (s.names.get s.file) t.line t.col ("opaque declaration '".toUTF8 ++ s.names.get nm ++ "' needs @[extern \"...\"]".toUTF8)
    if (s.peek cx).kind != Tok.eof && (s.peek cx).col != 0 then
      s := skipCommand s cx
  else
    s ← s.expectSym cx K.assign
    if isAlias then
      let (q3, x) ← parseType s cx
      s := q3
      d := { d with kind := .alias, ty := x, ext := 0 }
    else if ext != 0 then   -- the body is for the official toolchain; leanc substitutes its intrinsic
      s := skipCommand { s with pos := s.pos - 1 } cx
    else
      if ty == 0 then
        fatalAt (s.names.get s.file) t.line t.col ("definition '".toUTF8 ++ s.names.get nm ++ "' needs an explicit return type".toUTF8)
      let (q3, x) ← parseExpr s cx 0
      s := q3
      d := { d with a := x }
  return s.push d

def parseStructDecl (s0 : Ps) (cx : Pcx) (t : Token) : IO (Ps × Nat) := do   -- C: parse.c 1016-1054
  let (q, nm0) ← (s0.next cx).expectIdent cx
  let (q1, nm) := q.qualify nm0
  let mut s := q1
  if s.isKw cx K.extends_ then
    s.err (s.peek cx) "'extends' is not supported".toUTF8
  s ← s.expectKw cx K.where_
  let mut fields : Array Nat := Array.empty
  while (s.peek cx).kind == Tok.ident && (s.peek cx).col != 0 do
    if tokIs (s.peek2 cx) .sym K.cons then   -- a constructor name of its own
      s := (s.next cx).next cx
      continue
    let mut names : Array Token := Array.empty
    while (s.peek cx).kind == Tok.ident do
      names := names.push (s.peek cx)
      s := s.next cx
    s ← s.expectSym cx K.colon
    let (q2, ty) ← parseType s cx
    s := q2
    let mut dflt := 0
    if s.isSym cx K.assign then
      let (q3, x) ← parseExpr (s.next cx) { cx with lim := names[0]!.col + 1 } 0
      s := q3
      dflt := x
    for nt in names do
      let (q3, f) := s.push { s.node .param nt with name := nt.text, ty := ty, a := dflt }
      s := q3
      fields := fields.push f
  if s.isKw cx K.deriving_ then
    s := skipCommand s cx
  return s.push { s.stamp .structDecl t with name := nm, list := fields }

def parseIndDecl (s0 : Ps) (cx : Pcx) (t : Token) : IO (Ps × Nat) := do   -- C: parse.c 1055-1075
  let (q, nm0) ← (s0.next cx).expectIdent cx
  let (q1, nm) := q.qualify nm0
  let mut s ← q1.expectKw cx K.where_
  let mut ctors : Array Nat := Array.empty
  while s.isSym cx K.bar do
    s := s.next cx
    let ct := s.peek cx
    let (q2, cn) ← s.expectIdent cx
    let (q3, params) ← parseParams q2 cx
    s := q3
    if s.isSym cx K.colon then
      s.err (s.peek cx) "use binder syntax for constructor fields: | ctor (x : T)".toUTF8
    let (q4, c) := s.push { s.node .ctorDecl ct with name := cn, list := params }
    s := q4
    ctors := ctors.push c
  if s.isKw cx K.deriving_ then
    s := skipCommand s cx
  return s.push { s.stamp .indDecl t with name := nm, list := ctors }

/-- Is `o` a command that is checked by the official toolchain and erased here? -/
def isSkipped (o : Name) : Bool :=   -- C: parse.c 1076-1078
  o == K.theorem_ || o == K.lemma_ || o == K.instance_ || o == K.example_ || o == K.set_option_ || o == K.deriving_
    || o == K.attribute_ || o == K.universe_ || o == K.variable_ || o == K.export_ || o == K.axiom_

def isModifier (o : Name) : Bool :=   -- C: parse.c 938-939
  o == K.private_ || o == K.protected_ || o == K.partial_ || o == K.unsafe_ || o == K.noncomputable_

/-- The commands of a module, from its tokens. -/
def parseCommands (s0 : Ps) (cx : Pcx) : IO (Ps × Module) := do   -- C: parse.c 902-1090
  let mut s := s0
  let mut decls : Array Nat := Array.empty
  let mut imports : Array Name := Array.empty
  let mut nsStack : Array Name := Array.empty
  let mut opStack : Array Nat := Array.empty   -- the number of opens when each scope began
  let mut inOpen := 0   -- after `open ... in`: the number of opens to go back to after the next command, + 1
  let mut inKeep := 0   -- and the number after the first such `open`, which alone lasts through a section
  let mut ext : Name := 0
  let mut afterAttr := false
  let mut inl := false
  while (s.peek cx).kind != Tok.eof do
    if inOpen != 0 && !afterAttr then
      s := s.dropOpens (inOpen - 1)
      inOpen := 0
    let t0 := s.peek cx
    if t0.col != 0 && !afterAttr then
      s.err t0 "expected a top-level command at column 0".toUTF8
    afterAttr := false
    if s.isSym cx K.atSign then   -- attributes
      s ← (s.next cx).expectSym cx K.lbracket
      while !s.isSym cx K.rbracket do
        let a := s.peek cx
        s := s.next cx
        if a.kind == Tok.eof then
          s.err a "unterminated attribute".toUTF8
        if a.kind == Tok.ident && s.text a.text "extern".toUTF8 && (s.peek cx).kind == Tok.str then
          let (q, e) := s.intern (s.peek cx).str
          s := q
          ext := e
        if a.kind == Tok.ident && (s.text a.text "inline".toUTF8 || s.text a.text "always_inline".toUTF8) then
          inl := true
      s := s.next cx
      afterAttr := true
      continue
    if t0.kind != Tok.kw then
      if s.isSym cx K.hash then   -- #eval, #check, ...
        s := skipCommand s cx
        continue
      s.err t0 "expected a declaration".toUTF8
    let mut t := t0
    while isModifier t.text do
      s := s.next cx
      let d := s.peek cx
      if d.kind != Tok.kw then
        s.err d "expected a declaration after modifier".toUTF8
      t := d
    let kw := t.text
    if kw == K.import_ then
      let (q, nm) ← (s.next cx).expectIdent cx
      s := q
      imports := imports.push nm
    else if kw == K.namespace_ || kw == K.section_ || kw == K.mutual_ then
      s := s.next cx
      let named := kw == K.namespace_ || (kw == K.section_ && (s.peek cx).kind == Tok.ident && (s.peek cx).col != 0)
      if named && inOpen != 0 then   -- Lean ends the `in` before `end Q` can
        s.err t "'open ... in' cannot precede a namespace or a named section".toUTF8
      if nsStack.size == 64 then
        s.err t "namespaces nested too deeply".toUTF8
      nsStack := nsStack.push s.ns
      opStack := opStack.push (if inOpen != 0 then inOpen - 1 else s.opens.size)   -- `open ... in` lasts to its `end`
      if kw == K.section_ && inOpen != 0 then   -- `open A in open B in section` is Lean's `section open A
        s := s.dropOpens inKeep               -- section open B section end`: only A lasts
      inOpen := 0
      if kw == K.namespace_ then
        let (q, nm) ← s.expectIdent cx
        if q.ns == 1 then
          s := { q with ns := nm }
        else
          let (q2, full) := q.intern ((q.names.get q.ns).push 46 ++ q.names.get nm)
          s := { q2 with ns := full }
      else if kw == K.section_ && (s.peek cx).kind == Tok.ident && (s.peek cx).col != 0 then
        s := s.next cx
    else if kw == K.end_ then
      s := s.next cx
      if (s.peek cx).kind == Tok.ident && (s.peek cx).col != 0 then
        s := s.next cx
      if nsStack.size == 0 then
        s.err t "'end' without matching namespace/section".toUTF8
      s := { s.dropOpens opStack[opStack.size - 1]! with ns := nsStack[nsStack.size - 1]! }
      nsStack := nsStack.pop
      opStack := opStack.pop
    else if kw == K.open_ then
      let n := s.opens.size
      s := s.next cx
      while (s.peek cx).kind == Tok.ident && (s.peek cx).col != 0 do
        let o := (s.peek cx).text
        s := (s.next cx).addOpen o
      if s.isKw cx K.in_ then   -- for the next command only, which may follow on the same line
        s := s.next cx
        if inOpen == 0 then
          inOpen := n + 1
          inKeep := s.opens.size
        afterAttr := true
    else if kw == K.def_ || kw == K.abbrev_ || kw == K.opaque_ then
      let (q, d) ← parseDef s cx t ext inl
      s := q
      ext := 0
      inl := false
      decls := decls.push d
    else if kw == K.structure_ then
      let (q, d) ← parseStructDecl s cx t
      s := q
      decls := decls.push d
    else if kw == K.inductive_ then
      let (q, d) ← parseIndDecl s cx t
      s := q
      decls := decls.push d
    else if isSkipped kw then   -- proofs and instances: checked by the official toolchain, erased here
      ext := 0   -- C fault: `inl` stays for the next definition, and `ext` stays across other commands
      s := skipCommand s cx
    else
      s.err t "unsupported top-level command".toUTF8
  return (s, ⟨decls, imports⟩)

/-- `termination_by` and `decreasing_by` are for the official toolchain: each clause is dropped up to the
next line's first token at or left of the clause's column, or a `where`, which the parser then refuses. -/
def dropTermination (s : Ps) (toks : Array Token) : Array Token := Id.run do
  let a := s.names.find "termination_by".toUTF8
  let b := s.names.find "decreasing_by".toUTF8
  if a == 0 && b == 0 then
    return toks
  let mut out : Array Token := Array.empty
  let mut skip := false
  let mut col := 0
  for t in toks do
    if t.kind == Tok.ident && (t.text == a || t.text == b) then
      skip := true
      col := t.col
    else if t.col <= col || t.kind == Tok.eof || (t.kind == Tok.kw && t.text == K.where_) then
      skip := false
    if !skip then
      out := out.push t
  return out

def parseModule (p : Prog) (file : Name) (src : ByteArray) : IO (Prog × Module) := do   -- C: parse.c 898-901
  let nodes := p.nodes
  let names := p.names
  let p := { p with nodes := Array.empty, names := ⟨ByteArray.empty, Array.empty, Array.empty⟩ }
  let (s, toks) ← Ps.lexAt ⟨nodes, names, 0, file, 1, Array.empty⟩ src 0 src.size 1 0
  let (s, m) ← parseCommands s ⟨dropTermination s toks, 1, false⟩
  let ⟨nodes, names, _pos, _file, _ns, _opens⟩ := s
  return ({ p with nodes := nodes, names := names }, m)

end Leanc
