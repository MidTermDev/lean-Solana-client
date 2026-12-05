import Leanc.Base
/-! Tokens and syntax nodes (C: leanc.h 57-168). A node is its index in `Prog.nodes`; 0 is none. -/
namespace Leanc

inductive Tok where
  | eof | ident | kw | num | str | chr | interp | sym | dotid | dotnum
  deriving BEq, Inhabited

structure Token where
  kind : Tok
  text : Name            -- ident, kw, sym, dotid
  num : UInt64           -- num, chr, dotnum
  str : ByteArray        -- str: unescaped bytes; interp: the raw body
  line : Nat
  col : Nat
  space : Bool
  deriving Inhabited

structure LexOut where
  names : Names
  toks : Array Token
  err : ByteArray        -- empty: no error; otherwise the text after "error: "
  errLine : Nat
  errCol : Nat
  deriving Inhabited

inductive NK where
  | nil | num | str | chr | interp | ident | dotid | app | field | index | binop | unop | ite | mtch | arm
  | let_ | do_ | struct_ | fieldInit | anon | tuple | unit | arrLit | ascribe | nested | range | assign
  | for_ | while_ | repeat_ | ret | brk | cont | unless_ | proof | fun_ | tyName | tyProd | tyFun
  | def_ | param | structDecl | indDecl | ctorDecl | alias
  deriving BEq, Inhabited

structure Node where     -- a syntax node is its index in Prog.nodes; 0 = none
  kind : NK
  file : Name
  line : Nat
  col : Nat
  name : Name
  num : UInt64
  str : ByteArray        -- str, interp
  ext : Name             -- def_: the extern symbol (C: Node.str), 0 = none
  a : Nat
  b : Nat
  c : Nat
  ty : Nat
  list : Array Nat
  list2 : Array Nat
  flag : Nat
  ns : Name              -- declarations: enclosing namespace (1 = none)
  opens : Array Name     -- declarations: namespaces opened so far
  deriving Inhabited

structure Module where
  decls : Array Nat
  imports : Array Name
  deriving Inhabited

/-- Row 0 of `Prog.nodes`, and the value a new node starts from. -/
def noNode : Node := ⟨.nil, 0, 0, 0, 0, 0, ByteArray.empty, 0, 0, 0, 0, 0, Array.empty, Array.empty, 0, 0, Array.empty⟩

/-- C's `T_*` number. -/
def Tok.code (k : Tok) : Nat :=
  match k with
  | .eof => 0 | .ident => 1 | .kw => 2 | .num => 3 | .str => 4 | .chr => 5 | .interp => 6 | .sym => 7
  | .dotid => 8 | .dotnum => 9

/-- C's `N_*` number. -/
def NK.code (k : NK) : Nat :=
  match k with
  | .nil => 0 | .num => 1 | .str => 2 | .chr => 3 | .interp => 4 | .ident => 5 | .dotid => 6 | .app => 7
  | .field => 8 | .index => 9 | .binop => 10 | .unop => 11 | .ite => 12 | .mtch => 13 | .arm => 14
  | .let_ => 15 | .do_ => 16 | .struct_ => 17 | .fieldInit => 18 | .anon => 19 | .tuple => 20 | .unit => 21
  | .arrLit => 22 | .ascribe => 23 | .nested => 24 | .range => 25 | .assign => 26 | .for_ => 27
  | .while_ => 28 | .repeat_ => 29 | .ret => 30 | .brk => 31 | .cont => 32 | .unless_ => 33 | .proof => 34
  | .fun_ => 35 | .tyName => 36 | .tyProd => 37 | .tyFun => 38 | .def_ => 39 | .param => 40
  | .structDecl => 41 | .indDecl => 42 | .ctorDecl => 43 | .alias => 44

end Leanc
