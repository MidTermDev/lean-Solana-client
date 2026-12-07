import Leanc.Base
/-! Tokens and syntax nodes. A node is its index in `Prog.nodes`; 0 is none. -/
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
  ext : Name             -- def_: the extern symbol, 0 = none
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

end Leanc
