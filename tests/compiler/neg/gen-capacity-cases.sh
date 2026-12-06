#!/bin/sh
# Regenerates neg/cap_*.lean: programs one step past a fixed capacity of the compiler, each of which
# must be refused with that capacity's own message (../expected.txt has the text), and ../lets1000.lean,
# which stays just inside one. They are generated because they are long and uniform, and checked in.
#
#   tests/compiler/neg/gen-capacity-cases.sh
#
# pass        limit                               case
#   Gen       60 arguments in a call              cap_too_many_arguments
#   Gen       60 fields in a constructor          cap_ctor_fields
#   Gen       256 constructors (boxed type)       cap_too_many_constructors
#   Gen       64 fields, structure update         cap_update_64_fields
#   Live      61 fields set in one update         cap_update_too_many_fields
#   Elab      32 components in an identifier      cap_identifier_too_long
#   Elab      1,024 variables in scope            cap_nested_variables
#   Gen       4,096 panic stubs in a function     cap_function_too_large
#   Inline    256 bindings in an inlined body     cap_inliner_bindings
#   Elab      1,000 variables: accepted           ../lets1000.lean (must compile)
set -eu
N=$(cd "$(dirname "$0")" && pwd)
seqp() { i=1; while [ $i -le "$1" ]; do printf "$2" $i; i=$((i + 1)); done; }      # FORMAT has one %d
seqp2() { i=1; while [ $i -le "$1" ]; do printf "$2" $i $i; i=$((i + 1)); done; }  # FORMAT has two

{ printf 'def f'; seqp 61 ' (a%d : Nat)'; printf ' : Nat := a1\ndef main : IO Unit := IO.println s!"{f'; seqp 61 ' %d'; printf '}"\n'; } > "$N/cap_too_many_arguments.lean"

{ printf 'structure S where\n'; seqp 61 '  f%d : Nat\n'; printf 'def main : IO Unit := do\n  let s : S := {'
  seqp2 60 ' f%d := %d,'; printf ' f61 := 61 }\n  IO.println s!"{s.f1}"\n'; } > "$N/cap_ctor_fields.lean"

{ printf 'inductive E where\n'; seqp 257 '  | c%d\n'; printf '  | d (n : Nat)\ndef g (e : E) : Nat := match e with\n  | .d n => n\n  | _ => 0\n'
  printf 'def main : IO Unit := IO.println s!"{g E.c257}"\n'; } > "$N/cap_too_many_constructors.lean"

{ printf 'structure S where\n'; seqp 65 '  f%d : Nat\n'; printf 'partial def mk (n : Nat) : S := mk (n + 1)\ndef main : IO Unit := do\n  let s := mk 0\n'
  printf '  let t := { s with f1 := 5 }\n  IO.println s!"{t.f1}"\n'; } > "$N/cap_update_64_fields.lean"

{ printf 'structure S where\n'; seqp 65 '  f%d : Nat\n'; printf 'partial def mk (n : Nat) : S := mk (n + 1)\ndef main : IO Unit := do\n  let s := mk 0\n'
  printf '  let t := { s with'; seqp 61 ' f%d := 5,'; printf ' f62 := 5 }\n  IO.println s!"{t.f1}"\n'; } > "$N/cap_update_too_many_fields.lean"

{ printf 'def main : IO Unit := IO.println s!"{a'; seqp 33 '.b'; printf '}"\n'; } > "$N/cap_identifier_too_long.lean"

{ printf 'def main : IO Unit := do\n'; seqp2 1030 '  let x%d := %d\n'; printf '  IO.println s!"{x1}"\n'; } > "$N/cap_nested_variables.lean"

{ printf 'def main : IO Unit := do\n  let a : Array Nat := #[1]\n  let mut s := 0\n'; seqp 4100 '  s := s + a[%d]!\n'; printf '  IO.println s!"{s}"\n'; } > "$N/cap_function_too_large.lean"

{ printf '@[inline] def f (a : Nat) : Nat :=\n'; seqp2 257 '  let x%d := a + %d\n'; printf '  x257\ndef main : IO Unit := IO.println s!"{f 1}"\n'; } > "$N/cap_inliner_bindings.lean"

# The other side of the 1,024 limit: a let chain just inside it (../lets1000.lean).
D=$N/..
{ printf -- '-- 1,000 nested lets: just under the limit of 1,024 variables in scope. It must compile, at the\n-- default stack limit.\n'
  printf 'def f (x : Nat) : Nat := Id.run do\n  let a0 := x\n'; i=1; while [ $i -le 999 ]; do printf '  let a%d := a%d %% 7 + %d\n' $i $((i - 1)) $((i % 5)); i=$((i + 1)); done
  printf '  return a999\ndef main : IO Unit := do\n  IO.println s!"{f 3}"\n'; } > "$D/lets1000.lean"
