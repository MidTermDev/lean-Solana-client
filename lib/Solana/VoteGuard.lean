/-!
# The last word on a vote

Every vote this validator signs passes here first, whatever the rules of `Voter` decided. A vote is
let through only if it contradicts none cast before in its slot, by the table other validators judge
votes by (Agave's vote pool, spec 7.4): a validator that breaks it is banned by them, and could be
punished. `Proofs/VoteGuard.lean` proves that whatever is put to it, no two votes it lets through
contradict each other.

Kinds as the messages number them: 1 notarize (a block), 2 final, 3 skip, 4 notarize-fallback (a
block), 5 skip-fallback. In one slot:

* notarize excludes a skip, a notarize for another block, a fallback for the same block;
* skip excludes a notarize, final, a skip-fallback;
* final excludes a skip, a skip-fallback, any notarize-fallback;
* skip-fallback excludes final, a skip;
* notarize-fallback excludes final, a notarize for the same block, and a fourth block.

The record of what was cast is kept from a root on: a vote for a slot before the root is refused, so
what was forgotten can never be contradicted.
-/

namespace VoteGuard

structure Vote where
  kind : UInt8
  slot : UInt64
  id : ByteArray
  deriving Inhabited

/-- Does vote `v` contradict `w`, one cast before? (The relation is symmetric.) -/
def conflicts (v w : Vote) : Bool :=
  v.slot == w.slot && (
    (v.kind == 1 && ((w.kind == 1 && w.id != v.id) || w.kind == 3 || (w.kind == 4 && w.id == v.id))) ||
    (v.kind == 3 && (w.kind == 1 || w.kind == 2 || w.kind == 5)) ||
    (v.kind == 2 && (w.kind == 3 || w.kind == 5 || w.kind == 4)) ||
    (v.kind == 5 && (w.kind == 2 || w.kind == 3)) ||
    (v.kind == 4 && (w.kind == 2 || (w.kind == 1 && w.id == v.id))))

def same (v w : Vote) : Bool := v.kind == w.kind && v.slot == w.slot && v.id == w.id

/-- A notarize-fallback of `v`'s slot for another block than `v`'s. -/
def otherFallback (v w : Vote) : Bool := w.kind == 4 && w.slot == v.slot && w.id != v.id

/-- The votes cast in the slots from `root` on. -/
structure Guard where
  root : UInt64
  cast : Array Vote
  deriving Inhabited

def Guard.clashes (g : Guard) (v : Vote) : Bool := Id.run do
  for w in g.cast do
    if conflicts v w then
      return true
  return false

def Guard.holds (g : Guard) (v : Vote) : Bool := Id.run do
  for w in g.cast do
    if same v w then
      return true
  return false

/-- The notarize-fallbacks cast in `v`'s slot for other blocks than `v`'s. -/
def Guard.fallbacks (g : Guard) (v : Vote) : Nat := Id.run do
  let mut n := 0
  for w in g.cast do
    if otherFallback v w then
      n := n + 1
  return n

/-- May `v` be cast? Then it is noted as cast (once). A vote cast already may be sent again. -/
def Guard.admit (g : Guard) (v : Vote) : Guard × Bool :=
  if v.kind == 0 || v.kind > 5 || v.slot < g.root || g.clashes v || (v.kind == 4 && g.fallbacks v >= 3) then (g, false)
  else if g.holds v then (g, true)
  else ({ g with cast := g.cast.push v }, true)

/-- The record kept from `root` on (never moved back). -/
def Guard.prune (g : Guard) (root : UInt64) : Guard := Id.run do
  if root <= g.root then
    return g
  let mut kept : Array Vote := Array.emptyWithCapacity g.cast.size
  for w in g.cast do
    if w.slot >= root then
      kept := kept.push w
  return ⟨root, kept⟩

end VoteGuard
