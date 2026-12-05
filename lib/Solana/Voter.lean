import Fast
import Solana.Wire

/-!
# When to vote

Slots come in windows of four, each window one leader's. A validator votes
in every slot, once: for the block it was shown (notarize) or to skip the
slot; and where it voted for a block and then sees a certificate that three
fifths of the stake did too, that the slot is final. What it may vote for is
narrow, and the narrowness is the safety of the chain:

* The first block of a window is voted for only if the very pair of its
  slot and its parent block is *ready*: the parent has a certificate, and
  every slot between the two has a certificate that it was skipped. So a
  block cannot be certified that passes over a block that may yet be final.
* A later block of a window only if it is built on the slot before it, and
  this validator voted for exactly that parent.
* A slot that is not voted in by its deadline is skipped, and with it every
  slot of the window not yet voted in. The deadline runs from the moment the
  window's first parent became ready.
* Final only on a certificate for the very block voted for, and never in a
  slot where a skip was cast.

The second votes help the chain past a leader that showed different blocks
to different validators, or a slot the stake is split over:

* For a block that enough stake voted for (two fifths; or one fifth, with
  three fifths voting for it or to skip), once this validator voted in the
  slot otherwise: notarize-fallback (`weigh`). A later block of a window
  only once its parent has a certificate. The rest of the window is skipped
  first.
* To skip a slot whose block this validator voted for, when two fifths of
  the stake voted to skip it or for other blocks: skip-fallback.
* Either kind rules out the final vote in the slot, as a skip does.

When nothing has been final for ten seconds (`stall`), the deadlines of the
slots after the last final one grow by a twentieth a window, and the votes
cast since are sent again (`cast`). A slot's record of votes must be on
disk before a vote leaves (`record`).

The state is a value: a block that was executed and found valid, a
certificate that was checked, or the time goes in; the votes to cast and the
new root come out (`acts`).
-/

namespace Voter

structure Block where
  slot : UInt64
  id : ByteArray
  deriving Inhabited

def Block.same (a b : Block) : Bool := a.slot == b.slot && a.id == b.id

def has (ids : Array ByteArray) (id : ByteArray) : Bool := Id.run do
  for x in ids do
    if x == id then
      return true
  return false

def among (blocks : Array Block) (b : Block) : Bool := Id.run do
  for x in blocks do
    if x.same b then
      return true
  return false

def first (slot : UInt64) : UInt64 := slot - slot % 4
def last (slot : UInt64) : UInt64 := first slot + 3

/-- A block that was executed, and the block it is built on. -/
structure Held where
  block : Block
  parent : Block
  deriving Inhabited

/-- What is known of one slot, and what this validator has voted in it. -/
structure Slot where
  slot : UInt64
  /-- my votes: the id of the block voted for (empty: none); a skip; that the slot is final; the blocks
  voted for as a fallback; a skip as a fallback -/
  voted : ByteArray
  skipped : Bool
  over : Bool
  fallbacks : Array ByteArray
  skipFallback : Bool
  /-- certificates seen: the blocks of the slot with a certificate that they are notarized; those with
  any certificate for the block (a second-vote one, notarized, final at once); that the slot is
  skipped; that it is final -/
  notarized : Array Block
  certified : Array Block
  skipCert : Bool
  finalCert : Bool
  /-- the blocks a block of this slot may be built on -/
  ready : Array Block
  /-- the blocks of this slot executed here and found valid, each followed by its parent; while the
  slot is not voted in they wait to be voted on -/
  held : Array Held
  /-- blocks enough stake voted for to vote for as a fallback, waiting for their parent's certificate -/
  safe : Array Block
  deriving Inhabited

def Slot.any (s : Slot) : Bool := s.voted.size != 0 || s.skipped

/-- A slot in which no final vote may be cast: one voted to skip, or voted in as a fallback. -/
def Slot.bad (s : Slot) : Bool := s.skipped || s.fallbacks.size != 0 || s.skipFallback

/-- Something to do: send a vote (`kind` 1 notarize, 2 final, 3 skip, 4 notarize-fallback, 5
skip-fallback, as the messages number them), take a block as the new root (20), or fetch a block
that a certificate names (21). -/
structure Act where
  kind : UInt8
  slot : UInt64
  id : ByteArray
  deriving Inhabited

/-- A deadline: the slot whose readiness set it, the slot to skip if it is not voted in by then, and when (ms). -/
structure Timer where
  ready : UInt64
  slot : UInt64
  at_ : UInt64
  deriving Inhabited

structure State where
  root : UInt64
  slots : Array Slot
  /-- blocks known to be final and not yet the root -/
  final : Array Block
  /-- deadlines: of slots not yet voted in, to be skipped then -/
  timers : Array Timer
  /-- the highest slot that has had a parent ready (0: none yet) -/
  highest : UInt64
  /-- how long a slot is, in milliseconds -/
  slotTime : UInt64
  /-- the first slot votes are sent in -/
  since : UInt64
  acts : Array Act
  /-- that nothing has been final for a while, and the last slot that was (`stall`) -/
  stalled : Bool
  standstill : UInt64
  /-- the root's block id: it counts as certified, a parent fallback votes may build on -/
  rootId : ByteArray
  deriving Inhabited

def blank (slot : UInt64) : Slot :=
  ⟨slot, ByteArray.empty, false, false, Array.emptyWithCapacity 1, false, Array.emptyWithCapacity 1,
    Array.emptyWithCapacity 1, false, false, Array.emptyWithCapacity 1, Array.emptyWithCapacity 1, Array.emptyWithCapacity 1⟩

def Slot.holds (r : Slot) (b : Block) : Bool := Id.run do
  for h in r.held do
    if h.block.same b then
      return true
  return false

def State.about (st : State) (slot : UInt64) : Slot := Id.run do
  for s in st.slots do
    if s.slot == slot then
      return s
  return blank slot

/-- Puts a slot's record in, in place of what was there for its slot, before the records of later slots. -/
def State.put (st : State) (r : Slot) : State := Id.run do
  let mut out : Array Slot := Array.emptyWithCapacity (st.slots.size + 1)
  let mut placed := false
  for s in st.slots do
    if !placed && s.slot >= r.slot then
      out := out.push r
      placed := true
    if s.slot != r.slot then
      out := out.push s
  if !placed then
    out := out.push r
  return { st with slots := out }

/-- Notes something to do. A vote in a slot before `since` is not sent: what was voted there
before a restart is not known, so the slot is walked through in silence. -/
def State.does (st : State) (kind : UInt8) (slot : UInt64) (id : ByteArray) : State :=
  if kind < 20 && slot < st.since then st else { st with acts := st.acts.push ⟨kind, slot, id⟩ }

/-- Asks for a block a certificate names, unless it has been executed here. -/
def State.wants (st : State) (b : Block) : State :=
  if (st.about b.slot).holds b then st else st.does 21 b.slot b.id

/-- That the slot is final, if the block voted for there is the one a certificate calls notarized,
and no skip was cast in the slot. -/
def State.tryFinal (st : State) (b : Block) : State :=
  let r := st.about b.slot
  if !(among r.notarized b) || r.over || r.bad || r.voted != b.id then st
  else (st.put { r with over := true }).does 2 b.slot ByteArray.empty

/-- A skip in `slot`, if it is after the root and not yet voted in. -/
def State.skip (st : State) (slot : UInt64) : State :=
  let r := st.about slot
  if slot > st.root && !r.any then (st.put { r with skipped := true }).does 3 slot ByteArray.empty else st

/-- A skip in every slot of `slot`'s window after the root not yet voted in. -/
def State.skipWindow (st : State) (slot : UInt64) : State :=
  let f := first slot
  (((st.skip f).skip (f + 1)).skip (f + 2)).skip (f + 3)

/-- A fallback vote for block `b`, after a skip in what is left of its window; not where the final
vote was cast, nor twice. -/
def State.notarFallback (st0 : State) (b : Block) : State :=
  let st := st0.skipWindow b.slot
  let r := st.about b.slot
  if b.slot <= st.root || r.over || !r.any || has r.fallbacks b.id then st
  else (st.put { r with fallbacks := r.fallbacks.push b.id }).does 4 b.slot b.id

/-- A fallback vote to skip `slot`, after a skip in what is left of its window; not where the final
vote was cast, nor twice. -/
def State.skipFallbackVote (st0 : State) (slot : UInt64) : State :=
  let st := st0.skipWindow slot
  let r := st.about slot
  if slot <= st.root || r.over || !r.any || r.skipFallback then st
  else (st.put { r with skipFallback := true }).does 5 slot ByteArray.empty

/-- The highest slot known final (the root, if none after it is). -/
def State.finalTop (st : State) : UInt64 := Id.run do
  let mut top := st.root
  for b in st.final do
    if b.slot > top then
      top := b.slot
  return top

/-- Has `p` a certificate (or is it the root's block)? -/
def State.certifiedParent (st : State) (p : Block) : Bool :=
  (p.slot == st.root && p.id == st.rootId) || among (st.about p.slot).certified p

/-- The fallback votes for blocks found safe that can now be cast: in the first slot of a window at
once; in a later one once the block is here and its parent has a certificate (unless a later slot is
final by then). A block not here is asked for. -/
def State.trySafe (st0 : State) : State := Id.run do
  let mut st := st0
  for r in st0.slots do
    for b in r.safe do
      if b.slot % 4 == 0 || b.slot == 1 then
        st := st.notarFallback b
      else if b.slot > st.finalTop then
        let mut here := false
        for h in r.held do
          if h.block.same b then
            here := true
            if st.certifiedParent h.parent then
              st := st.notarFallback b
        if !here then
          st := st.wants b
  return st

/-- Is a block found safe waiting for its fallback vote? -/
def State.waitsSafe (st : State) : Bool := Id.run do
  for r in st.slots do
    if r.safe.size != 0 then
      return true
  return false

/-- Of the votes for blocks in `r`'s slot (`notar`, with `skip` to skip it, out of `total`): their stake
added up, the most any block has, and the blocks safe to vote for as a fallback (with those found before). -/
def safeBlocks (r : Slot) (slot : UInt64) (notar : Array (ByteArray × UInt64)) (skip total : UInt64) : UInt64 × UInt64 × Array Block := Id.run do
  let mut sum : UInt64 := 0
  let mut top : UInt64 := 0
  let mut safe := r.safe
  for x in notar do
    let n := if x.2 > total then total else x.2
    sum := if sum + n > total then total else sum + n
    top := if n > top then n else top
    let both := if skip + n > total then total else skip + n
    if r.voted != x.1 && (5 * n >= 2 * total || (5 * n >= total && 5 * both >= 3 * total)) && !(among safe ⟨slot, x.1⟩) then
      safe := safe.push ⟨slot, x.1⟩
  return (sum, top, safe)

/-- The blocks of `slot` found safe to vote for as a fallback noted, and their votes cast where they can be. -/
def State.withSafe (st : State) (slot : UInt64) (safe : Array Block) : State :=
  let r := st.about slot
  if safe.size != r.safe.size then (st.put { r with safe := safe }).trySafe else st

/-- Did two fifths of the stake vote to skip the slot or for blocks other than the most voted for? -/
def split (found : UInt64 × UInt64 × Array Block) (skip total : UInt64) : Bool :=
  let other := if skip + (found.1 - found.2.1) > total then total else skip + (found.1 - found.2.1)
  5 * other >= 2 * total

/-- What the stake voted in `slot` (once this validator has voted there): `notar`, the stake that voted
for each block; `skip`, that voted to skip; `total`, all of it. A block with two fifths of the stake,
or one fifth and three fifths for it or to skip, is safe to vote for as a fallback, unless it is the
one voted for here; and the slot is safe to skip as a fallback if this validator voted for a block
and two fifths of the stake voted to skip or for blocks other than the most voted for. -/
def State.weigh (st : State) (slot : UInt64) (notar : Array (ByteArray × UInt64)) (skip total : UInt64) : State :=
  let r := st.about slot
  if slot <= st.root || !r.any || total == 0 || total > 0x0FFFFFFFFFFFFFFF then st
  else
    let found := safeBlocks r slot notar skip total
    if r.voted.size != 0 && split found skip total then (st.withSafe slot found.2.2).skipFallbackVote slot
    else st.withSafe slot found.2.2

/-- Nothing has been final for a while, the last final slot being `final`: from now on the deadlines
of the slots after it grow (until a later slot is final). -/
def State.stall (st : State) (final : UInt64) : State :=
  if st.stalled then st else { st with stalled := true, standstill := final }

/-- The votes cast in the slots after `after` (and not before `since`, which after a restart are walked
through in silence), to send again when nothing has become final. -/
def State.cast (st : State) (after : UInt64) : Array Act := Id.run do
  let mut out : Array Act := Array.emptyWithCapacity 16
  for s in st.slots do
    if s.slot > after && s.slot >= st.since then
      if s.voted.size != 0 then
        out := out.push ⟨1, s.slot, s.voted⟩
      if s.skipped then
        out := out.push ⟨3, s.slot, ByteArray.empty⟩
      for id in s.fallbacks do
        out := out.push ⟨4, s.slot, id⟩
      if s.skipFallback then
        out := out.push ⟨5, s.slot, ByteArray.empty⟩
      if s.over then
        out := out.push ⟨2, s.slot, ByteArray.empty⟩
  return out

/-- A vote for block `b`, built on `parent`, if the rules allow it. -/
def State.tryNotarize (st : State) (b parent : Block) : State × Bool := Id.run do
  let r := st.about b.slot
  if r.any || b.slot <= st.root then
    return (st, false)
  if b.slot % 4 == 0 || b.slot == 1 then
    if !(among r.ready parent) then
      return (st, false)
  else if parent.slot + 1 != b.slot || (st.about parent.slot).voted != parent.id then
    return (st, false)
  return (((st.put { r with voted := b.id }).does 1 b.slot b.id).tryFinal b, true)

/-- Tries again every block of a slot not yet voted in, in order of slot. -/
def State.tryWaiting (st0 : State) : State := Id.run do
  let mut st := st0
  for r in st0.slots do
    for h in r.held do
      st := (st.tryNotarize h.block h.parent).1
  return st

/-- The deadlines of the slots from `slot` to the end of its window, counted from `start`: the
slot `i` after `slot` is waited for until `i + 1` slot times after it. -/
def arm (timers : Array Timer) (slot start slotTime : UInt64) : Array Timer :=
  let t0 := timers.push ⟨slot, slot, start + slotTime⟩
  let t1 := if slot % 4 <= 2 then t0.push ⟨slot, slot + 1, start + 2 * slotTime⟩ else t0
  let t2 := if slot % 4 <= 1 then t1.push ⟨slot, slot + 2, start + 3 * slotTime⟩ else t1
  if slot % 4 == 0 then t2.push ⟨slot, slot + 3, start + 4 * slotTime⟩ else t2

/-- How long after its parent is ready a slot is waited for, besides its own time: 400 ms, and while
nothing is final a twentieth more for each window since the last final slot, to an hour at most. -/
def State.delay (st : State) (slot : UInt64) : UInt64 := Id.run do
  let windows := if st.stalled && slot > st.standstill then (slot - st.standstill) / 4 else 0
  let mut wait : UInt64 := 400
  for _ in [0:(if windows > 200 then 200 else windows).toNat] do
    wait := wait * 105 / 100
  return if wait > 3600000 then 3600000 else wait

/-- The deadlines of the slots from `slot` to the end of its window start to run at `now`, unless they already do. -/
def State.startTimers (st : State) (slot now : UInt64) : State := Id.run do
  let mut running := false
  for t in st.timers do
    if t.ready == slot then
      running := true
  if running then
    return st
  return { st with timers := arm st.timers slot (now + st.delay slot) st.slotTime }

/-- A block of `slot` may now be built on `parent`: blocks that waited for that are voted on, and the
deadlines of the slots from `slot` to the end of its window start to run, unless they already do. -/
def State.parentReady (st0 : State) (slot : UInt64) (parent : Block) (now : UInt64) : State :=
  if slot <= st0.root then st0
  else
    let r := st0.about slot
    let st := ((if among r.ready parent then st0 else st0.put { r with ready := r.ready.push parent }).tryWaiting).startTimers slot now
    { st with highest := if slot > st.highest then slot else st.highest }

/-- The highest final block that was executed here and whose slot was voted in (the root, if none is higher). -/
def State.best (st : State) : Block := Id.run do
  let mut best : Block := ⟨st.root, ByteArray.empty⟩
  for b in st.final do
    let r := st.about b.slot
    if b.slot > best.slot && r.any && r.holds b then
      best := b
  return best

/-- Takes as the new root the highest final block that was executed here and whose slot was voted in. -/
def State.tryRoot (st : State) : State := Id.run do
  let best := st.best
  if best.slot <= st.root then
    return st
  let mut slots : Array Slot := Array.emptyWithCapacity st.slots.size
  for s in st.slots do
    if s.slot >= best.slot then
      slots := slots.push s
  let mut final : Array Block := Array.emptyWithCapacity 4
  for b in st.final do
    if b.slot > best.slot then
      final := final.push b
  let mut timers : Array Timer := Array.emptyWithCapacity st.timers.size
  for t in st.timers do
    if t.slot > best.slot then
      timers := timers.push t
  return ({ st with root := best.slot, rootId := best.id, slots := slots, final := final, timers := timers }).does 20 best.slot best.id

/-- Block `b` is final. If nothing has been ready yet in its window (this validator joined mid-way,
say) and it holds the block, the block's own parent is taken as ready for it: its deadlines run and
the slot gets voted in. -/
def State.armFinal (st0 : State) (b : Block) (now : UInt64) : State := Id.run do
  let mut st := st0
  if first b.slot != 0 && st.highest < first b.slot then
    for h in (st0.about b.slot).held do
      if h.block.same b then
        st := st.parentReady b.slot h.parent now
  return st

/-- After block `b` was executed or learnt to be final: the root moves, if it can; then, as `armFinal`,
if it is final (in this order, as Agave's). -/
def State.settle (st0 : State) (b : Block) (now : UInt64) : State :=
  let st := st0.tryRoot
  if among st.final b then st.armFinal b now else st

def State.finalized (st0 : State) (b : Block) (now : UInt64) : State :=
  let st := if st0.stalled && b.slot > st0.standstill then { st0 with stalled := false } else st0
  if b.slot <= st.root then st
  else if among st.final b then st.settle b now
  else (({ st with final := st.final.push b }).wants b).settle b now

/-- The blocks of `parents` are ready to be built on in slot `s`, and in every slot after it while
the slots between are certified skipped. -/
def State.spread (st0 : State) (from_ : UInt64) (parents : Array Block) (now : UInt64) : State := Id.run do
  let mut st := st0
  let mut s := from_
  for _ in [0:1024] do
    for p in parents do
      let t := st.about s
      if !(among t.ready p) then
        st := if s % 4 == 0 then st.parentReady s p now else st.put { t with ready := t.ready.push p }
    if !(st.about s).skipCert then
      break
    s := s + 1
  return st

/-- Block `b` has some certificate: it can be built on (if after `floor`). -/
def State.certifiedAbove (st : State) (b : Block) (now floor : UInt64) : State :=
  let r := st.about b.slot
  if b.slot <= floor || among r.certified b then st
  else
    let st := (st.put { r with certified := r.certified.push b }).spread (b.slot + 1) ((Array.emptyWithCapacity 1 : Array Block).push b) now
    if st.waitsSafe then st.trySafe else st

def State.certifiedBlock (st : State) (b : Block) (now : UInt64) : State := st.certifiedAbove b now st.root

/-- A certificate, already checked against the epoch's validators: of kind 7 that a slot is final,
8 that a block is final at once, 9 that a block is notarized, 10 the same with second votes, 11 that
a slot is skipped. -/
def State.certificate (st0 : State) (kind : UInt8) (slot : UInt64) (id : ByteArray) (now : UInt64) : State := Id.run do
  let mut st := st0
  if slot <= st.root then
    return st
  let b : Block := ⟨slot, id⟩
  let r := st.about slot
  if kind == 10 then
    if !(among r.certified b) then
      st := st.wants b
    return st.certifiedBlock b now
  if kind == 9 then
    if among r.notarized b then
      return st
    st := ((st.put { r with notarized := r.notarized.push b }).tryFinal b).wants b
    st := st.certifiedBlock b now
    return if r.finalCert then st.finalized b now else st
  if kind == 7 then
    if r.finalCert then
      return st
    st := st.put { r with finalCert := true }
    for x in r.notarized do
      st := st.finalized x now
    return st
  if kind == 8 then
    -- (as Agave's pool reports them: the block final first, so that the rest of its window gets deadlines
    -- if nothing was ready there; then what may be built on after it, counted from the root as it was)
    return (st.finalized b now).certifiedAbove b now st.root
  if kind == 11 && !r.skipCert && slot > st.root then
    -- what could be built on in this slot can be built on in the slots after
    return (st.put { r with skipCert := true }).spread (slot + 1) r.ready now
  return st

/-- Block `b`, built on `parent`, is held for its slot (once). -/
def State.hold (st : State) (b parent : Block) : State :=
  let r := st.about b.slot
  if r.holds b then st else st.put { r with held := r.held.push ⟨b, parent⟩ }

/-- A vote for block `b` if the rules allow it, and then for the blocks that waited for it. -/
def State.notarizeHeld (st : State) (b parent : Block) : State :=
  let tried := st.tryNotarize b parent
  if tried.2 then tried.1.tryWaiting else tried.1

/-- The fallback votes waiting for a block or a certificate, tried again. -/
def State.safeAgain (st : State) : State := if st.waitsSafe then st.trySafe else st

/-- Block `b`, built on `parent`, has been executed here and found valid. -/
def State.block (st : State) (b parent : Block) (now : UInt64) : State :=
  if b.slot <= st.root then st else (((st.hold b parent).notarizeHeld b parent).safeAgain).settle b now

/-- The time is `now`: slots whose deadline has passed without a vote are skipped, each with every
slot of its window not yet voted in. -/
def State.tick (st0 : State) (now : UInt64) : State := Id.run do
  let mut later : Array Timer := Array.emptyWithCapacity st0.timers.size
  for t in st0.timers do
    if t.at_ > now then
      later := later.push t
  let mut st := { st0 with timers := later }
  for t in st0.timers do
    if t.at_ <= now && t.slot > st.root && !(st.about t.slot).any then
      st := st.skipWindow t.slot
  return st

/-- A validator that starts from `root`, the last final block it has executed. -/
def start (root : Block) (slotTime now : UInt64) : State :=
  let st : State := ⟨root.slot, Array.emptyWithCapacity 64, Array.emptyWithCapacity 4, Array.emptyWithCapacity 24, 0, slotTime, 0, Array.emptyWithCapacity 8, false, 0, root.id⟩
  st.parentReady (root.slot + 1) root now

/-- The votes cast in the slots from the root on, to be put on disk before any of them is sent: for
each slot its number, the votes as bits (1 for a block, 2 skip, 4 final, 16 skip as a fallback), and
the block voted for; then a line for each block voted for as a fallback (bit 8). Its root never goes
back, not even after a restart from a final block before the record's root (`since`): the votes before
that were forgotten, so votes there are never to be sent. -/
def State.record (st : State) : ByteArray := Id.run do
  let mut b := Wire.putU64 (ByteArray.emptyWithCapacity (16 + 41 * st.slots.size)) (if st.since > st.root then st.since else st.root)
  for s in st.slots do
    if s.any || s.over then
      b := (Wire.putU64 b s.slot).push ((if s.voted.size == 32 then 1 else 0) ||| (if s.skipped then 2 else 0) ||| (if s.over then 4 else 0) ||| (if s.skipFallback then 16 else 0))
      b := b ++ (if s.voted.size == 32 then s.voted else Fast.zeroed 32 32)
      for id in s.fallbacks do
        if id.size == 32 then
          b := (Wire.putU64 b s.slot).push 8 ++ id
  return b

/-- The state with a record's votes put back: nothing recorded as voted is ever voted otherwise.
The record holds the slots from its root on, so no vote is sent in a slot before that root. -/
def State.recall (st0 : State) (record : ByteArray) : State := Id.run do
  if record.size < 8 then
    return st0
  let mut st := { st0 with since := Wire.u64 record 0 }
  for h : k in [0:(record.size - 8) / 41] do
    have : k < (record.size - 8) / 41 := h.upper
    have : 8 + 41 * k + 41 ≤ record.size := by omega
    let o := 8 + 41 * k
    let slot := Wire.u64 record o
    if slot >= st.root then
      let r := st.about slot
      let bits := record[8 + 41 * k + 8]'(by omega)
      let id := record.extract (o + 9) (o + 41)
      let voted := if bits &&& 1 != 0 then id else r.voted
      let fallbacks := if bits &&& 8 != 0 && !(has r.fallbacks id) then r.fallbacks.push id else r.fallbacks
      let skipFallback := r.skipFallback || bits &&& 16 != 0
      st := st.put { r with voted := voted, skipped := r.skipped || bits &&& 2 != 0, over := r.over || bits &&& 4 != 0, fallbacks := fallbacks, skipFallback := skipFallback }
  return st

end Voter
