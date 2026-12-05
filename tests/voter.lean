import Solana.Voter
import Solana.VoteGuard
import Encoding.Hex

/-! When a validator votes, on small histories: a window that goes well, a slot that is late, a
window whose leader built on the wrong parent, certificates in either order, a restart. What is
printed after each event is what the validator then does: its votes, a new root, blocks to fetch. -/

open Voter

def name (id : ByteArray) : String := if id.size == 0 then "" else s!" {String.fromUTF8! (id.extract 0 1)}"

/-- A block's id from a letter (the test's blocks are named A, B, ...). -/
def block (slot : UInt64) (letter : String) : Block := ⟨slot, letter.toUTF8 ++ Fast.zeroed 31 31⟩

/-- Says what the state asks to be done, and returns it with that list emptied. -/
def after (what : String) (st : State) : IO State := do
  let mut said := ""
  for a in st.acts do
    let verb := if a.kind == 1 then "votes for" else if a.kind == 2 then "votes final" else if a.kind == 3 then "votes to skip"
      else if a.kind == 4 then "votes as a fallback for" else if a.kind == 5 then "votes as a fallback to skip"
      else if a.kind == 20 then "takes as root" else "wants block"
    said := said ++ s!"{if said == "" then "" else "; "}{verb} {a.slot}{name a.id}"
  IO.println s!"{what}: {if said == "" then "nothing" else said}"
  return { st with acts := Array.emptyWithCapacity 8 }

def main : IO Unit := do
  -- the root is block R of slot 399; slots are 200 ms; time is in ms
  let r := block 399 "R"
  let a := block 400 "A"
  let b := block 401 "B"
  let mut st ← after "start at root 399 R" (start r 200 1000)
  st ← after "block 400 A on R, executed" (st.block a r 1010)
  st ← after "block 401 B on A" (st.block b a 1200)
  st ← after "certificate: 400 A notarized" (st.certificate 9 400 a.id 1210)
  st ← after "the same certificate again" (st.certificate 9 400 a.id 1215)
  st ← after "certificate: slot 400 final" (st.certificate 7 400 ByteArray.empty 1300)
  st ← after "certificate: 401 B final at once" (st.certificate 8 401 b.id 1400)
  -- slots 402 and 403 never come: their deadlines are 400 ms and three, four slots after 399 was ready
  st ← after "time 1999" (st.tick 1999)
  st ← after "time 2000" (st.tick 2000)
  st ← after "block 402 C on B, too late" (st.block (block 402 "C") b 2100)
  -- the next window may be built on B once 402 and 403 are certified skipped
  let d := block 404 "D"
  st ← after "block 404 D on B, before that is known" (st.block d b 2150)
  st ← after "certificate: 402 skipped" (st.certificate 11 402 ByteArray.empty 2200)
  st ← after "certificate: 403 skipped" (st.certificate 11 403 ByteArray.empty 2210)
  st ← after "block 404 E on A, another version" (st.block (block 404 "E") a 2220)
  st ← after "certificate: 404 E notarized (not what was voted for)" (st.certificate 9 404 (block 404 "E").id 2300)
  st ← after "certificate: 404 D notarized" (st.certificate 9 404 d.id 2310)
  -- final by the slow way: both certificates, in either order
  let f := block 405 "F"
  st ← after "block 405 F on D" (st.block f d 2400)
  st ← after "certificate: slot 405 final (no block named yet)" (st.certificate 7 405 ByteArray.empty 2500)
  st ← after "certificate: 405 F notarized" (st.certificate 9 405 f.id 2510)
  -- a block that is not built on the slot before it is never voted for
  st ← after "block 407 G on F (406 passed over)" (st.block (block 407 "G") f 2700)
  st ← after "time 3300" (st.tick 3300)
  -- a final block of a slot not voted in is not the root until the slot is voted in
  let h := block 408 "H"
  st ← after "certificate: 408 H final at once, block not here" (st.certificate 8 408 h.id 3400)
  st ← after "certificate: 406 and 407 skipped" ((st.certificate 11 406 ByteArray.empty 3410).certificate 11 407 ByteArray.empty 3410)
  st ← after "block 408 H on F arrives" (st.block h f 3500)

  -- a restart: the record of votes is put back, and nothing voted is voted otherwise
  let before := st.record
  let i := block 409 "I"
  st ← after "block 409 I on H" (st.block i h 3600)
  let record := st.record
  IO.println s!"the record of votes: {record.size} bytes"
  let mut again ← after "restart at root 408 H, record put back" ((start h 200 5000).recall record)
  again ← after "block 409 J on H, another version" (again.block (block 409 "J") h 5010)
  again ← after "certificate: 409 I notarized" (again.certificate 9 409 i.id 5020)
  again ← after "time 9000" (again.tick 9000)
  -- which is why the record goes to disk before the vote leaves: with the record of a moment
  -- earlier, the same validator would vote for the other version
  let mut stale ← after "restart with the record from before that vote" ((start h 200 5000).recall before)
  stale ← after "block 409 J on H" (stale.block (block 409 "J") h 5010)
  -- with no record at all it votes for nothing built on a block it does not remember voting for
  let mut fresh ← after "restart with no record" (start h 200 5000)
  fresh ← after "block 409 J on H" (fresh.block (block 409 "J") h 5010)
  fresh ← after "time 5600" (fresh.tick 5600)

  -- the second votes. Stake is counted out of 100: in slot 412 this validator voted for K, 40 voted for
  -- another version L; then it votes for L as a fallback, after skipping the rest of the window, and never final
  let k := block 412 "K"
  let l := block 412 "L"
  let mut st2 ← after "restart at root 408 H, from the record" ((start h 200 6000).recall record)
  st2 ← after "certificates: 409 I notarized, 410 and 411 skipped" (((st2.certificate 9 409 i.id 6010).certificate 11 410 ByteArray.empty 6010).certificate 11 411 ByteArray.empty 6010)
  st2 ← after "block 412 K on I" (st2.block k i 6100)
  st2 ← after "votes in 412: K 39, L 20, skip 0" (st2.weigh 412 #[(k.id, 39), (l.id, 20)] 0 100)
  st2 ← after "votes in 412: K 39, L 40, skip 0" (st2.weigh 412 #[(k.id, 39), (l.id, 40)] 0 100)
  st2 ← after "the same again" (st2.weigh 412 #[(k.id, 39), (l.id, 40)] 0 100)
  st2 ← after "certificate: 412 K notarized (no final vote: the slot had a fallback vote)" (st2.certificate 9 412 k.id 6200)
  -- 412, voted for K: 30 voted to skip and 15 for L, two fifths not for K: safe to skip as a fallback too
  st2 ← after "votes in 412: K 50, L 15, skip 30" (st2.weigh 412 #[(k.id, 50), (l.id, 15)] 30 100)
  -- 413 was voted to skip with the rest of the window; M on K (notarized) has half the stake: a fallback for it
  let m := block 413 "M"
  st2 ← after "block 413 M on K" (st2.block m k 6300)
  st2 ← after "votes in 413: M 50, N 15, skip 30" (st2.weigh 413 #[(m.id, 50), ((block 413 "N").id, 15)] 30 100)
  IO.println s!"the record of votes: {st2.record.size} bytes"
  -- the guard after a restart is that record: whatever slot the first final block is, no vote recorded is contradicted
  let g := VoteGuard.Guard.ofRecord st2.record
  IO.println s!"the guard from it: root {g.root}, {g.cast.size} votes; may vote in 412 to skip {(g.admit ⟨3, 412, ByteArray.empty⟩).2}, final {(g.admit ⟨2, 412, ByteArray.empty⟩).2}, for K {(g.admit ⟨1, 412, k.id⟩).2}, for L {(g.admit ⟨1, 412, l.id⟩).2}; in 407 {(g.admit ⟨1, 407, k.id⟩).2}"
  -- and its root never goes back, even after a restart from a final block before it
  IO.println s!"restart from a final block of slot 300: the record's root {Wire.u64 ((start (block 300 "Z") 200 7000).recall st2.record).record 0}"
  let mut st3 ← after "restart, the record put back" ((start h 200 7000).recall st2.record)
  st3 ← after "votes in 412 and 413 again" ((st3.weigh 412 #[(k.id, 39), (l.id, 40)] 0 100).weigh 413 #[(m.id, 50), ((block 413 "N").id, 15)] 30 100)
  -- a later block of a window, found safe, waits for its parent's certificate
  let o := block 414 "O"
  let p := block 415 "P"
  st2 ← after "time 7000" (st2.tick 7000)
  st2 ← after "votes in 415: P 45, skip 0 (P not here)" (st2.weigh 415 #[(p.id, 45)] 0 100)
  st2 ← after "block 415 P on O arrives" (st2.block p o 7100)
  st2 ← after "certificate: 414 O notarized" (st2.certificate 9 414 o.id 7200)
  -- nothing final for a while: the deadlines grow, a twentieth a window
  IO.println s!"wait for slot 416: {st2.delay 416} ms; stalled at 408: {(st2.stall 408).delay 416} ms, for slot 448: {(st2.stall 408).delay 448} ms, slot 100000: {(st2.stall 408).delay 100000} ms"
  IO.println s!"votes to send again after slot 411: {(st2.cast 411).size}"

