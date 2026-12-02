import Ipc
import Solana.Bank

/-!
# Executing a block's transactions on several cores

Most of a block's time goes into running its transactions' programs. With `--workers N` the executor
forks N processes at its start, before it holds the state, and sends each transaction to one of them as
soon as every earlier transaction it depends on has been kept: one that wrote an account it uses, or
read an account it writes (`plan`). Its accounts go with it, read as that leaves them; the worker runs it
(`Bank.process`) and sends back what changed, and the executor keeps the changes in the block's order. So
the accounts change as they would one transaction after another, and the bank hash is the same.

A transaction may also go to a worker before what it waits for is kept, when all of that went to the same
worker before it (`follows`): the worker runs them in turn, and holds every account it was sent or changed
in the block as it left it. The executor notes which workers hold each account as the last transaction
sent that may change it leaves it, and sends such an account by its address alone.

A worker keeps the programs it has registered, as the executor would. A program's code (its program data
account) goes to a worker once for each version of it (the slot it was deployed at, and its size), and
a program of the first two loaders (whose account is its code, and never changes) once at all. When a
transaction kept changes a program, the executor registers it again, and each worker is sent it again.

At the end of a block the workers also hash the accounts it changed, each a share of them, for the
lattice hash (`hashes`).
-/

namespace Parallel

/-- A worker as the executor sees it: where its requests go and its answers come from, the programs it
has registered (address, then from when each is callable and the size of its code) and where each is
(`index`, open-addressed, each a position plus one), the program accounts of the first two loaders it
holds, the transactions it has in hand (in the order sent), and whether it is to forget its programs before
the next (a program changed since it was last sent one). -/
structure Worker where
  ask : Ipc.Ring
  hear : Ipc.Ring
  programs : Array ByteArray
  index : Array Nat
  held : Array ByteArray
  queue : Array Nat
  forget : Bool
  deriving Inhabited

/-- Where a transaction went: not sent yet (`idle`), run by the executor itself (`here`), kept (`kept`), or the
worker it went to. -/
def idle : Nat := 0xFFFFFFFF
def kept : Nat := 0xFFFFFFFE
def here : Nat := 0xFFFFFFFD

/-- The most transactions a worker has in hand. -/
def depth : Nat := 3

/-- The largest message: a transaction, and accounts up to its 64 MiB of loaded data and some. -/
def messageMost : UInt64 := 96 * 1048576

def same (a b : Sbpf.Account) : Bool :=
  a.lamports == b.lamports && a.executable == b.executable && a.owner == b.owner && a.data == b.data

/-- An account that does not exist (as the executor holds one). -/
def absent (key : ByteArray) : Sbpf.Account := ⟨key, Sbpf.systemProgram, 0, ByteArray.empty, false⟩

def putBytes (b data : ByteArray) : ByteArray := Fast.push32 b data.size.toUInt64 ++ data

def putAccount (b : ByteArray) (a : Sbpf.Account) : ByteArray :=
  putBytes ((Wire.putU64 (b ++ a.key ++ a.owner) a.lamports).push (if a.executable then 1 else 0)) a.data

/-- The account written at `o` by `putAccount`, and where the next begins. -/
def accountAt (b : ByteArray) (o : UInt64) : Sbpf.Account × UInt64 :=
  let len := Wire.u32 b (o + 73).toNat
  (⟨b.extract o.toNat (o + 32).toNat, b.extract (o + 32).toNat (o + 64).toNat, Wire.u64 b (o + 64).toNat,
    b.extract (o + 77).toNat (o + 77 + len).toNat, Wire.u8 b (o + 72).toNat == 1⟩, o + 77 + len)

def bytesAt (b : ByteArray) (o : UInt64) : ByteArray × UInt64 :=
  let len := Wire.u32 b o.toNat
  (b.extract (o + 4).toNat (o + 4 + len).toNat, o + 4 + len)

/-- What a worker must know of the block: the machine's clock, latest blockhash, fee, features, whether to
interpret, the sysvars, and the stakes (message 1). -/
def blockMessage (m : Sbpf.Machine) : ByteArray := Id.run do
  let c := m.clock
  let mut b := Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (ByteArray.empty.push 1) c.slot) c.epochStartTimestamp)
    c.epoch) c.leaderScheduleEpoch) c.unixTimestamp
  b := Wire.putU64 (Wire.putU64 (putBytes b m.blockhash) m.lamportsPerSignature) m.features
  b := b.push (if m.interpret then 1 else 0)
  let s := m.sysvars
  b := putBytes (putBytes (putBytes (putBytes (putBytes b s.rent) s.epochSchedule) s.epochRewards) s.slotHashes) s.stakeHistory
  return putBytes (Wire.putU64 b s.lastRestartSlot) m.stakes

/-- The machine `m` with the block of message `b` set in it. -/
def withBlock (m : Sbpf.Machine) (b : ByteArray) : Sbpf.Machine := Id.run do
  let clock : Sbpf.Clock := ⟨Wire.u64 b 1, Wire.u64 b 9, Wire.u64 b 17, Wire.u64 b 25, Wire.u64 b 33⟩
  let (blockhash, o1) := bytesAt b 41
  let fee := Wire.u64 b o1.toNat
  let features := Wire.u64 b (o1 + 8).toNat
  let interpret := Wire.u8 b (o1 + 16).toNat == 1
  let (rent, o2) := bytesAt b (o1 + 17)
  let (schedule, o3) := bytesAt b o2
  let (rewards, o4) := bytesAt b o3
  let (hashes, o5) := bytesAt b o4
  let (history, o6) := bytesAt b o5
  let restart := Wire.u64 b o6.toNat
  let (stakes, _) := bytesAt b (o6 + 8)
  return { m with
    clock := clock, blockhash := blockhash, lamportsPerSignature := fee, features := features, interpret := interpret,
    sysvars := ⟨rent, schedule, rewards, hashes, history, restart⟩, stakes := stakes }

/-- A transaction for a worker (message 3): whether to forget its programs first, the transaction as sent,
the blockhash it is checked against, its accounts (each whole, or by its address alone: 1, a program of the
first two loaders the worker holds; 2, an account it holds for the block), and the programs to register
again from their code among them. -/
def txMessage (forget : Bool) (tx blockhash : ByteArray) (accounts : Array Sbpf.Account) (how : ByteArray) (register : Array ByteArray) : ByteArray := Id.run do
  let mut b := putBytes (putBytes ((ByteArray.empty.push 3).push (if forget then 1 else 0)) tx) blockhash
  b := Fast.push32 b accounts.size.toUInt64
  for h : k in [0:accounts.size] do
    let a := accounts[k]
    let by_ := if hb : k < how.size then how[k] else 0
    if by_ != 0 then
      b := (b.push by_) ++ a.key
    else
      b := putAccount (b.push 0) a
  b := Fast.push32 b register.size.toUInt64
  for key in register do
    b := b ++ key
  return b

/-- The version of the program registered at `key` in `m` (its address, from when it is callable, and the size
of its code), or empty if none is. -/
def versionOf (m : Sbpf.Machine) (key : ByteArray) : ByteArray :=
  let at_ := m.find key
  if h : at_ < m.programs.size then Wire.putU64 (Wire.putU64 (key ++ ByteArray.empty) m.programs[at_].since) m.programs[at_].holderSize.toUInt64
  else ByteArray.empty

/-- The open-addressed `index` of `programs`, by the first eight bytes of each address. -/
def indexOf (programs : Array ByteArray) : Array Nat := Id.run do
  let mut size : UInt64 := 64
  while size < 2 * programs.size.toUInt64 do
    size := 2 * size
  let mut index : Array Nat := Array.replicate size.toNat 0
  for hk : k in [0:programs.size] do
    let mut i := (Wire.u64 programs[k] 0 * (0x9E3779B97F4A7C15 : UInt64) >>> 20).toNat &&& (index.size - 1)
    for _ in [0:index.size] do
      if hi : i < index.size then
        if index[i] == 0 then
          index := index.set i (k.toUInt64 + 1).toNat hi
          break
      i := (i + 1) &&& (index.size - 1)
  return index

/-- `w` with these programs registered. -/
def Worker.withPrograms (w : Worker) (programs : Array ByteArray) : Worker :=
  { w with programs := programs, index := indexOf programs }

/-- Whether worker `w` has registered this version of a program. -/
def Worker.has (w : Worker) (version : ByteArray) : Bool := Id.run do
  let mut i := (Wire.u64 version 0 * (0x9E3779B97F4A7C15 : UInt64) >>> 20).toNat &&& (w.index.size - 1)
  for _ in [0:w.index.size] do
    let e := if h : i < w.index.size then w.index[i] else 0
    if e == 0 then
      return false
    if h : e - 1 < w.programs.size then
      if w.programs[e - 1] == version then
        return true
    i := (i + 1) &&& (w.index.size - 1)
  return false

/-- The programs of the upgradeable loader among a transaction's accounts whose code worker `w` lacks, at the
version the executor's machine `m` has registered: the programs, and the addresses of their code. -/
def Worker.lacks (w : Worker) (m : Sbpf.Machine) (accounts : Array Sbpf.Account) : Array ByteArray × Array ByteArray := Id.run do
  let mut programs : Array ByteArray := Array.emptyWithCapacity 2
  let mut holders : Array ByteArray := Array.emptyWithCapacity 2
  for a in accounts do
    if a.owner == Sbpf.loaderId && Sbpf.loaderKind a == 2 then
      if !(w.has (versionOf m a.key)) then
        programs := programs.push a.key
        holders := holders.push (a.data.extract 4 36)
  return (programs, holders)

/-- What of a transaction's accounts goes to worker `w`: those it names and its tables' (`declared` of them),
and the code of the programs `register` (fetched for it), which it registers again, at the versions the
executor's machine `m` has; a program account of the first two loaders it holds, and an account it holds
for the block (`holds`, for each of the declared), go by their addresses. Returns the worker as it will be,
and the message. -/
def Worker.request (w : Worker) (m : Sbpf.Machine) (tx blockhash : ByteArray) (accounts : Array Sbpf.Account) (declared : Nat)
    (register : Array ByteArray) (holds : Array Bool) : Worker × ByteArray := Id.run do
  let mut programs := w.programs
  let mut held := w.held
  let mut out : Array Sbpf.Account := Array.emptyWithCapacity accounts.size
  let mut how := ByteArray.emptyWithCapacity accounts.size
  for key in register do
    let mut others : Array ByteArray := Array.emptyWithCapacity programs.size
    for p in programs do
      if p.extract 0 32 != key then
        others := others.push p
    programs := others.push (versionOf m key)
  for hk : k in [0:accounts.size] do
    let a := accounts[k]
    -- (beyond its own: only the code of the programs to register)
    let mut leaveOut : Bool := k >= declared
    if leaveOut then
      for key in register do
        let at_ := Bank.find accounts key
        if h : at_ < accounts.size then
          if accounts[at_].data.extract 4 36 == a.key then
            leaveOut := false
    if !leaveOut then
      let byKey := a.executable && (a.owner == Bank.loaderV1 || a.owner == Bank.loaderV2)
      let mut has := false
      if byKey then
        for x in held do
          if x == a.key then
            has := true
        if !has then
          held := held.push a.key
      out := out.push a
      how := how.push (if has then 1 else if (if hh : k < holds.size then holds[k] else false) then 2 else 0)
  let w2 := if register.size != 0 then w.withPrograms programs else w
  return ({ w2 with held := held, forget := false }, txMessage w.forget tx blockhash out how register)

/-- Where the account at `key` is among `accounts`: at `hint` if it is there, as it nearly always is (an
account stays where it was unless one before it closed), else wherever it is. -/
def findNear (accounts : Array Sbpf.Account) (key : ByteArray) (hint : Nat) : Nat :=
  if h : hint < accounts.size then (if accounts[hint].key == key then hint else Bank.find accounts key)
  else Bank.find accounts key

/-- A worker's answer: whether the transaction was charged, why it failed, its fee, units, limit and loaded
bytes, and the accounts it changed. -/
def answer (r : Bank.Receipt) (before : Array Sbpf.Account) : ByteArray := Id.run do
  let mut b := Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (putBytes (ByteArray.empty.push (if r.charged then 1 else 0)) r.error.toUTF8)
    r.fee) r.units) r.limit) r.loaded
  let mut changed : Array Sbpf.Account := Array.emptyWithCapacity 8
  for hk : k in [0:before.size] do
    let a := before[k]
    -- (an account no longer among them was closed: it is absent now)
    let found := findNear r.bank.accounts a.key k
    let now := if h : found < r.bank.accounts.size then r.bank.accounts[found] else absent a.key
    if !(same a now) then
      changed := changed.push now
  b := Fast.push32 b changed.size.toUInt64
  for a in changed do
    b := putAccount b a
  return b

/-- The receipt an answer stands for, on `bank` whose accounts are those sent (the changed ones put in). -/
def receiptOf (b : ByteArray) (bank : Bank.Bank) : Bank.Receipt := Id.run do
  let (error, o1) := bytesAt b 1
  let fee := Wire.u64 b o1.toNat
  let units := Wire.u64 b (o1 + 8).toNat
  let limit := Wire.u64 b (o1 + 16).toNat
  let loaded := Wire.u64 b (o1 + 24).toNat
  let count := (Wire.u32 b (o1 + 32).toNat).toNat
  let mut o := o1 + 36
  let mut accounts := bank.accounts
  for _ in [0:count] do
    let (a, next) := accountAt b o
    o := next
    let at_ := Bank.find accounts a.key
    accounts := if h : at_ < accounts.size then accounts.set at_ a h else accounts.push a
  return ⟨String.fromUTF8! error, Wire.u8 b 0 == 1, fee, units, limit, loaded, Array.emptyWithCapacity 0, ByteArray.empty,
    { bank with accounts := accounts }, "", Array.emptyWithCapacity 0⟩

/-- `m` with no program registered (their machine code given back first). -/
def forgetPrograms (m0 : Sbpf.Machine) : Sbpf.Machine :=
  let m := m0.trim 0 0
  { Sbpf.Machine.create m.clock m.budget with
    sysvars := m.sysvars, blockhash := m.blockhash, lamportsPerSignature := m.lamportsPerSignature, stakes := m.stakes,
    features := m.features, interpret := m.interpret, heap := m.heap, cap := m.cap }

/-- The lattice hashes (2048 bytes each, `LtHash`) of `inputs` from `start` to `stop` (each an account as
`LtHash.accountInput` gives it), one after another. -/
def hashes (inputs : Array ByteArray) (start stop : Nat) : ByteArray := Id.run do
  let mut part : Array ByteArray := Array.emptyWithCapacity (stop - start)
  for hk : k in [0:inputs.size] do
    if start <= k && k < stop then
      part := part.push inputs[k]
  let mut out := ByteArray.emptyWithCapacity 65536
  for r in Blake3.rootNodes part Fast.quick do
    out := out ++ r.bytesBy 2048 Fast.quick
  return out

/-- Those `hashes` for a worker to work out (message 4). -/
def hashMessage (inputs : Array ByteArray) (start stop : Nat) : ByteArray := Id.run do
  let mut b := Fast.push32 (ByteArray.empty.push 4) (stop - start).toUInt64
  for hk : k in [0:inputs.size] do
    if start <= k && k < stop then
      b := putBytes b inputs[k]
  return b

/-- The next message of `r`, looked for `tries` times before giving up: waking a process that sleeps takes
longer than a transaction often does, and there are cores to spare. -/
def spinPop (r : Ipc.Ring) (tries : Nat) : IO (Option Ipc.Msg) := do
  for _ in [0:tries] do
    if !(← r.isEmpty) then
      return ← r.pop
  return none

/-- The `hashes` of all of `inputs`, the workers of `pool` (if any, and there are enough) each working out a
share of them, of about as many bytes. -/
def hashAll (pool : Array Worker) (inputs : Array ByteArray) : IO ByteArray := do
  let shares := if pool.size != 0 && inputs.size >= 64 then pool.size else 1
  let mut total : UInt64 := 1
  for x in inputs do
    total := total + x.size.toUInt64
  let mut bounds : Array Nat := Array.emptyWithCapacity (shares + 1)
  bounds := bounds.push 0
  let mut bytes : UInt64 := 0
  for hk : k in [0:inputs.size] do
    if bounds.size < shares && bytes * shares.toUInt64 >= total * bounds.size.toUInt64 then
      bounds := bounds.push k
    bytes := bytes + inputs[k].size.toUInt64
  while bounds.size <= shares do
    bounds := bounds.push inputs.size
  let mut sentTo : Array Bool := Array.emptyWithCapacity shares
  for hj : j in [0:shares] do
    let mut sent := false
    if hw : j < pool.size ∧ j + 1 < bounds.size then
      let message := hashMessage inputs bounds[j] bounds[j + 1]
      if shares > 1 && message.size.toUInt64 + 64 < messageMost then
        sent ← pool[j].ask.push 0 message
    sentTo := sentTo.push sent
  let mut outs := ByteArray.emptyWithCapacity 65536
  for hj : j in [0:sentTo.size] do
    let mut got : Option Ipc.Msg := none
    if hw : j < pool.size then
      if sentTo[j] then
        while got.isNone do
          got ← spinPop pool[j].hear 20000
          if got.isNone then
            got ← pool[j].hear.recv 1000
    if hb : j + 1 < bounds.size then
      outs := outs ++ (match got with | some m => m.data | none => hashes inputs bounds[j] bounds[j + 1])
  return outs

/-- Where `key` goes in a worker's accounts for the block (`slots`, open-addressed, each an index into `accounts`
plus one, or 0): its place, and the index of its account if it is there (else `Sbpf.notFound`). -/
def cachePlace (slots : Array Nat) (accounts : Array Sbpf.Account) (key : ByteArray) : Nat × Nat := Id.run do
  let mask := slots.size - 1
  let mut i := (Wire.u64 key 0 * (0x9E3779B97F4A7C15 : UInt64) >>> 20).toNat &&& mask
  for _ in [0:slots.size] do
    let e := if h : i < slots.size then slots[i] else 0
    if e == 0 then
      return (i, Sbpf.notFound)
    if h : e - 1 < accounts.size then
      if accounts[e - 1].key == key then
        return (i, e - 1)
    i := (i + 1) &&& mask
  return (i, Sbpf.notFound)

/-- `a` among them, in place of what was there at its address (the table doubling when three quarters full). -/
def cachePut (slots0 : Array Nat) (accounts0 : Array Sbpf.Account) (a : Sbpf.Account) : Array Nat × Array Sbpf.Account := Id.run do
  let mut slots := slots0
  let mut accounts := accounts0
  if 4 * accounts.size.toUInt64 >= 3 * slots.size.toUInt64 then
    slots := Array.replicate (2 * slots.size.toUInt64).toNat 0
    for hk : k in [0:accounts.size] do
      let (i, _) := cachePlace slots accounts accounts[k].key
      if h : i < slots.size then
        slots := slots.set i (k.toUInt64 + 1).toNat h
  let (i, at_) := cachePlace slots accounts a.key
  if h : at_ < accounts.size then
    accounts := accounts.set at_ a h
  else if h : i < slots.size then
    slots := slots.set i (accounts.size.toUInt64 + 1).toNat h
    accounts := accounts.push a
  return (slots, accounts)

/-- The worker transaction `deps` (what it waits for) lets go to before those are kept: the one all of them
not kept went to, none changing an address table (`writesTable`); `idle` if there is none, or none is left. -/
def follows (deps : Array Nat) (onWorker : Array Nat) (writesTable : Array Bool) : Nat := Id.run do
  let mut w := idle
  for d in deps do
    let at_ := if h : d < onWorker.size then onWorker[d] else idle
    if at_ != kept then
      if at_ >= 64 || (if h : d < writesTable.size then writesTable[d] else true) then
        return idle
      if w != idle && w != at_ then
        return idle
      w := at_
  return w

/-- Sends `m` on `r`, waiting while it is full (an answer must not be lost). -/
def send (r : Ipc.Ring) (m : ByteArray) : IO Unit := do
  while !(← r.push 0 m) do
    IO.sleep 1

/-- Which transactions may change an address table that some transaction of the block uses (each has as many
tables as `lookups` says, its first accounts; `places` as `plan` gives them). -/
def tableWriters (uses : Array (Array (ByteArray × Bool))) (places : Array (Array Nat)) (lookups : Array Nat) (size : Nat) : Array Bool := Id.run do
  let mut tables : Array Bool := Array.replicate size false
  for hi : i in [0:places.size] do
    let count := if hl : i < lookups.size then lookups[i] else 0
    for hj : j in [0:places[i].size] do
      if j < count then
        if ht : places[i][j] < tables.size then
          tables := tables.set places[i][j] true ht
  let mut out : Array Bool := Array.emptyWithCapacity uses.size
  for hi : i in [0:uses.size] do
    let mine := if h : i < places.size then places[i] else Array.emptyWithCapacity 0
    let mut writes := false
    for hj : j in [0:uses[i].size] do
      if uses[i][j].2 then
        if h : j < mine.size then
          if ht : mine[j] < tables.size then
            if tables[mine[j]] then
              writes := true
    out := out.push writes
  return out

/-- Of a transaction's accounts (`mine` their places, `accounts` as read), which are alone at their place
(`firsts`), and which of those worker `wi` holds as the last sent that may change them leaves them (`holders`);
none if they are not as planned (`aligned`). -/
def holdsOf (mine : Array Nat) (firsts : Array ByteArray) (holders : Array UInt64) (accounts : Array Sbpf.Account)
    (aligned : Bool) (wi : Nat) : Array Bool × Array Bool := Id.run do
  let bit : UInt64 := (1 : UInt64) <<< wi.toUInt64
  let mut owns : Array Bool := Array.emptyWithCapacity mine.size
  let mut holds : Array Bool := Array.emptyWithCapacity mine.size
  for hk : k in [0:mine.size] do
    let at_ := mine[k]
    let own := aligned && (if hf : at_ < firsts.size then firsts[at_] else ByteArray.empty)
      == (if ha : k < accounts.size then accounts[k].key else ByteArray.empty)
    owns := owns.push own
    holds := holds.push (own && ((if hh : at_ < holders.size then holders[at_] else 0) &&& bit) != 0)
  return (owns, holds)

/-- `holders` once a transaction went to worker `wi`: what it reads, the worker holds too; what it may change
(`uses`), the worker alone. Of accounts not as planned, no worker is known to hold any. -/
def noteHolders (holders0 : Array UInt64) (mine : Array Nat) (owns : Array Bool) (uses : Array (ByteArray × Bool))
    (aligned : Bool) (wi : Nat) : Array UInt64 := Id.run do
  if !aligned then
    return Array.replicate holders0.size 0
  let bit : UInt64 := (1 : UInt64) <<< wi.toUInt64
  let mut holders := holders0
  for hk : k in [0:mine.size] do
    let at_ := mine[k]
    if hh : at_ < holders.size then
      if (if ho : k < owns.size then owns[k] else false) then
        holders := holders.set at_ (if (if hs : k < uses.size then uses[k].2 else true) then bit else holders[at_] ||| bit) hh
  return holders

/-- How many bytes of translated machine code a worker keeps. -/
def codeBudget : Nat := 268435456

/-- A worker: takes a block's settings and transactions to run, until the executor ends. -/
def worker (ask hear : Ipc.Ring) : IO Unit := do
  let mut machine := Sbpf.Machine.create ⟨0, 0, 0, 0, 0⟩ 200000
  let mut heldKeys : Array ByteArray := Array.emptyWithCapacity 64
  let mut held : Array Sbpf.Account := Array.emptyWithCapacity 64
  -- (the accounts held for the block, `cachePlace`)
  let mut slots : Array Nat := Array.replicate 65536 0
  let mut holding : Array Sbpf.Account := Array.emptyWithCapacity 4096
  repeat
    let quick ← spinPop ask 2000000
    let got ← if quick.isSome then pure quick else ask.recv 1000
    match got with
    | none => pure ()
    | some m =>
      let b := m.data
      let kind := Wire.u8 b 0
      if kind == 1 then
        machine := (withBlock machine b).trim codeBudget (Wire.u64 b 1)
        slots := Array.replicate 65536 0
        holding := Array.emptyWithCapacity 4096
      else if kind == 4 then
        let mut inputs : Array ByteArray := Array.emptyWithCapacity 256
        let mut o : UInt64 := 5
        for _ in [0:(Wire.u32 b 1).toNat] do
          let (x, next) := bytesAt b o
          o := next
          inputs := inputs.push x
        send hear (hashes inputs 0 inputs.size)
      else if kind == 3 then
        if Wire.u8 b 1 == 1 then
          machine := forgetPrograms machine
          heldKeys := Array.emptyWithCapacity 64
          held := Array.emptyWithCapacity 64
        let (raw, o1) := bytesAt b 2
        let (blockhash, o2) := bytesAt b o1
        let count := (Wire.u32 b o2.toNat).toNat
        let mut o := o2 + 4
        let mut accounts : Array Sbpf.Account := Array.emptyWithCapacity count
        let mut missing := false
        for _ in [0:count] do
          let by_ := Wire.u8 b o.toNat
          if by_ == 1 then
            let key := b.extract (o + 1).toNat (o + 33).toNat
            o := o + 33
            for h : k in [0:heldKeys.size] do
              if heldKeys[k] == key then
                if hk : k < held.size then
                  accounts := accounts.push held[k]
          else if by_ == 2 then
            let key := b.extract (o + 1).toNat (o + 33).toNat
            o := o + 33
            let (_, at_) := cachePlace slots holding key
            if h : at_ < holding.size then
              accounts := accounts.push holding[at_]
            else
              missing := true
          else
            let (a, next) := accountAt b (o + 1)
            o := next
            accounts := accounts.push a
            if a.executable && (a.owner == Bank.loaderV1 || a.owner == Bank.loaderV2) then
              heldKeys := heldKeys.push a.key
              held := held.push a
        let registers := (Wire.u32 b o.toNat).toNat
        let mut again : Array ByteArray := Array.emptyWithCapacity registers
        for k in [0:registers] do
          again := again.push (b.extract (o + 4 + 32 * k.toUInt64).toNat (o + 36 + 32 * k.toUInt64).toNat)
        if missing then
          -- (an account it was to hold is not here: the executor is told, and nothing is run)
          send hear (ByteArray.empty.push 2)
        else
          let tx := (Tx.parseAt raw 0).1
          let bank : Bank.Bank := (⟨machine, accounts, blockhash, 5000⟩ : Bank.Bank).withPrograms again true
          let receipt := bank.process tx false
          machine := { receipt.bank.machine with clock := machine.clock }
          send hear (answer receipt accounts)
          -- (each of its accounts is held for the block as it leaves it)
          for hk : k in [0:accounts.size] do
            let a := accounts[k]
            let found := findNear receipt.bank.accounts a.key k
            let now := if h : found < receipt.bank.accounts.size then receipt.bank.accounts[found] else absent a.key
            let (s2, h2) := cachePut slots holding now
            slots := s2
            holding := h2

-- ------------------------------------------------------------------------- the order

/-- Where address word `k` is in an open-addressed table of such words (0: an empty place), or the empty
place it would go. -/
def slotOf (keys : Array UInt64) (k : UInt64) : Nat := Id.run do
  let mask := keys.size - 1
  let mut i := (k * (0x9E3779B97F4A7C15 : UInt64) >>> 20).toNat &&& mask
  for _ in [0:keys.size] do
    let e := if h : i < keys.size then keys[i] else 0
    if e == k || e == 0 then
      return i
    i := (i + 1) &&& mask
  return i

/-- For each transaction of a block, given its accounts (address, and whether it may write it), the earlier
transactions it must wait for: the last to write an account it uses, and if it writes one, those that read
it since. Accounts are told apart by the first eight bytes of their addresses (two that share them count as
one, which can only make a transaction wait for more than it must). Also the place of each account in the
table it keeps, and the address first entered at each place. -/
def plan (uses : Array (Array (ByteArray × Bool))) : Array (Array Nat) × Array (Array Nat) × Array ByteArray := Id.run do
  let mut total : UInt64 := 0
  for u in uses do
    total := total + u.size.toUInt64
  let mut cap : UInt64 := 1024
  while cap < 2 * total + 2 do
    cap := 2 * cap
  -- (flat arrays, each held here alone, so that setting a place does not copy them)
  let mut keys : Array UInt64 := Array.replicate cap.toNat 0
  let mut writer : Array UInt64 := Array.replicate cap.toNat 0
  let mut readers : Array (Array Nat) := Array.replicate cap.toNat (Array.emptyWithCapacity 0)
  let mut firsts : Array ByteArray := Array.replicate cap.toNat ByteArray.empty
  let mut out : Array (Array Nat) := Array.emptyWithCapacity uses.size
  let mut places : Array (Array Nat) := Array.emptyWithCapacity uses.size
  -- (for each transaction, the last that found it among what it waits for, one more: each is entered once)
  let mut stamp : Array UInt64 := Array.replicate uses.size 0
  for h : i in [0:uses.size] do
    let mut deps : Array Nat := Array.emptyWithCapacity 4
    let mark := i.toUInt64 + 1
    -- (what it waits for is read before it is entered: an account named twice must not make it wait for itself)
    for use in uses[i] do
      let at_ := slotOf keys (Wire.u64 use.1 0 ||| 1)
      if h : at_ < writer.size ∧ at_ < readers.size then
        let w := writer[at_]'h.1
        if use.2 then
          for d in readers[at_]'h.2 do
            if hs : d < stamp.size then
              if stamp[d] != mark then
                stamp := stamp.set d mark hs
                deps := deps.push d
        if w != 0 then
          let d := (w - 1).toNat
          if hs : d < stamp.size then
            if stamp[d] != mark then
              stamp := stamp.set d mark hs
              deps := deps.push d
    let mut mine : Array Nat := Array.emptyWithCapacity uses[i].size
    for use in uses[i] do
      let k := Wire.u64 use.1 0 ||| 1
      let at_ := slotOf keys k
      mine := mine.push at_
      if h : at_ < keys.size ∧ at_ < writer.size ∧ at_ < readers.size ∧ at_ < firsts.size then
        if keys[at_] == 0 then
          firsts := firsts.set at_ use.1 h.2.2.2
        keys := keys.set at_ k h.1
        if use.2 then
          writer := writer.set at_ (i.toUInt64 + 1) h.2.1
          readers := readers.set at_ (Array.emptyWithCapacity 0) h.2.2.1
        else
          -- (taken out before it grows, or the push would copy it: it is in `readers` too)
          let list := readers[at_]'h.2.2.1
          readers := readers.set at_ (Array.emptyWithCapacity 0) h.2.2.1
          if h2 : at_ < readers.size then
            readers := readers.set at_ (list.push i) h2
    out := out.push deps
    places := places.push mine
  return (out, places, firsts)

/-- From what each transaction waits for (`plan`): how many each waits for, whom each frees once kept, and those
free to go at once (in order). -/
def order (deps : Array (Array Nat)) : Array Nat × Array (Array Nat) × Array Nat := Id.run do
  let mut waits : Array Nat := Array.emptyWithCapacity deps.size
  let mut unlocks : Array (Array Nat) := Array.replicate deps.size (Array.emptyWithCapacity 0)
  let mut free : Array Nat := Array.emptyWithCapacity 64
  for hi : i in [0:deps.size] do
    waits := waits.push deps[i].size
    if deps[i].size == 0 then
      free := free.push i
    for d in deps[i] do
      if hd : d < unlocks.size then
        let list := unlocks[d]
        unlocks := unlocks.set d (Array.emptyWithCapacity 0) hd
        if hd2 : d < unlocks.size then
          unlocks := unlocks.set d (list.push i) hd2
  return (waits, unlocks, free)

/-- `xs` without its element at `k`. -/
def removeAt (xs : Array Nat) (k : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := Array.emptyWithCapacity xs.size
  for hi : i in [0:xs.size] do
    if i != k then
      out := out.push xs[i]
  return out

/-- `xs` (in order) with `x` put in its place. -/
def insertSorted (xs : Array Nat) (x : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := Array.emptyWithCapacity (xs.size + 1)
  let mut placed := false
  for y in xs do
    if !placed && x < y then
      out := out.push x
      placed := true
    out := out.push y
  if !placed then
    out := out.push x
  return out

/-- `chained` (for each worker, those that may follow what it has in hand) with each of `waiting` not sent yet
that may now follow on a worker (`follows`) among that worker's. -/
def offer (chained0 : Array (Array Nat)) (waiting : Array Nat) (deps : Array (Array Nat)) (onWorker : Array Nat)
    (writesTable : Array Bool) : Array (Array Nat) := Id.run do
  let mut chained := chained0
  for v in waiting do
    if (if ho : v < onWorker.size then onWorker[v] else 0) == idle then
      let f := follows (if hd : v < deps.size then deps[v] else Array.emptyWithCapacity 0) onWorker writesTable
      if hc : f < chained.size then
        chained := chained.set f (insertSorted chained[f] v) hc
  return chained

end Parallel
