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

A worker keeps the programs it has registered, as the executor would. A program's code (its program data
account) goes to a worker once for each version of it (the slot it was deployed at, and its size), and
a program of the first two loaders (whose account is its code, and never changes) once at all. When a
transaction kept changes a program, the executor registers it again, and each worker is sent it again.

At the end of a block the workers also hash the accounts it changed, each a share of them, for the
lattice hash (`hashes`).
-/

namespace Parallel

/-- A worker as the executor sees it: where its requests go and its answers come from, the programs it
has registered (address, then from when each is callable and the size of its code), the program accounts
of the first two loaders it holds, the transaction it is running (or `idle`), and whether it is to forget
its programs before the next (a program changed since it was last sent one). -/
structure Worker where
  ask : Ipc.Ring
  hear : Ipc.Ring
  programs : Array ByteArray
  held : Array ByteArray
  running : Nat
  forget : Bool
  deriving Inhabited

def idle : Nat := 0xFFFFFFFF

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
the blockhash it is checked against, its accounts (an account of the first two loaders' programs that the
worker holds by its address alone), and the programs to register again from their code among them. -/
def txMessage (forget : Bool) (tx blockhash : ByteArray) (accounts : Array Sbpf.Account) (byAddress : Array Bool) (register : Array ByteArray) : ByteArray := Id.run do
  let mut b := putBytes (putBytes ((ByteArray.empty.push 3).push (if forget then 1 else 0)) tx) blockhash
  b := Fast.push32 b accounts.size.toUInt64
  for h : k in [0:accounts.size] do
    let a := accounts[k]
    if (if hb : k < byAddress.size then byAddress[k] else false) then
      b := (b.push 1) ++ a.key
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

/-- The programs of the upgradeable loader among a transaction's accounts whose code worker `w` lacks, at the
version the executor's machine `m` has registered: the programs, and the addresses of their code. -/
def Worker.lacks (w : Worker) (m : Sbpf.Machine) (accounts : Array Sbpf.Account) : Array ByteArray × Array ByteArray := Id.run do
  let mut programs : Array ByteArray := Array.emptyWithCapacity 2
  let mut holders : Array ByteArray := Array.emptyWithCapacity 2
  for a in accounts do
    if a.owner == Sbpf.loaderId && Sbpf.loaderKind a == 2 then
      let version := versionOf m a.key
      let mut has := false
      for p in w.programs do
        if p == version then
          has := true
      if !has then
        programs := programs.push a.key
        holders := holders.push (a.data.extract 4 36)
  return (programs, holders)

/-- What of a transaction's accounts goes to worker `w`: those it names and its tables' (`declared` of them),
and the code of the programs `register` (fetched for it), which it registers again, at the versions the
executor's machine `m` has; a program account of the first two loaders it holds goes by its address.
Returns the worker as it will be, and the message. -/
def Worker.request (w : Worker) (m : Sbpf.Machine) (tx blockhash : ByteArray) (accounts : Array Sbpf.Account) (declared : Nat)
    (register : Array ByteArray) : Worker × ByteArray := Id.run do
  let mut programs := w.programs
  let mut held := w.held
  let mut out : Array Sbpf.Account := Array.emptyWithCapacity accounts.size
  let mut byAddress : Array Bool := Array.emptyWithCapacity accounts.size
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
      byAddress := byAddress.push has
  return ({ w with programs := programs, held := held, forget := false }, txMessage w.forget tx blockhash out byAddress register)

/-- A worker's answer: whether the transaction was charged, why it failed, its fee, units, limit and loaded
bytes, and the accounts it changed. -/
def answer (r : Bank.Receipt) (before : Array Sbpf.Account) : ByteArray := Id.run do
  let mut b := Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (putBytes (ByteArray.empty.push (if r.charged then 1 else 0)) r.error.toUTF8)
    r.fee) r.units) r.limit) r.loaded
  let mut changed : Array Sbpf.Account := Array.emptyWithCapacity 8
  for a in before do
    -- (an account no longer among them was closed: it is absent now)
    let found := Bank.find r.bank.accounts a.key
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

/-- How many bytes of translated machine code a worker keeps. -/
def codeBudget : Nat := 268435456

/-- A worker: takes a block's settings and transactions to run, until the executor ends. -/
def worker (ask hear : Ipc.Ring) : IO Unit := do
  let mut machine := Sbpf.Machine.create ⟨0, 0, 0, 0, 0⟩ 200000
  let mut heldKeys : Array ByteArray := Array.emptyWithCapacity 64
  let mut held : Array Sbpf.Account := Array.emptyWithCapacity 64
  repeat
    let quick ← spinPop ask 20000
    let got ← if quick.isSome then pure quick else ask.recv 1000
    match got with
    | none => pure ()
    | some m =>
      let b := m.data
      let kind := Wire.u8 b 0
      if kind == 1 then
        machine := (withBlock machine b).trim codeBudget (Wire.u64 b 1)
      else if kind == 4 then
        let mut inputs : Array ByteArray := Array.emptyWithCapacity 256
        let mut o : UInt64 := 5
        for _ in [0:(Wire.u32 b 1).toNat] do
          let (x, next) := bytesAt b o
          o := next
          inputs := inputs.push x
        let _ ← hear.push 0 (hashes inputs 0 inputs.size)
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
        for _ in [0:count] do
          if Wire.u8 b o.toNat == 1 then
            let key := b.extract (o + 1).toNat (o + 33).toNat
            o := o + 33
            for h : k in [0:heldKeys.size] do
              if heldKeys[k] == key then
                if hk : k < held.size then
                  accounts := accounts.push held[k]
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
        let tx := (Tx.parseAt raw 0).1
        let bank : Bank.Bank := (⟨machine, accounts, blockhash, 5000⟩ : Bank.Bank).withPrograms again true
        let receipt := bank.process tx false
        machine := { receipt.bank.machine with clock := machine.clock }
        let _ ← hear.push 0 (answer receipt accounts)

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
one, which can only make a transaction wait for more than it must). -/
def plan (uses : Array (Array (ByteArray × Bool))) : Array (Array Nat) := Id.run do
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
  let mut out : Array (Array Nat) := Array.emptyWithCapacity uses.size
  for h : i in [0:uses.size] do
    let mut deps : Array Nat := Array.emptyWithCapacity 4
    -- (what it waits for is read before it is entered: an account named twice must not make it wait for itself)
    for use in uses[i] do
      let at_ := slotOf keys (Wire.u64 use.1 0 ||| 1)
      if h : at_ < writer.size ∧ at_ < readers.size then
        let w := writer[at_]'h.1
        let mut from_ : Array Nat := if use.2 then readers[at_]'h.2 else Array.emptyWithCapacity 0
        if w != 0 then
          from_ := from_.push (w - 1).toNat
        for d in from_ do
          let mut known := false
          for e in deps do
            if e == d then
              known := true
          if !known then
            deps := deps.push d
    for use in uses[i] do
      let k := Wire.u64 use.1 0 ||| 1
      let at_ := slotOf keys k
      if h : at_ < keys.size ∧ at_ < writer.size ∧ at_ < readers.size then
        keys := keys.set at_ k h.1
        if use.2 then
          writer := writer.set at_ (i.toUInt64 + 1) h.2.1
          readers := readers.set at_ (Array.emptyWithCapacity 0) h.2.2
        else
          readers := readers.set at_ ((readers[at_]'h.2.2).push i) h.2.2
    out := out.push deps
  return out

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

end Parallel
