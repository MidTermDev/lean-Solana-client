import Solana.Bank

/-!
# What a leader may put in its block

Replay trusts that a block is valid; a leader must make it so. Every rule here is one that, broken by a
single transaction, makes Agave's validators reject the whole block (Agave v4.4.1, under Alpenglow):

* each transaction alone (`admissible`): its size, an encoding with nothing non-canonical or left over,
  the counts of signatures, keys, instructions and their accounts, and every signature valid;
* against the chain, as it is executed (in `RunReplay.step`): a recent blockhash or a durable nonce, not
  processed before on the chain (`key`, kept for the last 151 blocks), and a fee it can pay (only
  transactions `Bank.process` charges go in);
* the block's limits (`Costs`): 50,000,000 units in all, 20,000,000 on any account written, 50,000,000
  bytes of accounts created; a transaction goes in only if its cost as estimated before it runs fits
  (`cost`, from its limits; never under Agave's), and then counts its actual cost;
* which go first is the leader's choice: the most fee for the block they take (`priority`), as Agave's.
-/

namespace Leader

def blockUnits : UInt64 := 50000000
def accountUnits : UInt64 := 20000000
def allocatedMost : UInt64 := 50000000
/-- the bytes of entries in one block (Agave's own budget, which keeps it well within its shreds) -/
def entryBytesMost : UInt64 := 10485760

/-- A transaction that may go in a block as far as its own bytes say: the size its kind allows, encoded
exactly as it would be written back (no long forms of a length, nothing after it), 1 to 12 signatures,
one per signer and all valid, the header consistent, at most 64 instructions of at most 255 accounts
each, each run by a program among its own keys (not the payer), every account index in range, and at
most 64 accounts in all, a table it borrows from giving at least one. -/
def admissible (b : ByteArray) : Bool := Id.run do
  let (tx, used) := Tx.parseAt b 0
  let m := tx.message
  if tx.error != "" || used != b.size || b.size > (if m.v1 then 4096 else 1232) || tx.serialize != b
      || (!m.v1 && m.serialize != tx.signed) then
    return false
  if m.signers == 0 || m.signers > 12 || m.readonlySigned >= m.signers || m.keys.size < m.signers
      || m.readonlyUnsigned > m.keys.size - m.signers || m.instructions.size > 64 then
    return false
  let mut total : UInt64 := m.keys.size.toUInt64
  for l in m.lookups do
    if l.writable.size == 0 && l.readonly.size == 0 then
      return false
    total := total + l.writable.size.toUInt64 + l.readonly.size.toUInt64
  if total > 64 then
    return false
  for ix in m.instructions do
    if ix.program == 0 || ix.program >= m.keys.size || ix.accounts.size > 255 then
      return false
    for a in ix.accounts do
      if a.toUInt64 >= total then
        return false
  for hi : i in [0:m.keys.size] do
    for hj : j in [i + 1:m.keys.size] do
      if m.keys[i] == m.keys[j] then
        return false
  return tx.verify

/-- What the status cache knows a transaction by: its message (8 bytes of its hash; two messages that
share them only cost the second its place). -/
def key (tx : Tx.Transaction) : UInt64 := Wire.u64 (Sha256.hash tx.signed) 0 ||| 1

/-- Bytes of accounts the system program's instructions in `tx` ask to create, as Agave's cost model
counts them (or more), at most 20 MiB. -/
def allocated (tx : Tx.Transaction) : UInt64 := Id.run do
  let m := tx.message
  let mut sum : UInt64 := 0
  for ix in m.instructions do
    let program := if h : ix.program < m.keys.size then m.keys[ix.program] else ByteArray.empty
    if program == Sbpf.systemProgram then
      let tag := Wire.u32 ix.data 0
      let seed := if ix.data.size >= 44 then Wire.u64 ix.data 36 else 0
      let space := if tag == 0 || tag == 13 then Wire.u64 ix.data 12
        else if tag == 8 then Wire.u64 ix.data 4
        else if tag == 3 then (if seed < 1232 then Wire.u64 ix.data (52 + seed.toNat) else 10485760)
        else if tag == 9 then (if seed < 1232 then Wire.u64 ix.data (44 + seed.toNat) else 10485760)
        else 0
      sum := sum + min space 10485760
  return min sum 20971520

/-- A transaction's cost, running `units` and loading `loaded` bytes of accounts: its signatures (the
precompiles' too), the accounts it would write, its instructions' data, its units, and those bytes (a
page of 32 KiB at least). Estimated before it runs with its unit limit and `loadedLimit`; actual after. -/
def cost (tx : Tx.Transaction) (units loaded : UInt64) : UInt64 := Id.run do
  let m := tx.message
  let mut signatures : UInt64 := 720 * m.signers.toUInt64
  let mut data : UInt64 := 0
  for ix in m.instructions do
    let program := if h : ix.program < m.keys.size then m.keys[ix.program] else ByteArray.empty
    let count := Wire.u8 ix.data 0
    if program == Bank.ed25519Program then
      signatures := signatures + 2400 * count
    else if program == Bank.secp256k1Program then
      signatures := signatures + 6690 * count
    else if program == Bank.secp256r1Program then
      signatures := signatures + 4800 * count
    data := data + ix.data.size.toUInt64
  let mut writes := (m.keys.size - m.readonlySigned - m.readonlyUnsigned).toUInt64
  for l in m.lookups do
    writes := writes + l.writable.size.toUInt64
  return signatures + 300 * writes + (min data 65535) / 4 + units + max 8 ((loaded + 32767) / 32768 * 8)

/-- What a leader gains from a transaction for each unit of the block it takes, as Agave's scheduler ranks
them: the fee it keeps (the priority fee, and half the fee per signature; the other half is burned), in
millionths of a lamport per unit of the transaction's cost as estimated before it runs. -/
def priority (tx : Tx.Transaction) : UInt64 :=
  let b := Bank.budget tx.message tx.message.keys
  if b.error != "" then 0
  else min (b.priority + 2500 * b.signatures) 0xFFFFFFFFFF * 1000000 / (cost tx b.limit b.loadedLimit + 1)

/-- The positions of `keys` from the highest key to the lowest, equal ones in the order given (a merge sort,
bottom up). -/
def order (keys : Array UInt64) : Array Nat := Id.run do
  let n := keys.size.toUInt64
  let mut a : Array Nat := Array.emptyWithCapacity keys.size
  for i in [0:keys.size] do
    a := a.push i
  let mut width : UInt64 := 1
  while width < n do
    let mut b : Array Nat := Array.emptyWithCapacity keys.size
    let mut lo : UInt64 := 0
    while lo < n do
      let mid := min (lo + width) n
      let hi := min (lo + 2 * width) n
      let mut i := lo
      let mut j := mid
      while i < mid || j < hi do
        let x := if h : i.toNat < a.size then a[i.toNat] else 0
        let y := if h : j.toNat < a.size then a[j.toNat] else 0
        let kx := if h : x < keys.size then keys[x] else 0
        let ky := if h : y < keys.size then keys[y] else 0
        if j >= hi || (i < mid && kx >= ky) then
          b := b.push x
          i := i + 1
        else
          b := b.push y
          j := j + 1
      lo := hi
    a := b
    width := 2 * width
  return a

/-- The costs of a block so far: in all, of the accounts created, and on each account written (the
first eight bytes of its key, which can only make an account's count higher than it is). -/
structure Costs where
  total : UInt64
  allocated : UInt64
  accounts : Array UInt64
  units : Array UInt64
  deriving Inhabited

def Costs.empty : Costs := ⟨0, 0, Array.emptyWithCapacity 1024, Array.emptyWithCapacity 1024⟩

/-- The accounts `tx` may write, as the first eight bytes of their keys: as its header says, before
reserved accounts are made read-only (so possibly more than Agave counts). `keys` are its keys with
those borrowed from tables after them, the writable ones first. -/
def writable (tx : Tx.Transaction) (keys : Array ByteArray) : Array UInt64 := Id.run do
  let m := tx.message
  let mut borrowed : UInt64 := 0
  for l in m.lookups do
    borrowed := borrowed + l.writable.size.toUInt64
  let mut out : Array UInt64 := Array.emptyWithCapacity 16
  for hk : k in [0:keys.size] do
    if (k < m.signers - m.readonlySigned) || (k >= m.signers && k < m.keys.size - m.readonlyUnsigned)
        || (k >= m.keys.size && (k - m.keys.size).toUInt64 < borrowed) then
      out := out.push (Wire.u64 keys[k] 0)
  return out

/-- The accounts `tx` locks for writing, as Agave's cost tracker charges them: `writable`, less the reserved
accounts and (unless the upgradeable loader is among its keys) the programs it invokes, as `Bank.process`
makes them read-only. -/
def writableLocked (tx : Tx.Transaction) (keys : Array ByteArray) : Array UInt64 := Id.run do
  let m := tx.message
  let mut borrowed : UInt64 := 0
  for l in m.lookups do
    borrowed := borrowed + l.writable.size.toUInt64
  let mut loaderPresent := false
  for key in keys do
    if key == Sbpf.loaderId then loaderPresent := true
  let mut out : Array UInt64 := Array.emptyWithCapacity 16
  for hk : k in [0:keys.size] do
    let key := keys[k]
    let mut invoked := false
    if !loaderPresent then
      for ix in m.instructions do
        if ix.program == k then invoked := true
    if ((k < m.signers - m.readonlySigned) || (k >= m.signers && k < m.keys.size - m.readonlyUnsigned)
        || (k >= m.keys.size && (k - m.keys.size).toUInt64 < borrowed)) && !invoked && !(Bank.reserved key) then
      out := out.push (Wire.u64 key 0)
  return out

/-- Bytes of accounts the system program's instructions in `tx` ask to create, exactly as Agave's cost model
counts them: each such instruction's space, at most 20 MiB in all; nothing at all if one of them does not
decode (too short for its kind, an unknown kind) or asks for more than 10 MiB. -/
def allocatedExact (tx : Tx.Transaction) : UInt64 := Id.run do
  let m := tx.message
  let mut sum : UInt64 := 0
  for ix in m.instructions do
    let program := if h : ix.program < m.keys.size then m.keys[ix.program] else ByteArray.empty
    if program == Sbpf.systemProgram then
      let d := ix.data
      let size := d.size.toUInt64
      let tag := Wire.u32 d 0
      let seed := Wire.u64 d 36
      -- the bytes each kind needs (with a seed, the seed's own), and where its space is (0: it has none)
      let (need, at_) : UInt64 × UInt64 :=
        if size < 4 then (4, 0)
        else if tag == 0 || tag == 13 then (52, 12)
        else if tag == 1 || tag == 6 || tag == 7 then (36, 0)
        else if tag == 2 || tag == 5 then (12, 0)
        else if tag == 4 || tag == 12 then (4, 0)
        else if tag == 8 then (12, 4)
        else if tag == 3 then (if seed > 1232 then 0xFFFFFFFFFFFFFFFF else 92 + seed, 52 + seed)
        else if tag == 9 then (if seed > 1232 then 0xFFFFFFFFFFFFFFFF else 84 + seed, 44 + seed)
        else if tag == 10 then (if seed > 1232 then 0xFFFFFFFFFFFFFFFF else 76 + seed, 0)
        else if tag == 11 then (if Wire.u64 d 12 > 1232 then 0xFFFFFFFFFFFFFFFF else 52 + Wire.u64 d 12, 0)
        else (0xFFFFFFFFFFFFFFFF, 0)
      if need > size then
        return 0
      if at_ != 0 then
        let space := Wire.u64 d at_.toNat
        if space > 10485760 then
          return 0
        sum := sum + space
  return min sum 20971520

/-- Whether `cost` more, `allocated` more and `cost` on each of `accounts` fit in the block's limits. -/
def Costs.fits (c : Costs) (cost allocated : UInt64) (accounts : Array UInt64) : Bool := Id.run do
  if c.total + cost > blockUnits || cost > accountUnits || c.allocated + allocated > allocatedMost then
    return false
  for a in accounts do
    for hk : k in [0:c.accounts.size] do
      if c.accounts[k] == a && (if h : k < c.units.size then c.units[k] else 0) + cost > accountUnits then
        return false
  return true

/-- The costs with `cost`, `allocated` and `cost` on each of `accounts` added. -/
def Costs.add (c0 : Costs) (cost allocated : UInt64) (accounts : Array UInt64) : Costs := Id.run do
  let mut c := { c0 with total := c0.total + cost, allocated := c0.allocated + allocated }
  for a in accounts do
    let mut found := false
    for k in [0:c.accounts.size] do
      if (if h : k < c.accounts.size then c.accounts[k] else 0) == a then
        if h : k < c.units.size then
          c := { c with units := c.units.set k (c.units[k] + cost) h }
          found := true
    if !found then
      c := { c with accounts := c.accounts.push a, units := c.units.push cost }
  return c

end Leader
