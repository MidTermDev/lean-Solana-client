import Solana.Leader

/-! How a block received is held to Agave's cost limits (`Leader`, used by the executor before it votes):
what a transaction allocates, as Agave's cost model counts it; which accounts it locks for writing; and when
a block's transactions no longer fit. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8
def u64le (v : UInt64) : ByteArray := Wire.putU64 (ByteArray.emptyWithCapacity 8) v
def u32le (v : UInt64) : ByteArray := Wire.putU32 (ByteArray.emptyWithCapacity 4) v
def ws (k : ByteArray) : Tx.Key := ⟨k, true, true⟩
def w (k : ByteArray) : Tx.Key := ⟨k, false, true⟩
def r (k : ByteArray) : Tx.Key := ⟨k, false, false⟩

def payer : ByteArray := Ed25519.publicKey (key "payer")

def tx (instructions : Array Tx.Instruction) : Tx.Transaction :=
  Tx.parse (Tx.sign (Tx.compile payer instructions (key "blockhash")) #[key "payer"]).serialize

def create (space : UInt64) : Tx.Instruction :=
  ⟨Sbpf.systemProgram, #[ws payer, ws (key s!"new {space}")], u32le 0 ++ u64le 1 ++ u64le space ++ key "owner"⟩

def allocate (space : UInt64) : Tx.Instruction := ⟨Sbpf.systemProgram, #[ws (key s!"a {space}")], u32le 8 ++ u64le space⟩

def main : IO Unit := do
  IO.println s!"one account of 1,000 bytes: {Leader.allocatedExact (tx #[create 1000])}"
  IO.println s!"two, 1,000 and 5,000 bytes: {Leader.allocatedExact (tx #[create 1000, allocate 5000])}"
  IO.println s!"more than 10 MiB in one: {Leader.allocatedExact (tx #[create 1000, allocate 10485761])}"
  IO.println s!"three of 10 MiB (at most 20 MiB counted): {Leader.allocatedExact (tx #[allocate 10485760, allocate 10485759, allocate 10485758])}"
  let short : Tx.Instruction := ⟨Sbpf.systemProgram, #[ws payer], u32le 8 ++ ByteArray.empty.push 1⟩
  IO.println s!"one that does not decode, beside one of 1,000: {Leader.allocatedExact (tx #[create 1000, short])}"
  -- writable accounts: the payer and the new account; not the system program (invoked, and reserved)
  let t := tx #[create 1000]
  IO.println s!"accounts locked for writing: {(Leader.writableLocked t t.message.keys).size} of {t.message.keys.size} keys"
  -- a block's limits: 50 million units in all, 20 million on any account written, 50 MB allocated
  let mut c := Leader.Costs.empty
  let a := #[Wire.u64 (key "pool") 0]
  let mut fitted := 0
  for _ in [0:30] do
    if c.fits 1000000 0 a then
      c := c.add 1000000 0 a
      fitted := fitted + 1
  IO.println s!"one account written by transactions of 1,000,000 units: {fitted} fit"
  let mut d := Leader.Costs.empty
  let mut spread := 0
  for i in [0:60] do
    let b := #[Wire.u64 (key s!"account {i}") 0]
    if d.fits 1000000 0 b then
      d := d.add 1000000 0 b
      spread := spread + 1
  IO.println s!"each a different account: {spread} fit"
  let mut e := Leader.Costs.empty
  let mut allocations := 0
  for i in [0:10] do
    if e.fits 1000 10485760 #[i.toUInt64] then
      e := e.add 1000 10485760 #[i.toUInt64]
      allocations := allocations + 1
  IO.println s!"transactions allocating 10 MiB each: {allocations} fit"
