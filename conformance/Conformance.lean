import Solana.Bank
import Encoding.Protobuf
import Crypto.XXHash
import Encoding.Hex
import RunProgram

/-!
# Conformance: the execution model against the fixtures Agave and Firedancer share
`build/conformance LIST FEATURES` runs every instruction fixture named in LIST (one path a line, from
github.com/firedancer-io/test-vectors, `instr/fixtures/**.fix`) through `Sbpf.execute`, the same
instruction processing that replays mainnet, and compares what it does with what the fixture says Agave
did: whether the instruction succeeded, every account it changed (lamports, owner, executable, the XXH64
of the data), and the compute units left.

A fixture names the features it runs with. This client has the rules of every feature mainnet has turned
on (FEATURES lists every feature Agave knows, one address a line; those not in `Features.ids` are the
ones on), and follows the pending ones by `Features.ids`. A fixture that turns off a feature mainnet has
on tests rules mainnet no longer runs, and one that turns on a feature Agave does not know tests rules it
does not run yet: both are counted apart from the rest, which are the fixtures that test mainnet's rules.
-/

open Protobuf

def account (b : ByteArray) : Sbpf.Account :=
  let fs := fields b
  ⟨Protobuf.bytes fs 1, Protobuf.bytes fs 6, int fs 2, Protobuf.bytes fs 9, int fs 4 != 0⟩

/-- What a fixture's effects say an account became: address, lamports, owner, executable, data hash. -/
structure Expected where
  key : ByteArray
  lamports : UInt64
  owner : ByteArray
  executable : Bool
  dataHash : UInt64

def expected (b : ByteArray) : Expected :=
  let fs := fields b
  ⟨Protobuf.bytes fs 1, int fs 2, Protobuf.bytes fs 6, int fs 4 != 0, int fs 8⟩

def pad (s : String) (n : Nat) : String := Id.run do
  let mut out := s
  for _ in [0:n - s.length] do
    out := out ++ " "
  return out

def has (xs : Array UInt64) (x : UInt64) : Bool := Id.run do
  for y in xs do
    if y == x then return true
  return false

def listed (wanted : Array Expected) (key : ByteArray) : Bool := Id.run do
  for e in wanted do
    if e.key == key then return true
  return false

def hashOf (data : ByteArray) : UInt64 := if data.size == 0 then 0 else XXHash.hash64 data

def short (k : ByteArray) : String := String.fromUTF8! ((Base58.encode k).toUTF8.extract 0 8)

/-- The sysvars as the fixture's accounts give them (those it lacks are missing, as in the harness that made
the fixtures: a program asking for one fails), and the blockhash as its RecentBlockhashes sysvar gives it. -/
def withSysvars (m : Sbpf.Machine) (accounts : Array Sbpf.Account) : Sbpf.Machine := Id.run do
  let mut missing : UInt64 := 0
  for name in #[Sbpf.clockSysvar, Sbpf.rentSysvar, Sbpf.epochScheduleSysvar, Sbpf.epochRewardsSysvar,
      Sbpf.lastRestartSlotSysvar, Sbpf.slotHashesSysvar, Sbpf.stakeHistorySysvar] do
    if Bank.find accounts name == Sbpf.notFound then
      missing := missing ||| (1 <<< Sbpf.sysvarBit name)
  let mut out := { m with sysvars := { m.sysvars with missing := missing } }
  for a in accounts do
    if a.key == Sbpf.clockSysvar && a.data.size >= 40 then
      out := { out with clock := ⟨Wire.u64 a.data 0, Wire.u64 a.data 8, Wire.u64 a.data 16, Wire.u64 a.data 24, Wire.u64 a.data 32⟩ }
    else if a.key == Sbpf.rentSysvar && a.data.size >= 17 then
      out := { out with sysvars := { out.sysvars with rent := a.data.extract 0 17 } }
    else if a.key == Sbpf.epochScheduleSysvar && a.data.size >= 33 then
      out := { out with sysvars := { out.sysvars with epochSchedule := a.data.extract 0 33 } }
    else if a.key == Sbpf.epochRewardsSysvar && a.data.size >= 81 then
      out := { out with sysvars := { out.sysvars with epochRewards := a.data.extract 0 81 } }
    else if a.key == Sbpf.slotHashesSysvar && a.data.size >= 8 then
      out := { out with sysvars := { out.sysvars with slotHashes := a.data.extract 0 (8 + 40 * min (Wire.u64 a.data 0).toNat (a.data.size / 40)) } }
    else if a.key == Sbpf.stakeHistorySysvar && a.data.size >= 8 then
      out := { out with sysvars := { out.sysvars with stakeHistory := a.data.extract 0 (8 + 32 * min (Wire.u64 a.data 0).toNat (a.data.size / 32)) } }
    else if a.key == Sbpf.recentBlockhashesSysvar && a.data.size >= 48 && Wire.u64 a.data 0 != 0 then
      -- (the fixtures' harness takes its blockhash, the one a nonce advances to, and its fee rate from the
      -- sysvar's last entry)
      let last := 8 + 40 * (min (Wire.u64 a.data 0).toNat ((a.data.size - 8) / 40) - 1)
      out := { out with blockhash := a.data.extract last (last + 32), lamportsPerSignature := Wire.u64 a.data (last + 32) }
    else if a.key == Sbpf.lastRestartSlotSysvar && a.data.size >= 8 then
      out := { out with sysvars := { out.sysvars with lastRestartSlot := Wire.u64 a.data 0 } }
  return out

/-- Features mainnet has on that the fixtures (generated without them) leave off, and that cannot change what a
single instruction does: they are about slots, blocks, consensus, the transaction around the instruction,
or what a failed instruction costs (not compared here); rent is read from the fixture's own Rent sysvar.
Two others the fixtures also leave off do change instructions, but only those of one program each: the vote
program's custom commission collector and loader v3's floor on program data size (`rules`). -/
def blockLevel : Array UInt64 := Id.run do
  let mut out : Array UInt64 := Array.emptyWithCapacity 16
  for s in #["LTDSzjZKFJMKHYpNycG1FrWwGGTaFFwqEFjB5GGLNVD",  -- fee-only semantics (transactions)
      "iBRLjhJnkmDZgNoZRDMW11d8ZV7HvsL3vAyRjZB5npW", "iBRLMc81UjRa8fn8A6eE8bJTnRbgQoPTynM51akENCV",
      "iBRLL3k18HST852F1Mf3Lv83waTNQmmqvKDxvYGwQFL", "iBRL5RuWhw4yqaAZu96RUULHckHTZAoe2b77qaV38JZ",  -- slot times
      "A1pengvuM6JEcyNuTnMqepBKhwHE3N6PmUrdATGawhJS",  -- Alpenglow (consensus)
      "61BtM7BkDEE8Yq5fskEVAQT9mYA8qCejJWoLe5apqg81", "4a6f7o7iTcA8hRDCrPLkSatnt5Ykxiu36wo5p1Tt12wC",  -- rent rate (the sysvar's)
      "txv1aq4pp281K9um3tnPgkfX8UqtFT6wcVW3hNezGLL",  -- version-1 transactions
      "s51VGwCAgebo2745DSUris72RavoLkXGUmVJosESCXr", "4EBQBjw1kqF1dqUBb6fc5Ji4tCEQgNf9ESGGX3smwXwh",
      "BM11F4hqrpinQs28sEZfzQ2fYddivYs4NEAHF6QMjkJF",  -- the stake program's upgrade (at an epoch boundary)
      "B7H2caeia4ZFcpE3QcgMqbiWiBtWrdBRBSJ1DY6Ktxbq",  -- what a failed program costs
      "BY4JhHLahVzS9ynfDz4exzGPbVXhFmJvEyMWsXbDBqME",  -- the balance check after a transaction
      "P1BCUMpAC7V2GRBRiJCNUgpMyWZhoqt3LKo712ePqsz"] do  -- block limits
    out := out.push (Wire.u64 (Base58.decode s) 0)
  return out

def commissionCollector : UInt64 := Wire.u64 (Base58.decode "3HcSrCTGXTUnrTueHi4DAwNuMxZSsm5xui2Ax3mgxHqf") 0
def programDataFloor : UInt64 := Wire.u64 (Base58.decode "8whkDenELnfwYLirBc4Wb4H2Z1z5K7tiykpdxJS7cWg1") 0

/-- Which rules a fixture's features ask for: 0 mainnet's, 1 older ones (a feature mainnet has on is off),
2 newer ones (a feature Agave does not know is on); and the bits of `Features.ids` it turns on. -/
def rules (features : Array UInt64) (onMainnet known : Array UInt64) (program : ByteArray) : Nat × UInt64 := Id.run do
  let mut bits : UInt64 := 0
  for hi : i in [0:Features.ids.size] do
    let id := Wire.u64 (Base58.decode (Features.ids[i]'hi.upper)) 0
    if has features id && i < 64 then
      bits := bits ||| (1 <<< i.toUInt64)
  for f in onMainnet do
    if !(has features f) && !(has blockLevel f) && !(f == commissionCollector && program != Sbpf.voteProgram)
        && !(f == programDataFloor && program != Sbpf.loaderId) then
      return (1, bits)
  for f in features do
    if !(has known f) then
      return (2, bits)
  return (0, bits)

/-- Runs one fixture. Returns which rules it tests, and "" if the model did as Agave did, else how it differed. -/
def check (file : ByteArray) (onMainnet known : Array UInt64) : Nat × String := Id.run do
  let top := fields file
  let input := fields (Protobuf.bytes top 2)
  let output := fields (Protobuf.bytes top 3)
  let programId := Protobuf.bytes input 1
  let mut accounts : Array Sbpf.Account := Array.emptyWithCapacity 16
  for b in all input 3 do
    accounts := accounts.push (account b)
  let data := Protobuf.bytes input 5
  let cuAvail := int input 6
  let features := fixed64s (fields (Protobuf.bytes input 10)) 1
  let (kind, bits) := rules features onMainnet known programId
  let mut metas : Array Sbpf.Meta := Array.emptyWithCapacity 8
  for m in all input 4 do
    let fs := fields m
    let index := (int fs 1).toNat
    -- (as in a transaction, the program being invoked is not writable: `Bank.process`)
    let key := if h : index < accounts.size then accounts[index].key else ByteArray.empty
    metas := metas.push ⟨index, int fs 3 != 0, int fs 2 != 0 && key != programId⟩
  -- the bank holds the accounts, so that the programs among them are registered as replay registers them
  let mut bank := Bank.create ⟨0, 0, 0, 0, 0⟩
  for a in accounts do
    bank := bank.set a
  let mut keys : Array ByteArray := Array.emptyWithCapacity accounts.size
  for a in accounts do
    keys := keys.push a.key
  bank := bank.withPrograms keys true
  let withheld := if has features commissionCollector then 0 else Features.bit Features.withheldCollector
  let machine := { withSysvars bank.machine accounts with budget := cuAvail, features := bits, withheld := withheld }
  let st0 : Sbpf.State := ⟨accounts, 0, Array.emptyWithCapacity 8, ByteArray.empty, Sbpf.finished, 0, "", Array.emptyWithCapacity 8, ByteArray.empty⟩
  -- (the precompiles, as `Bank.process` runs them: on the instruction's data alone here, it being the only one)
  let precompile := if programId == Bank.ed25519Program then some (Bank.verifyEd25519 #[data] 0)
    else if programId == Bank.secp256k1Program then some (Bank.verifySecp256k1 #[data] 0)
    else if programId == Bank.secp256r1Program then some (Bank.verifySecp256r1 #[data] 0)
    else none
  let st : Sbpf.State := match precompile with
    | some result => if result == 0 then st0 else { st0 with status := 1, detail := s!"custom error {result - 1}" }
    | none => Sbpf.execute machine st0 programId metas data 1
  let succeeded := st.status == Sbpf.finished
  let agaveSucceeded := int output 1 == 0
  if succeeded != agaveSucceeded then
    return (kind, if agaveSucceeded then s!"failed ({st.detail}) where Agave succeeded"
      else s!"succeeded where Agave failed (result {int output 1}, custom {int output 2})")
  if !succeeded then
    return (kind, "")
  -- what it changed
  let left := cuAvail - st.units
  if left != int output 4 then
    return (kind, s!"{left} units left where Agave had {int output 4}")
  let mut wanted : Array Expected := Array.emptyWithCapacity 8
  for b in all output 3 do
    wanted := wanted.push (expected b)
  for e in wanted do
    let at_ := Bank.find st.accounts e.key
    if h : at_ < st.accounts.size then
      let a := st.accounts[at_]
      if a.lamports != e.lamports || a.owner != e.owner || a.executable != e.executable || hashOf a.data != e.dataHash then
        return (kind, s!"account {short e.key}: {a.lamports} lamports, owner {short a.owner}, {a.data.size} bytes, where Agave had {e.lamports}, owner {short e.owner}")
    else
      return (kind, s!"account {short e.key} is not among the instruction's")
  for hk : k in [0:min accounts.size st.accounts.size] do
    have : k < min accounts.size st.accounts.size := hk.upper
    let was := accounts[k]'(by omega)
    let now := st.accounts[k]'(by omega)
    if (now.lamports != was.lamports || now.data != was.data || now.owner != was.owner || now.executable != was.executable)
        && !(listed wanted now.key) then
      return (kind, s!"account {short now.key} changed, which Agave left alone")
  return (kind, "")

def lines (b : ByteArray) : Array String := Id.run do
  let mut out : Array String := Array.emptyWithCapacity 1024
  for l in RunProgram.split (String.fromUTF8! b) 10 do
    if l != "" then out := out.push l
  return out

def prefixes (ids : Array String) : Array UInt64 := Id.run do
  let mut out : Array UInt64 := Array.emptyWithCapacity ids.size
  for s in ids do
    out := out.push (Wire.u64 (Base58.decode s) 0)
  return out

/-- Entry `i` of `xs`, or 0 past the end. -/
def at0 (xs : Array UInt64) (i : Nat) : UInt64 := if h : i < xs.size then xs[i] else 0

/-- Entry `i` of `xs`, or "" past the end. -/
def part (xs : Array String) (i : Nat) : String := if h : i < xs.size then xs[i] else ""

def row (label : String) (c : Array UInt64) : String :=
  s!"{pad label 20} {at0 c 0} / {at0 c 1}    {at0 c 2} / {at0 c 3}    {at0 c 4} / {at0 c 5}"

def main : IO Unit := do
  let mut argv : Array String := Array.emptyWithCapacity 4
  for i in [0:(← Sys.argc)] do
    argv := argv.push (← Sys.arg i)
  if argv.size < 3 then
    IO.println "usage: conformance LIST FEATURES   (LIST: fixture paths, one a line; FEATURES: every feature Agave knows)"
    return
  let files := lines (← Sys.readFile (part argv 1) 0x10000000)
  let known := prefixes (lines (← Sys.readFile (part argv 2) 0x1000000))
  let pending := prefixes Features.ids
  let mut onMainnet : Array UInt64 := Array.emptyWithCapacity known.size
  for f in known do
    if !(has pending f) then onMainnet := onMainnet.push f
  -- counts by folder and rules, six to a folder: mainnet's agree, differ, older agree, differ, newer agree, differ
  let mut folders : Array String := Array.emptyWithCapacity 16
  let mut counts : Array UInt64 := Array.emptyWithCapacity 96
  let mut shown := 0
  for path in files do
    let parts := RunProgram.split path 47
    let folder := part parts (parts.size - 2)
    let (kind, why) := check (← Sys.readFile path 0x8000000) onMainnet known
    let mut at_ := folders.size
    for hf : i in [0:folders.size] do
      if folders[i]'hf.upper == folder then at_ := i
    if at_ == folders.size then
      folders := folders.push folder
      for _ in [0:6] do
        counts := counts.push 0
    let slot := (6 * at_.toUInt64 + 2 * kind.toUInt64 + (if why == "" then 0 else 1)).toNat
    if h : slot < counts.size then
      counts := counts.set slot (counts[slot] + 1) h
    if why != "" && shown < 2000 then
      IO.println s!"DIFFERS{if kind == 0 then "" else if kind == 1 then " (older rules)" else " (newer rules)"} {folder}/{part parts (parts.size - 1)}: {why}"
      shown := shown + 1
  IO.println ""
  IO.println "folder               mainnet's rules: agree / differ    older rules: agree / differ    newer rules: agree / differ"
  let mut total : Array UInt64 := Array.replicate 6 0
  for hf : i in [0:folders.size] do
    let mut c : Array UInt64 := Array.emptyWithCapacity 6
    for j in [0:6] do
      c := c.push (at0 counts (6 * i.toUInt64 + j.toUInt64).toNat)
    IO.println (row (folders[i]'hf.upper) c)
    let mut next : Array UInt64 := Array.emptyWithCapacity 6
    for j in [0:6] do
      next := next.push (at0 total j + at0 c j)
    total := next
  IO.println (row "all" total)
