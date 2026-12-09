import Solana.SbpfBase
import Solana.Features
import Solana.Alpenglow
import Solana.ZkProof

/-!
# Programs that are part of the runtime

Most programs are bytecode in an account. A few are not: they are built
into the validator and run as native code, because everything else needs
them. This file is those programs, written in Lean. Each takes the state, the
accounts an instruction refers to and its data, and returns the new state,
exactly like a bytecode program run by the interpreter.

* **System**: creates accounts, moves lamports, assigns ownership, and keeps
  nonce accounts, which let a transaction be signed now and sent much later.
* **The loader**: puts programs on chain. A program's code is uploaded into
  a buffer account in pieces, then deployed, and can later be upgraded,
  given more room, handed to another authority, made immutable, or closed.
-/

namespace Sbpf

/-- Fails with one of the standard program errors (2 = InvalidArgument, 3 =
InvalidInstructionData, 4 = InvalidAccountData, 5 = AccountDataTooSmall, 6 =
InsufficientFunds, 8 = MissingRequiredSignature, 11 = NotEnoughAccountKeys,
23 = InvalidAccountOwner). -/
def programError (st : State) (code : UInt64) : State :=
  { st with status := programFailed, r0 := code <<< 32 }

/-- Fails with a program's own numbered error (`Custom(code)`). -/
def customError (st : State) (code : UInt64) : State :=
  { st with status := programFailed, r0 := if code == 0 then 0x100000000 else code }

/-- The system program's errors: 0 = account already in use, 1 = not enough
lamports, 3 = data length too large, 5 = address does not match its seed,
6 = no recent blockhash, 7 = the nonce is still current. -/
def systemError (st : State) (code : UInt64) : State := customError st code

/-- The account `mt` refers to. (The runtime refers only to accounts there are; an empty one stands for any other.) -/
def accountFor (st : State) (mt : Meta) : Account :=
  if h : mt.index < st.accounts.size then st.accounts[mt.index] else ⟨ByteArray.empty, ByteArray.empty, 0, ByteArray.empty, false⟩

def keyOf (st : State) (mt : Meta) : ByteArray := (accountFor st mt).key

/-- Account `k` of an instruction, for where a rule above saw to it that there is one; past the end, a
reference to no account. -/
def metaAt (metas : Array Meta) (k : Nat) : Meta := if h : k < metas.size then metas[k] else ⟨notFound, false, false⟩

/-- The state with account `mt` replaced. -/
def setAccount (st : State) (mt : Meta) (a : Account) : State :=
  if h : mt.index < st.accounts.size then { st with accounts := st.accounts.set mt.index a } else st

/-- Can `code` be deployed (or be what an upgrade or an extension leaves)? It must load, as Agave's stricter
deployment loader loads it: no system call it does not know or the features do not offer, none of `sol_alloc_free_` (which programs may
no longer be deployed with), and, once only version 3 is deployed (`Features.onlyV3Deployed`), version 3.
A version 3 program names its system calls by hash in the calls themselves, and nothing looks them up
until one is made: it is deployed whatever it calls. -/
def deployable (m : Machine) (code : ByteArray) : Bool := Id.run do
  let p := load code
  if p.error != "" || (Features.has m.features Features.onlyV3Deployed && p.version < 3) then
    return false
  if p.version < 3 then
    for id in p.syscalls do
      if id != 0 && (id == sysAllocFree || id == sysUnknown || id >= 0x100000000 || !(Features.offered m.features id)) then
        return false
  return true

/-- `amount` more lamports for the account `mt` refers to, or ArithmeticOverflow if its balance would pass
what 64 bits hold (as Agave's `checked_add_lamports`; never so on mainnet, whose supply is far smaller). -/
def credit (st : State) (mt : Meta) (amount : UInt64) : State :=
  let to := accountFor st mt
  if to.lamports + amount < to.lamports then programError st 24
  else setAccount st mt { to with lamports := to.lamports + amount }

/-- Did the holder of `key` sign? True if any account the instruction refers to as a signer has that key. -/
def signedBy (st : State) (metas : Array Meta) (key : ByteArray) : Bool := Id.run do
  for mt in metas do
    if mt.signer && keyOf st mt == key then
      return true
  return false

/-- The most of an instruction's data the system, vote and loader programs read: Agave decodes it with
`limited_deserialize` and `PACKET_DATA_SIZE`, and fails an instruction whose fields run past 1232 bytes with
InvalidInstructionData, though a transaction of the v1 layout may carry more. -/
def packetBytes : Nat := 1232

-- ------------------------------------------------------- the system program

/-- The system program's `allocate` followed by `assign`: gives an empty,
system-owned account `space` zero bytes and hands it to `owner`. The account
itself must sign: nobody else can decide what an address becomes. -/
def allocateAndAssign (st : State) (target : Meta) (space : UInt64) (owner : ByteArray) (assign : Bool) : State :=
  let account := accountFor st target
  if !target.signer then programError st 8
  else if account.data.size != 0 || account.owner != systemProgram then systemError st 0
  else if space > 10485760 then systemError st 3
  else if !target.writable then st.stop accountRule ruleReadOnly
  else
    let sized : Account := { account with data := zeros ByteArray.empty space.toNat }
    let owned : Account := if assign then { sized with owner := owner } else sized
    setAccount st target owned

/-- The system program's `assign`: hands an account it owns to another program. -/
def assignOwner (st : State) (target : Meta) (owner : ByteArray) : State :=
  let account := accountFor st target
  if account.owner == owner then st
  else if !target.signer then programError st 8
  else if account.owner != systemProgram || !target.writable || !(zeroed account.data) then st.stop accountRule ruleOwner
  else setAccount st target { account with owner := owner }

/-- The system program's `transfer`: lamports from a signing, data-less, system-owned account to any
account. (Nothing at all may be "taken" from an account of any owner: programs do that to have the
balances they changed themselves written back.) -/
def systemTransfer (st : State) (source dest : Meta) (amount : UInt64) : State :=
  let from_ := accountFor st source
  if !source.signer then programError st 8
  else if from_.data.size != 0 then programError st 2
  else if amount > from_.lamports then systemError st 1
  else if amount != 0 && from_.owner != systemProgram then st.stop accountRule ruleSpend
  else if !source.writable || !dest.writable then st.stop accountRule ruleReadOnlyBalance
  else
    credit (setAccount st source { from_ with lamports := from_.lamports - amount }) dest amount

/-- An address derived from another: the hash of a base address, a seed
string and an owner. Whoever holds the base key controls every address
derived from it, without a key of its own. Returns the 32-byte address, or
one byte holding an error code (0 = seed too long, 2 = owner not allowed). -/
def seedAddress (base seed owner : ByteArray) : ByteArray :=
  let marker := "ProgramDerivedAddress".toUTF8
  if seed.size > 32 then ByteArray.empty.push 0
  else if Wire.eqAt owner (32 - marker.size) marker 0 marker.size then ByteArray.empty.push 2
  else Sha256.hash (base ++ seed ++ owner)

-- Nonce accounts. A transaction normally names a recent blockhash and is
-- only valid for about a minute. A nonce account stores a value that can
-- stand in for the blockhash for as long as it is not advanced: the
-- transaction's first instruction advances it, so it works exactly once.

def recentBlockhashesSysvar : ByteArray := Base58.decode "SysvarRecentB1ockHashes11111111111111111111"

/-- The value a nonce account stores for a blockhash. -/
def durableNonce (blockhash : ByteArray) : ByteArray := Sha256.hash ("DURABLE_NONCE".toUTF8 ++ blockhash)

/-- What a nonce account's data says: 0 = unreadable, 1 = uninitialized, 2 = initialized.
The data is a version (0 or 1), a state (0 or 1) and, if initialized, the
authority, the stored nonce and the fee rate when it was stored: 80 bytes. -/
def nonceKind (data : ByteArray) : Nat :=
  if data.size < 8 || Wire.u32 data 0 > 1 || Wire.u32 data 4 > 1 then 0
  else if Wire.u32 data 4 == 0 then 1
  else if data.size < 80 then 0
  else 2

def nonceState (authority nonce : ByteArray) (fee : UInt64) : ByteArray :=
  Wire.putU64 (Wire.putU32 (Wire.putU32 (ByteArray.emptyWithCapacity 80) 1) 1 ++ authority ++ nonce) fee

/-- Is account `index` of the instruction the sysvar with address `sysvar`?
Returns the program error to fail with, or 0. -/
def sysvarArgument (st : State) (metas : Array Meta) (index : Nat) (sysvar : ByteArray) : UInt64 :=
  if h : index ≥ metas.size then 11
  else if keyOf st metas[index] != sysvar then 2
  else 0

def systemInstruction (m : Machine) (st : State) (metas : Array Meta) (data : ByteArray) : State := Id.run do
  let st := st.charge 150
  if data.size < 4 then
    return programError st 3
  let tag := Wire.u32 data 0
  if tag == 0 then
    -- CreateAccount { lamports, space, owner }: size and hand over a new account, then fund it
    if data.size < 52 then
      return programError st 3
    if metas.size < 2 then
      return programError st 11
    if (accountFor st (metaAt metas 1)).lamports > 0 then
      return systemError st 0
    let made := allocateAndAssign st (metaAt metas 1) (Wire.u64 data 12) (data.extract 20 52) true
    if made.status != finished then
      return made
    return systemTransfer made (metaAt metas 0) (metaAt metas 1) (Wire.u64 data 4)
  if tag == 13 then
    -- CreateAccountAllowPrefund { lamports, space, owner }: the same for an account that may hold lamports
    -- already. It is account 0 here, and account 1 pays, if anything is to be paid.
    if data.size < 52 then
      return programError st 3
    if metas.size < (if Wire.u64 data 4 > 0 then 2 else 1) then
      return programError st 11
    let made := allocateAndAssign st (metaAt metas 0) (Wire.u64 data 12) (data.extract 20 52) true
    if made.status != finished || Wire.u64 data 4 == 0 then
      return made
    return systemTransfer made (metaAt metas 1) (metaAt metas 0) (Wire.u64 data 4)
  if tag == 1 then
    -- Assign { owner }
    if data.size < 36 then
      return programError st 3
    if metas.size < 1 then
      return programError st 11
    return assignOwner st (metaAt metas 0) (data.extract 4 36)
  if tag == 2 then
    -- Transfer { lamports }
    if data.size < 12 then
      return programError st 3
    if metas.size < 2 then
      return programError st 11
    return systemTransfer st (metaAt metas 0) (metaAt metas 1) (Wire.u64 data 4)
  if tag == 8 then
    -- Allocate { space }
    if data.size < 12 then
      return programError st 3
    if metas.size < 1 then
      return programError st 11
    return allocateAndAssign st (metaAt metas 0) (Wire.u64 data 4) ByteArray.empty false
  if tag == 3 || tag == 9 || tag == 10 then
    -- CreateAccountWithSeed, AllocateWithSeed, AssignWithSeed: the same three operations on an address
    -- derived from a base key and a seed. The base signs instead of the address, which has no key.
    -- Data: base, seed (length, bytes), then lamports and space as the operation needs, then owner.
    if data.size < 44 || Wire.u64 data 36 > data.size.toUInt64 then
      return programError st 3
    let rest := 44 + (Wire.u64 data 36).toNat
    let need := if tag == 3 then 48 else if tag == 9 then 40 else 32
    if data.size < rest + need || rest + need > packetBytes then
      return programError st 3
    if metas.size < (if tag == 3 then 2 else 1) then
      return programError st 11
    let base := data.extract 4 36
    let owner := data.extract (rest + need - 32) (rest + need)
    let target := metaAt metas (if tag == 3 then 1 else 0)
    let derived := seedAddress base (data.extract 44 rest) owner
    if derived.size != 32 then
      return customError st (Wire.u8 derived 0)
    if derived != keyOf st target then
      return systemError st 5
    let asSigner : Meta := { target with signer := signedBy st metas base }
    if tag == 10 then
      return assignOwner st asSigner owner
    if tag == 9 then
      return allocateAndAssign st asSigner (Wire.u64 data rest) owner true
    if (accountFor st target).lamports > 0 then
      return systemError st 0
    let made := allocateAndAssign st asSigner (Wire.u64 data (rest + 8)) owner true
    if made.status != finished then
      return made
    return systemTransfer made (metaAt metas 0) target (Wire.u64 data rest)
  if tag == 11 then
    -- TransferWithSeed { lamports, seed, owner }: from an address derived from the base (account 1), which signs
    if data.size < 20 || Wire.u64 data 12 > data.size.toUInt64 || data.size < 52 + (Wire.u64 data 12).toNat
        || 52 + (Wire.u64 data 12).toNat > packetBytes then
      return programError st 3
    if metas.size < 3 then
      return programError st 11
    let rest := 20 + (Wire.u64 data 12).toNat
    if !(metaAt metas 1).signer then
      return programError st 8
    let derived := seedAddress (keyOf st (metaAt metas 1)) (data.extract 20 rest) (data.extract rest (rest + 32))
    if derived.size != 32 then
      return customError st (Wire.u8 derived 0)
    if derived != keyOf st (metaAt metas 0) then
      return systemError st 5
    let asSigner : Meta := { metaAt metas 0 with signer := true }
    return systemTransfer st asSigner (metaAt metas 2) (Wire.u64 data 4)
  if tag == 4 || tag == 5 || tag == 6 || tag == 7 || tag == 12 then
    -- the nonce instructions; account 0 is the nonce account
    if metas.size < (if tag == 5 then 2 else 1) then
      return programError st 11
    let target := metaAt metas 0
    let account := accountFor st target
    let kind := nonceKind account.data
    let stored := account.data.extract 40 72
    let current := durableNonce m.blockhash
    -- the sysvars these instructions must be handed, a leftover from before programs could ask for them
    let need := if tag == 4 || tag == 6 then sysvarArgument st metas 1 recentBlockhashesSysvar
      else if tag == 5 then sysvarArgument st metas 2 recentBlockhashesSysvar else 0
    if need != 0 then
      return programError st need
    let needRent := if tag == 5 then sysvarArgument st metas 3 rentSysvar
      else if tag == 6 then sysvarArgument st metas 2 rentSysvar else 0
    if needRent != 0 then
      return programError st needRent
    if (tag == 4 || tag == 6) && m.blockhash.size != 32 then
      return systemError st 6
    if tag == 12 && account.owner != systemProgram then
      return programError st 23
    if !target.writable then
      return programError st 2
    if tag == 5 then
      -- WithdrawNonceAccount(lamports): to account 1. Taking everything closes the nonce account.
      let amount := Wire.u64 data 4
      if data.size < 12 then
        return programError st 3
      if kind == 0 then
        return programError st 4
      let mut after := account.data
      if kind == 1 then
        if amount > account.lamports then
          return programError st 6
      else if amount == account.lamports then
        if stored == current then
          return systemError st 7
        after := (Wire.putU32 (Wire.putU32 (ByteArray.emptyWithCapacity 8) 1) 0).copySlice 0 after 0 8
      else if amount > 0xFFFFFFFFFFFFFFFF - m.rentMinimum account.data.size || amount + m.rentMinimum account.data.size > account.lamports then
        return programError st 6
      if !(signedBy st metas (if kind == 1 then account.key else account.data.extract 8 40)) then
        return programError st 8
      if account.owner != systemProgram then
        return st.stop accountRule (if after != account.data then ruleData else ruleSpend)
      let dest := metaAt metas 1
      if !dest.writable then
        return st.stop accountRule ruleReadOnlyBalance
      return credit (setAccount st target { account with lamports := account.lamports - amount, data := after }) dest amount
    let mut after := account.data
    if tag == 6 then
      -- InitializeNonceAccount(authority): the account must already hold enough to be exempt from rent
      if data.size < 36 then
        return programError st 3
      if kind != 1 then
        return programError st 4
      if account.lamports < m.rentMinimum account.data.size then
        return programError st 6
      if account.data.size < 80 then
        return programError st 5
      after := (nonceState (data.extract 4 36) current m.lamportsPerSignature).copySlice 0 after 0 80
    else if kind != 2 then
      return programError st (if tag == 12 then 2 else 4)
    else if tag == 12 then
      -- UpgradeNonceAccount: from the old format, whose stored value could collide with a blockhash
      if Wire.u32 account.data 0 != 0 then
        return programError st 2
      after := (nonceState (account.data.extract 8 40) (durableNonce stored) (Wire.u64 account.data 72)).copySlice 0 after 0 80
    else if !(signedBy st metas (account.data.extract 8 40)) then
      return programError st 8
    else if tag == 4 then
      -- AdvanceNonceAccount: store the value for the current blockhash; fails if it already holds it
      if stored == current then
        return systemError st 7
      after := (nonceState (account.data.extract 8 40) current m.lamportsPerSignature).copySlice 0 after 0 80
    else
      -- AuthorizeNonceAccount(authority): hand control to another key
      if data.size < 36 then
        return programError st 3
      after := (data.extract 4 36).copySlice 0 after 8 32
    if account.owner != systemProgram then
      return st.stop accountRule ruleData
    return setAccount st target { account with data := after }
  return programError st 3

-- ---------------------------------------------------------------- the loader
--
-- The upgradeable loader owns three kinds of account, told apart by the first
-- four bytes of their data:
--   1  a buffer:        an authority (optional), then the code being uploaded          (37-byte header)
--   2  a program:       the address of its program data account                        (36 bytes)
--   3  program data:    the slot it was deployed in, an authority (optional), the code (45-byte header)
-- The program account is the address people call. The code lives in the
-- program data account so that it can be replaced without the address changing.

/-- Fails with an error of the runtime that programs themselves cannot return, by Agave's name for it. -/
def refused (st : State) (name : String) : State := st.stop runtimeError name

def loaderKind (a : Account) : UInt64 := if a.data.size < 4 then 99 else Wire.u32 a.data 0

/-- The optional address at `o`: a presence byte, then 32 bytes. Empty if absent. -/
def optionalKey (data : ByteArray) (o : Nat) : ByteArray :=
  if Wire.u8 data o == 1 then data.extract (o + 1) (o + 33) else ByteArray.empty

def putOptionalKey (b key : ByteArray) : ByteArray :=
  if key.size == 32 then b.push 1 ++ key else b.push 0

/-- Overwrites the start of an account's data, as storing a new state does. -/
def withHeader (a : Account) (header : ByteArray) : Account :=
  { a with data := header.copySlice 0 a.data 0 header.size }

def bufferHeader (authority : ByteArray) : ByteArray := putOptionalKey (Wire.putU32 (ByteArray.emptyWithCapacity 37) 1) authority

def programDataHeader (slot : UInt64) (authority : ByteArray) : ByteArray :=
  putOptionalKey (Wire.putU64 (Wire.putU32 (ByteArray.emptyWithCapacity 45) 3) slot) authority

/-- Why the loader may not modify account `mt`, or `""`. -/
def loaderMay (st : State) (mt : Meta) : String :=
  if !mt.writable then ruleReadOnly
  else if (accountFor st mt).owner != loaderId then ruleData
  else ""

/-- Moves `amount` lamports between two accounts of the instruction, the way a program that owns the source may. -/
def moveLamports (st : State) (source dest : Meta) (amount : UInt64) : State :=
  if amount == 0 then st
  else if !source.writable || !dest.writable then st.stop accountRule ruleReadOnlyBalance
  else
    let from_ := accountFor st source
    credit (setAccount st source { from_ with lamports := from_.lamports - amount }) dest amount

/-- The checks shared by everything an authority may do: there is one, it is account `who`, and it signed. -/
def authorityError (st : State) (metas : Array Meta) (authority : ByteArray) (who : Nat) : UInt64 :=
  if authority.size != 32 then 25
  else if h : who ≥ metas.size then 26
  else if keyOf st metas[who] != authority then 26
  else if !metas[who].signer then 8
  else 0

def voteProgram : ByteArray := Base58.decode "Vote111111111111111111111111111111111111111"

/-- Has the holder of `key` agreed? By signing; or, where the authority is an address derived from a
base key and a seed (`derived`: that address if its base signed, else empty), by being that address. -/
def agreed (st : State) (metas : Array Meta) (seeded : Bool) (derived key : ByteArray) : Bool :=
  if seeded then derived == key else signedBy st metas key

/-- Writes a vote state into account `mt` as the validators do: over the start of its data, whatever lay
beyond staying. An account in the oldest layout is 31 bytes short and is made larger, if its lamports
cover the larger size. -/
def storeVote (m : Machine) (st : State) (mt : Meta) (state : Alpenglow.VoteState) : State :=
  let account := accountFor st mt
  let short := account.data.size < 3762
  let data := if short then zeros account.data (3762 - account.data.size) else account.data
  let wire := state.serial
  if short && (account.lamports < m.rentMinimum 3762 || !mt.writable) then programError st 16
  else if !mt.writable then st.stop accountRule ruleReadOnly
  else if wire.size > data.size then programError st 5
  else setAccount st mt { account with data := wire ++ data.extract wire.size data.size }

/-- The vote program. Votes are no longer transactions, so what is left of it is the keeping of vote
accounts (account 0): setting one up (0); naming a new voter or withdrawer (1, and 7 where the new one
signs too, 10 and 11 where the present one is an address derived from a seed), a voter under Alpenglow
with a BLS key and a proof of holding it; withdrawing lamports to account 1 (3); a new node identity
(4); the commission in percent (5) or hundredths of a percent (18), and who collects it (17). Changes
other than a new voter need the withdrawer's agreement. Everything else it once did is refused. -/
def voteInstruction (m : Machine) (st0 : State) (metas : Array Meta) (data : ByteArray) : State := Id.run do
  let st := st0.charge 2100
  let missing := st.stop missingAccount "the vote program was given too few accounts"
  if metas.size < 1 then
    return missing
  let account := accountFor st (metaAt metas 0)
  if account.owner != voteProgram then
    return programError st 23
  if data.size < 4 then
    return programError st 3
  let tag := Wire.u32 data 0
  -- the instruction's data: (1, 7, 10, 11) what is changed, 0 the voter, 1 the withdrawer, 2 the voter
  -- with a BLS key (48 bytes) and its proof (96); then (10, 11) the owner and the seed of the derived address
  let authorizes := tag == 1 || tag == 7 || tag == 10 || tag == 11
  let seeded := tag == 10 || tag == 11
  let kindAt := if tag == 1 then 36 else 4
  let kind := if authorizes && data.size >= kindAt + 4 then Wire.u32 data kindAt else 0
  let seedAt := kindAt + 4 + (if kind == 2 then 144 else 0)
  let seedSize := if seeded && data.size >= seedAt + 40 then Wire.u64 data (seedAt + 32) else 0
  if kind > 2 || seedSize > 1232 then
    return programError st 3
  let need := if tag == 0 then 101 else if tag == 3 then 12 else if tag == 4 then 4 else if tag == 5 then 5
    else if tag == 17 then 8 else if tag == 18 then 10 else if tag == 1 || tag == 7 then seedAt
    else if seeded then seedAt + 40 + seedSize.toNat + (if tag == 10 then 32 else 0) else 0
  if need == 0 || data.size < need || need > packetBytes || (tag == 17 && Wire.u32 data 4 > 1) || (tag == 18 && Wire.u32 data 6 != 0) then
    -- (votes and what is not switched on yet: a commission on block fees, among others)
    return programError st 3
  -- the accounts each instruction needs
  if metas.size < (if tag == 7 || tag == 11 then 4 else if tag == 10 || tag == 17 then 3 else if tag == 3 || tag == 4 then 2 else 1) then
    return missing
  if (tag == 7 || tag == 11) && !(metaAt metas 3).signer then
    return programError st 8
  if tag == 0 || authorizes then
    -- (accounts 1 and 2 of a new account are the rent and clock sysvars; account 1 of an authorisation the clock)
    if metas.size < 2 then
      return missing
    if keyOf st (metaAt metas 1) != (if tag == 0 then rentSysvar else clockSysvar) then
      return programError st 2
  let layout := if account.data.size < 4 then 0 else Wire.u32 account.data 0
  let state := Alpenglow.VoteState.read account.data account.key
  if tag == 0 then
    if account.lamports < m.rentMinimum account.data.size then
      return programError st 6
    if metas.size < 3 then
      return missing
    if keyOf st (metaAt metas 2) != clockSysvar then
      return programError st 2
    if account.data.size != 3762 || (layout != 0 && !state.ok) then
      return programError st 4
    if layout == 3 || (layout != 0 && Wire.u64 state.voters 0 != 0) then
      return programError st 9
    if !(signedBy st metas (data.extract 4 36)) then
      return programError st 8
    return storeVote m st (metaAt metas 0) (Alpenglow.VoteState.fresh account.key (data.extract 4 36) (data.extract 36 68) (data.extract 68 100) (Wire.u8 data 100).toUInt8 m.clock.epoch)
  let mut derived := ByteArray.empty
  if seeded && (metaAt metas 2).signer then
    derived := seedAddress (keyOf st (metaAt metas 2)) (data.extract (seedAt + 40) (seedAt + 40 + seedSize.toNat)) (data.extract seedAt (seedAt + 32))
    if derived.size == 1 then
      return customError st (Wire.u8 derived 0)
  if !state.ok then
    return programError st 4
  -- (an account in an older layout that names no voter was never set up)
  if layout != 3 && Wire.u64 state.voters 0 == 0 then
    return programError st 10
  let byWithdrawer := agreed st metas seeded derived (state.head.extract 36 68)
  if authorizes then
    let authorized := if tag == 1 then data.extract 4 36 else if tag == 10 then data.extract (need - 32) need else keyOf st (metaAt metas 3)
    if kind == 1 then
      if !byWithdrawer then
        return programError st 8
      return storeVote m st (metaAt metas 0) { state with head := authorized.copySlice 0 state.head 36 32 }
    -- a new voter. One with a BLS key can only be replaced by one with a BLS key, proven
    if kind == 0 && Wire.u8 state.head 144 == 1 then
      return programError st 3
    let mut left := st
    let mut head := state.head
    if kind == 2 then
      left := st.charge 34500
      let blsKey := data.extract (kindAt + 4) (kindAt + 52)
      if !(Alpenglow.possessed account.key blsKey (data.extract (kindAt + 52) (kindAt + 148))) then
        return programError left 2
      head := (head.extract 0 144).push 1 ++ blsKey
    -- the withdrawer or this epoch's voter must agree; the new one votes from the epoch after the next
    -- leader schedule's, once: that epoch cannot be given away twice
    let entry := Alpenglow.voterAt state.voters m.clock.epoch
    if entry.size == 0 then
      return programError left 4
    if !byWithdrawer && !(agreed st metas seeded derived (entry.extract 8 40)) then
      return programError left 8
    let kept := Alpenglow.votersWith state.voters (m.clock.epoch - (if m.clock.epoch == 0 then 0 else 1)) m.clock.epoch (entry.extract 8 40)
    let target := m.clock.leaderScheduleEpoch + 1
    let there := Alpenglow.voterAt kept target
    if there.size != 0 && Wire.u64 there 0 == target then
      return customError left 5
    return storeVote m left (metaAt metas 0) { state with head := head, voters := Alpenglow.votersWith kept 0 target authorized }
  if !byWithdrawer then
    return programError st 8
  if tag == 4 then
    -- a new node identity, which must sign too
    let node := keyOf st (metaAt metas 1)
    if !(signedBy st metas node) then
      return programError st 8
    let head := node.copySlice 0 state.head 4 32
    -- (without the custom collector, the block revenue goes to whoever the node is)
    return storeVote m st (metaAt metas 0) { state with head := if Features.has m.withheld Features.withheldCollector then node.copySlice 0 head 100 32 else head }
  if tag == 5 || tag == 18 then
    -- the commission on rewards, kept in hundredths of a percent
    let rate := if tag == 5 then Wire.u8 data 4 * 100 else Wire.u16 data 4
    return storeVote m st (metaAt metas 0) { state with head := storeAt state.head 132 2 rate }
  if tag == 17 && Features.has m.withheld Features.withheldCollector then
    return programError st 3
  if tag == 17 then
    -- who receives the rewards' commission (0) or the block fees (1): the vote account itself, or a plain
    -- account that needs no rent and may be written
    let collector := accountFor st (metaAt metas 1)
    if collector.key != account.key then
      if collector.owner != systemProgram then
        return programError st 23
      if collector.lamports < m.rentMinimum collector.data.size then
        return programError st 6
      if !(metaAt metas 1).writable then
        return programError st 2
    return storeVote m st (metaAt metas 0) { state with head := collector.key.copySlice 0 state.head (if Wire.u32 data 4 == 0 then 68 else 100) 32 }
  -- a withdrawal. What it leaves must cover the account's size and what is owed to delegators, or be
  -- nothing, which empties the account, and that only once the validator has earned no credits for a whole epoch
  let lamports := Wire.u64 data 4
  let owed := Wire.u64 state.head 136
  if account.lamports < lamports then
    return programError st 6
  let mut left := st
  if account.lamports == lamports then
    let entries := state.credits.size
    if owed != 0 then
      return programError st 6
    if h : entries ≥ 3 then
      if m.clock.epoch < state.credits[entries - 3] + 2 then
        return customError st 18
    if !(metaAt metas 0).writable then
      return st.stop accountRule ruleReadOnly
    left := setAccount st (metaAt metas 0) { account with data := zeros ByteArray.empty account.data.size }
  else if account.lamports - lamports < m.rentMinimum account.data.size + owed then
    return programError st 6
  return moveLamports left (metaAt metas 0) (metaAt metas 1) lamports

def zkProofProgram : ByteArray := Base58.decode "ZkE1Gama1Proof11111111111111111111111111111"

/-- The ZK ElGamal proof program. Instructions 1 to 12 each check one kind of proof, given in the
instruction's data, or (when the data is just an offset) in the data of account 0. If two more accounts
follow, what the proof was about (its context) is stored in the first, for a later instruction to rely
on, and the second's holder may close it. Instruction 0 closes such an account (0) and gives its
lamports to account 1; account 2 is its authority and must sign. -/
def zkInstruction (st0 : State) (metas : Array Meta) (data : ByteArray) : State := Id.run do
  if h : data.size = 0 then
    return programError st0 3
  else
  let kind := data[0].toNat
  if h : kind > 12 then
    return programError st0 3
  else
  let st := st0.charge ZkProof.costs[kind]
  if kind == 0 then
    if metas.size < 3 then
      return st.stop missingAccount "the proof program was given too few accounts"
    let stored := accountFor st (metaAt metas 0)
    if !(metaAt metas 2).signer then
      return programError st 8
    if stored.key == keyOf st (metaAt metas 1) then
      return programError st 3
    if stored.owner != zkProofProgram then
      return programError st 23
    if stored.data.size < 33 then
      return programError st 4
    if Wire.u8 stored.data 32 == 0 then
      return programError st 10
    if keyOf st (metaAt metas 2) != stored.data.extract 0 32 then
      return programError st 23
    if !(metaAt metas 0).writable then
      return st.stop accountRule ruleReadOnly
    return setAccount (moveLamports st (metaAt metas 0) (metaAt metas 1) stored.lamports) (metaAt metas 0)
      { stored with lamports := 0, data := ByteArray.empty, owner := systemProgram }
  if ZkProof.sizes[kind] == 0 then
    return st.stop unsupportedInstruction s!"proof {kind} of the ZK ElGamal proof program is not provided"
  let size := ZkProof.sizes[kind]
  let mut proof := data.extract 1 data.size
  let mut next := 0
  if data.size == 5 then
    if metas.size < 1 then
      return st.stop missingAccount "the proof program was given too few accounts"
    let held := (accountFor st (metaAt metas 0)).data
    let start := (Wire.u32 data 1).toNat
    if size > held.size || start > held.size - size then
      return programError st 4
    proof := held.extract start (start + size)
    next := 1
  if proof.size != size || !(ZkProof.holds kind proof) then
    return programError st 3
  if metas.size < next + 2 then
    return st
  let stored := accountFor st (metaAt metas next)
  if stored.owner != zkProofProgram then
    return programError st 23
  if stored.data.size < 33 then
    return programError st 4
  if Wire.u8 stored.data 32 != 0 then
    return programError st 9
  let context := (keyOf st (metaAt metas (next + 1))).push kind.toUInt8 ++ proof.extract 0 ZkProof.contexts[kind]
  if stored.data.size != context.size then
    return programError st 4
  if !(metaAt metas next).writable then
    return st.stop accountRule ruleReadOnly
  return setAccount st (metaAt metas next) { stored with data := context }

def loaderInstruction (m : Machine) (st0 : State) (metas : Array Meta) (data : ByteArray) : State := Id.run do
  let st := st0.charge 2370
  if data.size < 4 then
    return programError st 3
  let tag := Wire.u32 data 0
  let slot := m.clock.slot
  if tag == 0 then
    -- InitializeBuffer: account 0 becomes a buffer that account 1 may write to
    if metas.size < 2 then
      return programError st 11
    let buffer := accountFor st (metaAt metas 0)
    if loaderKind buffer == 99 then
      return programError st 4
    if loaderKind buffer != 0 then
      return programError st 9
    if buffer.data.size < 37 then
      return programError st 5
    if loaderMay st (metaAt metas 0) != "" then
      return st.stop accountRule (loaderMay st (metaAt metas 0))
    return setAccount st (metaAt metas 0) (withHeader buffer (bufferHeader (keyOf st (metaAt metas 1))))
  if tag == 1 then
    -- Write { offset, bytes }: a piece of the code, into the buffer after its header
    if data.size < 16 || Wire.u64 data 8 > data.size.toUInt64 || data.size < 16 + (Wire.u64 data 8).toNat
        || 16 + (Wire.u64 data 8).toNat > packetBytes then
      return programError st 3
    if metas.size < 2 then
      return programError st 11
    let buffer := accountFor st (metaAt metas 0)
    if loaderKind buffer != 1 then
      return programError st 4
    let bad := authorityError st metas (optionalKey buffer.data 4) 1
    if bad != 0 then
      return programError st bad
    let at_ := 37 + (Wire.u32 data 4).toNat
    let bytes := data.extract 16 (16 + (Wire.u64 data 8).toNat)
    if buffer.data.size < at_ + bytes.size then
      return programError st 5
    if loaderMay st (metaAt metas 0) != "" then
      return st.stop accountRule (loaderMay st (metaAt metas 0))
    return setAccount st (metaAt metas 0) { buffer with data := bytes.copySlice 0 buffer.data at_ bytes.size }
  if tag == 2 then
    -- DeployWithMaxDataLen: accounts are payer, program data, program, buffer, rent, clock, system program, authority.
    -- The buffer's code is checked, moved into a new program data account at an address derived from the
    -- program's, and the program account is marked executable.
    if metas.size < 4 then
      return programError st 11
    let need := sysvarArgument st metas 4 rentSysvar
    if need != 0 then
      return programError st need
    let needClock := sysvarArgument st metas 5 clockSysvar
    if needClock != 0 then
      return programError st needClock
    if metas.size < 8 || data.size < 12 then
      return programError st (if metas.size < 8 then 11 else 3)
    let program := accountFor st (metaAt metas 2)
    if loaderKind program == 99 then
      return programError st 4
    if loaderKind program != 0 then
      return programError st 9
    if program.data.size < 36 then
      return programError st 5
    if program.lamports < m.rentMinimum program.data.size then
      return refused st "ExecutableAccountNotRentExempt"
    let buffer := accountFor st (metaAt metas 3)
    if loaderKind buffer != 1 then
      return programError st 2
    let authority := keyOf st (metaAt metas 7)
    if optionalKey buffer.data 4 != authority then
      return programError st 26
    if !(metaAt metas 7).signer then
      return programError st 8
    if buffer.data.size <= 37 then
      return programError st 4
    let code := buffer.data.extract 37 buffer.data.size
    let room := Wire.u64 data 4
    if room < code.size.toUInt64 then
      return programError st 5
    if room > 10485760 - 45 then
      return programError st 2
    let (derived, _) := findProgramAddress #[program.key] loaderId
    if derived != keyOf st (metaAt metas 1) then
      return programError st 2
    -- the buffer's lamports go back to the payer, who then pays for the program data account
    let refunded := moveLamports st (metaAt metas 3) (metaAt metas 0) buffer.lamports
    if refunded.status != finished then
      return refunded
    let size := 45 + room.toNat
    let created := systemInstruction m refunded #[metaAt metas 0, { metaAt metas 1 with signer := true }]
      (Wire.putU64 (Wire.putU64 (Wire.putU32 ByteArray.empty 0) (m.rentMinimum size)) size.toUInt64 ++ loaderId)
    if created.status != finished then
      return created
    if !(deployable m code) then
      return programError created 4
    let programData := accountFor created (metaAt metas 1)
    let filled := code.copySlice 0 (withHeader programData (programDataHeader slot authority)).data 45 code.size
    let st1 := setAccount created (metaAt metas 1) { programData with data := filled }
    let st2 := setAccount st1 (metaAt metas 3) { (accountFor st1 (metaAt metas 3)) with data := buffer.data.extract 0 37 }
    if loaderMay st2 (metaAt metas 2) != "" then
      return st2.stop accountRule (loaderMay st2 (metaAt metas 2))
    let header := Wire.putU32 (ByteArray.emptyWithCapacity 36) 2 ++ derived
    return setAccount st2 (metaAt metas 2) { withHeader program header with executable := true }
  if tag == 3 then
    -- Upgrade: accounts are program data, program, buffer, spill, rent, clock, authority.
    -- The buffer's code replaces the program's; lamports no longer needed go to the spill account.
    if metas.size < 3 then
      return programError st 11
    let need := sysvarArgument st metas 4 rentSysvar
    if need != 0 then
      return programError st need
    let needClock := sysvarArgument st metas 5 clockSysvar
    if needClock != 0 then
      return programError st needClock
    if metas.size < 7 then
      return programError st 11
    let program := accountFor st (metaAt metas 1)
    if !(metaAt metas 1).writable then
      return programError st 2
    if program.owner != loaderId then
      return programError st 7
    if loaderKind program != 2 then
      return programError st 4
    if program.data.extract 4 36 != keyOf st (metaAt metas 0) then
      return programError st 2
    let buffer := accountFor st (metaAt metas 2)
    if loaderKind buffer != 1 then
      return programError st 2
    let authority := keyOf st (metaAt metas 6)
    if optionalKey buffer.data 4 != authority then
      return programError st 26
    if !(metaAt metas 6).signer then
      return programError st 8
    if buffer.data.size <= 37 then
      return programError st 4
    let code := buffer.data.extract 37 buffer.data.size
    let programData := accountFor st (metaAt metas 0)
    -- (once the chain sizes the program's data to its code (SIMD-0433), it grows or shrinks to fit, up to
    -- 10 MiB; before, it keeps its size, which must hold the code)
    let fitted := Features.has m.features Features.programDataLength
    let size := if fitted then 45 + code.size else programData.data.size
    let required := if m.rentMinimum size == 0 then 1 else m.rentMinimum size
    if fitted && size > 10485760 then
      return programError st 4
    if !fitted && programData.data.size < 45 + code.size then
      return programError st 5
    if programData.lamports + buffer.lamports < required then
      return programError st 6
    if loaderKind programData != 3 then
      return programError st 4
    if Wire.u64 programData.data 4 == slot then
      return programError st 2
    let bad := authorityError st metas (optionalKey programData.data 12) 6
    if bad != 0 then
      return programError st bad
    if !(deployable m code) then
      return programError st 4
    if loaderMay st (metaAt metas 0) != "" || loaderMay st (metaAt metas 2) != "" then
      return st.stop accountRule ruleReadOnly
    if !(metaAt metas 3).writable then
      return st.stop accountRule ruleReadOnlyBalance
    let fresh := zeros (programDataHeader slot authority) (size - 45)
    let st1 := setAccount st (metaAt metas 0) { programData with data := code.copySlice 0 fresh 45 code.size, lamports := required }
    let st2 := setAccount st1 (metaAt metas 2) { (accountFor st1 (metaAt metas 2)) with data := buffer.data.extract 0 37, lamports := 0 }
    let spill := accountFor st2 (metaAt metas 3)
    return setAccount st2 (metaAt metas 3) { spill with lamports := spill.lamports + programData.lamports + buffer.lamports - required }
  if tag == 4 || tag == 7 then
    -- SetAuthority: account 1, the present authority, hands a buffer or a program to account 2.
    -- With no account 2 a program becomes immutable. The checked form requires the new authority to sign too.
    if metas.size < (if tag == 7 then 3 else 2) then
      return programError st 11
    let account := accountFor st (metaAt metas 0)
    let kind := loaderKind account
    let next := if h : metas.size > 2 then keyOf st metas[2] else ByteArray.empty
    if kind == 99 then
      return programError st 4
    if kind != 1 && kind != 3 then
      return programError st 2
    if kind == 1 && next.size != 32 then
      return programError st 26
    let bad := authorityError st metas (optionalKey account.data (if kind == 1 then 4 else 12)) 1
    if bad != 0 then
      return programError st bad
    if tag == 7 && !(metaAt metas 2).signer then
      return programError st 8
    if loaderMay st (metaAt metas 0) != "" then
      return st.stop accountRule (loaderMay st (metaAt metas 0))
    let header := if kind == 1 then bufferHeader next else programDataHeader (Wire.u64 account.data 4) next
    return setAccount st (metaAt metas 0) (withHeader account header)
  if tag == 5 then
    -- Close: account 0's lamports go to account 1 and it is emptied. A buffer or a program needs its
    -- authority (account 2); closing a program also needs the program account (account 3).
    if metas.size < 2 then
      return programError st 11
    if (metaAt metas 0).index == (metaAt metas 1).index then
      return programError st 2
    let account := accountFor st (metaAt metas 0)
    let kind := loaderKind account
    if kind == 99 then
      return programError st 4
    if kind == 2 || kind > 3 then
      return programError st 2
    if kind != 0 then
      if metas.size < (if kind == 1 then 3 else 4) then
        return programError st 11
      if kind == 3 then
        let program := accountFor st (metaAt metas 3)
        if !(metaAt metas 3).writable then
          return programError st 2
        if program.owner != loaderId then
          return programError st 7
        if Wire.u64 account.data 4 == slot then
          return programError st 2
        if loaderKind program != 2 || program.data.extract 4 36 != account.key then
          return programError st 2
      let bad := authorityError st metas (optionalKey account.data (if kind == 1 then 4 else 12)) 2
      if bad != 0 then
        return programError st bad
    if loaderMay st (metaAt metas 0) != "" then
      return st.stop accountRule (loaderMay st (metaAt metas 0))
    let emptied := setAccount st (metaAt metas 0) { account with data := zeros ByteArray.empty 4 }
    return moveLamports emptied (metaAt metas 0) (metaAt metas 1) account.lamports
  if tag == 9 || tag == 6 then
    -- ExtendProgramChecked { bytes }: more room for the code, paid for by the last account if rent requires
    -- it. Accounts: program data, program, authority, system program, payer. ExtendProgram, the older
    -- form, has no authority among them and asks for none (but the program must still have one).
    let payer := if tag == 9 then 4 else 3
    if data.size < 8 || Wire.u32 data 4 == 0 then
      return programError st 3
    if metas.size < payer - 1 then
      return programError st 11
    let programData := accountFor st (metaAt metas 0)
    let program := accountFor st (metaAt metas 1)
    if programData.owner != loaderId then
      return programError st 23
    if !(metaAt metas 0).writable || !(metaAt metas 1).writable then
      return programError st 2
    if program.owner != loaderId then
      return programError st 23
    if loaderKind program != 2 then
      return programError st 4
    if program.data.extract 4 36 != programData.key then
      return programError st 2
    let size := programData.data.size + (Wire.u32 data 4).toNat
    if size > 10485760 then
      return programError st 20
    -- SIMD-0431: at least 10 KiB at a time, unless that is exactly the room left
    if (Wire.u32 data 4).toNat < 10240 && (Wire.u32 data 4).toNat != 10485760 - programData.data.size then
      return programError st 2
    if loaderKind programData != 3 then
      return programError st 4
    if Wire.u64 programData.data 4 == slot then
      return programError st 2
    let authority := optionalKey programData.data 12
    let bad := if tag == 9 then authorityError st metas authority 2 else if authority.size != 32 then 25 else 0
    if bad != 0 then
      return programError st bad
    let required := if m.rentMinimum size == 0 then 1 else m.rentMinimum size
    let mut paid := st
    if required > programData.lamports then
      if metas.size <= payer then
        return programError st 11
      paid := systemInstruction m st #[metaAt metas payer, metaAt metas 0] (Wire.putU64 (Wire.putU32 ByteArray.empty 2) (required - programData.lamports))
      if paid.status != finished then
        return paid
    let grown := accountFor paid (metaAt metas 0)
    let bigger := zeros grown.data (size - grown.data.size)
    if !(deployable m (bigger.extract 45 size)) then
      return programError paid 4
    return setAccount paid (metaAt metas 0) { grown with data := (programDataHeader slot authority).copySlice 0 bigger 0 45 }
  -- Migrate (to a loader that is not enabled), or unknown
  return programError st 3

end Sbpf
