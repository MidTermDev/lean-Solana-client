import Solana.Features
import Solana.Epoch
import Encoding.Hex

/-! Following the chain's features (`Solana.Features`): which accounts say a feature is on, what the first
block of an epoch writes when one is waiting, and what rent and inflation become. -/

def account (key owner : ByteArray) (lamports : UInt64) (data : ByteArray) : Sbpf.Account := ⟨key, owner, lamports, data, false⟩

def main : IO Unit := do
  let keys := Features.keys
  let feature := Features.program
  let system := Sbpf.systemProgram
  let waiting := (ByteArray.empty.push 0) ++ Sbpf.zeros ByteArray.empty 8
  -- of the 35: the sha512 call waits; the CPI depth is on since slot 400; full inflation is on, but only from
  -- slot 2,000; the 2,575 rent waits with nothing in its account; a key the system owns (only funded)
  let mut accounts : Array Sbpf.Account := Array.emptyWithCapacity keys.size
  for hi : i in [0:keys.size] do
    let key := keys[i]'hi.upper
    accounts := accounts.push (
      if i == Features.sha512 then account key feature 953520 waiting
      else if i == Features.cpiNesting8 then account key feature 953520 (Wire.putU64 (ByteArray.empty.push 1) 400)
      else if i == Features.fullInflation then account key feature 953520 (Wire.putU64 (ByteArray.empty.push 1) 2000)
      else if i == Features.rent2575 then account key feature 0 waiting
      else if i == Features.blake3 then account key system 1000000 ByteArray.empty
      else account key system 0 ByteArray.empty)
  let slots := Features.slots accounts 1000
  let before := Features.setOf slots
  IO.println s!"on at slot 1000: {Features.names before}"
  let (after, writes) := Features.activate slots accounts 1000
  IO.println s!"turned on at slot 1000: {Features.names (Features.setOf after &&& ~~~before)}"
  for a in writes do
    IO.println s!"  rewrites {Base58.encode a.key}: {Hex.encode a.data}, {a.lamports} lamports"
  IO.println s!"the CPI depth: {Features.has (Features.setOf after) Features.cpiNesting8}; sha512 offered: {Features.offered (Features.setOf after) Sbpf.sysSha512}; blake3 offered: {Features.offered (Features.setOf after) Sbpf.sysBlake3}"
  IO.println s!"missing among them: {Features.names (Features.setOf after &&& Features.missing)}"
  -- rent, as several steps turn on together
  for newly in #[Features.bit Features.rent2575, Features.bit Features.rent2575 ||| Features.bit Features.rent696,
      Features.bit Features.rent1322 ||| Features.bit Features.rent6960, Features.bit Features.sha512] do
    IO.println s!"rent with {Features.names newly}: {Features.perByte newly} a byte"
  let rent := account (Base58.decode "SysvarRent111111111111111111111111111111111") (Base58.decode "Sysvar1111111111111111111111111111111111111") 1009200
    (Wire.putU64 (Wire.putU64 ByteArray.empty 5080) 0x3FF0000000000000 |>.push 50)
  for perByte in (#[2575, 6960, 9000] : Array UInt64) do
    let r := Features.rentAt rent perByte
    IO.println s!"the Rent sysvar at {perByte}: {Hex.encode r.data}, {r.lamports} lamports"
  -- inflation as mainnet has it (Agave's full inflation: 8%, 1.5%, 15%, nothing for the foundation), the
  -- disinflation doubled in epoch 1102, and full inflation turned on before, after and in the same epoch
  let mainnet := Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 ByteArray.empty
    0x3FB47AE147AE147B) 0x3F8EB851EB851EB8) 0x3FC3333333333333) 0) 0
  let year := Epoch.years 64368000 (1102 * 432000)
  IO.println s!"years of inflation by epoch 1102: {Hex.encode (Wire.putU64 ByteArray.empty year)}"
  let names := #["doubled", "full then doubled", "doubled then full", "both at once"]
  let fulls : Array UInt64 := #[0, 400, 476496000, 476064000]
  for hc : c in [0:names.size] do
    let mut s := Array.replicate Features.ids.size (0 : UInt64)
    s := if h : Features.fullInflation < s.size then s.set Features.fullInflation (if hf : c < fulls.size then fulls[c]'hf else 0) h else s
    s := if h : Features.doubleDisinflation < s.size then s.set Features.doubleDisinflation 476064000 h else s
    let inf := Features.inflation mainnet s year
    IO.println s!"inflation, {names[c]'hc.upper}: {Hex.encode inf}"
    IO.println s!"  epoch 1102's budget on 600M SOL: {Epoch.budget inf 1102 432000 600000000000000000}"
  IO.println s!"as it is now: {Epoch.budget mainnet 1102 432000 600000000000000000}"
  -- #27: a program given its accounts' addresses. Two accounts of 3 and 100 bytes of data, the first named
  -- again, and 5 bytes of instruction data: the input ends with 3 zeros (to a multiple of eight) and the
  -- addresses of the records (the third, a repeat, the first's), each of 8 bytes.
  let a : Sbpf.Account := ⟨Sha256.hash "a".toUTF8, Features.program, 1, Fast.pushZeros ByteArray.empty 3, false⟩
  let b : Sbpf.Account := ⟨Sha256.hash "b".toUTF8, Features.program, 1, Fast.pushZeros ByteArray.empty 100, false⟩
  let metas : Array Sbpf.Meta := #[⟨0, true, true⟩, ⟨1, false, true⟩, ⟨0, true, true⟩]
  let data := "hello".toUTF8
  let input := Sbpf.serialize #[a, b] metas data Features.program
  let tail := Sbpf.pointers #[a, b] metas data
  IO.println s!"account addresses: input of {input.size} bytes, then {tail.size}: {Hex.encode tail}; together a multiple of eight: {(input.size + tail.size) % 8 == 0}"
  IO.println s!"  the records at 8 and {8 + Sbpf.accountSpan 3} into the input begin with {Hex.encode (input.extract 8 9)} and {Hex.encode (input.extract (8 + Sbpf.accountSpan 3) (9 + Sbpf.accountSpan 3))}; the repeat, at {8 + Sbpf.accountSpan 3 + Sbpf.accountSpan 100}, with {Hex.encode (input.extract (8 + Sbpf.accountSpan 3 + Sbpf.accountSpan 100) (9 + Sbpf.accountSpan 3 + Sbpf.accountSpan 100))} (it repeats the first)"
