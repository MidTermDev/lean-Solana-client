import Leanc.Ir
/-! The table of builtins and the conversions by shape (C: elab.c 419-615). A row of the table is one
line holding its name, signature and runtime function as the first three string literals (harness
`msgs.sh` compares them with C's rows); no other line of this file has two string literals. -/
namespace Leanc

-- C's B_*: how a builtin is applied.
def B.op : Nat := 1
def B.rt : Nat := 2
def B.cast : Nat := 3
def B.special : Nat := 4

-- C's SP_*: the special builtins (elab.c 421-425).
def SP.tostring : Nat := 1
def SP.min : Nat := 2
def SP.max : Nat := 3
def SP.pure : Nat := 4
def SP.idrun : Nat := 5
def SP.panic : Nat := 6
def SP.unreachable : Nat := 7
def SP.print : Nat := 8
def SP.some : Nat := 9
def SP.none : Nat := 10
def SP.true : Nat := 11
def SP.false : Nat := 12
def SP.not : Nat := 13
def SP.unit : Nat := 14
def SP.arrayStatic : Nat := 15
def SP.conv : Nat := 18
def SP.decide : Nat := 20

/-- The builtins: name, signature (parameter codes, `&` borrowed, `>` the result), kind, arg (B.op: the
operation; B.special: the SP code), runtime function, arg2 (B.op: `num2`), over (takes the place of a
Lean definition of the same name), and the two types of a conversion (0 here). -/
def builtins : Array Builtin := #[   -- C: elab.c 438-549
  ⟨"ByteArray.empty".toUTF8, ">Y".toUTF8, B.rt, 0, "Rt.baEmpty".toUTF8, 0, false, 0, 0⟩,
  ⟨"ByteArray.emptyWithCapacity".toUTF8, "N>Y".toUTF8, B.rt, 0, "Rt.baNew".toUTF8, 0, false, 0, 0⟩,
  ⟨"ByteArray.mkEmpty".toUTF8, "N>Y".toUTF8, B.rt, 0, "Rt.baNew".toUTF8, 0, false, 0, 0⟩,
  ⟨"ByteArray.push".toUTF8, "Yb>Y".toUTF8, B.op, (Op.code .baPush), ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"ByteArray.size".toUTF8, "Y&>N".toUTF8, B.op, (Op.code .baSize), ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"ByteArray.get!".toUTF8, "Y&N>b".toUTF8, B.op, (Op.code .baGet), ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"ByteArray.set!".toUTF8, "YNb>Y".toUTF8, B.op, (Op.code .baSet), ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"ByteArray.set".toUTF8, "YNb>Y".toUTF8, B.op, (Op.code .baSet), ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"ByteArray.extract".toUTF8, "Y&NN>Y".toUTF8, B.rt, 0, "Rt.baExtract".toUTF8, 0, false, 0, 0⟩,
  ⟨"ByteArray.append".toUTF8, "YY&>Y".toUTF8, B.rt, 0, "Rt.baAppend".toUTF8, 0, false, 0, 0⟩,
  ⟨"ByteArray.isEmpty".toUTF8, "Y&>B".toUTF8, B.rt, 0, "Rt.baIsEmpty".toUTF8, 0, false, 0, 0⟩,
  ⟨"ByteArray.copySlice".toUTF8, "Y&NYNN>Y".toUTF8, B.rt, 0, "Rt.baCopySlice".toUTF8, 0, false, 0, 0⟩,
  ⟨"Fast.le16".toUTF8, "Y&N>q".toUTF8, B.op, (Op.code .baLe), ByteArray.empty, 2, true, 0, 0⟩,
  ⟨"Fast.le32".toUTF8, "Y&N>q".toUTF8, B.op, (Op.code .baLe), ByteArray.empty, 4, true, 0, 0⟩,
  ⟨"Fast.le64".toUTF8, "Y&N>q".toUTF8, B.op, (Op.code .baLe), ByteArray.empty, 8, true, 0, 0⟩,
  ⟨"Fast.put16".toUTF8, "YNq>Y".toUTF8, B.op, (Op.code .baPutLe), ByteArray.empty, 2, true, 0, 0⟩,
  ⟨"Fast.put32".toUTF8, "YNq>Y".toUTF8, B.op, (Op.code .baPutLe), ByteArray.empty, 4, true, 0, 0⟩,
  ⟨"Fast.put64".toUTF8, "YNq>Y".toUTF8, B.op, (Op.code .baPutLe), ByteArray.empty, 8, true, 0, 0⟩,
  ⟨"Fast.mulHi".toUTF8, "qq>q".toUTF8, B.op, (Op.code .mulHi), ByteArray.empty, 0, true, 0, 0⟩,
  ⟨"Fast.cpuBits".toUTF8, ">q".toUTF8, B.op, (Op.code .cpu), ByteArray.empty, 0, true, 0, 0⟩,
  ⟨"Fast.add32".toUTF8, "YNNN>Y".toUTF8, B.op, (Op.code .vec), ByteArray.empty, V.add32.toNat, true, 0, 0⟩,
  ⟨"Fast.xor".toUTF8, "YNNN>Y".toUTF8, B.op, (Op.code .vec), ByteArray.empty, V.xor.toNat, true, 0, 0⟩,
  ⟨"Fast.ror32".toUTF8, "YNNN>Y".toUTF8, B.op, (Op.code .vec), ByteArray.empty, V.ror32.toNat, true, 0, 0⟩,
  ⟨"Fast.add16".toUTF8, "YNNN>Y".toUTF8, B.op, (Op.code .vec), ByteArray.empty, V.add16.toNat, true, 0, 0⟩,
  ⟨"Fast.sub16".toUTF8, "YNNN>Y".toUTF8, B.op, (Op.code .vec), ByteArray.empty, V.sub16.toNat, true, 0, 0⟩,
  ⟨"Fast.add64".toUTF8, "YNNN>Y".toUTF8, B.op, (Op.code .vec), ByteArray.empty, V.add64.toNat, true, 0, 0⟩,
  ⟨"Fast.and".toUTF8, "YNNN>Y".toUTF8, B.op, (Op.code .vec), ByteArray.empty, V.and.toNat, true, 0, 0⟩,
  ⟨"Fast.srl64".toUTF8, "YNNN>Y".toUTF8, B.op, (Op.code .vec), ByteArray.empty, V.srl64.toNat, true, 0, 0⟩,
  ⟨"Fast.sll64".toUTF8, "YNNN>Y".toUTF8, B.op, (Op.code .vec), ByteArray.empty, V.sll64.toNat, true, 0, 0⟩,
  ⟨"Fast.madd52lo".toUTF8, "YNNNN>Y".toUTF8, B.op, (Op.code .vec), ByteArray.empty, V.madd52lo.toNat, true, 0, 0⟩,
  ⟨"Fast.madd52hi".toUTF8, "YNNNN>Y".toUTF8, B.op, (Op.code .vec), ByteArray.empty, V.madd52hi.toNat, true, 0, 0⟩,
  ⟨"Fast.move".toUTF8, "YNN>Y".toUTF8, B.op, (Op.code .vec), ByteArray.empty, V.move.toNat, true, 0, 0⟩,
  ⟨"Fast.set32".toUTF8, "YNq>Y".toUTF8, B.op, (Op.code .vec), ByteArray.empty, V.set32.toNat, true, 0, 0⟩,
  ⟨"Fast.add32x3".toUTF8, "YNNNN>Y".toUTF8, B.op, (Op.code .vec), ByteArray.empty, V.add32x3.toNat, true, 0, 0⟩,
  ⟨"Fast.xorRor32".toUTF8, "YNNNN>Y".toUTF8, B.op, (Op.code .vec), ByteArray.empty, V.xorror32.toNat, true, 0, 0⟩,
  ⟨"Fast.unpackLow32".toUTF8, "YNNN>Y".toUTF8, B.op, (Op.code .vec), ByteArray.empty, V.unpckldq.toNat, true, 0, 0⟩,
  ⟨"Fast.unpackHigh32".toUTF8, "YNNN>Y".toUTF8, B.op, (Op.code .vec), ByteArray.empty, V.unpckhdq.toNat, true, 0, 0⟩,
  ⟨"Fast.unpackLow64".toUTF8, "YNNN>Y".toUTF8, B.op, (Op.code .vec), ByteArray.empty, V.unpcklqdq.toNat, true, 0, 0⟩,
  ⟨"Fast.unpackHigh64".toUTF8, "YNNN>Y".toUTF8, B.op, (Op.code .vec), ByteArray.empty, V.unpckhqdq.toNat, true, 0, 0⟩,
  ⟨"Fast.shuffle128".toUTF8, "YNNNN>Y".toUTF8, B.op, (Op.code .vec), ByteArray.empty, V.shuf128.toNat, true, 0, 0⟩,
  ⟨"Fast.quarter32".toUTF8, "YNNNNNN>Y".toUTF8, B.op, (Op.code .vec), ByteArray.empty, V.quarter32.toNat, true, 0, 0⟩,
  ⟨"Fast.compiled".toUTF8, "".toUTF8, B.special, SP.true, ByteArray.empty, 0, true, 0, 0⟩,
  ⟨"Fast.bit".toUTF8, "B>q".toUTF8, B.cast, 0, ByteArray.empty, 0, true, 0, 0⟩,
  ⟨"Fast.bytes".toUTF8, "Y>Y".toUTF8, B.cast, 0, ByteArray.empty, 0, true, 0, 0⟩,
  ⟨"Fast.lanesOf".toUTF8, "Y>Y".toUTF8, B.cast, 0, ByteArray.empty, 0, true, 0, 0⟩,
  ⟨"Fast.push16".toUTF8, "Yq>Y".toUTF8, B.rt, 0, "Rt.baPush16".toUTF8, 0, true, 0, 0⟩,
  ⟨"Fast.push32".toUTF8, "Yq>Y".toUTF8, B.rt, 0, "Rt.baPush32".toUTF8, 0, true, 0, 0⟩,
  ⟨"Fast.push64".toUTF8, "Yq>Y".toUTF8, B.rt, 0, "Rt.baPush64".toUTF8, 0, true, 0, 0⟩,
  ⟨"Fast.pushZeros".toUTF8, "YN>Y".toUTF8, B.rt, 0, "Rt.baPushZeros".toUTF8, 0, true, 0, 0⟩,
  ⟨"Fast.zeroed".toUTF8, "NN>Y".toUTF8, B.rt, 0, "Rt.baZeroed".toUTF8, 0, true, 0, 0⟩,
  ⟨"Fast.scratch".toUTF8, "NNNN>Y".toUTF8, B.rt, 0, "Rt.scratchGet".toUTF8, 0, true, 0, 0⟩,
  ⟨"Fast.release".toUTF8, "YNN>q".toUTF8, B.rt, 0, "Rt.scratchPut".toUTF8, 0, true, 0, 0⟩,
  ⟨"Fast.sameAt".toUTF8, "Y&NY&NN>B".toUTF8, B.rt, 0, "Rt.baSameAt".toUTF8, 0, true, 0, 0⟩,
  ⟨"Fast.sha256Blocks".toUTF8, "YY&NN>Y".toUTF8, B.rt, 0, "Rt.sha256Blocks".toUTF8, 0, true, 0, 0⟩,
  ⟨"Fast.zeroRun".toUTF8, "Y&NN>N".toUTF8, B.rt, 0, "Rt.baZeroRun".toUTF8, 0, true, 0, 0⟩,
  ⟨"Fast.plainRun".toUTF8, "Y&NN>N".toUTF8, B.rt, 0, "Rt.baPlainRun".toUTF8, 0, true, 0, 0⟩,
  ⟨"Fast.remembered".toUTF8, "Y&>q".toUTF8, B.rt, 0, "Rt.memoGet".toUTF8, 0, true, 0, 0⟩,
  ⟨"Fast.remember".toUTF8, "Y&q>q".toUTF8, B.rt, 0, "Rt.memoPut".toUTF8, 0, true, 0, 0⟩,
  ⟨"Fast.codeReserve".toUTF8, "N>q".toUTF8, B.rt, 0, "Rt.codeReserve".toUTF8, 0, true, 0, 0⟩,
  ⟨"Fast.codeWrite".toUTF8, "qY&>q".toUTF8, B.rt, 0, "Rt.codeWrite".toUTF8, 0, true, 0, 0⟩,
  ⟨"Fast.codeRead".toUTF8, "q>q".toUTF8, B.rt, 0, "Rt.codeRead".toUTF8, 0, true, 0, 0⟩,
  ⟨"Fast.codeDiscard".toUTF8, "qN>q".toUTF8, B.rt, 0, "Rt.codeDiscard".toUTF8, 0, true, 0, 0⟩,
  ⟨"Fast.run".toUTF8, "qQYY&>P".toUTF8, B.rt, 0, "Rt.codeRun".toUTF8, 0, true, 0, 0⟩,
  ⟨"Fast.hot".toUTF8, "q>q".toUTF8, B.op, (Op.code .hot), ByteArray.empty, 0, true, 0, 0⟩,
  ⟨"Fast.hotNat".toUTF8, "N>N".toUTF8, B.op, (Op.code .hot), ByteArray.empty, 0, true, 0, 0⟩,
  ⟨"String.append".toUTF8, "SS&>S".toUTF8, B.rt, 0, "Rt.baAppend".toUTF8, 0, false, 0, 0⟩,
  ⟨"String.length".toUTF8, "S&>N".toUTF8, B.rt, 0, "Rt.strLength".toUTF8, 0, false, 0, 0⟩,
  ⟨"String.utf8ByteSize".toUTF8, "S&>N".toUTF8, B.op, (Op.code .baSize), ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"String.toUTF8".toUTF8, "S>Y".toUTF8, B.cast, 0, ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"String.fromUTF8!".toUTF8, "Y>S".toUTF8, B.cast, 0, ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"String.push".toUTF8, "Sc>S".toUTF8, B.rt, 0, "Rt.strPush".toUTF8, 0, false, 0, 0⟩,
  ⟨"String.singleton".toUTF8, "c>S".toUTF8, B.rt, 0, "Rt.strSingleton".toUTF8, 0, false, 0, 0⟩,
  ⟨"String.isEmpty".toUTF8, "S&>B".toUTF8, B.rt, 0, "Rt.baIsEmpty".toUTF8, 0, false, 0, 0⟩,
  ⟨"String.toNat!".toUTF8, "S&>N".toUTF8, B.rt, 0, "Rt.strToNat".toUTF8, 0, false, 0, 0⟩,
  ⟨"IO.FS.readBinFile".toUTF8, "S&>Y".toUTF8, B.rt, 0, "Rt.readFile".toUTF8, 0, false, 0, 0⟩,
  ⟨"IO.sleep".toUTF8, "d>U".toUTF8, B.rt, 0, "Rt.sleepMs".toUTF8, 0, false, 0, 0⟩,
  ⟨"IO.monoMsNow".toUTF8, ">N".toUTF8, B.rt, 0, "Rt.monoMs".toUTF8, 0, false, 0, 0⟩,
  ⟨"IO.monoNanosNow".toUTF8, ">N".toUTF8, B.rt, 0, "Rt.monoNs".toUTF8, 0, false, 0, 0⟩,
  ⟨"IO.getRandomBytes".toUTF8, "z>Y".toUTF8, B.rt, 0, "Rt.randomBytes".toUTF8, 0, false, 0, 0⟩,
  ⟨"IO.Process.exit".toUTF8, "b>!".toUTF8, B.rt, 0, "Rt.exit".toUTF8, 0, false, 0, 0⟩,
  ⟨"IO.println".toUTF8, "".toUTF8, B.special, SP.print, "Rt.println".toUTF8, 0, false, 0, 0⟩,
  ⟨"IO.print".toUTF8, "".toUTF8, B.special, SP.print, "Rt.print".toUTF8, 0, false, 0, 0⟩,
  ⟨"IO.eprintln".toUTF8, "".toUTF8, B.special, SP.print, "Rt.eprintln".toUTF8, 0, false, 0, 0⟩,
  ⟨"IO.eprint".toUTF8, "".toUTF8, B.special, SP.print, "Rt.eprint".toUTF8, 0, false, 0, 0⟩,
  ⟨"toString".toUTF8, "".toUTF8, B.special, SP.tostring, ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"min".toUTF8, "".toUTF8, B.special, SP.min, ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"max".toUTF8, "".toUTF8, B.special, SP.max, ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"pure".toUTF8, "".toUTF8, B.special, SP.pure, ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"Id.run".toUTF8, "".toUTF8, B.special, SP.idrun, ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"panic!".toUTF8, "".toUTF8, B.special, SP.panic, ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"unreachable!".toUTF8, "".toUTF8, B.special, SP.unreachable, ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"some".toUTF8, "".toUTF8, B.special, SP.some, ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"Option.some".toUTF8, "".toUTF8, B.special, SP.some, ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"none".toUTF8, "".toUTF8, B.special, SP.none, ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"Option.none".toUTF8, "".toUTF8, B.special, SP.none, ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"true".toUTF8, "".toUTF8, B.special, SP.true, ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"Bool.true".toUTF8, "".toUTF8, B.special, SP.true, ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"false".toUTF8, "".toUTF8, B.special, SP.false, ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"Bool.false".toUTF8, "".toUTF8, B.special, SP.false, ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"not".toUTF8, "".toUTF8, B.special, SP.not, ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"Bool.not".toUTF8, "".toUTF8, B.special, SP.not, ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"decide".toUTF8, "".toUTF8, B.special, SP.decide, ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"Unit.unit".toUTF8, "".toUTF8, B.special, SP.unit, ByteArray.empty, 0, false, 0, 0⟩,
  ⟨"Array.empty".toUTF8, "".toUTF8, B.special, SP.arrayStatic, "empty".toUTF8, 0, false, 0, 0⟩,
  ⟨"Array.emptyWithCapacity".toUTF8, "".toUTF8, B.special, SP.arrayStatic, "cap".toUTF8, 0, false, 0, 0⟩,
  ⟨"Array.mkEmpty".toUTF8, "".toUTF8, B.special, SP.arrayStatic, "cap".toUTF8, 0, false, 0, 0⟩,
  ⟨"Array.replicate".toUTF8, "".toUTF8, B.special, SP.arrayStatic, "replicate".toUTF8, 0, false, 0, 0⟩,
  ⟨"Vector.replicate".toUTF8, "".toUTF8, B.special, SP.arrayStatic, "replicate".toUTF8, 0, false, 0, 0⟩,
  ⟨"Array.mkArray".toUTF8, "".toUTF8, B.special, SP.arrayStatic, "replicate".toUTF8, 0, false, 0, 0⟩
]

/-- No builtin: kind 0. -/
def noBuiltin : Builtin := ⟨ByteArray.empty, ByteArray.empty, 0, 0, ByteArray.empty, 0, false, 0, 0⟩

/-- The operation of a B.op row. -/
def opOfCode (c : Nat) : Op :=
  if c == Op.code .baPush then .baPush
  else if c == Op.code .baSize then .baSize
  else if c == Op.code .baGet then .baGet
  else if c == Op.code .baSet then .baSet
  else if c == Op.code .baLe then .baLe
  else if c == Op.code .baPutLe then .baPutLe
  else if c == Op.code .mulHi then .mulHi
  else if c == Op.code .cpu then .cpu
  else if c == Op.code .vec then .vec
  else if c == Op.code .hot then .hot
  else .nil

/-- The names of the builtins, in their own table: row `i` is name `i + 1`. (Not in `Prog.names`: the
driver requires that table to hold the keywords alone when the elaborator starts, `K.ok`.) -/
def builtinNames : Names := Id.run do
  let mut nm : Names := ⟨ByteArray.empty, #[0, 0], Array.replicate 512 0⟩
  for b in builtins do
    let (q, _id) := nm.intern b.name
    nm := q
  return nm

/-- The row of the builtin table of that name + 1, or 0. -/
def builtinRow (name : ByteArray) : Nat := builtinNames.find name

/-- C's elab_init enters the table in a map; here the table is `builtinNames`, a constant. -/
def elabInit (p : Prog) : Prog :=   -- C: elab.c 593-595
  p

/-- The integer type of that name, or 0. -/
def intTypeNamed (s : ByteArray) : Nat :=   -- C: elab.c 551-557
  if s == "Nat".toUTF8 then T.nat
  else if s == "UInt8".toUTF8 then T.u8
  else if s == "UInt16".toUTF8 then T.u16
  else if s == "UInt32".toUTF8 then T.u32
  else if s == "UInt64".toUTF8 then T.u64
  else if s == "USize".toUTF8 then T.usize
  else if s == "Char".toUTF8 then T.chr
  else 0

/-- The builtin of that name: a row of the table, or a numeric conversion recognised by its shape
(`UInt8.toNat`, `Nat.toUInt64`, `UInt32.ofNat`, ...); kind 0 if none. C caches the conversions it
makes (dyn_builtins); nothing can observe it, so here they are made again at each lookup. -/
def lookupBuiltin (name : ByteArray) : Builtin :=   -- C: elab.c 564-591
  let r := builtinRow name
  if r != 0 then builtins[r - 1]!
  else
    let dot := Bytes.rfind name 46
    let src := if dot == 0 then 0 else intTypeNamed (name.extract 0 (dot - 1))
    let m := name.extract dot name.size
    let toTy := if Bytes.starts m "to".toUTF8 then intTypeNamed (m.extract 2 m.size)
      else if m == "ofNat".toUTF8 then src else 0
    let fromTy := if Bytes.starts m "to".toUTF8 then src else T.nat
    if src == 0 || toTy == 0 then noBuiltin
    else ⟨name, ByteArray.empty, B.special, SP.conv, ByteArray.empty, 0, false, fromTy, toTy⟩

/-- The type of a signature code. -/
def sigType (p : Prog) (c : UInt8) : IO (Prog × Nat) := do   -- C: elab.c 597-615
  if c == 78 then return (p, T.nat)          -- N
  if c == 98 then return (p, T.u8)           -- b
  if c == 119 then return (p, T.u16)         -- w
  if c == 100 then return (p, T.u32)         -- d
  if c == 113 then return (p, T.u64)         -- q
  if c == 122 then return (p, T.usize)       -- z
  if c == 66 then return (p, T.bool)         -- B
  if c == 99 then return (p, T.chr)          -- c
  if c == 83 then return (p, T.str)          -- S
  if c == 89 then return (p, T.bytes)        -- Y
  if c == 81 then return p.tyArray T.u64     -- Q
  if c == 80 then                            -- P
    let (p, a) := p.tyArray T.u64
    return p.tyProd a T.bytes
  if c == 85 then return (p, T.unit)         -- U
  if c == 33 then return (p, T.never)        -- !
  let m := "bad builtin signature char '".toUTF8
  fatal ((m.push c).push 39)
  return (p, 0)

end Leanc
