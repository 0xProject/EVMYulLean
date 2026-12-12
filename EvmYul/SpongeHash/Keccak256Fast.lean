/-!
# Proof-free fast runtime Keccak-256 (`Init`-only)

Implements Ethereum's Keccak-256 (`KECCAK[512](M, 256)` from NIST FIPS 202 with
the original `0x01 ... 0x80` Keccak padding, no SHA-3 domain suffix) using
unboxed `UInt64` lanes and direct `ByteArray` indexing with zero imports outside
Lean's `Init`.

`EvmYul.SpongeHash.Keccak256` imports this module and proves the `@[csimp]`
equivalence `keccak256 = keccak256Fast`. Standalone tools (such as
`scripts/GenerateWrappers.lean`) import only this file so they compile without
checking the equivalence proofs.
-/

namespace EvmYul

namespace SpongeHash

namespace Keccak256

/-- Keccak-256 sponge rate in bytes (`1088 / 8 = 136`). -/
def rateBytes : Nat := 136

namespace Fast

/-- Unrolled 25-lane Keccak-f[1600] state over unboxed `UInt64` lanes. -/
structure State25Fast where
  a0  : UInt64
  a1  : UInt64
  a2  : UInt64
  a3  : UInt64
  a4  : UInt64
  a5  : UInt64
  a6  : UInt64
  a7  : UInt64
  a8  : UInt64
  a9  : UInt64
  a10 : UInt64
  a11 : UInt64
  a12 : UInt64
  a13 : UInt64
  a14 : UInt64
  a15 : UInt64
  a16 : UInt64
  a17 : UInt64
  a18 : UInt64
  a19 : UInt64
  a20 : UInt64
  a21 : UInt64
  a22 : UInt64
  a23 : UInt64
  a24 : UInt64

def zeroStateFast : State25Fast :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

@[inline] def rotl64U64 (x k : UInt64) : UInt64 :=
  (x <<< k) ||| (x >>> (64 - k))

@[inline] def xor5U64 (u0 u1 u2 u3 u4 : UInt64) : UInt64 :=
  ((u0 ^^^ u1) ^^^ (u2 ^^^ u3)) ^^^ u4

@[inline] def chiLaneU64 (b0 b1 b2 : UInt64) : UInt64 :=
  b0 ^^^ ((~~~b1) &&& b2)

def roundFast (s : State25Fast) (rc : UInt64) : State25Fast :=
  let a0  := s.a0;  let a1  := s.a1;  let a2  := s.a2;  let a3  := s.a3;  let a4  := s.a4
  let a5  := s.a5;  let a6  := s.a6;  let a7  := s.a7;  let a8  := s.a8;  let a9  := s.a9
  let a10 := s.a10; let a11 := s.a11; let a12 := s.a12; let a13 := s.a13; let a14 := s.a14
  let a15 := s.a15; let a16 := s.a16; let a17 := s.a17; let a18 := s.a18; let a19 := s.a19
  let a20 := s.a20; let a21 := s.a21; let a22 := s.a22; let a23 := s.a23; let a24 := s.a24
  -- θ
  let c0 := xor5U64 a0 a5 a10 a15 a20
  let c1 := xor5U64 a1 a6 a11 a16 a21
  let c2 := xor5U64 a2 a7 a12 a17 a22
  let c3 := xor5U64 a3 a8 a13 a18 a23
  let c4 := xor5U64 a4 a9 a14 a19 a24
  let d0 := c4 ^^^ rotl64U64 c1 1
  let d1 := c0 ^^^ rotl64U64 c2 1
  let d2 := c1 ^^^ rotl64U64 c3 1
  let d3 := c2 ^^^ rotl64U64 c4 1
  let d4 := c3 ^^^ rotl64U64 c0 1
  let t0  := a0  ^^^ d0; let t1  := a1  ^^^ d1; let t2  := a2  ^^^ d2
  let t3  := a3  ^^^ d3; let t4  := a4  ^^^ d4
  let t5  := a5  ^^^ d0; let t6  := a6  ^^^ d1; let t7  := a7  ^^^ d2
  let t8  := a8  ^^^ d3; let t9  := a9  ^^^ d4
  let t10 := a10 ^^^ d0; let t11 := a11 ^^^ d1; let t12 := a12 ^^^ d2
  let t13 := a13 ^^^ d3; let t14 := a14 ^^^ d4
  let t15 := a15 ^^^ d0; let t16 := a16 ^^^ d1; let t17 := a17 ^^^ d2
  let t18 := a18 ^^^ d3; let t19 := a19 ^^^ d4
  let t20 := a20 ^^^ d0; let t21 := a21 ^^^ d1; let t22 := a22 ^^^ d2
  let t23 := a23 ^^^ d3; let t24 := a24 ^^^ d4
  -- ρ and π
  let b0  := t0
  let b1  := rotl64U64 t6  44; let b2  := rotl64U64 t12 43; let b3  := rotl64U64 t18 21
  let b4  := rotl64U64 t24 14; let b5  := rotl64U64 t3  28; let b6  := rotl64U64 t9  20
  let b7  := rotl64U64 t10 3;  let b8  := rotl64U64 t16 45; let b9  := rotl64U64 t22 61
  let b10 := rotl64U64 t1  1;  let b11 := rotl64U64 t7  6;  let b12 := rotl64U64 t13 25
  let b13 := rotl64U64 t19 8;  let b14 := rotl64U64 t20 18; let b15 := rotl64U64 t4  27
  let b16 := rotl64U64 t5  36; let b17 := rotl64U64 t11 10; let b18 := rotl64U64 t17 15
  let b19 := rotl64U64 t23 56; let b20 := rotl64U64 t2  62; let b21 := rotl64U64 t8  55
  let b22 := rotl64U64 t14 39; let b23 := rotl64U64 t15 41; let b24 := rotl64U64 t21 2
  -- χ and ι
  { a0  := chiLaneU64 b0  b1  b2  ^^^ rc
    a1  := chiLaneU64 b1  b2  b3
    a2  := chiLaneU64 b2  b3  b4
    a3  := chiLaneU64 b3  b4  b0
    a4  := chiLaneU64 b4  b0  b1
    a5  := chiLaneU64 b5  b6  b7
    a6  := chiLaneU64 b6  b7  b8
    a7  := chiLaneU64 b7  b8  b9
    a8  := chiLaneU64 b8  b9  b5
    a9  := chiLaneU64 b9  b5  b6
    a10 := chiLaneU64 b10 b11 b12
    a11 := chiLaneU64 b11 b12 b13
    a12 := chiLaneU64 b12 b13 b14
    a13 := chiLaneU64 b13 b14 b10
    a14 := chiLaneU64 b14 b10 b11
    a15 := chiLaneU64 b15 b16 b17
    a16 := chiLaneU64 b16 b17 b18
    a17 := chiLaneU64 b17 b18 b19
    a18 := chiLaneU64 b18 b19 b15
    a19 := chiLaneU64 b19 b15 b16
    a20 := chiLaneU64 b20 b21 b22
    a21 := chiLaneU64 b21 b22 b23
    a22 := chiLaneU64 b22 b23 b24
    a23 := chiLaneU64 b23 b24 b20
    a24 := chiLaneU64 b24 b20 b21 }

def keccakFFast (s : State25Fast) : State25Fast :=
  let s := roundFast s 0x0000000000000001
  let s := roundFast s 0x0000000000008082
  let s := roundFast s 0x800000000000808a
  let s := roundFast s 0x8000000080008000
  let s := roundFast s 0x000000000000808b
  let s := roundFast s 0x0000000080000001
  let s := roundFast s 0x8000000080008081
  let s := roundFast s 0x8000000000008009
  let s := roundFast s 0x000000000000008a
  let s := roundFast s 0x0000000000000088
  let s := roundFast s 0x0000000080008009
  let s := roundFast s 0x000000008000000a
  let s := roundFast s 0x000000008000808b
  let s := roundFast s 0x800000000000008b
  let s := roundFast s 0x8000000000008089
  let s := roundFast s 0x8000000000008003
  let s := roundFast s 0x8000000000008002
  let s := roundFast s 0x8000000000000080
  let s := roundFast s 0x000000000000800a
  let s := roundFast s 0x800000008000000a
  let s := roundFast s 0x8000000080008081
  let s := roundFast s 0x8000000000008080
  let s := roundFast s 0x0000000080000001
  roundFast s 0x8000000080008008

@[inline] def packLaneU64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  ((b0.toUInt64 ||| (b1.toUInt64 <<< 8)) ||| ((b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24))) |||
  (((b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40)) ||| ((b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)))

@[inline] def packLaneAt (msg : ByteArray) (off : Nat) (h : off + 8 ≤ msg.size) : UInt64 :=
  packLaneU64
    (msg.get off       (by omega)) (msg.get (off + 1) (by omega))
    (msg.get (off + 2) (by omega)) (msg.get (off + 3) (by omega))
    (msg.get (off + 4) (by omega)) (msg.get (off + 5) (by omega))
    (msg.get (off + 6) (by omega)) (msg.get (off + 7) (by omega))

def absorbFullBlockFast
    (msg : ByteArray) (base : Nat) (hbase : base + 136 ≤ msg.size) (s : State25Fast) : State25Fast :=
  keccakFFast
    { s with
      a0  := s.a0  ^^^ packLaneAt msg base         (by omega)
      a1  := s.a1  ^^^ packLaneAt msg (base + 8)   (by omega)
      a2  := s.a2  ^^^ packLaneAt msg (base + 16)  (by omega)
      a3  := s.a3  ^^^ packLaneAt msg (base + 24)  (by omega)
      a4  := s.a4  ^^^ packLaneAt msg (base + 32)  (by omega)
      a5  := s.a5  ^^^ packLaneAt msg (base + 40)  (by omega)
      a6  := s.a6  ^^^ packLaneAt msg (base + 48)  (by omega)
      a7  := s.a7  ^^^ packLaneAt msg (base + 56)  (by omega)
      a8  := s.a8  ^^^ packLaneAt msg (base + 64)  (by omega)
      a9  := s.a9  ^^^ packLaneAt msg (base + 72)  (by omega)
      a10 := s.a10 ^^^ packLaneAt msg (base + 80)  (by omega)
      a11 := s.a11 ^^^ packLaneAt msg (base + 88)  (by omega)
      a12 := s.a12 ^^^ packLaneAt msg (base + 96)  (by omega)
      a13 := s.a13 ^^^ packLaneAt msg (base + 104) (by omega)
      a14 := s.a14 ^^^ packLaneAt msg (base + 112) (by omega)
      a15 := s.a15 ^^^ packLaneAt msg (base + 120) (by omega)
      a16 := s.a16 ^^^ packLaneAt msg (base + 128) (by omega) }

def absorbFullBlocks (msg : ByteArray) :
    (remaining : Nat) → (base : Nat) → (base + remaining * 136 ≤ msg.size) →
    State25Fast → State25Fast
  | 0, _, _, s => s
  | n + 1, base, hbase, s =>
    let s' := absorbFullBlockFast msg base (by omega) s
    absorbFullBlocks msg n (base + 136) (by omega) s'

@[inline] def paddedByteAt (msg : ByteArray) (base k : Nat) : UInt8 :=
  let idx := base + k
  let b : UInt8 := if h : idx < msg.size then msg.get idx h else 0
  let b := if idx == msg.size then b ||| 0x01 else b
  if k == 135 then b ||| 0x80 else b

@[inline] def packPaddedLane (msg : ByteArray) (base laneOff : Nat) : UInt64 :=
  packLaneU64
    (paddedByteAt msg base laneOff)       (paddedByteAt msg base (laneOff + 1))
    (paddedByteAt msg base (laneOff + 2)) (paddedByteAt msg base (laneOff + 3))
    (paddedByteAt msg base (laneOff + 4)) (paddedByteAt msg base (laneOff + 5))
    (paddedByteAt msg base (laneOff + 6)) (paddedByteAt msg base (laneOff + 7))

def absorbFinalBlockFast (msg : ByteArray) (base : Nat) (s : State25Fast) : State25Fast :=
  keccakFFast
    { s with
      a0  := s.a0  ^^^ packPaddedLane msg base 0
      a1  := s.a1  ^^^ packPaddedLane msg base 8
      a2  := s.a2  ^^^ packPaddedLane msg base 16
      a3  := s.a3  ^^^ packPaddedLane msg base 24
      a4  := s.a4  ^^^ packPaddedLane msg base 32
      a5  := s.a5  ^^^ packPaddedLane msg base 40
      a6  := s.a6  ^^^ packPaddedLane msg base 48
      a7  := s.a7  ^^^ packPaddedLane msg base 56
      a8  := s.a8  ^^^ packPaddedLane msg base 64
      a9  := s.a9  ^^^ packPaddedLane msg base 72
      a10 := s.a10 ^^^ packPaddedLane msg base 80
      a11 := s.a11 ^^^ packPaddedLane msg base 88
      a12 := s.a12 ^^^ packPaddedLane msg base 96
      a13 := s.a13 ^^^ packPaddedLane msg base 104
      a14 := s.a14 ^^^ packPaddedLane msg base 112
      a15 := s.a15 ^^^ packPaddedLane msg base 120
      a16 := s.a16 ^^^ packPaddedLane msg base 128 }

@[inline] def byteOfU64 (w shift : UInt64) : UInt8 :=
  (w >>> shift).toUInt8

@[inline] def pushLane (out : ByteArray) (w : UInt64) : ByteArray :=
  let out := out.push (byteOfU64 w 0)
  let out := out.push (byteOfU64 w 8)
  let out := out.push (byteOfU64 w 16)
  let out := out.push (byteOfU64 w 24)
  let out := out.push (byteOfU64 w 32)
  let out := out.push (byteOfU64 w 40)
  let out := out.push (byteOfU64 w 48)
  out.push (byteOfU64 w 56)

def digestStateFast (s : State25Fast) : ByteArray :=
  let out := ByteArray.emptyWithCapacity 32
  let out := pushLane out s.a0
  let out := pushLane out s.a1
  let out := pushLane out s.a2
  pushLane out s.a3

end Fast

/-- Fast runtime Ethereum Keccak-256 using unboxed `UInt64` lanes and direct `ByteArray` reads. -/
def keccak256Fast (msg : ByteArray) : ByteArray :=
  let blocks := msg.size / rateBytes
  let s := Fast.absorbFullBlocks msg blocks 0
    (by change 0 + (msg.size / 136) * 136 ≤ msg.size; omega) Fast.zeroStateFast
  Fast.digestStateFast (Fast.absorbFinalBlockFast msg (blocks * rateBytes) s)

/-- Decode a big-endian byte list into a `Nat`. -/
def bytesToNatBE (bs : List UInt8) : Nat :=
  bs.foldl (fun acc b => acc * 256 + b.toNat) 0

end Keccak256

end SpongeHash

end EvmYul
