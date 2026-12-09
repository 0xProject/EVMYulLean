/-!
# Pure, total, kernel-reducible Keccak-256 (`Init`-only)

Implements Ethereum's Keccak-256 (`KECCAK[512](M, 256)` from NIST FIPS 202 with
the original `0x01 ... 0x80` Keccak padding, no SHA-3 domain suffix) with zero
external imports (`Init` only).

The 25-lane state is unrolled into `State25` over `BitVec 64`. Each permutation
round operates directly on the underlying `Nat` lane values using Lean's native
kernel-accelerated `Nat` bitwise primitives and re-wraps each lane with
`BitVec.ofFin` using an inline `< 2 ^ 64` proof (erased during reduction),
avoiding per-operation `BitVec` wrappers and `% 2 ^ 64` reductions so concrete
inputs reduce cleanly by kernel `rfl` at default `maxRecDepth` and
`maxHeartbeats`.

Machine-checked equivalence with the FIPS 202 specification lives in
`EvmYul.SpongeHash.Keccak256Proof` and `EvmYul.Specs.PureKeccak256`.
-/

namespace EvmYul

namespace SpongeHash

namespace Keccak256

/-- Keccak-256 sponge rate in bytes (`1088 / 8 = 136`). -/
def rateBytes : Nat := 136

/-- Keccak-256 digest size in bytes (`256 / 8 = 32`). -/
def digestBytes : Nat := 32

/-- Keccak-f[1600] 24 round constants (`RC[0..23]`). -/
def roundConstants : List (BitVec 64) :=
  [ 0x0000000000000001#64, 0x0000000000008082#64, 0x800000000000808a#64, 0x8000000080008000#64
  , 0x000000000000808b#64, 0x0000000080000001#64, 0x8000000080008081#64, 0x8000000000008009#64
  , 0x000000000000008a#64, 0x0000000000000088#64, 0x0000000080008009#64, 0x000000008000000a#64
  , 0x000000008000808b#64, 0x800000000000008b#64, 0x8000000000008089#64, 0x8000000000008003#64
  , 0x8000000000008002#64, 0x8000000000000080#64, 0x000000000000800a#64, 0x800000008000000a#64
  , 0x8000000080008081#64, 0x8000000000008080#64, 0x0000000080000001#64, 0x8000000080008008#64
  ]

/-- Unrolled 1600-bit Keccak-f[1600] state as 25 64-bit lanes (`a_{x + 5y}`). -/
structure State25 where
  a0  : BitVec 64
  a1  : BitVec 64
  a2  : BitVec 64
  a3  : BitVec 64
  a4  : BitVec 64
  a5  : BitVec 64
  a6  : BitVec 64
  a7  : BitVec 64
  a8  : BitVec 64
  a9  : BitVec 64
  a10 : BitVec 64
  a11 : BitVec 64
  a12 : BitVec 64
  a13 : BitVec 64
  a14 : BitVec 64
  a15 : BitVec 64
  a16 : BitVec 64
  a17 : BitVec 64
  a18 : BitVec 64
  a19 : BitVec 64
  a20 : BitVec 64
  a21 : BitVec 64
  a22 : BitVec 64
  a23 : BitVec 64
  a24 : BitVec 64
  deriving DecidableEq, Repr, Inhabited

/-- Initial all-zero 1600-bit sponge state. -/
def zeroState : State25 :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private theorem mask64_lt : 0xffffffffffffffff < 2 ^ 64 := by decide

private theorem land_mask64_lt (x : Nat) : Nat.land x 0xffffffffffffffff < 2 ^ 64 :=
  Nat.lt_of_le_of_lt Nat.and_le_right mask64_lt

private theorem xor_lt64 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    Nat.xor x y < 2 ^ 64 :=
  Nat.xor_lt_two_pow hx hy

private theorem land_lt64 {x y : Nat} (hy : y < 2 ^ 64) : Nat.land x y < 2 ^ 64 :=
  Nat.lt_of_le_of_lt Nat.and_le_right hy

private theorem lor_lt64 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    Nat.lor x y < 2 ^ 64 :=
  Nat.or_lt_two_pow hx hy

/-- 64-bit left circular rotation on raw `Nat` values `< 2 ^ 64` for `0 < k < 64`. -/
@[inline] def rotl64Nat (x k : Nat) : Nat :=
  Nat.lor (Nat.land (Nat.shiftLeft x k) 0xffffffffffffffff) (Nat.shiftRight x (64 - k))

private theorem rotl64Nat_lt {x k : Nat} (hx : x < 2 ^ 64) : rotl64Nat x k < 2 ^ 64 :=
  lor_lt64 (land_mask64_lt _) (Nat.lt_of_le_of_lt (Nat.shiftRight_le x (64 - k)) hx)

/-- Balanced 5-way XOR for θ column parity (depth 3 instead of 4). -/
@[inline] def xor5Nat (u0 u1 u2 u3 u4 : Nat) : Nat :=
  Nat.xor (Nat.xor (Nat.xor u0 u1) (Nat.xor u2 u3)) u4

/-- χ nonlinear mixing step on three 64-bit lanes: `b0 ⊕ (¬b1 ∧ b2)`. -/
@[inline] def chiLaneNat (b0 b1 b2 : Nat) : Nat :=
  Nat.xor b0 (Nat.land (Nat.xor b1 0xffffffffffffffff) b2)

private theorem chiLaneNat_lt {b0 b1 b2 : Nat} (h0 : b0 < 2 ^ 64) (h2 : b2 < 2 ^ 64) :
    chiLaneNat b0 b1 b2 < 2 ^ 64 :=
  xor_lt64 h0 (land_lt64 h2)

/-- One Keccak-f[1600] round: `ι(χ(π(ρ(θ(s)))), rc)`. -/
def round (s : State25) (rc : BitVec 64) : State25 :=
  let a0  := s.a0.toFin.val;  let a1  := s.a1.toFin.val;  let a2  := s.a2.toFin.val
  let a3  := s.a3.toFin.val;  let a4  := s.a4.toFin.val
  let a5  := s.a5.toFin.val;  let a6  := s.a6.toFin.val;  let a7  := s.a7.toFin.val
  let a8  := s.a8.toFin.val;  let a9  := s.a9.toFin.val
  let a10 := s.a10.toFin.val; let a11 := s.a11.toFin.val; let a12 := s.a12.toFin.val
  let a13 := s.a13.toFin.val; let a14 := s.a14.toFin.val
  let a15 := s.a15.toFin.val; let a16 := s.a16.toFin.val; let a17 := s.a17.toFin.val
  let a18 := s.a18.toFin.val; let a19 := s.a19.toFin.val
  let a20 := s.a20.toFin.val; let a21 := s.a21.toFin.val; let a22 := s.a22.toFin.val
  let a23 := s.a23.toFin.val; let a24 := s.a24.toFin.val
  -- θ
  let c0 := xor5Nat a0 a5 a10 a15 a20
  let c1 := xor5Nat a1 a6 a11 a16 a21
  let c2 := xor5Nat a2 a7 a12 a17 a22
  let c3 := xor5Nat a3 a8 a13 a18 a23
  let c4 := xor5Nat a4 a9 a14 a19 a24
  let d0 := Nat.xor c4 (rotl64Nat c1 1)
  let d1 := Nat.xor c0 (rotl64Nat c2 1)
  let d2 := Nat.xor c1 (rotl64Nat c3 1)
  let d3 := Nat.xor c2 (rotl64Nat c4 1)
  let d4 := Nat.xor c3 (rotl64Nat c0 1)
  let t0  := Nat.xor a0  d0; let t1  := Nat.xor a1  d1; let t2  := Nat.xor a2  d2
  let t3  := Nat.xor a3  d3; let t4  := Nat.xor a4  d4
  let t5  := Nat.xor a5  d0; let t6  := Nat.xor a6  d1; let t7  := Nat.xor a7  d2
  let t8  := Nat.xor a8  d3; let t9  := Nat.xor a9  d4
  let t10 := Nat.xor a10 d0; let t11 := Nat.xor a11 d1; let t12 := Nat.xor a12 d2
  let t13 := Nat.xor a13 d3; let t14 := Nat.xor a14 d4
  let t15 := Nat.xor a15 d0; let t16 := Nat.xor a16 d1; let t17 := Nat.xor a17 d2
  let t18 := Nat.xor a18 d3; let t19 := Nat.xor a19 d4
  let t20 := Nat.xor a20 d0; let t21 := Nat.xor a21 d1; let t22 := Nat.xor a22 d2
  let t23 := Nat.xor a23 d3; let t24 := Nat.xor a24 d4
  -- ρ and π
  let b0  := t0
  let b1  := rotl64Nat t6  44; let b2  := rotl64Nat t12 43; let b3  := rotl64Nat t18 21
  let b4  := rotl64Nat t24 14; let b5  := rotl64Nat t3  28; let b6  := rotl64Nat t9  20
  let b7  := rotl64Nat t10 3;  let b8  := rotl64Nat t16 45; let b9  := rotl64Nat t22 61
  let b10 := rotl64Nat t1  1;  let b11 := rotl64Nat t7  6;  let b12 := rotl64Nat t13 25
  let b13 := rotl64Nat t19 8;  let b14 := rotl64Nat t20 18; let b15 := rotl64Nat t4  27
  let b16 := rotl64Nat t5  36; let b17 := rotl64Nat t11 10; let b18 := rotl64Nat t17 15
  let b19 := rotl64Nat t23 56; let b20 := rotl64Nat t2  62; let b21 := rotl64Nat t8  55
  let b22 := rotl64Nat t14 39; let b23 := rotl64Nat t15 41; let b24 := rotl64Nat t21 2
  -- Bounds for erased `BitVec.ofFin` proofs (zero reduction overhead)
  have hc0 : c0 < 2 ^ 64 :=
    xor_lt64 (xor_lt64 (xor_lt64 s.a0.toFin.isLt s.a5.toFin.isLt)
                       (xor_lt64 s.a10.toFin.isLt s.a15.toFin.isLt)) s.a20.toFin.isLt
  have hc1 : c1 < 2 ^ 64 :=
    xor_lt64 (xor_lt64 (xor_lt64 s.a1.toFin.isLt s.a6.toFin.isLt)
                       (xor_lt64 s.a11.toFin.isLt s.a16.toFin.isLt)) s.a21.toFin.isLt
  have hc2 : c2 < 2 ^ 64 :=
    xor_lt64 (xor_lt64 (xor_lt64 s.a2.toFin.isLt s.a7.toFin.isLt)
                       (xor_lt64 s.a12.toFin.isLt s.a17.toFin.isLt)) s.a22.toFin.isLt
  have hc3 : c3 < 2 ^ 64 :=
    xor_lt64 (xor_lt64 (xor_lt64 s.a3.toFin.isLt s.a8.toFin.isLt)
                       (xor_lt64 s.a13.toFin.isLt s.a18.toFin.isLt)) s.a23.toFin.isLt
  have hc4 : c4 < 2 ^ 64 :=
    xor_lt64 (xor_lt64 (xor_lt64 s.a4.toFin.isLt s.a9.toFin.isLt)
                       (xor_lt64 s.a14.toFin.isLt s.a19.toFin.isLt)) s.a24.toFin.isLt
  have hd0 : d0 < 2 ^ 64 := xor_lt64 hc4 (rotl64Nat_lt hc1)
  have hd1 : d1 < 2 ^ 64 := xor_lt64 hc0 (rotl64Nat_lt hc2)
  have hd2 : d2 < 2 ^ 64 := xor_lt64 hc1 (rotl64Nat_lt hc3)
  have hd3 : d3 < 2 ^ 64 := xor_lt64 hc2 (rotl64Nat_lt hc4)
  have hd4 : d4 < 2 ^ 64 := xor_lt64 hc3 (rotl64Nat_lt hc0)
  have hb0  : b0  < 2 ^ 64 := xor_lt64 s.a0.toFin.isLt hd0
  have hb1  : b1  < 2 ^ 64 := rotl64Nat_lt (xor_lt64 s.a6.toFin.isLt hd1)
  have hb2  : b2  < 2 ^ 64 := rotl64Nat_lt (xor_lt64 s.a12.toFin.isLt hd2)
  have hb3  : b3  < 2 ^ 64 := rotl64Nat_lt (xor_lt64 s.a18.toFin.isLt hd3)
  have hb4  : b4  < 2 ^ 64 := rotl64Nat_lt (xor_lt64 s.a24.toFin.isLt hd4)
  have hb5  : b5  < 2 ^ 64 := rotl64Nat_lt (xor_lt64 s.a3.toFin.isLt hd3)
  have hb6  : b6  < 2 ^ 64 := rotl64Nat_lt (xor_lt64 s.a9.toFin.isLt hd4)
  have hb7  : b7  < 2 ^ 64 := rotl64Nat_lt (xor_lt64 s.a10.toFin.isLt hd0)
  have hb8  : b8  < 2 ^ 64 := rotl64Nat_lt (xor_lt64 s.a16.toFin.isLt hd1)
  have hb9  : b9  < 2 ^ 64 := rotl64Nat_lt (xor_lt64 s.a22.toFin.isLt hd2)
  have hb10 : b10 < 2 ^ 64 := rotl64Nat_lt (xor_lt64 s.a1.toFin.isLt hd1)
  have hb11 : b11 < 2 ^ 64 := rotl64Nat_lt (xor_lt64 s.a7.toFin.isLt hd2)
  have hb12 : b12 < 2 ^ 64 := rotl64Nat_lt (xor_lt64 s.a13.toFin.isLt hd3)
  have hb13 : b13 < 2 ^ 64 := rotl64Nat_lt (xor_lt64 s.a19.toFin.isLt hd4)
  have hb14 : b14 < 2 ^ 64 := rotl64Nat_lt (xor_lt64 s.a20.toFin.isLt hd0)
  have hb15 : b15 < 2 ^ 64 := rotl64Nat_lt (xor_lt64 s.a4.toFin.isLt hd4)
  have hb16 : b16 < 2 ^ 64 := rotl64Nat_lt (xor_lt64 s.a5.toFin.isLt hd0)
  have hb17 : b17 < 2 ^ 64 := rotl64Nat_lt (xor_lt64 s.a11.toFin.isLt hd1)
  have hb18 : b18 < 2 ^ 64 := rotl64Nat_lt (xor_lt64 s.a17.toFin.isLt hd2)
  have hb19 : b19 < 2 ^ 64 := rotl64Nat_lt (xor_lt64 s.a23.toFin.isLt hd3)
  have hb20 : b20 < 2 ^ 64 := rotl64Nat_lt (xor_lt64 s.a2.toFin.isLt hd2)
  have hb21 : b21 < 2 ^ 64 := rotl64Nat_lt (xor_lt64 s.a8.toFin.isLt hd3)
  have hb22 : b22 < 2 ^ 64 := rotl64Nat_lt (xor_lt64 s.a14.toFin.isLt hd4)
  have hb23 : b23 < 2 ^ 64 := rotl64Nat_lt (xor_lt64 s.a15.toFin.isLt hd0)
  have hb24 : b24 < 2 ^ 64 := rotl64Nat_lt (xor_lt64 s.a21.toFin.isLt hd1)
  -- χ and ι
  { a0  := BitVec.ofFin ⟨Nat.xor (chiLaneNat b0 b1 b2) rc.toFin.val,
                         xor_lt64 (chiLaneNat_lt hb0 hb2) rc.toFin.isLt⟩
    a1  := BitVec.ofFin ⟨chiLaneNat b1  b2  b3,  chiLaneNat_lt hb1  hb3⟩
    a2  := BitVec.ofFin ⟨chiLaneNat b2  b3  b4,  chiLaneNat_lt hb2  hb4⟩
    a3  := BitVec.ofFin ⟨chiLaneNat b3  b4  b0,  chiLaneNat_lt hb3  hb0⟩
    a4  := BitVec.ofFin ⟨chiLaneNat b4  b0  b1,  chiLaneNat_lt hb4  hb1⟩
    a5  := BitVec.ofFin ⟨chiLaneNat b5  b6  b7,  chiLaneNat_lt hb5  hb7⟩
    a6  := BitVec.ofFin ⟨chiLaneNat b6  b7  b8,  chiLaneNat_lt hb6  hb8⟩
    a7  := BitVec.ofFin ⟨chiLaneNat b7  b8  b9,  chiLaneNat_lt hb7  hb9⟩
    a8  := BitVec.ofFin ⟨chiLaneNat b8  b9  b5,  chiLaneNat_lt hb8  hb5⟩
    a9  := BitVec.ofFin ⟨chiLaneNat b9  b5  b6,  chiLaneNat_lt hb9  hb6⟩
    a10 := BitVec.ofFin ⟨chiLaneNat b10 b11 b12, chiLaneNat_lt hb10 hb12⟩
    a11 := BitVec.ofFin ⟨chiLaneNat b11 b12 b13, chiLaneNat_lt hb11 hb13⟩
    a12 := BitVec.ofFin ⟨chiLaneNat b12 b13 b14, chiLaneNat_lt hb12 hb14⟩
    a13 := BitVec.ofFin ⟨chiLaneNat b13 b14 b10, chiLaneNat_lt hb13 hb10⟩
    a14 := BitVec.ofFin ⟨chiLaneNat b14 b10 b11, chiLaneNat_lt hb14 hb11⟩
    a15 := BitVec.ofFin ⟨chiLaneNat b15 b16 b17, chiLaneNat_lt hb15 hb17⟩
    a16 := BitVec.ofFin ⟨chiLaneNat b16 b17 b18, chiLaneNat_lt hb16 hb18⟩
    a17 := BitVec.ofFin ⟨chiLaneNat b17 b18 b19, chiLaneNat_lt hb17 hb19⟩
    a18 := BitVec.ofFin ⟨chiLaneNat b18 b19 b15, chiLaneNat_lt hb18 hb15⟩
    a19 := BitVec.ofFin ⟨chiLaneNat b19 b15 b16, chiLaneNat_lt hb19 hb16⟩
    a20 := BitVec.ofFin ⟨chiLaneNat b20 b21 b22, chiLaneNat_lt hb20 hb22⟩
    a21 := BitVec.ofFin ⟨chiLaneNat b21 b22 b23, chiLaneNat_lt hb21 hb23⟩
    a22 := BitVec.ofFin ⟨chiLaneNat b22 b23 b24, chiLaneNat_lt hb22 hb24⟩
    a23 := BitVec.ofFin ⟨chiLaneNat b23 b24 b20, chiLaneNat_lt hb23 hb20⟩
    a24 := BitVec.ofFin ⟨chiLaneNat b24 b20 b21, chiLaneNat_lt hb24 hb21⟩ }

/-- Full 24-round Keccak-f[1600] permutation, unrolled for kernel reduction. -/
def keccakF (s : State25) : State25 :=
  let s := round s 0x0000000000000001#64
  let s := round s 0x0000000000008082#64
  let s := round s 0x800000000000808a#64
  let s := round s 0x8000000080008000#64
  let s := round s 0x000000000000808b#64
  let s := round s 0x0000000080000001#64
  let s := round s 0x8000000080008081#64
  let s := round s 0x8000000000008009#64
  let s := round s 0x000000000000008a#64
  let s := round s 0x0000000000000088#64
  let s := round s 0x0000000080008009#64
  let s := round s 0x000000008000000a#64
  let s := round s 0x000000008000808b#64
  let s := round s 0x800000000000008b#64
  let s := round s 0x8000000000008089#64
  let s := round s 0x8000000000008003#64
  let s := round s 0x8000000000008002#64
  let s := round s 0x8000000000000080#64
  let s := round s 0x000000000000800a#64
  let s := round s 0x800000008000000a#64
  let s := round s 0x8000000080008081#64
  let s := round s 0x8000000000008080#64
  let s := round s 0x0000000080000001#64
  round s 0x8000000080008008#64

/-- Pack 8 little-endian bytes into one 64-bit lane. -/
@[inline] def packLane (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : BitVec 64 :=
  BitVec.ofNat 64
    (Nat.lor
      (Nat.lor (Nat.lor b0.toNat (Nat.shiftLeft b1.toNat 8))
               (Nat.lor (Nat.shiftLeft b2.toNat 16) (Nat.shiftLeft b3.toNat 24)))
      (Nat.lor (Nat.lor (Nat.shiftLeft b4.toNat 32) (Nat.shiftLeft b5.toNat 40))
               (Nat.lor (Nat.shiftLeft b6.toNat 48) (Nat.shiftLeft b7.toNat 56))))

/-- Peel one byte from a byte list, defaulting to `0` on empty input. -/
@[inline] def peelByte : List UInt8 → UInt8 × List UInt8
  | b :: rest => (b, rest)
  | [] => (0, [])

/-- Peel 8 bytes as a little-endian 64-bit lane, zero-padding past end of list. -/
def peelLane : List UInt8 → BitVec 64 × List UInt8
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    (packLane b0 b1 b2 b3 b4 b5 b6 b7, rest)
  | xs =>
    let (b0, xs) := peelByte xs
    let (b1, xs) := peelByte xs
    let (b2, xs) := peelByte xs
    let (b3, xs) := peelByte xs
    let (b4, xs) := peelByte xs
    let (b5, xs) := peelByte xs
    let (b6, xs) := peelByte xs
    let (b7, xs) := peelByte xs
    (packLane b0 b1 b2 b3 b4 b5 b6 b7, xs)

/-- Absorb one 136-byte (17-lane) rate block into `s`, apply `keccakF`, and return the remaining
    bytes (`xs.drop 136`). -/
def absorbOneBlock (s : State25) (xs : List UInt8) : State25 × List UInt8 :=
  let (l0,  xs) := peelLane xs
  let (l1,  xs) := peelLane xs
  let (l2,  xs) := peelLane xs
  let (l3,  xs) := peelLane xs
  let (l4,  xs) := peelLane xs
  let (l5,  xs) := peelLane xs
  let (l6,  xs) := peelLane xs
  let (l7,  xs) := peelLane xs
  let (l8,  xs) := peelLane xs
  let (l9,  xs) := peelLane xs
  let (l10, xs) := peelLane xs
  let (l11, xs) := peelLane xs
  let (l12, xs) := peelLane xs
  let (l13, xs) := peelLane xs
  let (l14, xs) := peelLane xs
  let (l15, xs) := peelLane xs
  let (l16, xs) := peelLane xs
  let s' : State25 :=
    { s with
      a0  := s.a0  ^^^ l0,  a1  := s.a1  ^^^ l1,  a2  := s.a2  ^^^ l2,  a3  := s.a3  ^^^ l3
      a4  := s.a4  ^^^ l4,  a5  := s.a5  ^^^ l5,  a6  := s.a6  ^^^ l6,  a7  := s.a7  ^^^ l7
      a8  := s.a8  ^^^ l8,  a9  := s.a9  ^^^ l9,  a10 := s.a10 ^^^ l10, a11 := s.a11 ^^^ l11
      a12 := s.a12 ^^^ l12, a13 := s.a13 ^^^ l13, a14 := s.a14 ^^^ l14, a15 := s.a15 ^^^ l15
      a16 := s.a16 ^^^ l16 }
  (keccakF s', xs)

/-- Suffix of `n` zero bytes followed by the final `0x80` delimiter byte. -/
def padZeros : Nat → List UInt8
  | 0 => [0x80]
  | n + 1 => 0 :: padZeros n

/-- Pad a final partial block (`rem.length < k`) to exactly `k` bytes with Keccak `pad10*1`
    (`0x01 || 0x00* || 0x80`, or `0x81` when one padding byte remains), lazily one cons cell at a
    time so kernel reduction stays O(1) in stack depth. -/
def padFinal : List UInt8 → Nat → List UInt8
  | _, 0 => []
  | _, 1 => [0x81]
  | [], n + 2 => 0x01 :: padZeros n
  | b :: bs, n + 2 => b :: padFinal bs (n + 1)

/-- Tail-recursive count of full 136-byte (17-lane) blocks in `xs`, matching `lanes` strictly on
    every 8-byte step so kernel WHNF depth is O(1) even for multi-block inputs. -/
def countBlocksAux : List UInt8 → Nat → Nat → Nat
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: xs, 16, blocks =>
    countBlocksAux xs 0 (blocks + 1)
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: xs, lanes, blocks =>
    countBlocksAux xs (lanes + 1) blocks
  | _, _, blocks => blocks

/-- Absorb `n` full 136-byte blocks from `xs`, then pad and absorb the final partial block. -/
def absorbLoop : Nat → State25 → List UInt8 → State25
  | 0, s, rem => (absorbOneBlock s (padFinal rem rateBytes)).1
  | n + 1, s, xs =>
    let (s', rest) := absorbOneBlock s xs
    absorbLoop n s' rest

/-- Extract one byte at bit offset `shift` from a 64-bit lane. -/
@[inline] def byteOfLane (w : BitVec 64) (shift : Nat) : UInt8 :=
  UInt8.ofNat (Nat.shiftRight w.toFin.val shift)

/-- Squeeze the 32-byte (256-bit) little-endian digest from lanes `a0..a3`. -/
def digestState (s : State25) : List UInt8 :=
  [ byteOfLane s.a0 0,  byteOfLane s.a0 8,  byteOfLane s.a0 16, byteOfLane s.a0 24
  , byteOfLane s.a0 32, byteOfLane s.a0 40, byteOfLane s.a0 48, byteOfLane s.a0 56
  , byteOfLane s.a1 0,  byteOfLane s.a1 8,  byteOfLane s.a1 16, byteOfLane s.a1 24
  , byteOfLane s.a1 32, byteOfLane s.a1 40, byteOfLane s.a1 48, byteOfLane s.a1 56
  , byteOfLane s.a2 0,  byteOfLane s.a2 8,  byteOfLane s.a2 16, byteOfLane s.a2 24
  , byteOfLane s.a2 32, byteOfLane s.a2 40, byteOfLane s.a2 48, byteOfLane s.a2 56
  , byteOfLane s.a3 0,  byteOfLane s.a3 8,  byteOfLane s.a3 16, byteOfLane s.a3 24
  , byteOfLane s.a3 32, byteOfLane s.a3 40, byteOfLane s.a3 48, byteOfLane s.a3 56
  ]

/-- Keccak-256 over a byte list, returning a 32-byte digest list. -/
def keccak256Bytes (msg : List UInt8) : List UInt8 :=
  digestState (absorbLoop (countBlocksAux msg 0 0) zeroState msg)

/-- Ethereum Keccak-256 over a `ByteArray`, returning a 32-byte `ByteArray`. -/
def keccak256 (msg : ByteArray) : ByteArray :=
  ⟨⟨keccak256Bytes msg.data.toList⟩⟩

/-- Decode a big-endian byte list into a `Nat`. -/
def bytesToNatBE (bs : List UInt8) : Nat :=
  bs.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- Ethereum Keccak-256 decoded as a big-endian 256-bit `Nat`. -/
def keccak256Nat (msg : ByteArray) : Nat :=
  bytesToNatBE (keccak256Bytes msg.data.toList)

/-- `keccak256Bytes` always produces exactly 32 bytes. -/
theorem keccak256Bytes_length (msg : List UInt8) : (keccak256Bytes msg).length = 32 := rfl

/-- `keccak256` always produces a 32-byte `ByteArray`. -/
theorem keccak256_size (msg : ByteArray) : (keccak256 msg).size = 32 := rfl

end Keccak256

end SpongeHash

end EvmYul
