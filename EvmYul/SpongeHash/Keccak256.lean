/-!
# Pure, total, kernel-reducible Keccak-256 (`Init`-only)

Implements Ethereum's Keccak-256 (`KECCAK[512](M, 256)` from NIST FIPS 202 with
the original `0x01 ... 0x80` Keccak padding, no SHA-3 domain suffix) with zero
external imports (`Init` only).

The kernel-facing implementation (`keccak256`) unrolls the 25-lane state into
`Internal.State25` over `BitVec 64` and runs each round directly on raw `Nat`
lane values via `BitVec.ofFin`, so concrete inputs reduce cleanly by kernel
`rfl` at default `maxRecDepth` and `maxHeartbeats`.

For runtime execution (`#eval` and compiled binaries), `@[csimp]` replaces
`keccak256` with `keccak256Fast`, which keeps all 25 lanes in unboxed `UInt64`
values and reads directly from the input `ByteArray` without `List UInt8`
conversion. The equivalence `keccak256 = keccak256Fast` is proved here using
only standard axioms (`propext`, `Quot.sound`).

Machine-checked equivalence with the FIPS 202 specification lives in
`EvmYul.SpongeHash.Keccak256Proof` and `EvmYul.Specs.PureKeccak256`.
-/

namespace EvmYul

namespace SpongeHash

namespace Keccak256

/-- Keccak-256 sponge rate in bytes (`1088 / 8 = 136`). -/
def rateBytes : Nat := 136

namespace Internal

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

private theorem shiftLeft_u8_lt64 (b : UInt8) {k : Nat} (hk : k ≤ 56) :
    Nat.shiftLeft b.toNat k < 2 ^ 64 := by
  change b.toNat <<< k < 2 ^ 64
  rw [Nat.shiftLeft_eq]
  have hb : b.toNat < 2 ^ 8 := b.toBitVec.isLt
  have hpow : 2 ^ 8 * 2 ^ k ≤ 2 ^ 64 := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos k)) hpow

private theorem packLane_lt (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    Nat.lor
      (Nat.lor (Nat.lor b0.toNat (Nat.shiftLeft b1.toNat 8))
               (Nat.lor (Nat.shiftLeft b2.toNat 16) (Nat.shiftLeft b3.toNat 24)))
      (Nat.lor (Nat.lor (Nat.shiftLeft b4.toNat 32) (Nat.shiftLeft b5.toNat 40))
               (Nat.lor (Nat.shiftLeft b6.toNat 48) (Nat.shiftLeft b7.toNat 56))) < 2 ^ 64 :=
  lor_lt64
    (lor_lt64 (lor_lt64 (Nat.lt_trans b0.toBitVec.isLt (by decide)) (shiftLeft_u8_lt64 b1 (by decide)))
              (lor_lt64 (shiftLeft_u8_lt64 b2 (by decide)) (shiftLeft_u8_lt64 b3 (by decide))))
    (lor_lt64 (lor_lt64 (shiftLeft_u8_lt64 b4 (by decide)) (shiftLeft_u8_lt64 b5 (by decide)))
              (lor_lt64 (shiftLeft_u8_lt64 b6 (by decide)) (shiftLeft_u8_lt64 b7 (by decide))))

/-- Pack 8 little-endian bytes into one 64-bit lane via `BitVec.ofFin` (no `% 2 ^ 64` reduction). -/
@[inline] def packLane (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : BitVec 64 :=
  BitVec.ofFin
    ⟨Nat.lor
      (Nat.lor (Nat.lor b0.toNat (Nat.shiftLeft b1.toNat 8))
               (Nat.lor (Nat.shiftLeft b2.toNat 16) (Nat.shiftLeft b3.toNat 24)))
      (Nat.lor (Nat.lor (Nat.shiftLeft b4.toNat 32) (Nat.shiftLeft b5.toNat 40))
               (Nat.lor (Nat.shiftLeft b6.toNat 48) (Nat.shiftLeft b7.toNat 56))),
      packLane_lt b0 b1 b2 b3 b4 b5 b6 b7⟩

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

theorem countBlocksAux_eq (xs : List UInt8) (lanes blocks : Nat) (hl : lanes < 17) :
    countBlocksAux xs lanes blocks = blocks + (lanes * 8 + xs.length) / 136 := by
  match xs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    by_cases h16 : lanes = 16
    · subst h16
      simp only [countBlocksAux, List.length_cons]
      rw [countBlocksAux_eq rest 0 (blocks + 1) (by omega)]
      omega
    · have hlt : lanes + 1 < 17 := by omega
      have heq : countBlocksAux (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) lanes blocks =
          countBlocksAux rest (lanes + 1) blocks := by
        match lanes, h16 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
        | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
        | n + 17, _ => omega
      rw [heq, countBlocksAux_eq rest (lanes + 1) blocks hlt]
      simp only [List.length_cons]
      omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
  | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
    simp only [countBlocksAux, List.length_cons, List.length_nil]
    omega
termination_by xs.length

private theorem padZeros_length (n : Nat) : (padZeros n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [padZeros, ih]

private theorem padZeros_getD (n i : Nat) (hi : i < n + 1) :
    (padZeros n).getD i 0 = if i = n then 0x80 else 0 := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst this
    rfl
  | succ n ih =>
    rcases i with _ | i
    · rfl
    · simp only [padZeros, List.getD_cons_succ, ih i (by omega), Nat.succ.injEq]

theorem padFinal_length (rem : List UInt8) (k : Nat) (hrem : rem.length < k) :
    (padFinal rem k).length = k := by
  induction k generalizing rem with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [padFinal]
    | succ k =>
      cases rem with
      | nil => simp [padFinal, padZeros_length]
      | cons b bs =>
        simp only [padFinal, List.length_cons]
        rw [ih bs (by simp at hrem; omega)]

theorem padFinal_getD (rem : List UInt8) (k i : Nat)
    (hrem : rem.length < k) (hi : i < k) :
    (padFinal rem k).getD i 0 =
      rem.getD i 0 ||| (if i = rem.length then 0x01 else 0) ||| (if i + 1 = k then 0x80 else 0) := by
  induction k generalizing rem i with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      cases rem with
      | nil =>
        have : i = 0 := by omega
        subst this
        decide
      | cons _ _ => simp at hrem
    | succ k =>
      cases rem with
      | nil =>
        rcases i with _ | i
        · simp [padFinal]
        · simp only [padFinal, List.getD_cons_succ, padZeros_getD k i (by omega),
            List.length_nil, List.getD_nil]
          by_cases h : i = k
          · subst h; simp
          · simp [h]
      | cons b bs =>
        rcases i with _ | i
        · simp [padFinal]
        · simp only [padFinal, List.getD_cons_succ, List.length_cons]
          rw [ih bs i (by simp at hrem; omega) (by omega)]
          simp only [Nat.succ.injEq]

end Internal

/-- Keccak-256 over a byte list, returning a 32-byte digest list. -/
def keccak256Bytes (msg : List UInt8) : List UInt8 :=
  Internal.digestState (Internal.absorbLoop (Internal.countBlocksAux msg 0 0) Internal.zeroState msg)

/-- Ethereum Keccak-256 over a `ByteArray`, returning a 32-byte `ByteArray`. -/
def keccak256 (msg : ByteArray) : ByteArray :=
  ⟨⟨keccak256Bytes msg.data.toList⟩⟩

/-- Decode a big-endian byte list into a `Nat`. -/
def bytesToNatBE (bs : List UInt8) : Nat :=
  bs.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- `keccak256Bytes` always produces exactly 32 bytes. -/
theorem keccak256Bytes_length (msg : List UInt8) : (keccak256Bytes msg).length = 32 := rfl

/-- `keccak256` always produces a 32-byte `ByteArray`. -/
theorem keccak256_size (msg : ByteArray) : (keccak256 msg).size = 32 := rfl

/-! ## Fast runtime implementation (`UInt64` lanes + direct `ByteArray` indexing) -/

/-- Unrolled 25-lane Keccak-f[1600] state over unboxed `UInt64` lanes. -/
private structure State25Fast where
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

private def zeroStateFast : State25Fast :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

@[inline] private def rotl64U64 (x k : UInt64) : UInt64 :=
  (x <<< k) ||| (x >>> (64 - k))

@[inline] private def xor5U64 (u0 u1 u2 u3 u4 : UInt64) : UInt64 :=
  ((u0 ^^^ u1) ^^^ (u2 ^^^ u3)) ^^^ u4

@[inline] private def chiLaneU64 (b0 b1 b2 : UInt64) : UInt64 :=
  b0 ^^^ ((~~~b1) &&& b2)

private def roundFast (s : State25Fast) (rc : UInt64) : State25Fast :=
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

private def keccakFFast (s : State25Fast) : State25Fast :=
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

@[inline] private def packLaneU64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  ((b0.toUInt64 ||| (b1.toUInt64 <<< 8)) ||| ((b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24))) |||
  (((b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40)) ||| ((b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)))

@[inline] private def packLaneAt (msg : ByteArray) (off : Nat) (h : off + 8 ≤ msg.size) : UInt64 :=
  packLaneU64
    (msg.get off       (by omega)) (msg.get (off + 1) (by omega))
    (msg.get (off + 2) (by omega)) (msg.get (off + 3) (by omega))
    (msg.get (off + 4) (by omega)) (msg.get (off + 5) (by omega))
    (msg.get (off + 6) (by omega)) (msg.get (off + 7) (by omega))

private def absorbFullBlockFast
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

private def absorbFullBlocks (msg : ByteArray) :
    (remaining : Nat) → (base : Nat) → (base + remaining * 136 ≤ msg.size) →
    State25Fast → State25Fast
  | 0, _, _, s => s
  | n + 1, base, hbase, s =>
    let s' := absorbFullBlockFast msg base (by omega) s
    absorbFullBlocks msg n (base + 136) (by omega) s'

@[inline] private def paddedByteAt (msg : ByteArray) (base k : Nat) : UInt8 :=
  let idx := base + k
  let b : UInt8 := if h : idx < msg.size then msg.get idx h else 0
  let b := if idx == msg.size then b ||| 0x01 else b
  if k == 135 then b ||| 0x80 else b

@[inline] private def packPaddedLane (msg : ByteArray) (base laneOff : Nat) : UInt64 :=
  packLaneU64
    (paddedByteAt msg base laneOff)       (paddedByteAt msg base (laneOff + 1))
    (paddedByteAt msg base (laneOff + 2)) (paddedByteAt msg base (laneOff + 3))
    (paddedByteAt msg base (laneOff + 4)) (paddedByteAt msg base (laneOff + 5))
    (paddedByteAt msg base (laneOff + 6)) (paddedByteAt msg base (laneOff + 7))

private def absorbFinalBlockFast (msg : ByteArray) (base : Nat) (s : State25Fast) : State25Fast :=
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

@[inline] private def byteOfU64 (w shift : UInt64) : UInt8 :=
  (w >>> shift).toUInt8

@[inline] private def pushLane (out : ByteArray) (w : UInt64) : ByteArray :=
  let out := out.push (byteOfU64 w 0)
  let out := out.push (byteOfU64 w 8)
  let out := out.push (byteOfU64 w 16)
  let out := out.push (byteOfU64 w 24)
  let out := out.push (byteOfU64 w 32)
  let out := out.push (byteOfU64 w 40)
  let out := out.push (byteOfU64 w 48)
  out.push (byteOfU64 w 56)

private def digestStateFast (s : State25Fast) : ByteArray :=
  let out := ByteArray.emptyWithCapacity 32
  let out := pushLane out s.a0
  let out := pushLane out s.a1
  let out := pushLane out s.a2
  pushLane out s.a3

/-- Fast runtime Ethereum Keccak-256 using unboxed `UInt64` lanes and direct `ByteArray` reads. -/
def keccak256Fast (msg : ByteArray) : ByteArray :=
  let blocks := msg.size / rateBytes
  let s := absorbFullBlocks msg blocks 0 (by change 0 + (msg.size / 136) * 136 ≤ msg.size; omega) zeroStateFast
  digestStateFast (absorbFinalBlockFast msg (blocks * rateBytes) s)

/-! ## Proof that `keccak256 = keccak256Fast` (`@[csimp]`) -/

private def State25Fast.toState25 (s : State25Fast) : Internal.State25 where
  a0  := s.a0.toBitVec;  a1  := s.a1.toBitVec;  a2  := s.a2.toBitVec
  a3  := s.a3.toBitVec;  a4  := s.a4.toBitVec
  a5  := s.a5.toBitVec;  a6  := s.a6.toBitVec;  a7  := s.a7.toBitVec
  a8  := s.a8.toBitVec;  a9  := s.a9.toBitVec
  a10 := s.a10.toBitVec; a11 := s.a11.toBitVec; a12 := s.a12.toBitVec
  a13 := s.a13.toBitVec; a14 := s.a14.toBitVec
  a15 := s.a15.toBitVec; a16 := s.a16.toBitVec; a17 := s.a17.toBitVec
  a18 := s.a18.toBitVec; a19 := s.a19.toBitVec
  a20 := s.a20.toBitVec; a21 := s.a21.toBitVec; a22 := s.a22.toBitVec
  a23 := s.a23.toBitVec; a24 := s.a24.toBitVec

private theorem toBitVec_eq_of_toNat {x : UInt64} {y : BitVec 64} (h : x.toNat = y.toFin.val) :
    x.toBitVec = y := by
  apply BitVec.eq_of_toNat_eq
  exact h

private theorem State25_ext {x y : Internal.State25}
    (h0  : x.a0  = y.a0)  (h1  : x.a1  = y.a1)  (h2  : x.a2  = y.a2)  (h3  : x.a3  = y.a3)
    (h4  : x.a4  = y.a4)  (h5  : x.a5  = y.a5)  (h6  : x.a6  = y.a6)  (h7  : x.a7  = y.a7)
    (h8  : x.a8  = y.a8)  (h9  : x.a9  = y.a9)  (h10 : x.a10 = y.a10) (h11 : x.a11 = y.a11)
    (h12 : x.a12 = y.a12) (h13 : x.a13 = y.a13) (h14 : x.a14 = y.a14) (h15 : x.a15 = y.a15)
    (h16 : x.a16 = y.a16) (h17 : x.a17 = y.a17) (h18 : x.a18 = y.a18) (h19 : x.a19 = y.a19)
    (h20 : x.a20 = y.a20) (h21 : x.a21 = y.a21) (h22 : x.a22 = y.a22) (h23 : x.a23 = y.a23)
    (h24 : x.a24 = y.a24) : x = y := by
  cases x; cases y
  simp only at *
  subst_vars; rfl

private theorem u64_not_toNat (a : UInt64) :
    (~~~a).toNat = Nat.xor a.toNat 0xffffffffffffffff := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h1 : (~~~a).toNat.testBit i = (~~~a.toBitVec).getLsbD i := by
    rw [← UInt64.toBitVec_not]; rfl
  have hbit : a.toBitVec.getLsbD i = a.toNat.testBit i := rfl
  rw [h1, BitVec.getLsbD_not, hbit,
      show Nat.xor a.toNat 0xffffffffffffffff = a.toNat ^^^ 0xffffffffffffffff from rfl,
      Nat.testBit_xor]
  by_cases hi : i < 64
  · have hm : (0xffffffffffffffff : Nat).testBit i = true := by
      have h : ∀ j : Fin 64, (0xffffffffffffffff : Nat).testBit j.val = true := by decide
      exact h ⟨i, hi⟩
    simp only [hi, decide_true, Bool.true_and, hm, Bool.xor_true]
  · have ha : a.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.toBitVec.isLt
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have hm : (0xffffffffffffffff : Nat).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0xffffffffffffffff < 2 ^ 64)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [hi, decide_false, Bool.false_and, ha, hm, Bool.false_xor]

private theorem u64_xor_toNat (x y : UInt64) : (x ^^^ y).toNat = Nat.xor x.toNat y.toNat :=
  UInt64.toNat_xor x y

private theorem u64_xor5_toNat (u0 u1 u2 u3 u4 : UInt64) :
    (xor5U64 u0 u1 u2 u3 u4).toNat =
      Internal.xor5Nat u0.toNat u1.toNat u2.toNat u3.toNat u4.toNat := by
  simp only [xor5U64, Internal.xor5Nat, u64_xor_toNat]

private theorem u64_rotl_toNat (x k : UInt64) (hk0 : 0 < k.toNat) (hk64 : k.toNat < 64) :
    (rotl64U64 x k).toNat = Internal.rotl64Nat x.toNat k.toNat := by
  have hsub : ((64 : UInt64) - k).toNat = 64 - k.toNat := by
    rw [UInt64.toNat_sub_of_le]
    · rfl
    · exact Nat.le_of_lt hk64
  have hsub_lt : 64 - k.toNat < 64 := by omega
  simp only [rotl64U64, Internal.rotl64Nat, UInt64.toNat_or, UInt64.toNat_shiftLeft,
    UInt64.toNat_shiftRight, hsub, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hsub_lt]
  rw [← Nat.and_two_pow_sub_one_eq_mod (x.toNat <<< k.toNat) 64]
  rfl

private theorem u64_chi_toNat (b0 b1 b2 : UInt64) :
    (chiLaneU64 b0 b1 b2).toNat = Internal.chiLaneNat b0.toNat b1.toNat b2.toNat := by
  simp only [chiLaneU64, Internal.chiLaneNat, u64_xor_toNat, UInt64.toNat_and, u64_not_toNat]
  rfl

private theorem roundFast_toState25 (s : State25Fast) (rc : UInt64) :
    (roundFast s rc).toState25 = Internal.round s.toState25 rc.toBitVec := by
  let a0  := s.a0;  let a1  := s.a1;  let a2  := s.a2;  let a3  := s.a3;  let a4  := s.a4
  let a5  := s.a5;  let a6  := s.a6;  let a7  := s.a7;  let a8  := s.a8;  let a9  := s.a9
  let a10 := s.a10; let a11 := s.a11; let a12 := s.a12; let a13 := s.a13; let a14 := s.a14
  let a15 := s.a15; let a16 := s.a16; let a17 := s.a17; let a18 := s.a18; let a19 := s.a19
  let a20 := s.a20; let a21 := s.a21; let a22 := s.a22; let a23 := s.a23; let a24 := s.a24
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
  let b0  := t0
  let b1  := rotl64U64 t6  44; let b2  := rotl64U64 t12 43; let b3  := rotl64U64 t18 21
  let b4  := rotl64U64 t24 14; let b5  := rotl64U64 t3  28; let b6  := rotl64U64 t9  20
  let b7  := rotl64U64 t10 3;  let b8  := rotl64U64 t16 45; let b9  := rotl64U64 t22 61
  let b10 := rotl64U64 t1  1;  let b11 := rotl64U64 t7  6;  let b12 := rotl64U64 t13 25
  let b13 := rotl64U64 t19 8;  let b14 := rotl64U64 t20 18; let b15 := rotl64U64 t4  27
  let b16 := rotl64U64 t5  36; let b17 := rotl64U64 t11 10; let b18 := rotl64U64 t17 15
  let b19 := rotl64U64 t23 56; let b20 := rotl64U64 t2  62; let b21 := rotl64U64 t8  55
  let b22 := rotl64U64 t14 39; let b23 := rotl64U64 t15 41; let b24 := rotl64U64 t21 2
  let c0' := Internal.xor5Nat a0.toNat a5.toNat a10.toNat a15.toNat a20.toNat
  let c1' := Internal.xor5Nat a1.toNat a6.toNat a11.toNat a16.toNat a21.toNat
  let c2' := Internal.xor5Nat a2.toNat a7.toNat a12.toNat a17.toNat a22.toNat
  let c3' := Internal.xor5Nat a3.toNat a8.toNat a13.toNat a18.toNat a23.toNat
  let c4' := Internal.xor5Nat a4.toNat a9.toNat a14.toNat a19.toNat a24.toNat
  let d0' := Nat.xor c4' (Internal.rotl64Nat c1' 1)
  let d1' := Nat.xor c0' (Internal.rotl64Nat c2' 1)
  let d2' := Nat.xor c1' (Internal.rotl64Nat c3' 1)
  let d3' := Nat.xor c2' (Internal.rotl64Nat c4' 1)
  let d4' := Nat.xor c3' (Internal.rotl64Nat c0' 1)
  let t0'  := Nat.xor a0.toNat  d0'; let t1'  := Nat.xor a1.toNat  d1'; let t2'  := Nat.xor a2.toNat  d2'
  let t3'  := Nat.xor a3.toNat  d3'; let t4'  := Nat.xor a4.toNat  d4'
  let t5'  := Nat.xor a5.toNat  d0'; let t6'  := Nat.xor a6.toNat  d1'; let t7'  := Nat.xor a7.toNat  d2'
  let t8'  := Nat.xor a8.toNat  d3'; let t9'  := Nat.xor a9.toNat  d4'
  let t10' := Nat.xor a10.toNat d0'; let t11' := Nat.xor a11.toNat d1'; let t12' := Nat.xor a12.toNat d2'
  let t13' := Nat.xor a13.toNat d3'; let t14' := Nat.xor a14.toNat d4'
  let t15' := Nat.xor a15.toNat d0'; let t16' := Nat.xor a16.toNat d1'; let t17' := Nat.xor a17.toNat d2'
  let t18' := Nat.xor a18.toNat d3'; let t19' := Nat.xor a19.toNat d4'
  let t20' := Nat.xor a20.toNat d0'; let t21' := Nat.xor a21.toNat d1'; let t22' := Nat.xor a22.toNat d2'
  let t23' := Nat.xor a23.toNat d3'; let t24' := Nat.xor a24.toNat d4'
  let b0'  := t0'
  let b1'  := Internal.rotl64Nat t6'  44; let b2'  := Internal.rotl64Nat t12' 43; let b3'  := Internal.rotl64Nat t18' 21
  let b4'  := Internal.rotl64Nat t24' 14; let b5'  := Internal.rotl64Nat t3'  28; let b6'  := Internal.rotl64Nat t9'  20
  let b7'  := Internal.rotl64Nat t10' 3;  let b8'  := Internal.rotl64Nat t16' 45; let b9'  := Internal.rotl64Nat t22' 61
  let b10' := Internal.rotl64Nat t1'  1;  let b11' := Internal.rotl64Nat t7'  6;  let b12' := Internal.rotl64Nat t13' 25
  let b13' := Internal.rotl64Nat t19' 8;  let b14' := Internal.rotl64Nat t20' 18; let b15' := Internal.rotl64Nat t4'  27
  let b16' := Internal.rotl64Nat t5'  36; let b17' := Internal.rotl64Nat t11' 10; let b18' := Internal.rotl64Nat t17' 15
  let b19' := Internal.rotl64Nat t23' 56; let b20' := Internal.rotl64Nat t2'  62; let b21' := Internal.rotl64Nat t8'  55
  let b22' := Internal.rotl64Nat t14' 39; let b23' := Internal.rotl64Nat t15' 41; let b24' := Internal.rotl64Nat t21' 2
  have hc0 : c0.toNat = c0' := u64_xor5_toNat ..
  have hc1 : c1.toNat = c1' := u64_xor5_toNat ..
  have hc2 : c2.toNat = c2' := u64_xor5_toNat ..
  have hc3 : c3.toNat = c3' := u64_xor5_toNat ..
  have hc4 : c4.toNat = c4' := u64_xor5_toNat ..
  have hd0 : d0.toNat = d0' := by rw [u64_xor_toNat, u64_rotl_toNat c1 1 (by decide) (by decide), hc4, hc1]; rfl
  have hd1 : d1.toNat = d1' := by rw [u64_xor_toNat, u64_rotl_toNat c2 1 (by decide) (by decide), hc0, hc2]; rfl
  have hd2 : d2.toNat = d2' := by rw [u64_xor_toNat, u64_rotl_toNat c3 1 (by decide) (by decide), hc1, hc3]; rfl
  have hd3 : d3.toNat = d3' := by rw [u64_xor_toNat, u64_rotl_toNat c4 1 (by decide) (by decide), hc2, hc4]; rfl
  have hd4 : d4.toNat = d4' := by rw [u64_xor_toNat, u64_rotl_toNat c0 1 (by decide) (by decide), hc3, hc0]; rfl
  have ht0  : t0.toNat  = t0'  := by rw [u64_xor_toNat, hd0]
  have ht1  : t1.toNat  = t1'  := by rw [u64_xor_toNat, hd1]
  have ht2  : t2.toNat  = t2'  := by rw [u64_xor_toNat, hd2]
  have ht3  : t3.toNat  = t3'  := by rw [u64_xor_toNat, hd3]
  have ht4  : t4.toNat  = t4'  := by rw [u64_xor_toNat, hd4]
  have ht5  : t5.toNat  = t5'  := by rw [u64_xor_toNat, hd0]
  have ht6  : t6.toNat  = t6'  := by rw [u64_xor_toNat, hd1]
  have ht7  : t7.toNat  = t7'  := by rw [u64_xor_toNat, hd2]
  have ht8  : t8.toNat  = t8'  := by rw [u64_xor_toNat, hd3]
  have ht9  : t9.toNat  = t9'  := by rw [u64_xor_toNat, hd4]
  have ht10 : t10.toNat = t10' := by rw [u64_xor_toNat, hd0]
  have ht11 : t11.toNat = t11' := by rw [u64_xor_toNat, hd1]
  have ht12 : t12.toNat = t12' := by rw [u64_xor_toNat, hd2]
  have ht13 : t13.toNat = t13' := by rw [u64_xor_toNat, hd3]
  have ht14 : t14.toNat = t14' := by rw [u64_xor_toNat, hd4]
  have ht15 : t15.toNat = t15' := by rw [u64_xor_toNat, hd0]
  have ht16 : t16.toNat = t16' := by rw [u64_xor_toNat, hd1]
  have ht17 : t17.toNat = t17' := by rw [u64_xor_toNat, hd2]
  have ht18 : t18.toNat = t18' := by rw [u64_xor_toNat, hd3]
  have ht19 : t19.toNat = t19' := by rw [u64_xor_toNat, hd4]
  have ht20 : t20.toNat = t20' := by rw [u64_xor_toNat, hd0]
  have ht21 : t21.toNat = t21' := by rw [u64_xor_toNat, hd1]
  have ht22 : t22.toNat = t22' := by rw [u64_xor_toNat, hd2]
  have ht23 : t23.toNat = t23' := by rw [u64_xor_toNat, hd3]
  have ht24 : t24.toNat = t24' := by rw [u64_xor_toNat, hd4]
  have hb0  : b0.toNat  = b0'  := ht0
  have hb1  : b1.toNat  = b1'  := by rw [u64_rotl_toNat t6  44 (by decide) (by decide), ht6]; rfl
  have hb2  : b2.toNat  = b2'  := by rw [u64_rotl_toNat t12 43 (by decide) (by decide), ht12]; rfl
  have hb3  : b3.toNat  = b3'  := by rw [u64_rotl_toNat t18 21 (by decide) (by decide), ht18]; rfl
  have hb4  : b4.toNat  = b4'  := by rw [u64_rotl_toNat t24 14 (by decide) (by decide), ht24]; rfl
  have hb5  : b5.toNat  = b5'  := by rw [u64_rotl_toNat t3  28 (by decide) (by decide), ht3]; rfl
  have hb6  : b6.toNat  = b6'  := by rw [u64_rotl_toNat t9  20 (by decide) (by decide), ht9]; rfl
  have hb7  : b7.toNat  = b7'  := by rw [u64_rotl_toNat t10 3  (by decide) (by decide), ht10]; rfl
  have hb8  : b8.toNat  = b8'  := by rw [u64_rotl_toNat t16 45 (by decide) (by decide), ht16]; rfl
  have hb9  : b9.toNat  = b9'  := by rw [u64_rotl_toNat t22 61 (by decide) (by decide), ht22]; rfl
  have hb10 : b10.toNat = b10' := by rw [u64_rotl_toNat t1  1  (by decide) (by decide), ht1]; rfl
  have hb11 : b11.toNat = b11' := by rw [u64_rotl_toNat t7  6  (by decide) (by decide), ht7]; rfl
  have hb12 : b12.toNat = b12' := by rw [u64_rotl_toNat t13 25 (by decide) (by decide), ht13]; rfl
  have hb13 : b13.toNat = b13' := by rw [u64_rotl_toNat t19 8  (by decide) (by decide), ht19]; rfl
  have hb14 : b14.toNat = b14' := by rw [u64_rotl_toNat t20 18 (by decide) (by decide), ht20]; rfl
  have hb15 : b15.toNat = b15' := by rw [u64_rotl_toNat t4  27 (by decide) (by decide), ht4]; rfl
  have hb16 : b16.toNat = b16' := by rw [u64_rotl_toNat t5  36 (by decide) (by decide), ht5]; rfl
  have hb17 : b17.toNat = b17' := by rw [u64_rotl_toNat t11 10 (by decide) (by decide), ht11]; rfl
  have hb18 : b18.toNat = b18' := by rw [u64_rotl_toNat t17 15 (by decide) (by decide), ht17]; rfl
  have hb19 : b19.toNat = b19' := by rw [u64_rotl_toNat t23 56 (by decide) (by decide), ht23]; rfl
  have hb20 : b20.toNat = b20' := by rw [u64_rotl_toNat t2  62 (by decide) (by decide), ht2]; rfl
  have hb21 : b21.toNat = b21' := by rw [u64_rotl_toNat t8  55 (by decide) (by decide), ht8]; rfl
  have hb22 : b22.toNat = b22' := by rw [u64_rotl_toNat t14 39 (by decide) (by decide), ht14]; rfl
  have hb23 : b23.toNat = b23' := by rw [u64_rotl_toNat t15 41 (by decide) (by decide), ht15]; rfl
  have hb24 : b24.toNat = b24' := by rw [u64_rotl_toNat t21 2  (by decide) (by decide), ht21]; rfl
  apply State25_ext
  · exact toBitVec_eq_of_toNat (show (chiLaneU64 b0  b1  b2  ^^^ rc).toNat =
      Nat.xor (Internal.chiLaneNat b0' b1' b2') rc.toNat by rw [u64_xor_toNat, u64_chi_toNat, hb0, hb1, hb2])
  · exact toBitVec_eq_of_toNat (show (chiLaneU64 b1  b2  b3).toNat  = Internal.chiLaneNat b1'  b2'  b3'  by rw [u64_chi_toNat, hb1,  hb2,  hb3])
  · exact toBitVec_eq_of_toNat (show (chiLaneU64 b2  b3  b4).toNat  = Internal.chiLaneNat b2'  b3'  b4'  by rw [u64_chi_toNat, hb2,  hb3,  hb4])
  · exact toBitVec_eq_of_toNat (show (chiLaneU64 b3  b4  b0).toNat  = Internal.chiLaneNat b3'  b4'  b0'  by rw [u64_chi_toNat, hb3,  hb4,  hb0])
  · exact toBitVec_eq_of_toNat (show (chiLaneU64 b4  b0  b1).toNat  = Internal.chiLaneNat b4'  b0'  b1'  by rw [u64_chi_toNat, hb4,  hb0,  hb1])
  · exact toBitVec_eq_of_toNat (show (chiLaneU64 b5  b6  b7).toNat  = Internal.chiLaneNat b5'  b6'  b7'  by rw [u64_chi_toNat, hb5,  hb6,  hb7])
  · exact toBitVec_eq_of_toNat (show (chiLaneU64 b6  b7  b8).toNat  = Internal.chiLaneNat b6'  b7'  b8'  by rw [u64_chi_toNat, hb6,  hb7,  hb8])
  · exact toBitVec_eq_of_toNat (show (chiLaneU64 b7  b8  b9).toNat  = Internal.chiLaneNat b7'  b8'  b9'  by rw [u64_chi_toNat, hb7,  hb8,  hb9])
  · exact toBitVec_eq_of_toNat (show (chiLaneU64 b8  b9  b5).toNat  = Internal.chiLaneNat b8'  b9'  b5'  by rw [u64_chi_toNat, hb8,  hb9,  hb5])
  · exact toBitVec_eq_of_toNat (show (chiLaneU64 b9  b5  b6).toNat  = Internal.chiLaneNat b9'  b5'  b6'  by rw [u64_chi_toNat, hb9,  hb5,  hb6])
  · exact toBitVec_eq_of_toNat (show (chiLaneU64 b10 b11 b12).toNat = Internal.chiLaneNat b10' b11' b12' by rw [u64_chi_toNat, hb10, hb11, hb12])
  · exact toBitVec_eq_of_toNat (show (chiLaneU64 b11 b12 b13).toNat = Internal.chiLaneNat b11' b12' b13' by rw [u64_chi_toNat, hb11, hb12, hb13])
  · exact toBitVec_eq_of_toNat (show (chiLaneU64 b12 b13 b14).toNat = Internal.chiLaneNat b12' b13' b14' by rw [u64_chi_toNat, hb12, hb13, hb14])
  · exact toBitVec_eq_of_toNat (show (chiLaneU64 b13 b14 b10).toNat = Internal.chiLaneNat b13' b14' b10' by rw [u64_chi_toNat, hb13, hb14, hb10])
  · exact toBitVec_eq_of_toNat (show (chiLaneU64 b14 b10 b11).toNat = Internal.chiLaneNat b14' b10' b11' by rw [u64_chi_toNat, hb14, hb10, hb11])
  · exact toBitVec_eq_of_toNat (show (chiLaneU64 b15 b16 b17).toNat = Internal.chiLaneNat b15' b16' b17' by rw [u64_chi_toNat, hb15, hb16, hb17])
  · exact toBitVec_eq_of_toNat (show (chiLaneU64 b16 b17 b18).toNat = Internal.chiLaneNat b16' b17' b18' by rw [u64_chi_toNat, hb16, hb17, hb18])
  · exact toBitVec_eq_of_toNat (show (chiLaneU64 b17 b18 b19).toNat = Internal.chiLaneNat b17' b18' b19' by rw [u64_chi_toNat, hb17, hb18, hb19])
  · exact toBitVec_eq_of_toNat (show (chiLaneU64 b18 b19 b15).toNat = Internal.chiLaneNat b18' b19' b15' by rw [u64_chi_toNat, hb18, hb19, hb15])
  · exact toBitVec_eq_of_toNat (show (chiLaneU64 b19 b15 b16).toNat = Internal.chiLaneNat b19' b15' b16' by rw [u64_chi_toNat, hb19, hb15, hb16])
  · exact toBitVec_eq_of_toNat (show (chiLaneU64 b20 b21 b22).toNat = Internal.chiLaneNat b20' b21' b22' by rw [u64_chi_toNat, hb20, hb21, hb22])
  · exact toBitVec_eq_of_toNat (show (chiLaneU64 b21 b22 b23).toNat = Internal.chiLaneNat b21' b22' b23' by rw [u64_chi_toNat, hb21, hb22, hb23])
  · exact toBitVec_eq_of_toNat (show (chiLaneU64 b22 b23 b24).toNat = Internal.chiLaneNat b22' b23' b24' by rw [u64_chi_toNat, hb22, hb23, hb24])
  · exact toBitVec_eq_of_toNat (show (chiLaneU64 b23 b24 b20).toNat = Internal.chiLaneNat b23' b24' b20' by rw [u64_chi_toNat, hb23, hb24, hb20])
  · exact toBitVec_eq_of_toNat (show (chiLaneU64 b24 b20 b21).toNat = Internal.chiLaneNat b24' b20' b21' by rw [u64_chi_toNat, hb24, hb20, hb21])

private theorem roundFast_step {s : State25Fast} {t : Internal.State25}
    {rc : UInt64} {rc' : BitVec 64} (hs : s.toState25 = t) (hrc : rc.toBitVec = rc') :
    (roundFast s rc).toState25 = Internal.round t rc' := by
  rw [roundFast_toState25, hs, hrc]

private theorem keccakFFast_toState25 (s : State25Fast) :
    (keccakFFast s).toState25 = Internal.keccakF s.toState25 := by
  unfold keccakFFast Internal.keccakF
  dsimp only
  repeat refine roundFast_step ?_ rfl
  rfl

private theorem u8_shl_u64_toNat (b : UInt8) (k : UInt64) (hk : k.toNat ≤ 56) :
    (b.toUInt64 <<< k).toNat = Nat.shiftLeft b.toNat k.toNat := by
  rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk (by decide))]
  exact Nat.mod_eq_of_lt (Internal.shiftLeft_u8_lt64 b hk)

private theorem packLaneU64_toBitVec (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (packLaneU64 b0 b1 b2 b3 b4 b5 b6 b7).toBitVec = Internal.packLane b0 b1 b2 b3 b4 b5 b6 b7 := by
  apply toBitVec_eq_of_toNat
  simp only [packLaneU64, UInt64.toNat_or, UInt8.toNat_toUInt64]
  rw [u8_shl_u64_toNat b1 8  (by decide), u8_shl_u64_toNat b2 16 (by decide),
      u8_shl_u64_toNat b3 24 (by decide), u8_shl_u64_toNat b4 32 (by decide),
      u8_shl_u64_toNat b5 40 (by decide), u8_shl_u64_toNat b6 48 (by decide),
      u8_shl_u64_toNat b7 56 (by decide)]
  rfl

private theorem byteArray_toList_length (msg : ByteArray) :
    msg.data.toList.length = msg.size :=
  Array.length_toList

private theorem byteArray_get_eq_toList (msg : ByteArray) (i : Nat) (hi : i < msg.size) :
    msg.get i hi = msg.data.toList[i]'(by rw [byteArray_toList_length]; exact hi) := by
  cases msg with
  | mk data =>
    cases data with
    | mk xs => rfl

private theorem drop_cons_of_lt (msg : ByteArray) (i : Nat) (hi : i < msg.size) :
    msg.data.toList.drop i = msg.get i hi :: msg.data.toList.drop (i + 1) := by
  have hi' : i < msg.data.toList.length := by rw [byteArray_toList_length]; exact hi
  rw [byteArray_get_eq_toList msg i hi, List.drop_eq_getElem_cons hi']

private theorem peelLane_drop_of_le (msg : ByteArray) (off : Nat) (h : off + 8 ≤ msg.size) :
    Internal.peelLane (msg.data.toList.drop off) =
      ((packLaneAt msg off h).toBitVec, msg.data.toList.drop (off + 8)) := by
  rw [drop_cons_of_lt msg off (by omega),
      drop_cons_of_lt msg (off + 1) (by omega),
      drop_cons_of_lt msg (off + 2) (by omega),
      drop_cons_of_lt msg (off + 3) (by omega),
      drop_cons_of_lt msg (off + 4) (by omega),
      drop_cons_of_lt msg (off + 5) (by omega),
      drop_cons_of_lt msg (off + 6) (by omega),
      drop_cons_of_lt msg (off + 7) (by omega)]
  simp only [Internal.peelLane, packLaneAt, packLaneU64_toBitVec]

private theorem absorbOneBlock_eq_of_peels (s : State25Fast)
    {xs0 xs1 xs2 xs3 xs4 xs5 xs6 xs7 xs8 xs9 xs10 xs11 xs12 xs13 xs14 xs15 xs16 xs17 : List UInt8}
    {l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 : UInt64}
    (h0  : Internal.peelLane xs0  = (l0.toBitVec,  xs1))
    (h1  : Internal.peelLane xs1  = (l1.toBitVec,  xs2))
    (h2  : Internal.peelLane xs2  = (l2.toBitVec,  xs3))
    (h3  : Internal.peelLane xs3  = (l3.toBitVec,  xs4))
    (h4  : Internal.peelLane xs4  = (l4.toBitVec,  xs5))
    (h5  : Internal.peelLane xs5  = (l5.toBitVec,  xs6))
    (h6  : Internal.peelLane xs6  = (l6.toBitVec,  xs7))
    (h7  : Internal.peelLane xs7  = (l7.toBitVec,  xs8))
    (h8  : Internal.peelLane xs8  = (l8.toBitVec,  xs9))
    (h9  : Internal.peelLane xs9  = (l9.toBitVec,  xs10))
    (h10 : Internal.peelLane xs10 = (l10.toBitVec, xs11))
    (h11 : Internal.peelLane xs11 = (l11.toBitVec, xs12))
    (h12 : Internal.peelLane xs12 = (l12.toBitVec, xs13))
    (h13 : Internal.peelLane xs13 = (l13.toBitVec, xs14))
    (h14 : Internal.peelLane xs14 = (l14.toBitVec, xs15))
    (h15 : Internal.peelLane xs15 = (l15.toBitVec, xs16))
    (h16 : Internal.peelLane xs16 = (l16.toBitVec, xs17)) :
    (keccakFFast
      { s with
        a0  := s.a0  ^^^ l0,  a1  := s.a1  ^^^ l1,  a2  := s.a2  ^^^ l2,  a3  := s.a3  ^^^ l3
        a4  := s.a4  ^^^ l4,  a5  := s.a5  ^^^ l5,  a6  := s.a6  ^^^ l6,  a7  := s.a7  ^^^ l7
        a8  := s.a8  ^^^ l8,  a9  := s.a9  ^^^ l9,  a10 := s.a10 ^^^ l10, a11 := s.a11 ^^^ l11
        a12 := s.a12 ^^^ l12, a13 := s.a13 ^^^ l13, a14 := s.a14 ^^^ l14, a15 := s.a15 ^^^ l15
        a16 := s.a16 ^^^ l16 }).toState25 =
      (Internal.absorbOneBlock s.toState25 xs0).1 ∧
    (Internal.absorbOneBlock s.toState25 xs0).2 = xs17 := by
  unfold Internal.absorbOneBlock
  rw [h0];  dsimp only
  rw [h1];  dsimp only
  rw [h2];  dsimp only
  rw [h3];  dsimp only
  rw [h4];  dsimp only
  rw [h5];  dsimp only
  rw [h6];  dsimp only
  rw [h7];  dsimp only
  rw [h8];  dsimp only
  rw [h9];  dsimp only
  rw [h10]; dsimp only
  rw [h11]; dsimp only
  rw [h12]; dsimp only
  rw [h13]; dsimp only
  rw [h14]; dsimp only
  rw [h15]; dsimp only
  rw [h16]; dsimp only
  refine ⟨?_, rfl⟩
  rw [keccakFFast_toState25]
  simp only [State25Fast.toState25, UInt64.toBitVec_xor]

private theorem absorbFullBlockFast_eq (msg : ByteArray) (base : Nat)
    (hbase : base + 136 ≤ msg.size) (s : State25Fast) :
    (absorbFullBlockFast msg base hbase s).toState25 =
      (Internal.absorbOneBlock s.toState25 (msg.data.toList.drop base)).1 ∧
    (Internal.absorbOneBlock s.toState25 (msg.data.toList.drop base)).2 =
      msg.data.toList.drop (base + 136) :=
  absorbOneBlock_eq_of_peels s
    (peelLane_drop_of_le msg base         (by omega))
    (peelLane_drop_of_le msg (base + 8)   (by omega))
    (peelLane_drop_of_le msg (base + 16)  (by omega))
    (peelLane_drop_of_le msg (base + 24)  (by omega))
    (peelLane_drop_of_le msg (base + 32)  (by omega))
    (peelLane_drop_of_le msg (base + 40)  (by omega))
    (peelLane_drop_of_le msg (base + 48)  (by omega))
    (peelLane_drop_of_le msg (base + 56)  (by omega))
    (peelLane_drop_of_le msg (base + 64)  (by omega))
    (peelLane_drop_of_le msg (base + 72)  (by omega))
    (peelLane_drop_of_le msg (base + 80)  (by omega))
    (peelLane_drop_of_le msg (base + 88)  (by omega))
    (peelLane_drop_of_le msg (base + 96)  (by omega))
    (peelLane_drop_of_le msg (base + 104) (by omega))
    (peelLane_drop_of_le msg (base + 112) (by omega))
    (peelLane_drop_of_le msg (base + 120) (by omega))
    (peelLane_drop_of_le msg (base + 128) (by omega))

private theorem list_drop_cons_of_lt (xs : List UInt8) (i : Nat) (hi : i < xs.length) :
    xs.drop i = xs.getD i 0 :: xs.drop (i + 1) := by
  have hget : xs.getD i 0 = xs[i]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [hget, List.drop_eq_getElem_cons hi]

private theorem paddedByteAt_eq_padFinal (msg : ByteArray) (base k : Nat)
    (hlo : base ≤ msg.size) (hhi : msg.size - base < 136) (hk : k < 136) :
    paddedByteAt msg base k = (Internal.padFinal (msg.data.toList.drop base) rateBytes).getD k 0 := by
  have hrem_len : (msg.data.toList.drop base).length = msg.size - base := by
    rw [List.length_drop, byteArray_toList_length]
  rw [rateBytes, Internal.padFinal_getD _ 136 k (by omega) hk, hrem_len]
  unfold paddedByteAt
  dsimp only
  have hget : (msg.data.toList.drop base).getD k 0 =
      if h : base + k < msg.size then msg.get (base + k) h else 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop]
    by_cases h : base + k < msg.size
    · have h' : base + k < msg.data.toList.length := by rw [byteArray_toList_length]; exact h
      rw [dite_eq_left h, List.getElem?_eq_getElem h', Option.getD_some, byteArray_get_eq_toList msg _ h]
    · have h' : msg.data.toList.length ≤ base + k := by rw [byteArray_toList_length]; omega
      rw [dite_eq_right h, List.getElem?_eq_none h', Option.getD_none]
  rw [hget]
  have heq1 : (base + k == msg.size) = decide (k = msg.size - base) := by
    by_cases h : k = msg.size - base
    · have heq : base + k = msg.size := by omega
      rw [beq_iff_eq.mpr heq, decide_eq_true h]
    · have hne : base + k ≠ msg.size := by omega
      rw [beq_eq_false_iff_ne.mpr hne, decide_eq_false h]
  have heq2 : (k == 135) = decide (k + 1 = 136) := by
    by_cases h : k + 1 = 136
    · have heq : k = 135 := by omega
      rw [beq_iff_eq.mpr heq, decide_eq_true h]
    · have hne : k ≠ 135 := by omega
      rw [beq_eq_false_iff_ne.mpr hne, decide_eq_false h]
  rw [heq1, heq2]
  by_cases h1 : k = msg.size - base <;> by_cases h2 : k + 1 = 136
  · simp only [decide_eq_true h1, decide_eq_true h2, ↓reduceIte, ite_eq_left h1, ite_eq_left h2]
  · simp only [decide_eq_true h1, decide_eq_false h2, Bool.false_eq_true, ↓reduceIte,
      ite_eq_left h1, ite_eq_right h2, UInt8.or_zero]
  · simp only [decide_eq_false h1, decide_eq_true h2, Bool.false_eq_true, ↓reduceIte,
      ite_eq_right h1, ite_eq_left h2, UInt8.or_zero]
  · simp only [decide_eq_false h1, decide_eq_false h2, Bool.false_eq_true, ↓reduceIte,
      ite_eq_right h1, ite_eq_right h2, UInt8.or_zero]

private theorem peelLane_padFinal (msg : ByteArray) (base laneOff : Nat)
    (hlo : base ≤ msg.size) (hhi : msg.size - base < 136) (hoff : laneOff + 8 ≤ 136) :
    Internal.peelLane ((Internal.padFinal (msg.data.toList.drop base) rateBytes).drop laneOff) =
      ((packPaddedLane msg base laneOff).toBitVec,
       (Internal.padFinal (msg.data.toList.drop base) rateBytes).drop (laneOff + 8)) := by
  let P := Internal.padFinal (msg.data.toList.drop base) rateBytes
  have hP_len : P.length = 136 := by
    apply Internal.padFinal_length
    rw [List.length_drop, byteArray_toList_length]
    exact hhi
  change Internal.peelLane (P.drop laneOff) = ((packPaddedLane msg base laneOff).toBitVec, P.drop (laneOff + 8))
  rw [list_drop_cons_of_lt P laneOff       (by omega),
      list_drop_cons_of_lt P (laneOff + 1) (by omega),
      list_drop_cons_of_lt P (laneOff + 2) (by omega),
      list_drop_cons_of_lt P (laneOff + 3) (by omega),
      list_drop_cons_of_lt P (laneOff + 4) (by omega),
      list_drop_cons_of_lt P (laneOff + 5) (by omega),
      list_drop_cons_of_lt P (laneOff + 6) (by omega),
      list_drop_cons_of_lt P (laneOff + 7) (by omega)]
  simp only [Internal.peelLane, packPaddedLane, packLaneU64_toBitVec]
  rw [paddedByteAt_eq_padFinal msg base laneOff       hlo hhi (by omega),
      paddedByteAt_eq_padFinal msg base (laneOff + 1) hlo hhi (by omega),
      paddedByteAt_eq_padFinal msg base (laneOff + 2) hlo hhi (by omega),
      paddedByteAt_eq_padFinal msg base (laneOff + 3) hlo hhi (by omega),
      paddedByteAt_eq_padFinal msg base (laneOff + 4) hlo hhi (by omega),
      paddedByteAt_eq_padFinal msg base (laneOff + 5) hlo hhi (by omega),
      paddedByteAt_eq_padFinal msg base (laneOff + 6) hlo hhi (by omega),
      paddedByteAt_eq_padFinal msg base (laneOff + 7) hlo hhi (by omega)]

private theorem absorbFinalBlockFast_eq (msg : ByteArray) (base : Nat)
    (hlo : base ≤ msg.size) (hhi : msg.size - base < 136) (s : State25Fast) :
    (absorbFinalBlockFast msg base s).toState25 =
      (Internal.absorbOneBlock s.toState25 (Internal.padFinal (msg.data.toList.drop base) rateBytes)).1 := by
  have h := absorbOneBlock_eq_of_peels s
    (peelLane_padFinal msg base 0   hlo hhi (by decide))
    (peelLane_padFinal msg base 8   hlo hhi (by decide))
    (peelLane_padFinal msg base 16  hlo hhi (by decide))
    (peelLane_padFinal msg base 24  hlo hhi (by decide))
    (peelLane_padFinal msg base 32  hlo hhi (by decide))
    (peelLane_padFinal msg base 40  hlo hhi (by decide))
    (peelLane_padFinal msg base 48  hlo hhi (by decide))
    (peelLane_padFinal msg base 56  hlo hhi (by decide))
    (peelLane_padFinal msg base 64  hlo hhi (by decide))
    (peelLane_padFinal msg base 72  hlo hhi (by decide))
    (peelLane_padFinal msg base 80  hlo hhi (by decide))
    (peelLane_padFinal msg base 88  hlo hhi (by decide))
    (peelLane_padFinal msg base 96  hlo hhi (by decide))
    (peelLane_padFinal msg base 104 hlo hhi (by decide))
    (peelLane_padFinal msg base 112 hlo hhi (by decide))
    (peelLane_padFinal msg base 120 hlo hhi (by decide))
    (peelLane_padFinal msg base 128 hlo hhi (by decide))
  simpa only [absorbFinalBlockFast, List.drop_zero] using h.1

private theorem absorbFullAndFinal_eq (msg : ByteArray) :
    ∀ (n base : Nat) (hbase : base + n * 136 ≤ msg.size),
      msg.size - (base + n * 136) < 136 →
      ∀ (s : State25Fast),
      (absorbFinalBlockFast msg (base + n * 136) (absorbFullBlocks msg n base hbase s)).toState25 =
        Internal.absorbLoop n s.toState25 (msg.data.toList.drop base)
  | 0, base, hbase, hrem, s => by
    simp only [Nat.zero_mul, Nat.add_zero] at hbase hrem ⊢
    exact absorbFinalBlockFast_eq msg base hbase hrem s
  | n + 1, base, hbase, hrem, s => by
    simp only [absorbFullBlocks, Internal.absorbLoop]
    have ⟨hblk, hrest⟩ := absorbFullBlockFast_eq msg base (by omega) s
    rw [← hblk, hrest]
    have hshift : base + (n + 1) * 136 = (base + 136) + n * 136 := by omega
    rw [hshift]
    exact absorbFullAndFinal_eq msg n (base + 136) (by omega) (by omega)
      (absorbFullBlockFast msg base (by omega) s)

private theorem byteOfU64_eq (w k : UInt64) (hk : k.toNat < 64) :
    byteOfU64 w k = Internal.byteOfLane w.toBitVec k.toNat := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp only [byteOfU64, Internal.byteOfLane, UInt8.toNat_toBitVec, UInt64.toNat_toUInt8,
    UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk]
  rfl

private theorem push_data_toList (a : ByteArray) (b : UInt8) :
    (a.push b).data.toList = a.data.toList ++ [b] := by
  simp only [ByteArray.data_push, Array.toList_push]

private theorem pushLane_data_toList (a : ByteArray) (w : UInt64) :
    (pushLane a w).data.toList = a.data.toList ++
      [ Internal.byteOfLane w.toBitVec 0,  Internal.byteOfLane w.toBitVec 8
      , Internal.byteOfLane w.toBitVec 16, Internal.byteOfLane w.toBitVec 24
      , Internal.byteOfLane w.toBitVec 32, Internal.byteOfLane w.toBitVec 40
      , Internal.byteOfLane w.toBitVec 48, Internal.byteOfLane w.toBitVec 56 ] := by
  simp only [pushLane, push_data_toList, List.append_assoc, List.cons_append, List.nil_append]
  rw [byteOfU64_eq w 0  (by decide), byteOfU64_eq w 8  (by decide),
      byteOfU64_eq w 16 (by decide), byteOfU64_eq w 24 (by decide),
      byteOfU64_eq w 32 (by decide), byteOfU64_eq w 40 (by decide),
      byteOfU64_eq w 48 (by decide), byteOfU64_eq w 56 (by decide)]
  rfl

private theorem digestStateFast_eq (s : State25Fast) :
    digestStateFast s = ⟨⟨Internal.digestState s.toState25⟩⟩ := by
  have hdata : (digestStateFast s).data.toList = Internal.digestState s.toState25 := by
    simp only [digestStateFast, pushLane_data_toList, ByteArray.emptyWithCapacity,
      Internal.digestState, State25Fast.toState25]
    rfl
  cases hd : digestStateFast s with
  | mk arr =>
    simp only [hd] at hdata
    congr 1
    exact Array.toList_inj.mp hdata

/-- Runtime fast path equivalence: `keccak256` and `keccak256Fast` are extensionally equal on all
    `ByteArray` inputs. `@[csimp]` directs Lean's compiler to emit `keccak256Fast` in compiled code
    and `#eval` while preserving `keccak256` for kernel `rfl` reduction. -/
@[csimp] theorem keccak256_eq_fast : keccak256 = keccak256Fast := by
  funext msg
  unfold keccak256 keccak256Bytes keccak256Fast
  rw [Internal.countBlocksAux_eq msg.data.toList 0 0 (by decide)]
  simp only [Nat.zero_mul, Nat.zero_add, Array.length_toList]
  have hsize : msg.data.size = msg.size := rfl
  rw [hsize]
  have hdrop : msg.data.toList = msg.data.toList.drop 0 := by simp
  rw [hdrop, digestStateFast_eq]
  congr 3
  have hzero : zeroStateFast.toState25 = Internal.zeroState := rfl
  have hbase : 0 + (msg.size / 136) * 136 ≤ msg.size := by omega
  have hrem : msg.size - (0 + (msg.size / 136) * 136) < 136 := by omega
  have hloop := absorbFullAndFinal_eq msg (msg.size / 136) 0 hbase hrem zeroStateFast
  rw [hzero] at hloop
  simpa only [rateBytes, Nat.zero_add] using hloop.symm

end Keccak256

end SpongeHash

end EvmYul
