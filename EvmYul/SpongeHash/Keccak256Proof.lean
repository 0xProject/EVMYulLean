import EvmYul.SpongeHash.Keccak256
import EvmYul.SpongeHash.Fips202.Sponge

/-!
# Machine-checked FIPS 202 equivalence proof for `EvmYul.SpongeHash.Keccak256`

Proves that the fast, kernel-reducible `State25` implementation in
`EvmYul.SpongeHash.Keccak256` is extensionally equal on all `ByteArray` inputs
to NIST FIPS 202 `KECCAK[512](M, 256)` (`Keccak256.Spec.keccak256`), via
`Keccak256.keccak256_eq` from `EvmYul.SpongeHash.Fips202.Sponge`.

Main theorem:
`keccak256_eq_fips202 (msg : ByteArray) : keccak256 msg = ⟨⟨Keccak256.Spec.keccak256 msg.data.toList⟩⟩`.
-/

namespace EvmYul.SpongeHash.Keccak256

private abbrev Lanes := _root_.Keccak256.Lanes

/-- View a `State25` as a 25-lane function (zero outside `0..24`). -/
def State25.toLanes (s : State25) : Lanes
  | 0  => s.a0  | 1  => s.a1  | 2  => s.a2  | 3  => s.a3  | 4  => s.a4
  | 5  => s.a5  | 6  => s.a6  | 7  => s.a7  | 8  => s.a8  | 9  => s.a9
  | 10 => s.a10 | 11 => s.a11 | 12 => s.a12 | 13 => s.a13 | 14 => s.a14
  | 15 => s.a15 | 16 => s.a16 | 17 => s.a17 | 18 => s.a18 | 19 => s.a19
  | 20 => s.a20 | 21 => s.a21 | 22 => s.a22 | 23 => s.a23 | 24 => s.a24
  | _  => 0

/-- Agreement on the 25 active lanes `0..24` of a Keccak-f[1600] state. -/
def LanesEq25 (a b : Lanes) : Prop :=
  ∀ i < 25, a i = b i

private theorem LanesEq25.refl (a : Lanes) : LanesEq25 a a := fun _ _ => rfl

private theorem LanesEq25.trans {a b c : Lanes} (h1 : LanesEq25 a b) (h2 : LanesEq25 b c) :
    LanesEq25 a c := fun i hi => (h1 i hi).trans (h2 i hi)

private theorem toLanes_zeroState : LanesEq25 zeroState.toLanes _root_.Keccak256.zero := by
  intro i hi
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 => rfl
  | n + 25 => omega

/-! ## Congruence of `Keccak256` lane operations under `LanesEq25` -/

private theorem LanesEq25_thetaG {a b : Lanes} (h : LanesEq25 a b) :
    LanesEq25 (_root_.Keccak256.thetaG _root_.Keccak256.bv a)
              (_root_.Keccak256.thetaG _root_.Keccak256.bv b) := by
  intro i hi
  simp only [_root_.Keccak256.thetaG, _root_.Keccak256.thetaD, _root_.Keccak256.parity]
  rw [h i hi,
      h ((i % 5 + 4) % 5) (by omega), h ((i % 5 + 4) % 5 + 5) (by omega),
      h ((i % 5 + 4) % 5 + 10) (by omega), h ((i % 5 + 4) % 5 + 15) (by omega),
      h ((i % 5 + 4) % 5 + 20) (by omega),
      h ((i % 5 + 1) % 5) (by omega), h ((i % 5 + 1) % 5 + 5) (by omega),
      h ((i % 5 + 1) % 5 + 10) (by omega), h ((i % 5 + 1) % 5 + 15) (by omega),
      h ((i % 5 + 1) % 5 + 20) (by omega)]

private theorem LanesEq25_rhoG {a b : Lanes} (h : LanesEq25 a b) :
    LanesEq25 (_root_.Keccak256.rhoG _root_.Keccak256.bv a)
              (_root_.Keccak256.rhoG _root_.Keccak256.bv b) := by
  intro i hi
  simp only [_root_.Keccak256.rhoG, h i hi]

private theorem pi_src_lt25 : ∀ i : Fin 25, _root_.Keccak256.PI_SRC i.val < 25 := by decide

private theorem LanesEq25_piG {a b : Lanes} (h : LanesEq25 a b) :
    LanesEq25 (_root_.Keccak256.piG a) (_root_.Keccak256.piG b) := by
  intro i hi
  exact h _ (pi_src_lt25 ⟨i, hi⟩)

private theorem LanesEq25_chiG {a b : Lanes} (h : LanesEq25 a b) :
    LanesEq25 (_root_.Keccak256.chiG _root_.Keccak256.bv a)
              (_root_.Keccak256.chiG _root_.Keccak256.bv b) := by
  intro i hi
  simp only [_root_.Keccak256.chiG]
  rw [h i hi, h ((i % 5 + 1) % 5 + (i - i % 5)) (by omega),
      h ((i % 5 + 2) % 5 + (i - i % 5)) (by omega)]

private theorem LanesEq25_roundL (ir : Nat) {a b : Lanes} (h : LanesEq25 a b) :
    LanesEq25 (_root_.Keccak256.roundL a ir) (_root_.Keccak256.roundL b ir) := by
  have hr : LanesEq25 (_root_.Keccak256.roundG _root_.Keccak256.bv a)
                      (_root_.Keccak256.roundG _root_.Keccak256.bv b) :=
    LanesEq25_chiG (LanesEq25_piG (LanesEq25_rhoG (LanesEq25_thetaG h)))
  intro i hi
  simp only [_root_.Keccak256.roundL, _root_.Keccak256.iotaL]
  split
  · rw [hr 0 (by omega)]
  · exact hr i hi

private theorem LanesEq25_keccakF {a b : Lanes} (h : LanesEq25 a b) :
    LanesEq25 (_root_.Keccak256.keccakF a) (_root_.Keccak256.keccakF b) := by
  unfold _root_.Keccak256.keccakF
  generalize List.range 24 = l
  induction l generalizing a b with
  | nil => exact h
  | cons ir l ih => exact ih (LanesEq25_roundL ir h)

private theorem LanesEq25_absorbBlock {s₁ s₂ blk₁ blk₂ : Lanes}
    (hs : LanesEq25 s₁ s₂) (hb : LanesEq25 blk₁ blk₂) :
    LanesEq25 (_root_.Keccak256.absorbBlock s₁ blk₁) (_root_.Keccak256.absorbBlock s₂ blk₂) := by
  apply LanesEq25_keccakF
  intro i hi
  dsimp only
  rw [hs i hi, hb i hi]

private theorem LanesEq25_absorb {P₁ P₂ : Nat → UInt8}
    (hP : ∀ k, P₁ k = P₂ k) {s₁ s₂ : Lanes} (hs : LanesEq25 s₁ s₂) (n : Nat) :
    LanesEq25 (_root_.Keccak256.absorb P₁ s₁ n) (_root_.Keccak256.absorb P₂ s₂ n) := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    apply LanesEq25_absorbBlock ih
    intro j _
    simp only [_root_.Keccak256.block, _root_.Keccak256.le64, hP]

/-! ## Bit-level bridge between `Nat` lane operations and `BitVec 64` -/

private theorem nat_lor_eq (x y : Nat) : Nat.lor x y = x ||| y := rfl
private theorem nat_land_eq (x y : Nat) : Nat.land x y = x &&& y := rfl
private theorem nat_xor_eq (x y : Nat) : Nat.xor x y = x ^^^ y := rfl
private theorem nat_shl_eq (x k : Nat) : Nat.shiftLeft x k = x <<< k := rfl
private theorem nat_shr_eq (x k : Nat) : Nat.shiftRight x k = x >>> k := rfl

private theorem xor_lt_64 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    Nat.xor x y < 2 ^ 64 :=
  Nat.xor_lt_two_pow hx hy

private theorem ofFin_eq_ofNat {v : Nat} (hv : v < 2 ^ 64) :
    (BitVec.ofFin ⟨v, hv⟩ : BitVec 64) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt hv]

private theorem ofNat_toFin_val (x : BitVec 64) : BitVec.ofNat 64 x.toFin.val = x := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem testBit_mask64 (i : Nat) (hi : i < 64) :
    (0xffffffffffffffff : Nat).testBit i = true := by
  have h : ∀ j : Fin 64, (0xffffffffffffffff : Nat).testBit j.val = true := by decide
  exact h ⟨i, hi⟩

private theorem ofNat_xor (x y : Nat) :
    BitVec.ofNat 64 (Nat.xor x y) = BitVec.ofNat 64 x ^^^ BitVec.ofNat 64 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

private theorem ofNat_xor5Nat (u0 u1 u2 u3 u4 : Nat) :
    BitVec.ofNat 64 (xor5Nat u0 u1 u2 u3 u4) =
      (((BitVec.ofNat 64 u0 ^^^ BitVec.ofNat 64 u1) ^^^ BitVec.ofNat 64 u2) ^^^
        BitVec.ofNat 64 u3) ^^^ BitVec.ofNat 64 u4 := by
  simp only [xor5Nat, ofNat_xor, BitVec.xor_assoc]

private theorem ofNat_rotl64Nat {x : Nat} (hx : x < 2 ^ 64) (k : Nat) (hk0 : 0 < k) (hk64 : k < 64) :
    BitVec.ofNat 64 (rotl64Nat x k) = (BitVec.ofNat 64 x).rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_rotateLeft]
  simp only [hi, decide_true, Bool.true_and, rotl64Nat,
    nat_lor_eq, nat_land_eq, nat_shl_eq, nat_shr_eq,
    Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    testBit_mask64 i hi, Bool.and_true, Nat.mod_eq_of_lt hk64]
  by_cases h : i < k
  · have hge : ¬ k ≤ i := by omega
    have hlt : 64 - k + i < 64 := by omega
    simp only [h, hge, decide_false, Bool.false_and, Bool.false_or, ↓reduceIte,
      BitVec.getLsbD_ofNat, hlt, decide_true, Bool.true_and]
  · have hge : k ≤ i := by omega
    have hlt : i - k < 64 := by omega
    have hbig : 64 - k + i ≥ 64 := by omega
    have hzero : x.testBit (64 - k + i) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hbig))
    simp only [h, hge, decide_true, Bool.true_and, ↓reduceIte, hzero, Bool.or_false,
      BitVec.getLsbD_ofNat, hlt]

private theorem ofNat_chiLaneNat (b0 b1 b2 : Nat) :
    BitVec.ofNat 64 (chiLaneNat b0 b1 b2) =
      BitVec.ofNat 64 b0 ^^^ ((~~~BitVec.ofNat 64 b1) &&& BitVec.ofNat 64 b2) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [chiLaneNat, nat_xor_eq, nat_land_eq,
    BitVec.getLsbD_ofNat, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and, Nat.testBit_xor, Nat.testBit_and,
    testBit_mask64 i hi, Bool.xor_true]

private theorem rotl64Nat_lt_64 {x k : Nat} (hx : x < 2 ^ 64) : rotl64Nat x k < 2 ^ 64 :=
  Nat.or_lt_two_pow
    (Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 0xffffffffffffffff < 2 ^ 64))
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le x (64 - k)) hx)

private theorem xor5Nat_lt_64 {u0 u1 u2 u3 u4 : Nat}
    (h0 : u0 < 2 ^ 64) (h1 : u1 < 2 ^ 64) (h2 : u2 < 2 ^ 64) (h3 : u3 < 2 ^ 64) (h4 : u4 < 2 ^ 64) :
    xor5Nat u0 u1 u2 u3 u4 < 2 ^ 64 :=
  xor_lt_64 (xor_lt_64 (xor_lt_64 h0 h1) (xor_lt_64 h2 h3)) h4

/-! ## One round and full 24-round `keccakF` -/

theorem toLanes_round (s : State25) (ir : Nat) :
    LanesEq25 (round s (_root_.Keccak256.RCL ir)).toLanes
              (_root_.Keccak256.roundL s.toLanes ir) := by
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
  have hc0lt : c0 < 2 ^ 64 := xor5Nat_lt_64 s.a0.toFin.isLt s.a5.toFin.isLt s.a10.toFin.isLt s.a15.toFin.isLt s.a20.toFin.isLt
  have hc1lt : c1 < 2 ^ 64 := xor5Nat_lt_64 s.a1.toFin.isLt s.a6.toFin.isLt s.a11.toFin.isLt s.a16.toFin.isLt s.a21.toFin.isLt
  have hc2lt : c2 < 2 ^ 64 := xor5Nat_lt_64 s.a2.toFin.isLt s.a7.toFin.isLt s.a12.toFin.isLt s.a17.toFin.isLt s.a22.toFin.isLt
  have hc3lt : c3 < 2 ^ 64 := xor5Nat_lt_64 s.a3.toFin.isLt s.a8.toFin.isLt s.a13.toFin.isLt s.a18.toFin.isLt s.a23.toFin.isLt
  have hc4lt : c4 < 2 ^ 64 := xor5Nat_lt_64 s.a4.toFin.isLt s.a9.toFin.isLt s.a14.toFin.isLt s.a19.toFin.isLt s.a24.toFin.isLt
  have hd0lt : d0 < 2 ^ 64 := xor_lt_64 hc4lt (rotl64Nat_lt_64 hc1lt)
  have hd1lt : d1 < 2 ^ 64 := xor_lt_64 hc0lt (rotl64Nat_lt_64 hc2lt)
  have hd2lt : d2 < 2 ^ 64 := xor_lt_64 hc1lt (rotl64Nat_lt_64 hc3lt)
  have hd3lt : d3 < 2 ^ 64 := xor_lt_64 hc2lt (rotl64Nat_lt_64 hc4lt)
  have hd4lt : d4 < 2 ^ 64 := xor_lt_64 hc3lt (rotl64Nat_lt_64 hc0lt)
  let P := _root_.Keccak256.piG (_root_.Keccak256.rhoG _root_.Keccak256.bv (_root_.Keccak256.thetaG _root_.Keccak256.bv s.toLanes))
  have hc0 : BitVec.ofNat 64 c0 = _root_.Keccak256.parity _root_.Keccak256.bv s.toLanes 0 := by
    simp only [c0, a0, a5, a10, a15, a20, ofNat_xor5Nat, ofNat_toFin_val]; rfl
  have hc1 : BitVec.ofNat 64 c1 = _root_.Keccak256.parity _root_.Keccak256.bv s.toLanes 1 := by
    simp only [c1, a1, a6, a11, a16, a21, ofNat_xor5Nat, ofNat_toFin_val]; rfl
  have hc2 : BitVec.ofNat 64 c2 = _root_.Keccak256.parity _root_.Keccak256.bv s.toLanes 2 := by
    simp only [c2, a2, a7, a12, a17, a22, ofNat_xor5Nat, ofNat_toFin_val]; rfl
  have hc3 : BitVec.ofNat 64 c3 = _root_.Keccak256.parity _root_.Keccak256.bv s.toLanes 3 := by
    simp only [c3, a3, a8, a13, a18, a23, ofNat_xor5Nat, ofNat_toFin_val]; rfl
  have hc4 : BitVec.ofNat 64 c4 = _root_.Keccak256.parity _root_.Keccak256.bv s.toLanes 4 := by
    simp only [c4, a4, a9, a14, a19, a24, ofNat_xor5Nat, ofNat_toFin_val]; rfl
  have hd0 : BitVec.ofNat 64 d0 = _root_.Keccak256.thetaD _root_.Keccak256.bv s.toLanes 0 := by
    simp only [d0, ofNat_xor, ofNat_rotl64Nat hc1lt 1 (by decide) (by decide), hc4, hc1]; rfl
  have hd1 : BitVec.ofNat 64 d1 = _root_.Keccak256.thetaD _root_.Keccak256.bv s.toLanes 1 := by
    simp only [d1, ofNat_xor, ofNat_rotl64Nat hc2lt 1 (by decide) (by decide), hc0, hc2]; rfl
  have hd2 : BitVec.ofNat 64 d2 = _root_.Keccak256.thetaD _root_.Keccak256.bv s.toLanes 2 := by
    simp only [d2, ofNat_xor, ofNat_rotl64Nat hc3lt 1 (by decide) (by decide), hc1, hc3]; rfl
  have hd3 : BitVec.ofNat 64 d3 = _root_.Keccak256.thetaD _root_.Keccak256.bv s.toLanes 3 := by
    simp only [d3, ofNat_xor, ofNat_rotl64Nat hc4lt 1 (by decide) (by decide), hc2, hc4]; rfl
  have hd4 : BitVec.ofNat 64 d4 = _root_.Keccak256.thetaD _root_.Keccak256.bv s.toLanes 4 := by
    simp only [d4, ofNat_xor, ofNat_rotl64Nat hc0lt 1 (by decide) (by decide), hc3, hc0]; rfl
  have hb0  : BitVec.ofNat 64 (Nat.xor a0 d0) = P 0 := by
    simp only [a0, ofNat_xor, ofNat_toFin_val, hd0]; rfl
  have hb1  : BitVec.ofNat 64 (rotl64Nat (Nat.xor a6 d1) 44) = P 1 := by
    rw [ofNat_rotl64Nat (xor_lt_64 s.a6.toFin.isLt hd1lt) 44 (by decide) (by decide),
        ofNat_xor, ofNat_toFin_val, hd1]; rfl
  have hb2  : BitVec.ofNat 64 (rotl64Nat (Nat.xor a12 d2) 43) = P 2 := by
    rw [ofNat_rotl64Nat (xor_lt_64 s.a12.toFin.isLt hd2lt) 43 (by decide) (by decide),
        ofNat_xor, ofNat_toFin_val, hd2]; rfl
  have hb3  : BitVec.ofNat 64 (rotl64Nat (Nat.xor a18 d3) 21) = P 3 := by
    rw [ofNat_rotl64Nat (xor_lt_64 s.a18.toFin.isLt hd3lt) 21 (by decide) (by decide),
        ofNat_xor, ofNat_toFin_val, hd3]; rfl
  have hb4  : BitVec.ofNat 64 (rotl64Nat (Nat.xor a24 d4) 14) = P 4 := by
    rw [ofNat_rotl64Nat (xor_lt_64 s.a24.toFin.isLt hd4lt) 14 (by decide) (by decide),
        ofNat_xor, ofNat_toFin_val, hd4]; rfl
  have hb5  : BitVec.ofNat 64 (rotl64Nat (Nat.xor a3 d3) 28) = P 5 := by
    rw [ofNat_rotl64Nat (xor_lt_64 s.a3.toFin.isLt hd3lt) 28 (by decide) (by decide),
        ofNat_xor, ofNat_toFin_val, hd3]; rfl
  have hb6  : BitVec.ofNat 64 (rotl64Nat (Nat.xor a9 d4) 20) = P 6 := by
    rw [ofNat_rotl64Nat (xor_lt_64 s.a9.toFin.isLt hd4lt) 20 (by decide) (by decide),
        ofNat_xor, ofNat_toFin_val, hd4]; rfl
  have hb7  : BitVec.ofNat 64 (rotl64Nat (Nat.xor a10 d0) 3) = P 7 := by
    rw [ofNat_rotl64Nat (xor_lt_64 s.a10.toFin.isLt hd0lt) 3 (by decide) (by decide),
        ofNat_xor, ofNat_toFin_val, hd0]; rfl
  have hb8  : BitVec.ofNat 64 (rotl64Nat (Nat.xor a16 d1) 45) = P 8 := by
    rw [ofNat_rotl64Nat (xor_lt_64 s.a16.toFin.isLt hd1lt) 45 (by decide) (by decide),
        ofNat_xor, ofNat_toFin_val, hd1]; rfl
  have hb9  : BitVec.ofNat 64 (rotl64Nat (Nat.xor a22 d2) 61) = P 9 := by
    rw [ofNat_rotl64Nat (xor_lt_64 s.a22.toFin.isLt hd2lt) 61 (by decide) (by decide),
        ofNat_xor, ofNat_toFin_val, hd2]; rfl
  have hb10 : BitVec.ofNat 64 (rotl64Nat (Nat.xor a1 d1) 1) = P 10 := by
    rw [ofNat_rotl64Nat (xor_lt_64 s.a1.toFin.isLt hd1lt) 1 (by decide) (by decide),
        ofNat_xor, ofNat_toFin_val, hd1]; rfl
  have hb11 : BitVec.ofNat 64 (rotl64Nat (Nat.xor a7 d2) 6) = P 11 := by
    rw [ofNat_rotl64Nat (xor_lt_64 s.a7.toFin.isLt hd2lt) 6 (by decide) (by decide),
        ofNat_xor, ofNat_toFin_val, hd2]; rfl
  have hb12 : BitVec.ofNat 64 (rotl64Nat (Nat.xor a13 d3) 25) = P 12 := by
    rw [ofNat_rotl64Nat (xor_lt_64 s.a13.toFin.isLt hd3lt) 25 (by decide) (by decide),
        ofNat_xor, ofNat_toFin_val, hd3]; rfl
  have hb13 : BitVec.ofNat 64 (rotl64Nat (Nat.xor a19 d4) 8) = P 13 := by
    rw [ofNat_rotl64Nat (xor_lt_64 s.a19.toFin.isLt hd4lt) 8 (by decide) (by decide),
        ofNat_xor, ofNat_toFin_val, hd4]; rfl
  have hb14 : BitVec.ofNat 64 (rotl64Nat (Nat.xor a20 d0) 18) = P 14 := by
    rw [ofNat_rotl64Nat (xor_lt_64 s.a20.toFin.isLt hd0lt) 18 (by decide) (by decide),
        ofNat_xor, ofNat_toFin_val, hd0]; rfl
  have hb15 : BitVec.ofNat 64 (rotl64Nat (Nat.xor a4 d4) 27) = P 15 := by
    rw [ofNat_rotl64Nat (xor_lt_64 s.a4.toFin.isLt hd4lt) 27 (by decide) (by decide),
        ofNat_xor, ofNat_toFin_val, hd4]; rfl
  have hb16 : BitVec.ofNat 64 (rotl64Nat (Nat.xor a5 d0) 36) = P 16 := by
    rw [ofNat_rotl64Nat (xor_lt_64 s.a5.toFin.isLt hd0lt) 36 (by decide) (by decide),
        ofNat_xor, ofNat_toFin_val, hd0]; rfl
  have hb17 : BitVec.ofNat 64 (rotl64Nat (Nat.xor a11 d1) 10) = P 17 := by
    rw [ofNat_rotl64Nat (xor_lt_64 s.a11.toFin.isLt hd1lt) 10 (by decide) (by decide),
        ofNat_xor, ofNat_toFin_val, hd1]; rfl
  have hb18 : BitVec.ofNat 64 (rotl64Nat (Nat.xor a17 d2) 15) = P 18 := by
    rw [ofNat_rotl64Nat (xor_lt_64 s.a17.toFin.isLt hd2lt) 15 (by decide) (by decide),
        ofNat_xor, ofNat_toFin_val, hd2]; rfl
  have hb19 : BitVec.ofNat 64 (rotl64Nat (Nat.xor a23 d3) 56) = P 19 := by
    rw [ofNat_rotl64Nat (xor_lt_64 s.a23.toFin.isLt hd3lt) 56 (by decide) (by decide),
        ofNat_xor, ofNat_toFin_val, hd3]; rfl
  have hb20 : BitVec.ofNat 64 (rotl64Nat (Nat.xor a2 d2) 62) = P 20 := by
    rw [ofNat_rotl64Nat (xor_lt_64 s.a2.toFin.isLt hd2lt) 62 (by decide) (by decide),
        ofNat_xor, ofNat_toFin_val, hd2]; rfl
  have hb21 : BitVec.ofNat 64 (rotl64Nat (Nat.xor a8 d3) 55) = P 21 := by
    rw [ofNat_rotl64Nat (xor_lt_64 s.a8.toFin.isLt hd3lt) 55 (by decide) (by decide),
        ofNat_xor, ofNat_toFin_val, hd3]; rfl
  have hb22 : BitVec.ofNat 64 (rotl64Nat (Nat.xor a14 d4) 39) = P 22 := by
    rw [ofNat_rotl64Nat (xor_lt_64 s.a14.toFin.isLt hd4lt) 39 (by decide) (by decide),
        ofNat_xor, ofNat_toFin_val, hd4]; rfl
  have hb23 : BitVec.ofNat 64 (rotl64Nat (Nat.xor a15 d0) 41) = P 23 := by
    rw [ofNat_rotl64Nat (xor_lt_64 s.a15.toFin.isLt hd0lt) 41 (by decide) (by decide),
        ofNat_xor, ofNat_toFin_val, hd0]; rfl
  have hb24 : BitVec.ofNat 64 (rotl64Nat (Nat.xor a21 d1) 2) = P 24 := by
    rw [ofNat_rotl64Nat (xor_lt_64 s.a21.toFin.isLt hd1lt) 2 (by decide) (by decide),
        ofNat_xor, ofNat_toFin_val, hd1]; rfl
  intro i hi
  match i with
  | 0 =>
    change BitVec.ofFin _ = P 0 ^^^ ((~~~P 1) &&& P 2) ^^^ _root_.Keccak256.RCL ir
    rw [ofFin_eq_ofNat, ofNat_xor, ofNat_chiLaneNat, ofNat_toFin_val, hb0, hb1, hb2]
  | 1 =>
    change BitVec.ofFin _ = P 1 ^^^ ((~~~P 2) &&& P 3)
    rw [ofFin_eq_ofNat, ofNat_chiLaneNat, hb1, hb2, hb3]
  | 2 =>
    change BitVec.ofFin _ = P 2 ^^^ ((~~~P 3) &&& P 4)
    rw [ofFin_eq_ofNat, ofNat_chiLaneNat, hb2, hb3, hb4]
  | 3 =>
    change BitVec.ofFin _ = P 3 ^^^ ((~~~P 4) &&& P 0)
    rw [ofFin_eq_ofNat, ofNat_chiLaneNat, hb3, hb4, hb0]
  | 4 =>
    change BitVec.ofFin _ = P 4 ^^^ ((~~~P 0) &&& P 1)
    rw [ofFin_eq_ofNat, ofNat_chiLaneNat, hb4, hb0, hb1]
  | 5 =>
    change BitVec.ofFin _ = P 5 ^^^ ((~~~P 6) &&& P 7)
    rw [ofFin_eq_ofNat, ofNat_chiLaneNat, hb5, hb6, hb7]
  | 6 =>
    change BitVec.ofFin _ = P 6 ^^^ ((~~~P 7) &&& P 8)
    rw [ofFin_eq_ofNat, ofNat_chiLaneNat, hb6, hb7, hb8]
  | 7 =>
    change BitVec.ofFin _ = P 7 ^^^ ((~~~P 8) &&& P 9)
    rw [ofFin_eq_ofNat, ofNat_chiLaneNat, hb7, hb8, hb9]
  | 8 =>
    change BitVec.ofFin _ = P 8 ^^^ ((~~~P 9) &&& P 5)
    rw [ofFin_eq_ofNat, ofNat_chiLaneNat, hb8, hb9, hb5]
  | 9 =>
    change BitVec.ofFin _ = P 9 ^^^ ((~~~P 5) &&& P 6)
    rw [ofFin_eq_ofNat, ofNat_chiLaneNat, hb9, hb5, hb6]
  | 10 =>
    change BitVec.ofFin _ = P 10 ^^^ ((~~~P 11) &&& P 12)
    rw [ofFin_eq_ofNat, ofNat_chiLaneNat, hb10, hb11, hb12]
  | 11 =>
    change BitVec.ofFin _ = P 11 ^^^ ((~~~P 12) &&& P 13)
    rw [ofFin_eq_ofNat, ofNat_chiLaneNat, hb11, hb12, hb13]
  | 12 =>
    change BitVec.ofFin _ = P 12 ^^^ ((~~~P 13) &&& P 14)
    rw [ofFin_eq_ofNat, ofNat_chiLaneNat, hb12, hb13, hb14]
  | 13 =>
    change BitVec.ofFin _ = P 13 ^^^ ((~~~P 14) &&& P 10)
    rw [ofFin_eq_ofNat, ofNat_chiLaneNat, hb13, hb14, hb10]
  | 14 =>
    change BitVec.ofFin _ = P 14 ^^^ ((~~~P 10) &&& P 11)
    rw [ofFin_eq_ofNat, ofNat_chiLaneNat, hb14, hb10, hb11]
  | 15 =>
    change BitVec.ofFin _ = P 15 ^^^ ((~~~P 16) &&& P 17)
    rw [ofFin_eq_ofNat, ofNat_chiLaneNat, hb15, hb16, hb17]
  | 16 =>
    change BitVec.ofFin _ = P 16 ^^^ ((~~~P 17) &&& P 18)
    rw [ofFin_eq_ofNat, ofNat_chiLaneNat, hb16, hb17, hb18]
  | 17 =>
    change BitVec.ofFin _ = P 17 ^^^ ((~~~P 18) &&& P 19)
    rw [ofFin_eq_ofNat, ofNat_chiLaneNat, hb17, hb18, hb19]
  | 18 =>
    change BitVec.ofFin _ = P 18 ^^^ ((~~~P 19) &&& P 15)
    rw [ofFin_eq_ofNat, ofNat_chiLaneNat, hb18, hb19, hb15]
  | 19 =>
    change BitVec.ofFin _ = P 19 ^^^ ((~~~P 15) &&& P 16)
    rw [ofFin_eq_ofNat, ofNat_chiLaneNat, hb19, hb15, hb16]
  | 20 =>
    change BitVec.ofFin _ = P 20 ^^^ ((~~~P 21) &&& P 22)
    rw [ofFin_eq_ofNat, ofNat_chiLaneNat, hb20, hb21, hb22]
  | 21 =>
    change BitVec.ofFin _ = P 21 ^^^ ((~~~P 22) &&& P 23)
    rw [ofFin_eq_ofNat, ofNat_chiLaneNat, hb21, hb22, hb23]
  | 22 =>
    change BitVec.ofFin _ = P 22 ^^^ ((~~~P 23) &&& P 24)
    rw [ofFin_eq_ofNat, ofNat_chiLaneNat, hb22, hb23, hb24]
  | 23 =>
    change BitVec.ofFin _ = P 23 ^^^ ((~~~P 24) &&& P 20)
    rw [ofFin_eq_ofNat, ofNat_chiLaneNat, hb23, hb24, hb20]
  | 24 =>
    change BitVec.ofFin _ = P 24 ^^^ ((~~~P 20) &&& P 21)
    rw [ofFin_eq_ofNat, ofNat_chiLaneNat, hb24, hb20, hb21]
  | n + 25 => omega

private theorem round_step {s : State25} {a : Lanes} (ir : Nat) (h : LanesEq25 s.toLanes a) :
    LanesEq25 (round s (_root_.Keccak256.RCL ir)).toLanes (_root_.Keccak256.roundL a ir) :=
  LanesEq25.trans (toLanes_round s ir) (LanesEq25_roundL ir h)

theorem toLanes_keccakF (s : State25) :
    LanesEq25 (keccakF s).toLanes (_root_.Keccak256.keccakF s.toLanes) := by
  unfold keccakF _root_.Keccak256.keccakF
  change LanesEq25
    (round (round (round (round (round (round (round (round
    (round (round (round (round (round (round (round (round
    (round (round (round (round (round (round (round (round s
      (_root_.Keccak256.RCL 0))  (_root_.Keccak256.RCL 1))  (_root_.Keccak256.RCL 2))  (_root_.Keccak256.RCL 3))
      (_root_.Keccak256.RCL 4))  (_root_.Keccak256.RCL 5))  (_root_.Keccak256.RCL 6))  (_root_.Keccak256.RCL 7))
      (_root_.Keccak256.RCL 8))  (_root_.Keccak256.RCL 9))  (_root_.Keccak256.RCL 10)) (_root_.Keccak256.RCL 11))
      (_root_.Keccak256.RCL 12)) (_root_.Keccak256.RCL 13)) (_root_.Keccak256.RCL 14)) (_root_.Keccak256.RCL 15))
      (_root_.Keccak256.RCL 16)) (_root_.Keccak256.RCL 17)) (_root_.Keccak256.RCL 18)) (_root_.Keccak256.RCL 19))
      (_root_.Keccak256.RCL 20)) (_root_.Keccak256.RCL 21)) (_root_.Keccak256.RCL 22)) (_root_.Keccak256.RCL 23)).toLanes
    (_root_.Keccak256.roundL (_root_.Keccak256.roundL (_root_.Keccak256.roundL (_root_.Keccak256.roundL
    (_root_.Keccak256.roundL (_root_.Keccak256.roundL (_root_.Keccak256.roundL (_root_.Keccak256.roundL
    (_root_.Keccak256.roundL (_root_.Keccak256.roundL (_root_.Keccak256.roundL (_root_.Keccak256.roundL
    (_root_.Keccak256.roundL (_root_.Keccak256.roundL (_root_.Keccak256.roundL (_root_.Keccak256.roundL
    (_root_.Keccak256.roundL (_root_.Keccak256.roundL (_root_.Keccak256.roundL (_root_.Keccak256.roundL
    (_root_.Keccak256.roundL (_root_.Keccak256.roundL (_root_.Keccak256.roundL (_root_.Keccak256.roundL s.toLanes
      0)  1)  2)  3)  4)  5)  6)  7)  8)  9)  10) 11)
      12) 13) 14) 15) 16) 17) 18) 19) 20) 21) 22) 23)
  repeat apply round_step
  exact LanesEq25.refl _

/-! ## Lane packing, peeling, and single-block absorption -/

private theorem testBit_u8_ge8 (b : UInt8) (k : Nat) (hk : 8 ≤ k) : b.toNat.testBit k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toBitVec.isLt (Nat.pow_le_pow_right (by decide) hk))

private theorem testBit_shl_u8 (b : UInt8) (s i : Nat) :
    (b.toNat <<< s).testBit i = if s ≤ i ∧ i < s + 8 then b.toNat.testBit (i - s) else false := by
  rw [Nat.testBit_shiftLeft]
  split
  · next h => simp [h.1]
  · next h =>
    by_cases h1 : s ≤ i
    · simp [h1, testBit_u8_ge8 b (i - s) (by omega)]
    · simp [h1]

private theorem testBit_u8_ite (b : UInt8) (i : Nat) :
    b.toNat.testBit i = if i < 8 then b.toNat.testBit i else false := by
  split
  · rfl
  · exact testBit_u8_ge8 b i (by omega)

private theorem packLane_eq (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    packLane b0 b1 b2 b3 b4 b5 b6 b7 =
      b7.toBitVec ++ b6.toBitVec ++ b5.toBitVec ++ b4.toBitVec ++
      b3.toBitVec ++ b2.toBitVec ++ b1.toBitVec ++ b0.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [packLane, nat_lor_eq, nat_shl_eq, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    Nat.testBit_or, BitVec.getLsbD_append, testBit_shl_u8, Nat.sub_sub]
  rw [testBit_u8_ite b0 i]
  have hbit : ∀ (b : UInt8) (j : Nat), b.toBitVec.getLsbD j = b.toNat.testBit j := fun _ _ => rfl
  simp only [hbit]
  have hle : ∀ {p q : Nat}, p < q → ¬ q ≤ p := fun h => by omega
  by_cases h0 : i < 8
  · simp [h0, hle (show i < 8 by omega), hle (show i < 16 by omega), hle (show i < 24 by omega),
      hle (show i < 32 by omega), hle (show i < 40 by omega), hle (show i < 48 by omega),
      hle (show i < 56 by omega)]
  by_cases h1 : i < 16
  · simp [h0, show i - 8 < 8 by omega, show 8 ≤ i ∧ i < 16 by omega,
      hle (show i < 16 by omega), hle (show i < 24 by omega), hle (show i < 32 by omega),
      hle (show i < 40 by omega), hle (show i < 48 by omega), hle (show i < 56 by omega)]
  by_cases h2 : i < 24
  · simp [h0, show ¬ i - 8 < 8 by omega, show i - 16 < 8 by omega,
      show ¬ i < 16 by omega, show 16 ≤ i ∧ i < 24 by omega,
      hle (show i < 24 by omega), hle (show i < 32 by omega), hle (show i < 40 by omega),
      hle (show i < 48 by omega), hle (show i < 56 by omega)]
  by_cases h3 : i < 32
  · simp [h0, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega,
      show i - 24 < 8 by omega, show ¬ i < 16 by omega, show ¬ i < 24 by omega,
      show 24 ≤ i ∧ i < 32 by omega, hle (show i < 32 by omega), hle (show i < 40 by omega),
      hle (show i < 48 by omega), hle (show i < 56 by omega)]
  by_cases h4 : i < 40
  · simp [h0, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega,
      show ¬ i - 24 < 8 by omega, show i - 32 < 8 by omega,
      show ¬ i < 16 by omega, show ¬ i < 24 by omega, show ¬ i < 32 by omega,
      show 32 ≤ i ∧ i < 40 by omega, hle (show i < 40 by omega), hle (show i < 48 by omega),
      hle (show i < 56 by omega)]
  by_cases h5 : i < 48
  · simp [h0, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega,
      show ¬ i - 24 < 8 by omega, show ¬ i - 32 < 8 by omega,
      show i - 40 < 8 by omega, show ¬ i < 16 by omega,
      show ¬ i < 24 by omega, show ¬ i < 32 by omega, show ¬ i < 40 by omega,
      show 40 ≤ i ∧ i < 48 by omega, hle (show i < 48 by omega), hle (show i < 56 by omega)]
  by_cases h6 : i < 56
  · simp [h0, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega,
      show ¬ i - 24 < 8 by omega, show ¬ i - 32 < 8 by omega,
      show ¬ i - 40 < 8 by omega, show i - 48 < 8 by omega, show ¬ i < 16 by omega,
      show ¬ i < 24 by omega, show ¬ i < 32 by omega, show ¬ i < 40 by omega,
      show ¬ i < 48 by omega, show 48 ≤ i ∧ i < 56 by omega, hle (show i < 56 by omega)]
  · simp [h0, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega,
      show ¬ i - 24 < 8 by omega, show ¬ i - 32 < 8 by omega,
      show ¬ i - 40 < 8 by omega, show ¬ i - 48 < 8 by omega, show ¬ i < 16 by omega,
      show ¬ i < 24 by omega, show ¬ i < 32 by omega, show ¬ i < 40 by omega,
      show ¬ i < 48 by omega, show ¬ i < 56 by omega, show 56 ≤ i ∧ i < 64 by omega]

private theorem peelLane_eq (xs : List UInt8) :
    peelLane xs = (_root_.Keccak256.le64 (fun k => xs.getD k 0) 0, xs.drop 8) := by
  rcases xs with _ | ⟨b0, xs⟩
  · simp [peelLane, peelByte, packLane_eq, _root_.Keccak256.le64]
  rcases xs with _ | ⟨b1, xs⟩
  · simp [peelLane, peelByte, packLane_eq, _root_.Keccak256.le64]
  rcases xs with _ | ⟨b2, xs⟩
  · simp [peelLane, peelByte, packLane_eq, _root_.Keccak256.le64]
  rcases xs with _ | ⟨b3, xs⟩
  · simp [peelLane, peelByte, packLane_eq, _root_.Keccak256.le64]
  rcases xs with _ | ⟨b4, xs⟩
  · simp [peelLane, peelByte, packLane_eq, _root_.Keccak256.le64]
  rcases xs with _ | ⟨b5, xs⟩
  · simp [peelLane, peelByte, packLane_eq, _root_.Keccak256.le64]
  rcases xs with _ | ⟨b6, xs⟩
  · simp [peelLane, peelByte, packLane_eq, _root_.Keccak256.le64]
  rcases xs with _ | ⟨b7, xs⟩
  · simp [peelLane, peelByte, packLane_eq, _root_.Keccak256.le64]
  simp [peelLane, packLane_eq, _root_.Keccak256.le64]

private theorem getD_drop (xs : List UInt8) (n k : Nat) :
    (xs.drop n).getD k 0 = xs.getD (n + k) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem le64_drop (xs : List UInt8) (n : Nat) :
    _root_.Keccak256.le64 (fun k => (xs.drop n).getD k 0) 0 =
      _root_.Keccak256.le64 (fun k => xs.getD k 0) n := by
  simp only [_root_.Keccak256.le64, getD_drop, Nat.zero_add, Nat.add_zero]

private theorem absorbOneBlock_eq (s : State25) (xs : List UInt8) :
    LanesEq25 (absorbOneBlock s xs).1.toLanes
      (_root_.Keccak256.absorbBlock s.toLanes (_root_.Keccak256.block (fun k => xs.getD k 0) 0)) ∧
    (absorbOneBlock s xs).2 = xs.drop 136 := by
  unfold absorbOneBlock
  simp only [peelLane_eq, List.drop_drop, le64_drop]
  constructor
  · apply LanesEq25.trans (toLanes_keccakF _)
    apply LanesEq25_keccakF
    intro i hi
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 =>
      simp [State25.toLanes, _root_.Keccak256.block]
    | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 =>
      simp [State25.toLanes, _root_.Keccak256.block]
    | n + 25 => omega
  · trivial

/-! ## Block counting and final-block padding -/

private theorem countBlocksAux_eq (xs : List UInt8) (lanes blocks : Nat) (hl : lanes < 17) :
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

private theorem padFinal_getD (rem : List UInt8) (k i : Nat)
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

private theorem padFinal_eq_padded (rem : List UInt8) (hrem : rem.length < 136) (i : Nat) (hi : i < 136) :
    (padFinal rem rateBytes).getD i 0 = _root_.Keccak256.padded rem i := by
  rw [rateBytes, padFinal_getD rem 136 i hrem hi]
  unfold _root_.Keccak256.padded
  rw [show rem.length / 136 = 0 from Nat.div_eq_of_lt hrem]

private theorem padded_shift136 (xs : List UInt8) (hxs : 136 ≤ xs.length) (k : Nat) :
    _root_.Keccak256.padded xs (136 + k) = _root_.Keccak256.padded (xs.drop 136) k := by
  unfold _root_.Keccak256.padded
  rw [getD_drop, List.length_drop]
  have h1 : (136 + k = xs.length) ↔ (k = xs.length - 136) := by omega
  have h2 : (136 + k + 1 = (xs.length / 136 + 1) * 136) ↔
            (k + 1 = ((xs.length - 136) / 136 + 1) * 136) := by omega
  simp only [h1, h2]

private theorem padded_prefix136 (xs : List UInt8) (hxs : 136 ≤ xs.length) (k : Nat) (hk : k < 136) :
    xs.getD k 0 = _root_.Keccak256.padded xs k := by
  unfold _root_.Keccak256.padded
  have h1 : k ≠ xs.length := by omega
  have h2 : k + 1 ≠ (xs.length / 136 + 1) * 136 := by omega
  simp [h1, h2]

private theorem block_congr {P₁ P₂ : Nat → UInt8} (h : ∀ k < 136, P₁ k = P₂ k) :
    LanesEq25 (_root_.Keccak256.block P₁ 0) (_root_.Keccak256.block P₂ 0) := by
  intro j _
  simp only [_root_.Keccak256.block]
  split
  · next hj =>
    simp only [_root_.Keccak256.le64, Nat.mul_zero, Nat.zero_add]
    rw [h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega),
        h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]
  · rfl

/-! ## Absorption loop, digest, and main equivalence theorem -/

private theorem toLanes_absorbLoop (n : Nat) (s : State25) (xs : List UInt8)
    (hn : xs.length / 136 = n) :
    LanesEq25 (absorbLoop n s xs).toLanes
      (_root_.Keccak256.absorb (_root_.Keccak256.padded xs) s.toLanes (n + 1)) := by
  induction n generalizing s xs with
  | zero =>
    have hxs : xs.length < 136 := by omega
    simp only [absorbLoop, _root_.Keccak256.absorb]
    have h1 := (absorbOneBlock_eq s (padFinal xs rateBytes)).1
    apply LanesEq25.trans h1
    apply LanesEq25_absorbBlock (LanesEq25.refl _)
    exact block_congr fun k hk => padFinal_eq_padded xs hxs k hk
  | succ n ih =>
    have hxs : 136 ≤ xs.length := by omega
    simp only [absorbLoop]
    have ⟨hblk, hrest⟩ := absorbOneBlock_eq s xs
    rw [hrest]
    have hdrop : (xs.drop 136).length / 136 = n := by rw [List.length_drop]; omega
    have hrec := ih (absorbOneBlock s xs).1 (xs.drop 136) hdrop
    rw [show n + 1 + 1 = 1 + (n + 1) by omega, _root_.Keccak256.absorb_add]
    apply LanesEq25.trans hrec
    apply LanesEq25_absorb
    · intro k; symm; rw [Nat.mul_one]; exact padded_shift136 xs hxs k
    · simp only [_root_.Keccak256.absorb]
      apply LanesEq25.trans hblk
      apply LanesEq25_absorbBlock (LanesEq25.refl _)
      exact block_congr fun k hk => padded_prefix136 xs hxs k hk

private theorem byteOfLane_eq (w : BitVec 64) (shift : Nat) :
    byteOfLane w shift = UInt8.ofBitVec (w.extractLsb' shift 8) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [byteOfLane, BitVec.extractLsb']

private theorem digestState_eq (s : State25) (a : Lanes) (h : LanesEq25 s.toLanes a) :
    digestState s = _root_.Keccak256.digest a := by
  unfold digestState _root_.Keccak256.digest
  have hr : List.range 32 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
       16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := rfl
  rw [hr]
  have h0 : s.a0 = a 0 := h 0 (by decide)
  have h1 : s.a1 = a 1 := h 1 (by decide)
  have h2 : s.a2 = a 2 := h 2 (by decide)
  have h3 : s.a3 = a 3 := h 3 (by decide)
  simp only [List.map, h0, h1, h2, h3, byteOfLane_eq]

/-- `keccak256Bytes` agrees with NIST FIPS 202 `KECCAK[512](M, 256)` on all byte lists. -/
theorem keccak256Bytes_eq_fips202 (M : List UInt8) :
    keccak256Bytes M = _root_.Keccak256.Spec.keccak256 M := by
  rw [_root_.Keccak256.keccak256_eq]
  unfold keccak256Bytes
  rw [countBlocksAux_eq M 0 0 (by decide)]
  simp only [Nat.zero_mul, Nat.zero_add]
  apply digestState_eq
  apply LanesEq25.trans (toLanes_absorbLoop (M.length / 136) zeroState M rfl)
  exact LanesEq25_absorb (fun _ => rfl) toLanes_zeroState _

/-- `keccak256` agrees with NIST FIPS 202 `KECCAK[512](M, 256)` on all `ByteArray` inputs. -/
theorem keccak256_eq_fips202 (msg : ByteArray) :
    keccak256 msg = ⟨⟨_root_.Keccak256.Spec.keccak256 msg.data.toList⟩⟩ := by
  unfold keccak256
  rw [keccak256Bytes_eq_fips202]

end EvmYul.SpongeHash.Keccak256
