import EvmYul.UInt256

/-! # Arithmetic, comparison, bitwise, and shift lemmas for `EvmYul.UInt256`

Bridges `EvmYul.UInt256` operations to `BitVec 256`, `Nat`, and `Int` (`EvmYul.int256` /
`EvmYul.uint256OfInt`) arithmetic.
-/

set_option autoImplicit false

namespace EvmYul.UInt256

open BitVec

/-! ## `BitVec 256` ring and projection identities -/

theorem add_comm (a b : UInt256) : a + b = b + a := by
  apply UInt256.ext
  simp only [add_toBitVec]
  exact BitVec.add_comm a.toBitVec b.toBitVec

theorem add_assoc (a b c : UInt256) : (a + b) + c = a + (b + c) := by
  apply UInt256.ext
  simp only [add_toBitVec]
  exact BitVec.add_assoc a.toBitVec b.toBitVec c.toBitVec

theorem add_zero (a : UInt256) : a + ⟨0⟩ = a := by
  apply UInt256.ext
  simp only [add_toBitVec]
  exact BitVec.add_zero a.toBitVec

theorem zero_add (a : UInt256) : ⟨0⟩ + a = a := by
  apply UInt256.ext
  simp only [add_toBitVec]
  exact BitVec.zero_add a.toBitVec

theorem sub_zero (a : UInt256) : a - ⟨0⟩ = a := by
  apply UInt256.ext
  simp only [sub_toBitVec]
  exact BitVec.sub_zero a.toBitVec

theorem sub_self (a : UInt256) : a - a = ⟨0⟩ := by
  apply UInt256.ext
  simp only [sub_toBitVec]
  exact BitVec.sub_self a.toBitVec

theorem add_sub_cancel (a b : UInt256) : (a + b) - b = a := by
  apply UInt256.ext
  simp only [add_toBitVec, sub_toBitVec]
  exact BitVec.add_sub_cancel a.toBitVec b.toBitVec

theorem sub_add_cancel (a b : UInt256) : (a - b) + b = a := by
  apply UInt256.ext
  simp only [add_toBitVec, sub_toBitVec]
  exact BitVec.sub_add_cancel a.toBitVec b.toBitVec

theorem mul_comm (a b : UInt256) : a * b = b * a := by
  apply UInt256.ext
  simp only [mul_toBitVec]
  exact BitVec.mul_comm a.toBitVec b.toBitVec

theorem mul_one (a : UInt256) : a * ⟨1⟩ = a := by
  apply UInt256.ext
  simp [mul_toBitVec]

theorem one_mul (a : UInt256) : ⟨1⟩ * a = a := by
  apply UInt256.ext
  simp [mul_toBitVec]

theorem mul_zero (a : UInt256) : a * ⟨0⟩ = ⟨0⟩ := by
  apply UInt256.ext
  simp [mul_toBitVec]

theorem zero_mul (a : UInt256) : ⟨0⟩ * a = ⟨0⟩ := by
  apply UInt256.ext
  simp [mul_toBitVec]

theorem toNat_lt_size (a : UInt256) : a.toNat < UInt256.size := by
  simpa [UInt256.toNat, UInt256.size] using a.toBitVec.isLt

theorem toNat_lt_pow256 (a : UInt256) : a.toNat < 2 ^ 256 := a.toBitVec.isLt

theorem eq_of_toNat_eq {a b : UInt256} (h : a.toNat = b.toNat) : a = b :=
  UInt256.ext (BitVec.eq_of_toNat_eq h)

@[simp]
theorem ofNat_toNat (a : UInt256) : UInt256.ofNat a.toNat = a := by
  cases a with
  | mk bv =>
    apply UInt256.ext
    change BitVec.ofNat 256 bv.toNat = bv
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem toNat_ofNat (n : Nat) : (UInt256.ofNat n).toNat = n % UInt256.size := by
  simp [UInt256.ofNat, UInt256.toNat, UInt256.size, BitVec.toNat_ofNat]

private theorem toNat_ofNat_mod (n : Nat) : (UInt256.ofNat n).toNat = n % 2 ^ 256 :=
  toNat_ofNat n

theorem eq0_zero : UInt256.eq0 ⟨0⟩ = true := by
  rfl

theorem eq0_one : UInt256.eq0 ⟨1⟩ = false := by
  rfl

theorem xor_two_pow_sub_one {n u : Nat} (h : u < 2 ^ n) :
    Nat.xor (2 ^ n - 1) u = 2 ^ n - 1 - u := by
  apply Nat.eq_of_testBit_eq
  intro i
  change ((2 ^ n - 1) ^^^ u).testBit i = (2 ^ n - 1 - u).testBit i
  rw [Nat.sub_sub, Nat.add_comm 1 u, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow_sub_succ h]
  by_cases hi : i < n
  · simp [hi]
  · have hu : u < 2 ^ i :=
      Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi))
    simp [hi, Nat.testBit_lt_two_pow hu]

theorem fromSigned_eq_toInt (a : UInt256) : a.fromSigned = a.toBitVec.toInt := by
  unfold UInt256.fromSigned BitVec.toInt
  have hcond : a.toNat < 2 ^ 255 ↔ 2 * a.toBitVec.toNat < 2 ^ 256 := by
    have h256 : (2 : Nat) ^ 256 = 2 * 2 ^ 255 := Nat.pow_succ'
    change a.toNat < 2 ^ 255 ↔ 2 * a.toNat < 2 ^ 256
    rw [h256]
    generalize (2 : Nat) ^ 255 = H
    omega
  by_cases h : a.toNat < 2 ^ 255
  · have h' : 2 * a.toBitVec.toNat < 2 ^ 256 := hcond.mp h
    rw [ite_eq_left h, ite_eq_left h']
    rfl
  · have h' : ¬ 2 * a.toBitVec.toNat < 2 ^ 256 := fun h' => h (hcond.mpr h')
    rw [ite_eq_right h, ite_eq_right h']
    have hlt : a.toNat < 2 ^ 256 := a.toBitVec.isLt
    have hxor : Nat.xor (UInt256.size - 1) a.val.val = 2 ^ 256 - 1 - a.toNat :=
      xor_two_pow_sub_one hlt
    change - ((Nat.xor (UInt256.size - 1) a.val.val : Nat) : Int) - 1 =
      (a.toNat : Int) - ((2 ^ 256 : Nat) : Int)
    rw [hxor]
    generalize (2 : Nat) ^ 256 = S at hlt ⊢
    omega

theorem toSigned_eq_ofInt {i : Int} (hlo : -(UInt256.size : Int) ≤ i) :
    UInt256.toSigned i = ⟨BitVec.ofInt 256 i⟩ := by
  cases i with
  | ofNat n => rfl
  | negSucc n =>
    apply UInt256.ext
    apply BitVec.eq_of_toNat_eq
    have hn : n < 2 ^ 256 := by
      rw [UInt256.size, Int.negSucc_eq] at hlo
      generalize (2 : Nat) ^ 256 = S at hlo ⊢
      omega
    have hsub : 2 ^ 256 - 1 - n < 2 ^ 256 := by
      generalize (2 : Nat) ^ 256 = S at hn ⊢
      omega
    change (BitVec.ofNat 256 (2 ^ 256 - 1 - n)).toNat = (BitVec.ofInt 256 (.negSucc n)).toNat
    rw [BitVec.ofInt_negSucc_eq_not_ofNat, BitVec.toNat_not, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsub, Nat.mod_eq_of_lt hn]

theorem toSigned_eq_ofNat_add (i : Int) :
    UInt256.toSigned i =
      if 0 ≤ i then UInt256.ofNat i.toNat else UInt256.ofNat (((UInt256.size : Int) + i).toNat) := by
  cases i with
  | ofNat n =>
    have h0 : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
    rw [ite_eq_left h0]
    rfl
  | negSucc n =>
    have h0 : ¬ ((0 : Int) ≤ Int.negSucc n) := by
      rw [Int.negSucc_eq]; omega
    rw [ite_eq_right h0]
    change UInt256.ofNat (UInt256.size - 1 - n) =
      UInt256.ofNat (((UInt256.size : Int) + Int.negSucc n).toNat)
    apply congrArg UInt256.ofNat
    rw [Int.negSucc_eq]
    generalize UInt256.size = S
    omega

theorem sub_toNat_of_le {a b : UInt256} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  change (a.toBitVec - b.toBitVec).toNat = a.toBitVec.toNat - b.toBitVec.toNat
  exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

theorem add_toNat_of_lt {a b : UInt256} (h : a.toNat + b.toNat < UInt256.size) :
    (a + b).toNat = a.toNat + b.toNat := by
  change (a.toBitVec + b.toBitVec).toNat = a.toBitVec.toNat + b.toBitVec.toNat
  exact BitVec.toNat_add_of_lt h

theorem lnot_toNat (a : UInt256) : a.lnot.toNat = UInt256.size - 1 - a.toNat := by
  unfold UInt256.lnot
  have hmax_lt : UInt256.size - 1 < UInt256.size := by
    have hpos : 0 < UInt256.size := Nat.two_pow_pos 256
    generalize UInt256.size = S at hpos ⊢
    omega
  have hmax : (UInt256.ofNat (UInt256.size - 1)).toNat = UInt256.size - 1 :=
    UInt256.toNat_ofNat_of_lt hmax_lt
  have hle : a.toNat ≤ (UInt256.ofNat (UInt256.size - 1)).toNat := by
    rw [hmax]
    have hlt : a.toNat < UInt256.size := a.toNat_lt_size
    generalize UInt256.size = S at hlt ⊢
    omega
  rw [sub_toNat_of_le hle, hmax]

/-! ## Bridge between `fromSigned`/`toSigned` and `int256`/`uint256OfInt` -/

theorem fromSigned_eq_int256 (a : UInt256) : UInt256.fromSigned a = int256 a.toNat := by
  rw [fromSigned_eq_toInt]
  unfold BitVec.toInt int256
  have hcond : a.toNat < 2 ^ 255 ↔ 2 * a.toBitVec.toNat < 2 ^ 256 := by
    have h256 : (2 : Nat) ^ 256 = 2 * 2 ^ 255 := Nat.pow_succ'
    change a.toNat < 2 ^ 255 ↔ 2 * a.toNat < 2 ^ 256
    rw [h256]
    generalize (2 : Nat) ^ 255 = H
    omega
  by_cases h : a.toNat < 2 ^ 255
  · rw [ite_eq_left (hcond.mp h), ite_eq_left h]
    rfl
  · rw [ite_eq_right (fun h' => h (hcond.mpr h')), ite_eq_right h]
    rfl

theorem toSigned_eq_ofNat_uint256OfInt {x : Int} (hlo : -(UInt256.size : Int) ≤ x) :
    UInt256.toSigned x = UInt256.ofNat (uint256OfInt x) := by
  rw [toSigned_eq_ofInt hlo]
  apply UInt256.ext
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  change uint256OfInt x = (UInt256.ofNat (uint256OfInt x)).toNat
  have hlt : uint256OfInt x < UInt256.size := by
    unfold uint256OfInt UInt256.size
    omega
  exact (UInt256.toNat_ofNat_of_lt hlt).symm

/-! ## Pure `Nat` and `Int` arithmetic helpers -/

theorem int_tmod_bounds (x d : Int) :
    (0 ≤ x → 0 ≤ x.tmod d ∧ x.tmod d ≤ x) ∧ (x ≤ 0 → x ≤ x.tmod d ∧ x.tmod d ≤ 0) := by
  have bound : (x.tmod d).natAbs ≤ x.natAbs := by
    rw [Int.natAbs_tmod]
    exact Nat.mod_le _ _
  constructor
  · intro hx
    exact ⟨Int.tmod_nonneg _ hx, by omega⟩
  · intro hx
    have := Int.tmod_nonneg d (Int.neg_nonneg_of_nonpos hx)
    rw [Int.neg_tmod] at this
    omega

/-! ## The signed number of a word -/

theorem int256_of_lt {w : Nat} (h : w < 2 ^ 255) : int256 w = (w : Int) := by
  unfold int256
  split <;> omega

theorem int256_of_ge {w : Nat} (h : 2 ^ 255 ≤ w) : int256 w = (w : Int) - 2 ^ 256 := by
  unfold int256
  split <;> omega

theorem int256_range (a : UInt256) :
    -(2 ^ 255) ≤ int256 a.toNat ∧ int256 a.toNat < 2 ^ 255 := by
  have ha := toNat_lt_pow256 a
  unfold int256
  split <;> omega

theorem uint256OfInt_lt (x : Int) : uint256OfInt x < 2 ^ 256 := by
  unfold uint256OfInt
  omega

theorem int256_uint256OfInt {x : Int} (h1 : -(2 ^ 255) ≤ x) (h2 : x < 2 ^ 255) :
    int256 (uint256OfInt x) = x := by
  unfold int256 uint256OfInt
  split <;> omega

theorem uint256OfInt_int256 {w : Nat} (h : w < 2 ^ 256) : uint256OfInt (int256 w) = w := by
  unfold int256 uint256OfInt
  split <;> omega

/-- A number and its signed reading agree modulo `2²⁵⁶`. -/
theorem int256_mod_cong (w : Nat) :
    (w : Int) % (2 ^ 256 : Int) = int256 w % (2 ^ 256 : Int) := by
  unfold int256
  split <;> omega

/-- The signed number of a wrapped result is `x` when `x` is in the signed range and agrees with
the unwrapped result modulo `2²⁵⁶`. -/
theorem int256_wrap {n : Nat} {x : Int}
    (key : (n : Int) % (2 ^ 256 : Int) = x % (2 ^ 256 : Int))
    (h1 : -(2 ^ 255) ≤ x) (h2 : x < 2 ^ 255) :
    int256 (n % 2 ^ 256) = x := by
  unfold int256
  split <;> omega

theorem ofNat_int256_of_lt {n : Nat} (h : n < 2 ^ 255) : int256 (UInt256.ofNat n).toNat = n := by
  rw [toNat_ofNat_of_lt (by change n < 2 ^ 256; omega), int256_of_lt h]

/-- The signed number of a word whose number `k` is below `2²⁵⁵`. -/
theorem int256_of_toNat_eq {a : UInt256} {k : Nat} (h : a.toNat = k) (hk : k < 2 ^ 255) :
    int256 a.toNat = (k : Int) := by
  rw [h, int256_of_lt hk]

/-- The number of a word whose signed number is the natural number `k`. -/
theorem toNat_of_int256_eq {a : UInt256} {k : Nat} (h : int256 a.toNat = (k : Int)) :
    a.toNat = k := by
  have ha := toNat_lt_pow256 a
  by_cases hsmall : a.toNat < 2 ^ 255
  · rw [int256_of_lt hsmall] at h
    omega
  · rw [int256_of_ge (by omega)] at h
    omega

theorem int256_eq_min_iff {a : UInt256} :
    int256 a.toNat = -(2 ^ 255) ↔ a.toNat = 2 ^ 255 := by
  have ha := toNat_lt_pow256 a
  unfold int256
  split <;> omega

theorem int256_eq_zero_iff {a : UInt256} :
    int256 a.toNat = 0 ↔ a.toNat = 0 := by
  have ha := toNat_lt_pow256 a
  unfold int256
  split <;> omega

theorem toNat_eq_of_int256_eq {a b : UInt256} (h : int256 a.toNat = int256 b.toNat) :
    a.toNat = b.toNat := by
  have ha := toNat_lt_pow256 a
  have hb := toNat_lt_pow256 b
  unfold int256 at h
  split at h <;> split at h <;> omega

theorem eq_of_int256_eq {a b : UInt256} (h : int256 a.toNat = int256 b.toNat) : a = b :=
  eq_of_toNat_eq (toNat_eq_of_int256_eq h)

/-! ## Addition, subtraction, multiplication, division, remainder -/

theorem add_toNat (a b : UInt256) : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 256 := rfl

theorem add_int256 {a b : UInt256}
    (h1 : -(2 ^ 255) ≤ int256 a.toNat + int256 b.toNat)
    (h2 : int256 a.toNat + int256 b.toNat < 2 ^ 255) :
    int256 (a + b).toNat = int256 a.toNat + int256 b.toNat := by
  rw [add_toNat]
  refine int256_wrap ?_ h1 h2
  rw [Int.natCast_add, Int.add_emod, int256_mod_cong a.toNat, int256_mod_cong b.toNat,
    ← Int.add_emod]

theorem sub_toNat (a b : UInt256) :
    (a - b).toNat = (a.toNat + 2 ^ 256 - b.toNat) % 2 ^ 256 := by
  have hb := toNat_lt_pow256 b
  have h : (a - b).toNat = (2 ^ 256 - b.toNat + a.toNat) % 2 ^ 256 := rfl
  rw [h]
  congr 1
  omega

theorem sub_int256 {a b : UInt256}
    (h1 : -(2 ^ 255) ≤ int256 a.toNat - int256 b.toNat)
    (h2 : int256 a.toNat - int256 b.toNat < 2 ^ 255) :
    int256 (a - b).toNat = int256 a.toNat - int256 b.toNat := by
  have hb := toNat_lt_pow256 b
  rw [sub_toNat]
  refine int256_wrap ?_ h1 h2
  have hc : ((a.toNat + 2 ^ 256 - b.toNat : Nat) : Int) =
      (a.toNat : Int) - (b.toNat : Int) + 2 ^ 256 := by omega
  rw [hc, Int.add_emod_right, Int.sub_emod, int256_mod_cong a.toNat, int256_mod_cong b.toNat,
    ← Int.sub_emod]

/-- `sub(0, a)` negates a signed word when it is not `−2²⁵⁵`. -/
theorem zero_sub_int256 {a : UInt256} (h : -(2 ^ 255) < int256 a.toNat) :
    int256 (UInt256.ofNat 0 - a).toNat = -int256 a.toNat := by
  have h0 : int256 (UInt256.ofNat 0).toNat = 0 := by decide
  have hr := int256_range a
  have hs := sub_int256 (a := UInt256.ofNat 0) (b := a) (by rw [h0]; omega) (by rw [h0]; omega)
  rw [h0, Int.zero_sub] at hs
  exact hs

theorem mul_toNat (a b : UInt256) : (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 256 := rfl

theorem mul_toNat_of_lt {a b : UInt256} (h : a.toNat * b.toNat < 2 ^ 256) :
    (a * b).toNat = a.toNat * b.toNat :=
  Nat.mod_eq_of_lt h

theorem mul_int256 {a b : UInt256}
    (h1 : -(2 ^ 255) ≤ int256 a.toNat * int256 b.toNat)
    (h2 : int256 a.toNat * int256 b.toNat < 2 ^ 255) :
    int256 (a * b).toNat = int256 a.toNat * int256 b.toNat := by
  rw [mul_toNat]
  refine int256_wrap ?_ h1 h2
  rw [Int.natCast_mul, Int.mul_emod, int256_mod_cong a.toNat, int256_mod_cong b.toNat,
    ← Int.mul_emod]

/-- Division by zero gives zero in the EVM and on natural numbers, so the result needs no case. -/
theorem div_toNat (a b : UInt256) : (a / b).toNat = a.toNat / b.toNat := rfl

theorem mod_toNat (a b : UInt256) :
    (UInt256.mod a b).toNat = if b.toNat = 0 then 0 else a.toNat % b.toNat := by
  unfold UInt256.mod
  split <;> rename_i h
  · have hz : b.toNat = 0 := congrArg Fin.val (beq_iff_eq.mp h)
    rw [ite_eq_left hz]
    rfl
  · have hz : b.toNat ≠ 0 := fun hz => h (beq_iff_eq.mpr (Fin.ext hz))
    rw [ite_eq_right hz]
    rfl

theorem mod_toNat_of_ne_zero {a b : UInt256} (h : b.toNat ≠ 0) :
    (UInt256.mod a b).toNat = a.toNat % b.toNat := by
  rw [mod_toNat, ite_eq_right h]

/-! ## Words that hold a `Bool` -/

@[simp]
theorem fromBool_toNat (c : Bool) : (UInt256.fromBool c).toNat = if c then 1 else 0 := by
  cases c <;> rfl

@[simp]
theorem int256_ite_one_zero (p : Prop) [Decidable p] :
    int256 (if p then 1 else 0) = if p then (1 : Int) else 0 := by
  split <;> decide

@[simp]
theorem ite_one_zero_eq_zero_iff (p : Prop) [Decidable p] :
    ((if p then (1 : Nat) else 0) = 0) ↔ ¬ p := by
  split <;> simp_all

@[simp]
theorem ite_one_zero_ne_zero_iff (p : Prop) [Decidable p] :
    ((if p then (1 : Nat) else 0) ≠ 0) ↔ p := by
  split <;> simp_all

@[simp]
theorem ite_one_zero_int_eq_zero_iff (p : Prop) [Decidable p] :
    ((if p then (1 : Int) else 0) = 0) ↔ ¬ p := by
  split <;> simp_all

@[simp]
theorem ite_one_zero_int_ne_zero_iff (p : Prop) [Decidable p] :
    ((if p then (1 : Int) else 0) ≠ 0) ↔ p := by
  split <;> simp_all

@[simp ↓]
theorem fromBool_int256 (c : Bool) :
    int256 (UInt256.fromBool c).toNat = if c then (1 : Int) else 0 := by
  cases c <;> decide

theorem fromBool_ne_zero {c : Bool} : UInt256.fromBool c ≠ UInt256.ofNat 0 ↔ c = true := by
  cases c <;> decide

theorem fromBool_eq_zero {c : Bool} : UInt256.fromBool c = UInt256.ofNat 0 ↔ c = false := by
  cases c <;> decide

@[simp]
theorem isZero_fromBool (c : Bool) :
    UInt256.isZero (UInt256.fromBool c) = UInt256.fromBool (!c) := by
  cases c <;> decide

@[simp ↓]
theorem isZero_isZero_fromBool (c : Bool) :
    UInt256.isZero (UInt256.isZero (UInt256.fromBool c)) = UInt256.fromBool c := by
  rw [isZero_fromBool, isZero_fromBool, Bool.not_not]

@[simp]
theorem isZero_isZero_lt (a b : UInt256) :
    UInt256.isZero (UInt256.isZero (UInt256.lt a b)) = UInt256.lt a b :=
  isZero_isZero_fromBool _

@[simp]
theorem isZero_isZero_gt (a b : UInt256) :
    UInt256.isZero (UInt256.isZero (UInt256.gt a b)) = UInt256.gt a b :=
  isZero_isZero_fromBool _

@[simp]
theorem isZero_isZero_slt (a b : UInt256) :
    UInt256.isZero (UInt256.isZero (UInt256.slt a b)) = UInt256.slt a b :=
  isZero_isZero_fromBool _

@[simp]
theorem isZero_isZero_sgt (a b : UInt256) :
    UInt256.isZero (UInt256.isZero (UInt256.sgt a b)) = UInt256.sgt a b :=
  isZero_isZero_fromBool _

@[simp]
theorem isZero_isZero_eq (a b : UInt256) :
    UInt256.isZero (UInt256.isZero (UInt256.eq a b)) = UInt256.eq a b :=
  isZero_isZero_fromBool _

@[simp]
theorem isZero_isZero_isZero (a : UInt256) :
    UInt256.isZero (UInt256.isZero (UInt256.isZero a)) = UInt256.isZero a :=
  isZero_isZero_fromBool _

@[simp]
theorem land_fromBool (c d : Bool) :
    UInt256.land (UInt256.fromBool c) (UInt256.fromBool d) = UInt256.fromBool (c && d) := by
  cases c <;> cases d <;> decide

@[simp]
theorem lor_fromBool (c d : Bool) :
    UInt256.lor (UInt256.fromBool c) (UInt256.fromBool d) = UInt256.fromBool (c || d) := by
  cases c <;> cases d <;> decide

@[simp]
theorem xor_fromBool (c d : Bool) :
    UInt256.xor (UInt256.fromBool c) (UInt256.fromBool d) = UInt256.fromBool (Bool.xor c d) := by
  cases c <;> cases d <;> decide

private theorem fromBool_decide_toNat (p : Prop) [Decidable p] :
    (UInt256.fromBool (decide p)).toNat = if p then 1 else 0 := by
  by_cases h : p
  · rw [decide_eq_true h, ite_eq_left h]
    rfl
  · rw [decide_eq_false h, ite_eq_right h]
    rfl

/-! ## Comparisons -/

theorem lt_eq_fromBool (a b : UInt256) :
    UInt256.lt a b = UInt256.fromBool (decide (a.toNat < b.toNat)) := rfl

theorem lt_toNat (a b : UInt256) :
    (UInt256.lt a b).toNat = if a.toNat < b.toNat then 1 else 0 := by
  rw [lt_eq_fromBool, fromBool_decide_toNat]

theorem lt_ne_zero {a b : UInt256} : UInt256.lt a b ≠ UInt256.ofNat 0 ↔ a.toNat < b.toNat := by
  rw [lt_eq_fromBool, fromBool_ne_zero, decide_eq_true_eq]

theorem lt_eq_zero {a b : UInt256} : UInt256.lt a b = UInt256.ofNat 0 ↔ b.toNat ≤ a.toNat := by
  rw [lt_eq_fromBool, fromBool_eq_zero, decide_eq_false_iff_not, Nat.not_lt]

theorem gt_eq_fromBool (a b : UInt256) :
    UInt256.gt a b = UInt256.fromBool (decide (b.toNat < a.toNat)) := rfl

theorem gt_toNat (a b : UInt256) :
    (UInt256.gt a b).toNat = if b.toNat < a.toNat then 1 else 0 := by
  rw [gt_eq_fromBool, fromBool_decide_toNat]

theorem gt_ne_zero {a b : UInt256} : UInt256.gt a b ≠ UInt256.ofNat 0 ↔ b.toNat < a.toNat := by
  rw [gt_eq_fromBool, fromBool_ne_zero, decide_eq_true_eq]

theorem gt_eq_zero {a b : UInt256} : UInt256.gt a b = UInt256.ofNat 0 ↔ a.toNat ≤ b.toNat := by
  rw [gt_eq_fromBool, fromBool_eq_zero, decide_eq_false_iff_not, Nat.not_lt]

theorem eq_eq_fromBool (a b : UInt256) :
    UInt256.eq a b = UInt256.fromBool (decide (a.toNat = b.toNat)) :=
  congrArg UInt256.fromBool
    (decide_eq_decide.mpr ⟨congrArg UInt256.toNat, eq_of_toNat_eq⟩)

theorem eq_toNat (a b : UInt256) :
    (UInt256.eq a b).toNat = if a.toNat = b.toNat then 1 else 0 := by
  rw [eq_eq_fromBool, fromBool_decide_toNat]

theorem eq_ne_zero {a b : UInt256} : UInt256.eq a b ≠ UInt256.ofNat 0 ↔ a.toNat = b.toNat := by
  rw [eq_eq_fromBool, fromBool_ne_zero, decide_eq_true_eq]

theorem eq_eq_zero {a b : UInt256} : UInt256.eq a b = UInt256.ofNat 0 ↔ a.toNat ≠ b.toNat := by
  rw [eq_eq_fromBool, fromBool_eq_zero, decide_eq_false_iff_not]

theorem isZero_eq_fromBool (a : UInt256) :
    UInt256.isZero a = UInt256.fromBool (decide (a.toNat = 0)) :=
  congrArg UInt256.fromBool
    (decide_eq_decide.mpr ⟨congrArg UInt256.toNat, fun h => eq_of_toNat_eq (b := ⟨0⟩) h⟩)

theorem isZero_toNat (a : UInt256) :
    (UInt256.isZero a).toNat = if a.toNat = 0 then 1 else 0 := by
  rw [isZero_eq_fromBool, fromBool_decide_toNat]

theorem isZero_ne_zero {a : UInt256} : UInt256.isZero a ≠ UInt256.ofNat 0 ↔ a.toNat = 0 := by
  rw [isZero_eq_fromBool, fromBool_ne_zero, decide_eq_true_eq]

theorem isZero_eq_zero {a : UInt256} : UInt256.isZero a = UInt256.ofNat 0 ↔ a.toNat ≠ 0 := by
  rw [isZero_eq_fromBool, fromBool_eq_zero, decide_eq_false_iff_not]

/-! ## Signed comparisons -/

private theorem sltBool_eq (a b : UInt256) :
    UInt256.sltBool a b = decide (int256 a.toNat < int256 b.toNat) := by
  have ha := toNat_lt_pow256 a
  have hb := toNat_lt_pow256 b
  have hlt : (a < b) = (a.toNat < b.toNat) := rfl
  unfold UInt256.sltBool
  by_cases hna : a.toNat ≥ 2 ^ 255 <;> by_cases hnb : b.toNat ≥ 2 ^ 255
  · rw [ite_eq_left hna, ite_eq_left hnb, int256_of_ge hna, int256_of_ge hnb]
    refine decide_eq_decide.mpr ?_
    rw [hlt]
    constructor <;> intro _ <;> omega
  · rw [ite_eq_left hna, ite_eq_right hnb, int256_of_ge hna,
      int256_of_lt (by omega : b.toNat < 2 ^ 255)]
    exact (decide_eq_true (by omega)).symm
  · rw [ite_eq_right hna, ite_eq_left hnb, int256_of_lt (by omega : a.toNat < 2 ^ 255),
      int256_of_ge hnb]
    exact (decide_eq_false (by omega)).symm
  · rw [ite_eq_right hna, ite_eq_right hnb, int256_of_lt (by omega : a.toNat < 2 ^ 255),
      int256_of_lt (by omega : b.toNat < 2 ^ 255)]
    refine decide_eq_decide.mpr ?_
    rw [hlt]
    constructor <;> intro _ <;> omega

private theorem sgtBool_eq_sltBool (a b : UInt256) :
    UInt256.sgtBool a b = UInt256.sltBool b a := by
  unfold UInt256.sgtBool UInt256.sltBool
  by_cases hna : a.toNat ≥ 2 ^ 255 <;> by_cases hnb : b.toNat ≥ 2 ^ 255 <;>
    simp [hna, hnb]

theorem slt_eq_fromBool (a b : UInt256) :
    UInt256.slt a b = UInt256.fromBool (decide (int256 a.toNat < int256 b.toNat)) :=
  congrArg UInt256.fromBool (sltBool_eq a b)

theorem slt_toNat (a b : UInt256) :
    (UInt256.slt a b).toNat = if int256 a.toNat < int256 b.toNat then 1 else 0 := by
  rw [slt_eq_fromBool, fromBool_decide_toNat]

theorem slt_ne_zero {a b : UInt256} :
    UInt256.slt a b ≠ UInt256.ofNat 0 ↔ int256 a.toNat < int256 b.toNat := by
  rw [slt_eq_fromBool, fromBool_ne_zero, decide_eq_true_eq]

theorem slt_eq_zero {a b : UInt256} :
    UInt256.slt a b = UInt256.ofNat 0 ↔ int256 b.toNat ≤ int256 a.toNat := by
  rw [slt_eq_fromBool, fromBool_eq_zero, decide_eq_false_iff_not, Int.not_lt]

theorem sgt_eq_fromBool (a b : UInt256) :
    UInt256.sgt a b = UInt256.fromBool (decide (int256 b.toNat < int256 a.toNat)) :=
  congrArg UInt256.fromBool ((sgtBool_eq_sltBool a b).trans (sltBool_eq b a))

theorem sgt_toNat (a b : UInt256) :
    (UInt256.sgt a b).toNat = if int256 b.toNat < int256 a.toNat then 1 else 0 := by
  rw [sgt_eq_fromBool, fromBool_decide_toNat]

theorem sgt_ne_zero {a b : UInt256} :
    UInt256.sgt a b ≠ UInt256.ofNat 0 ↔ int256 b.toNat < int256 a.toNat := by
  rw [sgt_eq_fromBool, fromBool_ne_zero, decide_eq_true_eq]

theorem sgt_eq_zero {a b : UInt256} :
    UInt256.sgt a b = UInt256.ofNat 0 ↔ int256 a.toNat ≤ int256 b.toNat := by
  rw [sgt_eq_fromBool, fromBool_eq_zero, decide_eq_false_iff_not, Int.not_lt]

theorem sgt_zero_toNat_of_lt {a : UInt256} (h : a.toNat < 2 ^ 255) :
    (UInt256.sgt a (UInt256.ofNat 0)).toNat = if a.toNat = 0 then 0 else 1 := by
  rw [sgt_toNat, ofNat_int256_of_lt (Nat.two_pow_pos 255), int256_of_lt h]
  split <;> split <;> omega

/-! ## Bitwise operations -/

theorem land_toNat (a b : UInt256) : (UInt256.land a b).toNat = a.toNat &&& b.toNat := by
  show (Fin.land a.val b.val).val = _
  simp only [Fin.land]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left a.val.isLt)

theorem lor_toNat (a b : UInt256) : (UInt256.lor a b).toNat = a.toNat ||| b.toNat := by
  show (Fin.lor a.val b.val).val = _
  simp only [Fin.lor]
  exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow a.val.isLt b.val.isLt)

theorem xor_toNat (a b : UInt256) : (UInt256.xor a b).toNat = a.toNat ^^^ b.toNat := by
  show (Fin.xor a.val b.val).val = _
  simp only [Fin.xor]
  exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow a.val.isLt b.val.isLt)

/-- The mask `m = 2ᵏ − 1` keeps the low `k` bits. -/
theorem land_mask_toNat {a : UInt256} {m k : Nat} (hm : m + 1 = 2 ^ k) :
    (UInt256.land a (UInt256.ofNat m)).toNat = a.toNat % 2 ^ k := by
  have ha := toNat_lt_pow256 a
  have hpos := Nat.two_pow_pos k
  have hm' : m = 2 ^ k - 1 := by omega
  subst hm'
  rw [land_toNat, toNat_ofNat_mod]
  by_cases hk : k ≤ 256
  · have hle : 2 ^ k ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) hk
    rw [Nat.mod_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ 256), Nat.and_two_pow_sub_one_eq_mod]
  · obtain ⟨t, ht⟩ := Nat.pow_dvd_pow 2 (by omega : 256 ≤ k)
    have hmask : (2 ^ k - 1) % 2 ^ 256 = 2 ^ 256 - 1 := by
      rw [ht] at hpos ⊢
      omega
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- The mask `m = 2ᵏ − 1` leaves a word below `2ᵏ` unchanged. -/
theorem land_mask_of_lt {a : UInt256} {m k : Nat} (hm : m + 1 = 2 ^ k) (h : a.toNat < 2 ^ k) :
    UInt256.land a (UInt256.ofNat m) = a :=
  eq_of_toNat_eq (by rw [land_mask_toNat hm, Nat.mod_eq_of_lt h])

@[simp]
theorem land_land_self (a b : UInt256) :
    UInt256.land (UInt256.land a b) b = UInt256.land a b :=
  eq_of_toNat_eq (by rw [land_toNat, land_toNat, Nat.and_assoc, Nat.and_self])

@[simp]
theorem land_self_land (a b : UInt256) :
    UInt256.land a (UInt256.land a b) = UInt256.land a b :=
  eq_of_toNat_eq (by rw [land_toNat, land_toNat, ← Nat.and_assoc, Nat.and_self])

@[simp]
theorem land_land_self_left (a b : UInt256) :
    UInt256.land (UInt256.land a b) a = UInt256.land a b :=
  eq_of_toNat_eq (by rw [land_toNat, land_toNat, Nat.and_comm a.toNat b.toNat,
    Nat.and_assoc, Nat.and_self, Nat.and_comm])

@[simp]
theorem land_self_land_right (a b : UInt256) :
    UInt256.land b (UInt256.land a b) = UInt256.land a b :=
  eq_of_toNat_eq (by rw [land_toNat, land_toNat, Nat.and_comm b.toNat,
    Nat.and_assoc, Nat.and_self])

theorem land_comm (a b : UInt256) : UInt256.land a b = UInt256.land b a :=
  eq_of_toNat_eq (by rw [land_toNat, land_toNat, Nat.and_comm])

/-- Masking a word `< 256` with `0xff` on the right is a no-op. -/
theorem land_mask_0xff_of_lt {a : UInt256} (h : a.toNat < 256) :
    UInt256.land a (UInt256.ofNat 0xff) = a :=
  land_mask_of_lt (k := 8) (by decide) h

/-- Masking a word `< 256` with `0xff` on the left is a no-op. -/
theorem land_mask_0xff_left_of_lt {a : UInt256} (h : a.toNat < 256) :
    UInt256.land (UInt256.ofNat 0xff) a = a := by
  rw [land_comm]
  exact land_mask_0xff_of_lt h

/-- Masking `UInt256.ofNat n` with `0xff` on the right when `n < 256` is a no-op. -/
theorem land_ofNat_mask_0xff_of_lt {n : Nat} (h : n < 256) :
    UInt256.land (UInt256.ofNat n) (UInt256.ofNat 0xff) = UInt256.ofNat n :=
  land_mask_0xff_of_lt (by rw [toNat_ofNat_of_lt (by change n < 2 ^ 256; omega)]; exact h)

/-- Masking `UInt256.ofNat n` with `0xff` on the left when `n < 256` is a no-op. -/
theorem land_mask_0xff_ofNat_of_lt {n : Nat} (h : n < 256) :
    UInt256.land (UInt256.ofNat 0xff) (UInt256.ofNat n) = UInt256.ofNat n :=
  land_mask_0xff_left_of_lt (by rw [toNat_ofNat_of_lt (by change n < 2 ^ 256; omega)]; exact h)

theorem lor_comm (a b : UInt256) : UInt256.lor a b = UInt256.lor b a :=
  eq_of_toNat_eq (by rw [lor_toNat, lor_toNat, Nat.or_comm])

theorem xor_comm (a b : UInt256) : UInt256.xor a b = UInt256.xor b a :=
  eq_of_toNat_eq (by rw [xor_toNat, xor_toNat, Nat.xor_comm])

@[simp]
theorem lnot_max_uint256 :
    UInt256.lnot
        (UInt256.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) =
      UInt256.ofNat 0 := by
  decide

@[simp]
theorem land_zero_word (a : UInt256) : UInt256.land a (UInt256.ofNat 0) = UInt256.ofNat 0 :=
  eq_of_toNat_eq (by rw [land_toNat, toNat_ofNat_of_lt (Nat.two_pow_pos 256), Nat.and_zero])

@[simp]
theorem zero_land_word (a : UInt256) : UInt256.land (UInt256.ofNat 0) a = UInt256.ofNat 0 :=
  eq_of_toNat_eq (by rw [land_toNat, toNat_ofNat_of_lt (Nat.two_pow_pos 256), Nat.zero_and])

@[simp]
theorem lor_zero_word (a : UInt256) : UInt256.lor a (UInt256.ofNat 0) = a :=
  eq_of_toNat_eq (by rw [lor_toNat, toNat_ofNat_of_lt (Nat.two_pow_pos 256), Nat.or_zero])

@[simp]
theorem zero_lor_word (a : UInt256) : UInt256.lor (UInt256.ofNat 0) a = a :=
  eq_of_toNat_eq (by rw [lor_toNat, toNat_ofNat_of_lt (Nat.two_pow_pos 256), Nat.zero_or])

@[simp]
theorem land_max_uint256 (a : UInt256) :
    UInt256.land a
        (UInt256.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) = a :=
  land_mask_of_lt (k := 256) (by decide) (toNat_lt_pow256 a)

@[simp]
theorem max_uint256_land (a : UInt256) :
    UInt256.land
        (UInt256.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) a = a :=
  (land_comm _ _).trans (land_max_uint256 a)

/-- The branch-free choice `a ^ ((a ^ b) ⋅ c)` between two words: `b` when `c` is `true`, and `a`
when `c` is `false`. -/
theorem xor_mul_fromBool (a b : UInt256) (c : Bool) :
    UInt256.xor a (UInt256.xor a b * UInt256.fromBool c) = if c then b else a := by
  have hx : a.toNat ^^^ b.toNat < 2 ^ 256 :=
    Nat.xor_lt_two_pow (toNat_lt_pow256 a) (toNat_lt_pow256 b)
  apply eq_of_toNat_eq
  rw [xor_toNat, mul_toNat, xor_toNat, fromBool_toNat]
  cases c
  · show a.toNat ^^^ (a.toNat ^^^ b.toNat) * 0 % 2 ^ 256 = a.toNat
    rw [Nat.mul_zero, Nat.zero_mod, Nat.xor_zero]
  · show a.toNat ^^^ (a.toNat ^^^ b.toNat) * 1 % 2 ^ 256 = b.toNat
    rw [Nat.mul_one, Nat.mod_eq_of_lt hx, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-! ## Words written as `UInt256.ofNat` -/

theorem ofNat_add_ofNat (a b : Nat) :
    UInt256.ofNat a + UInt256.ofNat b = UInt256.ofNat (a + b) := by
  apply eq_of_toNat_eq
  rw [add_toNat, toNat_ofNat_mod, toNat_ofNat_mod, toNat_ofNat_mod]
  exact (Nat.add_mod a b (2 ^ 256)).symm

theorem ofNat_sub_ofNat {a b : Nat} (h : b ≤ a) :
    UInt256.ofNat a - UInt256.ofNat b = UInt256.ofNat (a - b) := by
  apply eq_of_toNat_eq
  rw [sub_toNat, toNat_ofNat_mod, toNat_ofNat_mod, toNat_ofNat_mod]
  omega

/-! ## Shifts -/

theorem shiftLeft_toNat (value shift : UInt256) :
    (UInt256.shiftLeft value shift).toNat = (value.toNat * 2 ^ shift.toNat) % 2 ^ 256 := by
  unfold UInt256.shiftLeft
  change (if 256 ≤ shift.toNat then _ else _ : UInt256).toNat = _
  split <;> rename_i h
  · rw [Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (Nat.pow_dvd_pow 2 h) (Nat.dvd_mul_left _ _))]
    rfl
  · change value.toNat <<< shift.toNat % 2 ^ 256 = _
    rw [Nat.shiftLeft_eq]

theorem shiftLeft_toNat_of_lt {value shift : UInt256}
    (h : value.toNat * 2 ^ shift.toNat < 2 ^ 256) :
    (UInt256.shiftLeft value shift).toNat = value.toNat * 2 ^ shift.toNat := by
  rw [shiftLeft_toNat, Nat.mod_eq_of_lt h]

@[simp]
theorem shiftLeft_zero (value : UInt256) :
    UInt256.shiftLeft value (UInt256.ofNat 0) = value := by
  apply eq_of_toNat_eq
  rw [shiftLeft_toNat, toNat_ofNat_of_lt (Nat.two_pow_pos 256), Nat.pow_zero, Nat.mul_one,
    Nat.mod_eq_of_lt (toNat_lt_pow256 value)]

theorem shiftLeft_int256 {value shift : UInt256}
    (h1 : -(2 ^ 255) ≤ int256 value.toNat * 2 ^ shift.toNat)
    (h2 : int256 value.toNat * 2 ^ shift.toNat < 2 ^ 255) :
    int256 (UInt256.shiftLeft value shift).toNat = int256 value.toNat * 2 ^ shift.toNat := by
  rw [shiftLeft_toNat]
  refine int256_wrap ?_ h1 h2
  have hc : ((value.toNat * 2 ^ shift.toNat : Nat) : Int) =
      (value.toNat : Int) * 2 ^ shift.toNat := rfl
  rw [hc, Int.mul_emod, int256_mod_cong value.toNat, ← Int.mul_emod]

/-- Disjoint bit sets combine without carry on natural numbers. -/
private theorem nat_or_eq_add_of_disjoint {a b : Nat}
    (h : ∀ i, ¬ (a.testBit i = true ∧ b.testBit i = true)) :
    a ||| b = a + b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha; simp
    · have hlt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)
      have hdiv_disj : ∀ i, ¬ ((a / 2).testBit i = true ∧ (b / 2).testBit i = true) := by
        intro i hi
        have h1 := h (i + 1)
        rw [Nat.testBit_succ, Nat.testBit_succ] at h1
        exact h1 hi
      have hrec := ih (a / 2) hlt hdiv_disj
      have hdiv_or : (a ||| b) / 2 = a / 2 ||| b / 2 := by
        simpa only [Nat.shiftRight_eq_div_pow, Nat.pow_one] using
          (Nat.shiftRight_or_distrib (a := a) (b := b) (i := 1))
      have hbit0 : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
        intro ⟨ha1, hb1⟩
        have h0 := h 0
        simp [Nat.testBit_zero, ha1, hb1] at h0
      have hmod_or : (a ||| b) % 2 = a % 2 + b % 2 := by
        have h1 : ∀ z : Nat, z % 2 = z &&& 1 := fun z => (Nat.and_one_is_mod z).symm
        rw [h1 (a ||| b), Nat.and_or_distrib_right, ← h1 a, ← h1 b]
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2
        · rw [ha2, hb2]; decide
        · rw [ha2, hb2]; decide
        · rw [ha2, hb2]; decide
        · exact absurd ⟨ha2, hb2⟩ hbit0
      have hda := Nat.div_add_mod a 2
      have hdb := Nat.div_add_mod b 2
      have hdo := Nat.div_add_mod (a ||| b) 2
      omega

/-- Disjoint bit fields combine without carry on natural numbers: `a ⋅ 2ᵏ ||| b = a ⋅ 2ᵏ + b`
when `b < 2ᵏ`. -/
private theorem nat_mul_two_pow_or_eq_add (a : Nat) {k b : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hb]

/-- Disjoint bit fields combine without carry: shifting `hi` left by `shift` bits clears the low
`shift` bits, so bitwise OR with `lo < 2ˢʰⁱᶠᵗ` equals word addition. -/
theorem lor_shiftLeft_eq_add {hi shift lo : UInt256} (hlo : lo.toNat < 2 ^ shift.toNat) :
    UInt256.lor (UInt256.shiftLeft hi shift) lo = UInt256.shiftLeft hi shift + lo := by
  apply eq_of_toNat_eq
  rw [lor_toNat, add_toNat, shiftLeft_toNat]
  by_cases hs : shift.toNat < 256
  · have hpow : 2 ^ 256 = 2 ^ (256 - shift.toNat) * 2 ^ shift.toNat := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hs)]
    have hmod : (hi.toNat * 2 ^ shift.toNat) % 2 ^ 256 =
        (hi.toNat % 2 ^ (256 - shift.toNat)) * 2 ^ shift.toNat := by
      rw [hpow, Nat.mul_mod_mul_right]
    have hr : hi.toNat % 2 ^ (256 - shift.toNat) < 2 ^ (256 - shift.toNat) :=
      Nat.mod_lt _ (Nat.two_pow_pos _)
    have hsum : (hi.toNat % 2 ^ (256 - shift.toNat)) * 2 ^ shift.toNat + lo.toNat < 2 ^ 256 := by
      have hle : (hi.toNat % 2 ^ (256 - shift.toNat) + 1) * 2 ^ shift.toNat ≤ 2 ^ 256 := by
        rw [hpow]
        exact Nat.mul_le_mul_right _ hr
      rw [Nat.add_mul, Nat.one_mul] at hle
      omega
    rw [hmod, nat_mul_two_pow_or_eq_add _ hlo, Nat.mod_eq_of_lt hsum]
  · have hdvd : 2 ^ 256 ∣ hi.toNat * 2 ^ shift.toNat :=
      Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_left _ _)
    rw [Nat.mod_eq_zero_of_dvd hdvd, Nat.zero_or, Nat.zero_add,
      Nat.mod_eq_of_lt (toNat_lt_pow256 lo)]

/-- Disjoint bit fields pack as `hi ⋅ 2ˢʰⁱᶠᵗ + lo` when `hi ⋅ 2ˢʰⁱᶠᵗ < 2²⁵⁶` and
`lo < 2ˢʰⁱᶠᵗ`. -/
theorem lor_shiftLeft_toNat {hi shift lo : UInt256}
    (hhi : hi.toNat * 2 ^ shift.toNat < 2 ^ 256)
    (hlo : lo.toNat < 2 ^ shift.toNat) :
    (UInt256.lor (UInt256.shiftLeft hi shift) lo).toNat =
      hi.toNat * 2 ^ shift.toNat + lo.toNat := by
  rw [lor_toNat, shiftLeft_toNat_of_lt hhi, nat_mul_two_pow_or_eq_add _ hlo]

/-- Disjoint bit fields pack as `lo + hi ⋅ 2ˢʰⁱᶠᵗ` when `lo` is on the left of `lor`. -/
theorem lor_shiftLeft_right_toNat {lo hi shift : UInt256}
    (hhi : hi.toNat * 2 ^ shift.toNat < 2 ^ 256)
    (hlo : lo.toNat < 2 ^ shift.toNat) :
    (UInt256.lor lo (UInt256.shiftLeft hi shift)).toNat =
      lo.toNat + hi.toNat * 2 ^ shift.toNat := by
  rw [lor_comm, lor_shiftLeft_toNat hhi hlo, Nat.add_comm]

theorem shiftRight_toNat (value shift : UInt256) :
    (UInt256.shiftRight value shift).toNat = value.toNat / 2 ^ shift.toNat := by
  have hv := toNat_lt_pow256 value
  unfold UInt256.shiftRight
  change (if 256 ≤ shift.toNat then _ else _ : UInt256).toNat = _
  split <;> rename_i h
  · rw [Nat.div_eq_of_lt
      (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) h))]
    rfl
  · change value.toNat >>> shift.toNat % 2 ^ 256 = _
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv)

@[simp]
theorem shiftRight_zero (value : UInt256) :
    UInt256.shiftRight value (UInt256.ofNat 0) = value := by
  apply eq_of_toNat_eq
  rw [shiftRight_toNat, toNat_ofNat_of_lt (Nat.two_pow_pos 256), Nat.pow_zero, Nat.div_one]

private theorem complement_toNat (a : UInt256) :
    (UInt256.complement a).toNat = 2 ^ 256 - 1 - a.toNat := by
  have ha : a.toBitVec.toNat < 2 ^ 256 := a.toBitVec.isLt
  simp only [UInt256.complement, UInt256.toNat, UInt256.val, BitVec.toNat_ofFin, Fin.sub_def,
    Fin.add_def, BitVec.val_toFin, Fin.val_zero, Fin.val_one, UInt256.size]
  omega

/-- The quotient `x / d` from the two bounds that define rounding toward `−∞`. -/
private theorem ediv_eq_of_bounds {x q d : Int} (hd : 0 < d) (hlo : d * q ≤ x)
    (hhi : x < d * q + d) : x / d = q := by
  apply Int.le_antisymm
  · exact Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul hd).mpr
      (by rw [Int.add_mul, Int.one_mul, Int.mul_comm q d]; exact hhi))
  · exact (Int.le_ediv_iff_mul_le hd).mpr (by rw [Int.mul_comm]; exact hlo)

/-- `sar` divides the signed number by `2ˢʰⁱᶠᵗ` and rounds toward `−∞`. -/
theorem sar_int256 (shift value : UInt256) :
    int256 (UInt256.sar shift value).toNat = int256 value.toNat / 2 ^ shift.toNat := by
  have hv := toNat_lt_pow256 value
  have hd : (0 : Int) < 2 ^ shift.toNat := Int.pow_pos (by decide)
  have hfloor : ∀ m : Nat,
      (2 : Int) ^ shift.toNat * ((m / 2 ^ shift.toNat : Nat) : Int) ≤ (m : Int) ∧
      (m : Int) < 2 ^ shift.toNat * ((m / 2 ^ shift.toNat : Nat) : Int) + 2 ^ shift.toNat := by
    intro m
    have h1 := Nat.mul_div_le m (2 ^ shift.toNat)
    have h2 := Nat.lt_mul_div_succ m (Nat.two_pow_pos shift.toNat)
    rw [Nat.mul_add, Nat.mul_one] at h2
    exact ⟨Int.ofNat_le.mpr h1, Int.ofNat_lt.mpr h2⟩
  have hzero : int256 (⟨0⟩ : UInt256).toNat = 0 := by decide
  symm
  unfold UInt256.sar
  by_cases hneg : 2 ^ 255 ≤ value.toNat
  · have hs : UInt256.sltBool value ⟨0⟩ = true := by
      rw [sltBool_eq, hzero, int256_of_ge hneg]
      exact decide_eq_true (by omega)
    rw [ite_eq_left hs,
      show UInt256.complement value >>> shift =
        UInt256.shiftRight (UInt256.complement value) shift from rfl,
      complement_toNat, shiftRight_toNat, complement_toNat]
    obtain ⟨h1, h2⟩ := hfloor (2 ^ 256 - 1 - value.toNat)
    have hq : (2 ^ 256 - 1 - value.toNat) / 2 ^ shift.toNat ≤ 2 ^ 256 - 1 - value.toNat :=
      Nat.div_le_self _ _
    generalize (2 ^ 256 - 1 - value.toNat) / 2 ^ shift.toNat = q at h1 h2 hq ⊢
    have hm : ((2 ^ 256 - 1 - value.toNat : Nat) : Int) = 2 ^ 256 - 1 - (value.toNat : Int) := by
      omega
    have hQ : ((2 ^ 256 - 1 - q : Nat) : Int) = 2 ^ 256 - 1 - (q : Int) := by omega
    rw [hm] at h1 h2
    rw [int256_of_ge hneg, int256_of_ge (by omega : 2 ^ 255 ≤ 2 ^ 256 - 1 - q), hQ]
    have hmul : (2 : Int) ^ shift.toNat * (2 ^ 256 - 1 - (q : Int) - 2 ^ 256) =
        -((2 : Int) ^ shift.toNat * (q : Int) + (2 : Int) ^ shift.toNat) := by
      rw [show (2 ^ 256 - 1 - (q : Int) - 2 ^ 256 : Int) = -((q : Int) + 1) by omega,
        Int.mul_neg, Int.mul_add, Int.mul_one]
    exact ediv_eq_of_bounds hd (by rw [hmul]; omega) (by rw [hmul]; omega)
  · have hs : ¬ UInt256.sltBool value ⟨0⟩ = true := by
      rw [sltBool_eq, hzero, int256_of_lt (by omega : value.toNat < 2 ^ 255), decide_eq_true_eq]
      omega
    rw [ite_eq_right hs, show value >>> shift = UInt256.shiftRight value shift from rfl,
      shiftRight_toNat]
    have hq : value.toNat / 2 ^ shift.toNat ≤ value.toNat := Nat.div_le_self _ _
    obtain ⟨h1, h2⟩ := hfloor value.toNat
    rw [int256_of_lt (by omega : value.toNat < 2 ^ 255),
      int256_of_lt (by omega : value.toNat / 2 ^ shift.toNat < 2 ^ 255)]
    exact ediv_eq_of_bounds hd h1 h2

theorem clz_toNat (a : UInt256) :
    (UInt256.clz a).toNat = if a.toNat = 0 then 256 else 255 - Nat.log2 a.toNat := by
  unfold UInt256.clz
  by_cases h : a.toNat = 0
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    exact toNat_ofNat_of_lt (by change 255 - Nat.log2 a.toNat < 2 ^ 256; omega)

/-! ## Signed division -/

private theorem neg_toNat (x : UInt256) :
    (⟨BitVec.ofFin (x.val * (-1))⟩ : UInt256).toNat = (2 ^ 256 - x.toNat) % 2 ^ 256 := by
  have hrw : (x.val * (-1) : Fin UInt256.size) = (0 - x.val : Fin UInt256.size) := by
    apply Fin.ext
    rw [Fin.val_mul, Fin.val_sub]
    have h0 : (0 : Fin UInt256.size).val = 0 := rfl
    have h1 : (-1 : Fin UInt256.size).val = UInt256.size - 1 := by
      change (UInt256.size - 1 % UInt256.size) % UInt256.size = UInt256.size - 1
      have hlt : 1 < UInt256.size := Nat.one_lt_two_pow (by decide)
      rw [Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt hlt) Nat.zero_lt_one)]
    rw [h0, h1, Nat.add_zero]
    by_cases hx0 : x.val.val = 0
    · rw [hx0, Nat.zero_mul, Nat.sub_zero, Nat.zero_mod, Nat.mod_self]
    · have hmul : ∀ a M : Nat, 0 < a → a < M → a * (M - 1) = (a - 1) * M + (M - a) := by
        intro a M ha hlt
        rw [Nat.mul_sub, Nat.mul_one, Nat.sub_mul, Nat.one_mul]
        have hM : M ≤ a * M := Nat.le_mul_of_pos_left M ha
        omega
      rw [hmul x.val.val UInt256.size (Nat.pos_of_ne_zero hx0) x.val.isLt,
        Nat.mul_add_mod_self_right]
  rw [hrw]
  simp only [UInt256.toNat, UInt256.val, BitVec.toNat_ofFin, Fin.sub_def, BitVec.val_toFin,
    Fin.val_zero, UInt256.size]
  omega

private theorem abs_toNat_of_ge {a : UInt256} (h : 2 ^ 255 ≤ a.toNat) :
    (UInt256.abs a).toNat = 2 ^ 256 - a.toNat := by
  unfold UInt256.abs
  rw [ite_eq_left h, neg_toNat]
  omega

theorem sdiv_toNat (a b : UInt256) :
    (UInt256.sdiv a b).toNat = uint256OfInt ((int256 a.toNat).tdiv (int256 b.toNat)) := by
  have ha := toNat_lt_pow256 a
  have hb := toNat_lt_pow256 b
  have hpos : ∀ q : Nat, q < 2 ^ 256 → uint256OfInt (q : Int) = q := by
    intro q hq
    unfold uint256OfInt
    omega
  have hnegq : ∀ q : Nat, q ≤ 2 ^ 256 → uint256OfInt (-(q : Int)) = (2 ^ 256 - q) % 2 ^ 256 := by
    intro q hq
    unfold uint256OfInt
    omega
  have hneg : ∀ w : Nat, w < 2 ^ 256 → 2 ^ 255 ≤ w →
      int256 w = -((2 ^ 256 - w : Nat) : Int) := by
    intro w hw hge
    rw [int256_of_ge hge]
    omega
  unfold UInt256.sdiv
  by_cases hna : 2 ^ 255 ≤ a.toNat <;> by_cases hnb : 2 ^ 255 ≤ b.toNat
  · rw [ite_eq_left hna, ite_eq_left hnb, div_toNat, abs_toNat_of_ge hna, abs_toNat_of_ge hnb,
      hneg a.toNat ha hna, hneg b.toNat hb hnb, Int.neg_tdiv_neg, ← Int.ofNat_tdiv]
    exact (hpos _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))).symm
  · rw [ite_eq_left hna, ite_eq_right hnb, neg_toNat, div_toNat, abs_toNat_of_ge hna,
      hneg a.toNat ha hna, int256_of_lt (by omega : b.toNat < 2 ^ 255), Int.neg_tdiv,
      ← Int.ofNat_tdiv]
    exact (hnegq _ (Nat.le_trans (Nat.div_le_self _ _) (by omega))).symm
  · rw [ite_eq_right hna, ite_eq_left hnb, neg_toNat, div_toNat, abs_toNat_of_ge hnb,
      int256_of_lt (by omega : a.toNat < 2 ^ 255), hneg b.toNat hb hnb, Int.tdiv_neg,
      ← Int.ofNat_tdiv]
    exact (hnegq _ (Nat.le_trans (Nat.div_le_self _ _) (by omega))).symm
  · rw [ite_eq_right hna, ite_eq_right hnb, div_toNat,
      int256_of_lt (by omega : a.toNat < 2 ^ 255), int256_of_lt (by omega : b.toNat < 2 ^ 255),
      ← Int.ofNat_tdiv]
    exact (hpos _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)).symm

/-- The quotient of two numbers of the signed range is in the signed range, except for
`−2²⁵⁵ / −1`. -/
private theorem tdiv_range {x y : Int} (hx1 : -(2 ^ 255) ≤ x) (hx2 : x < 2 ^ 255)
    (h : x ≠ -(2 ^ 255) ∨ y ≠ -1) : -(2 ^ 255) ≤ x.tdiv y ∧ x.tdiv y < 2 ^ 255 := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg x <;> obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg y
  · rw [← Int.ofNat_tdiv]
    have hle := Nat.div_le_self n m
    generalize n / m = q at hle ⊢
    omega
  · rw [Int.tdiv_neg, ← Int.ofNat_tdiv]
    have hle := Nat.div_le_self n m
    generalize n / m = q at hle ⊢
    omega
  · rw [Int.neg_tdiv, ← Int.ofNat_tdiv]
    have hle := Nat.div_le_self n m
    generalize n / m = q at hle ⊢
    omega
  · rw [Int.neg_tdiv_neg, ← Int.ofNat_tdiv]
    have hlt : n / m < 2 ^ 255 := by
      by_cases hm : m = 1
      · subst hm
        rw [Nat.div_one]
        omega
      · by_cases hm0 : m = 0
        · subst hm0
          rw [Nat.div_zero]
          exact Nat.two_pow_pos 255
        · exact Nat.div_lt_of_lt_mul (by omega)
    generalize n / m = q at hlt ⊢
    omega

theorem sdiv_int256 {a b : UInt256}
    (h : int256 a.toNat ≠ -(2 ^ 255) ∨ int256 b.toNat ≠ -1) :
    int256 (UInt256.sdiv a b).toNat = (int256 a.toNat).tdiv (int256 b.toNat) := by
  obtain ⟨hlo, hhi⟩ := int256_range a
  obtain ⟨h1, h2⟩ := tdiv_range hlo hhi h
  rw [sdiv_toNat, int256_uint256OfInt h1 h2]

/-! ## Signed remainder, modular arithmetic, exponentiation, byte extraction, and sign extension -/

private theorem abs_toNat_of_lt {a : UInt256} (h : a.toNat < 2 ^ 255) :
    (UInt256.abs a).toNat = a.toNat := by
  unfold UInt256.abs
  rw [ite_eq_right (by omega : ¬ 2 ^ 255 ≤ a.toNat)]

private theorem eq0_eq_true_iff (a : UInt256) : a.eq0 = true ↔ a.toNat = 0 := by
  unfold UInt256.eq0
  rw [decide_eq_true_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => eq_of_toNat_eq h⟩

private theorem toSigned_toNat {z : Int} (h1 : -(2 ^ 255) ≤ z) :
    (UInt256.toSigned z).toNat = uint256OfInt z := by
  rw [toSigned_eq_ofNat_uint256OfInt (by change -(2 ^ 256 : Int) ≤ z; omega),
    toNat_ofNat_of_lt (uint256OfInt_lt z)]

theorem smod_toNat (a b : UInt256) :
    (UInt256.smod a b).toNat =
      if b.toNat = 0 then 0 else uint256OfInt ((int256 a.toNat).tmod (int256 b.toNat)) := by
  have ha := toNat_lt_pow256 a
  have hb := toNat_lt_pow256 b
  have hneg : ∀ w : Nat, w < 2 ^ 256 → 2 ^ 255 ≤ w →
      int256 w = -((2 ^ 256 - w : Nat) : Int) := fun w hw hge => by
    rw [int256_of_ge hge]; omega
  unfold UInt256.smod
  by_cases hb0 : b.toNat = 0
  · rw [ite_eq_left hb0]
    have hbeq : (b.toNat == 0) = true := beq_iff_eq.mpr hb0
    rw [ite_eq_left hbeq]
    rfl
  · rw [ite_eq_right hb0]
    have hbeq : ¬ (b.toNat == 0) = true := fun h => hb0 (beq_iff_eq.mp h)
    rw [ite_eq_right hbeq]
    have hbabs_pos : 0 < (UInt256.abs b).toNat := by
      by_cases hnb : 2 ^ 255 ≤ b.toNat
      · rw [abs_toNat_of_ge hnb]; omega
      · rw [abs_toNat_of_lt (by omega)]; omega
    have hbabs_le : (UInt256.abs b).toNat ≤ 2 ^ 255 := by
      by_cases hnb : 2 ^ 255 ≤ b.toNat
      · rw [abs_toNat_of_ge hnb]; omega
      · rw [abs_toNat_of_lt (by omega)]; omega
    have hmod_toNat : (UInt256.abs a % UInt256.abs b).toNat =
        (UInt256.abs a).toNat % (UInt256.abs b).toNat :=
      mod_toNat_of_ne_zero (by omega)
    have hr_lt : (UInt256.abs a).toNat % (UInt256.abs b).toNat < 2 ^ 255 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ hbabs_pos) hbabs_le
    have hsgn_eq : a.sgn * ((UInt256.abs a % UInt256.abs b).toNat : Int) =
        (int256 a.toNat).tmod (int256 b.toNat) := by
      rw [hmod_toNat]
      unfold UInt256.sgn
      by_cases hna : 2 ^ 255 ≤ a.toNat <;> by_cases hnb : 2 ^ 255 ≤ b.toNat
      · rw [ite_eq_left hna, abs_toNat_of_ge hna, abs_toNat_of_ge hnb,
          hneg a.toNat ha hna, hneg b.toNat hb hnb, Int.neg_tmod, Int.tmod_neg, ← Int.ofNat_tmod]
        omega
      · rw [ite_eq_left hna, abs_toNat_of_ge hna, abs_toNat_of_lt (by omega),
          hneg a.toNat ha hna, int256_of_lt (by omega : b.toNat < 2 ^ 255), Int.neg_tmod,
          ← Int.ofNat_tmod]
        omega
      · rw [ite_eq_right hna, abs_toNat_of_lt (by omega), abs_toNat_of_ge hnb,
          int256_of_lt (by omega : a.toNat < 2 ^ 255), hneg b.toNat hb hnb, Int.tmod_neg,
          ← Int.ofNat_tmod]
        by_cases ha0 : a.toNat = 0
        · rw [ite_eq_left ((eq0_eq_true_iff a).mpr ha0), ha0, Nat.zero_mod]
          rfl
        · rw [ite_eq_right (fun h => ha0 ((eq0_eq_true_iff a).mp h)), Int.one_mul]
      · rw [ite_eq_right hna, abs_toNat_of_lt (by omega), abs_toNat_of_lt (by omega),
          int256_of_lt (by omega : a.toNat < 2 ^ 255), int256_of_lt (by omega : b.toNat < 2 ^ 255),
          ← Int.ofNat_tmod]
        by_cases ha0 : a.toNat = 0
        · rw [ite_eq_left ((eq0_eq_true_iff a).mpr ha0), ha0, Nat.zero_mod]
          rfl
        · rw [ite_eq_right (fun h => ha0 ((eq0_eq_true_iff a).mp h)), Int.one_mul]
    rw [hsgn_eq]
    have hlo : -(2 ^ 255) ≤ a.sgn * ((UInt256.abs a % UInt256.abs b).toNat : Int) := by
      rw [hmod_toNat]
      unfold UInt256.sgn
      split
      · omega
      · split <;> omega
    rw [hsgn_eq] at hlo
    exact toSigned_toNat hlo

theorem smod_int256 {a b : UInt256} (h : int256 b.toNat ≠ 0) :
    int256 (UInt256.smod a b).toNat = (int256 a.toNat).tmod (int256 b.toNat) := by
  have hb0 : b.toNat ≠ 0 := fun hz => h (int256_eq_zero_iff.mpr hz)
  rw [smod_toNat, ite_eq_right hb0]
  have hbounds := int_tmod_bounds (int256 a.toNat) (int256 b.toNat)
  have har := int256_range a
  exact int256_uint256OfInt (by omega) (by omega)

theorem addMod_toNat (a b c : UInt256) :
    (UInt256.addMod a b c).toNat = if c.toNat = 0 then 0 else (a.toNat + b.toNat) % c.toNat := by
  unfold UInt256.addMod
  by_cases hc : c.toNat = 0
  · rw [ite_eq_left ((eq0_eq_true_iff c).mpr hc), ite_eq_left hc]
    rfl
  · rw [ite_eq_right (fun h => hc ((eq0_eq_true_iff c).mp h)), ite_eq_right hc]
    have hlt : (a.toNat + b.toNat) % c.toNat < 2 ^ 256 :=
      Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hc)) (toNat_lt_pow256 c)
    exact toNat_ofNat_of_lt hlt

theorem addMod_toNat_of_ne_zero {a b c : UInt256} (h : c.toNat ≠ 0) :
    (UInt256.addMod a b c).toNat = (a.toNat + b.toNat) % c.toNat := by
  rw [addMod_toNat, ite_eq_right h]

theorem mulMod_toNat (a b c : UInt256) :
    (UInt256.mulMod a b c).toNat = if c.toNat = 0 then 0 else (a.toNat * b.toNat) % c.toNat := by
  unfold UInt256.mulMod
  by_cases hc : c.toNat = 0
  · rw [ite_eq_left ((eq0_eq_true_iff c).mpr hc), ite_eq_left hc]
    rfl
  · rw [ite_eq_right (fun h => hc ((eq0_eq_true_iff c).mp h)), ite_eq_right hc]
    have hlt : (a.toNat * b.toNat) % c.toNat < 2 ^ 256 :=
      Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hc)) (toNat_lt_pow256 c)
    exact toNat_ofNat_of_lt hlt

theorem mulMod_toNat_of_ne_zero {a b c : UInt256} (h : c.toNat ≠ 0) :
    (UInt256.mulMod a b c).toNat = (a.toNat * b.toNat) % c.toNat := by
  rw [mulMod_toNat, ite_eq_right h]

private theorem powAux_toNat (n : Nat) :
    ∀ acc a : UInt256, (UInt256.powAux acc a n).toNat = (acc.toNat * a.toNat ^ n) % 2 ^ 256 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc a
    rw [UInt256.powAux.eq_def]
    cases n with
    | zero =>
      dsimp only
      rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (toNat_lt_pow256 acc)]
    | succ m =>
      dsimp only
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      have hsq : ((a * a).toNat ^ ((m + 1) / 2)) % 2 ^ 256 =
          (a.toNat ^ (2 * ((m + 1) / 2))) % 2 ^ 256 := by
        rw [mul_toNat, ← Nat.pow_two, ← Nat.pow_mod, ← Nat.pow_mul]
      by_cases hodd : (m + 1) % 2 = 1
      · have h1 : (m.succ % 2 == 1) = true := beq_iff_eq.mpr hodd
        rw [ite_eq_left h1, ih ((m + 1) / 2) hlt]
        rw [Nat.mul_mod, hsq, mul_toNat, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
          ← Nat.pow_succ', show (2 * ((m + 1) / 2)).succ = m + 1 by omega]
      · have h1 : ¬ (m.succ % 2 == 1) = true := fun h => hodd (beq_iff_eq.mp h)
        rw [ite_eq_right h1, ih ((m + 1) / 2) hlt]
        rw [Nat.mul_mod, hsq, ← Nat.mul_mod, show 2 * ((m + 1) / 2) = m + 1 by omega]

theorem exp_toNat (a b : UInt256) :
    (UInt256.exp a b).toNat = a.toNat ^ b.toNat % 2 ^ 256 := by
  unfold UInt256.exp UInt256.pow
  rw [powAux_toNat]
  change (1 * a.toNat ^ b.toNat) % 2 ^ 256 = _
  rw [Nat.one_mul]

theorem exp_toNat_of_lt {a b : UInt256} (h : a.toNat ^ b.toNat < 2 ^ 256) :
    (UInt256.exp a b).toNat = a.toNat ^ b.toNat := by
  rw [exp_toNat, Nat.mod_eq_of_lt h]

theorem byteAt_toNat (a b : UInt256) :
    (UInt256.byteAt a b).toNat =
      if a.toNat < 32 then b.toNat / 2 ^ ((31 - a.toNat) * 8) % 256 else 0 := by
  unfold UInt256.byteAt
  by_cases ha : a.toNat < 32
  · have hnot : ¬ a > { toBitVec := 31 } := by
      change ¬ 31 < a.toNat
      omega
    rw [ite_eq_right hnot, ite_eq_left ha]
    change (UInt256.land (UInt256.shiftRight b (UInt256.ofNat ((31 - a.toNat) * 8)))
      (UInt256.ofNat 255)).toNat = _
    rw [land_mask_toNat (k := 8) (by decide), shiftRight_toNat,
      toNat_ofNat_of_lt (by change (31 - a.toNat) * 8 < 2 ^ 256; omega)]
  · have hgt : a > { toBitVec := 31 } := by
      change 31 < a.toNat
      omega
    rw [ite_eq_left hgt, ite_eq_right ha]
    rfl

private theorem nat_testBit_two_pow_sub_one_sub {x i : Nat} (hx : x < 2 ^ 256) (hi : i < 256) :
    (2 ^ 256 - 1 - x).testBit i = !x.testBit i := by
  rw [Nat.sub_sub, Nat.add_comm 1 x, Nat.testBit_two_pow_sub_succ hx, decide_eq_true hi,
    Bool.true_and]

private theorem mod_two_pow_succ (n t : Nat) :
    n % 2 ^ (t + 1) = n % 2 ^ t + (n / 2 ^ t % 2) * 2 ^ t := by
  have hpow_pos := Nat.two_pow_pos t
  have hpow_t1 : 2 ^ (t + 1) = 2 ^ t * 2 := Nat.pow_succ 2 t
  have h1 := Nat.div_add_mod n (2 ^ t)
  have h2 := Nat.div_add_mod (n / 2 ^ t) 2
  have hdecomp : n = 2 ^ (t + 1) * (n / 2 ^ t / 2) + (n % 2 ^ t + (n / 2 ^ t % 2) * 2 ^ t) := by
    calc
      n = 2 ^ t * (n / 2 ^ t) + n % 2 ^ t := h1.symm
      _ = 2 ^ t * (2 * (n / 2 ^ t / 2) + n / 2 ^ t % 2) + n % 2 ^ t := by rw [h2]
      _ = 2 ^ (t + 1) * (n / 2 ^ t / 2) + (n % 2 ^ t + (n / 2 ^ t % 2) * 2 ^ t) := by
        rw [hpow_t1, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ t) (n / 2 ^ t % 2)]
        omega
  have hrem_lt : n % 2 ^ t + (n / 2 ^ t % 2) * 2 ^ t < 2 ^ (t + 1) := by
    have hlt1 := Nat.mod_lt n hpow_pos
    have hmod2 : n / 2 ^ t % 2 = 0 ∨ n / 2 ^ t % 2 = 1 := by omega
    rcases hmod2 with h | h
    · rw [h, Nat.zero_mul, Nat.add_zero, hpow_t1]; omega
    · rw [h, Nat.one_mul, hpow_t1]; omega
  rw [show n % 2 ^ (t + 1) =
    (2 ^ (t + 1) * (n / 2 ^ t / 2) + (n % 2 ^ t + (n / 2 ^ t % 2) * 2 ^ t)) % 2 ^ (t + 1)
    from congrArg (· % 2 ^ (t + 1)) hdecomp]
  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrem_lt]

theorem signextend_toNat (a b : UInt256) :
    (UInt256.signextend a b).toNat =
      if a.toNat ≤ 31 then
        if b.toNat % 2 ^ (8 * (a.toNat + 1)) < 2 ^ (8 * a.toNat + 7) then
          b.toNat % 2 ^ (8 * (a.toNat + 1))
        else
          2 ^ 256 - 2 ^ (8 * (a.toNat + 1)) + b.toNat % 2 ^ (8 * (a.toNat + 1))
      else b.toNat := by
  have hb := toNat_lt_pow256 b
  unfold UInt256.signextend
  by_cases ha : a.toNat ≤ 31
  · rw [ite_eq_left ha, ite_eq_left ha]
    have ht_lt : 8 * a.toNat + 7 < 256 := by omega
    have hk_eq : 8 * (a.toNat + 1) = (8 * a.toNat + 7) + 1 := by omega
    rw [hk_eq]
    have htest : (a * { toBitVec := 8 } + { toBitVec := 7 }).toNat = 8 * a.toNat + 7 := by
      have h8 : ({ toBitVec := 8 } : UInt256).toNat = 8 := by decide
      have h7 : ({ toBitVec := 7 } : UInt256).toNat = 7 := by decide
      rw [add_toNat_of_lt, mul_toNat_of_lt, h8, h7]
      · omega
      · rw [h8]; omega
      · rw [mul_toNat_of_lt (by rw [h8]; omega), h8, h7]; change a.toNat * 8 + 7 < 2 ^ 256; omega
    generalize h_t_eq : 8 * a.toNat + 7 = t at ht_lt htest ⊢
    have hsign : (({ toBitVec := 1 } : UInt256) <<< (a * { toBitVec := 8 } + { toBitVec := 7 })).toNat =
        2 ^ t := by
      change (UInt256.shiftLeft (UInt256.ofNat 1) _).toNat = _
      have hpow_lt : 1 * 2 ^ t < 2 ^ 256 := by
        rw [Nat.one_mul]
        exact Nat.pow_lt_pow_right (by decide) ht_lt
      rw [shiftLeft_toNat_of_lt (by rw [htest]; exact hpow_lt), htest,
        toNat_ofNat_of_lt (by decide : 1 < UInt256.size), Nat.one_mul]
    have hpow_t_pos : 0 < 2 ^ t := Nat.two_pow_pos t
    have hpow_t1 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpow_t_le : 2 ^ t ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow_t1_le : 2 ^ (t + 1) ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by omega)
    have hdiv_mod := mod_two_pow_succ b.toNat t
    have hlt_t := Nat.mod_lt b.toNat hpow_t_pos
    have hbit_iff : (b.toNat &&& 2 ^ t ≠ 0) ↔ 2 ^ t ≤ b.toNat % 2 ^ (t + 1) := by
      have hand_eq : b.toNat &&& 2 ^ t = if b.toNat.testBit t then 2 ^ t else 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, Nat.testBit_two_pow]
        by_cases hbt : b.toNat.testBit t
        · rw [ite_eq_left hbt, Nat.testBit_two_pow]
          by_cases hi : t = i
          · subst hi; simp [hbt]
          · simp [hi]
        · rw [ite_eq_right hbt, Nat.zero_testBit]
          by_cases hi : t = i
          · subst hi; simp [hbt]
          · simp [hi]
      have htb_mod : b.toNat.testBit t = decide (2 ^ t ≤ b.toNat % 2 ^ (t + 1)) := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hmod2 : b.toNat / 2 ^ t % 2 = 0 ∨ b.toNat / 2 ^ t % 2 = 1 := by omega
        rcases hmod2 with hm | hm
        · rw [hm, hdiv_mod, hm, Nat.zero_mul, Nat.add_zero]
          exact (decide_eq_false (by omega)).symm
        · rw [hm, hdiv_mod, hm, Nat.one_mul]
          exact (decide_eq_true (by omega)).symm
      rw [hand_eq, htb_mod]
      by_cases hc : 2 ^ t ≤ b.toNat % 2 ^ (t + 1)
      · rw [decide_eq_true hc, ite_eq_left rfl]; omega
      · rw [decide_eq_false hc, ite_eq_right (by decide)]; omega
    have hcond_iff :
        (b &&& ({ toBitVec := 1 } <<< (a * { toBitVec := 8 } + { toBitVec := 7 })) ≠
          { toBitVec := 0 }) ↔ 2 ^ t ≤ b.toNat % 2 ^ (t + 1) := by
      have hne : ∀ x : UInt256, (x ≠ { toBitVec := 0 }) ↔ x.toNat ≠ 0 := fun x =>
        ⟨fun h hz => h (eq_of_toNat_eq hz), fun h heq => h (congrArg UInt256.toNat heq)⟩
      rw [hne, show (b &&& _).toNat = (UInt256.land b _).toNat from rfl, land_toNat, hsign]
      exact hbit_iff
    by_cases hneg : 2 ^ t ≤ b.toNat % 2 ^ (t + 1)
    · rw [ite_eq_left (hcond_iff.mpr hneg), ite_eq_right (by omega)]
      change (UInt256.lor b (UInt256.size.toUInt256 - _)).toNat = _
      have hsz : UInt256.size.toUInt256.toNat = 0 := by decide
      have hsub : (UInt256.size.toUInt256 -
          ({ toBitVec := 1 } <<< (a * { toBitVec := 8 } + { toBitVec := 7 }))).toNat =
          2 ^ 256 - 2 ^ t := by
        rw [sub_toNat, hsz, hsign, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega : 2 ^ 256 - 2 ^ t < 2 ^ 256)]
      rw [lor_toNat, hsub]
      have hrem_eq : b.toNat % 2 ^ (t + 1) = 2 ^ t + b.toNat % 2 ^ t := by
        have hmod2 : b.toNat / 2 ^ t % 2 = 0 ∨ b.toNat / 2 ^ t % 2 = 1 := by omega
        rcases hmod2 with hm | hm
        · rw [hdiv_mod, hm, Nat.zero_mul, Nat.add_zero] at hneg; omega
        · rw [hdiv_mod, hm, Nat.one_mul, Nat.add_comm]
      have hrhs : 2 ^ 256 - 2 ^ (t + 1) + b.toNat % 2 ^ (t + 1) =
          2 ^ 256 - 2 ^ t + b.toNat % 2 ^ t := by
        rw [hrem_eq, hpow_t1]; omega
      rw [hrhs]
      have hmask_tb : ∀ i, (2 ^ 256 - 2 ^ t).testBit i = decide (t ≤ i ∧ i < 256) := by
        intro i
        have heq : 2 ^ 256 - 2 ^ t = 2 ^ 256 - 1 - (2 ^ t - 1) := by omega
        by_cases hi : i < 256
        · rw [heq, nat_testBit_two_pow_sub_one_sub (by omega) hi, Nat.testBit_two_pow_sub_one]
          by_cases hti : i < t
          · have hnot : ¬ t ≤ i := by omega
            simp [hti, hnot]
          · have hti' : t ≤ i := by omega
            simp [hti, hti', hi]
        · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 2 ^ 256 - 2 ^ t < 2 ^ 256)
            (Nat.pow_le_pow_right (by decide) (by omega)))]
          exact (decide_eq_false (by omega)).symm
      have hsum_eq_or : 2 ^ 256 - 2 ^ t + b.toNat % 2 ^ t =
          (2 ^ 256 - 2 ^ t) ||| (b.toNat % 2 ^ t) := by
        symm
        apply nat_or_eq_add_of_disjoint
        intro i ⟨h1, h2⟩
        rw [hmask_tb, decide_eq_true_eq] at h1
        rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at h2
        omega
      rw [hsum_eq_or]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_or, Nat.testBit_or, hmask_tb, Nat.testBit_mod_two_pow]
      by_cases hi256 : i < 256
      · by_cases hit : i < t
        · have h1 : decide (t ≤ i ∧ i < 256) = false := decide_eq_false (by omega)
          have h2 : decide (i < t) = true := decide_eq_true hit
          simp [h1, h2]
        · have h1 : decide (t ≤ i ∧ i < 256) = true := decide_eq_true (by omega)
          simp [h1]
      · have hb0 : b.toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb
            (Nat.pow_le_pow_right (by decide) (by omega)))
        have h1 : decide (t ≤ i ∧ i < 256) = false := decide_eq_false (by omega)
        simp [hb0, h1]
    · rw [ite_eq_right (fun h => hneg (hcond_iff.mp h)), ite_eq_left (by omega)]
      change (UInt256.land b (_ - UInt256.ofNat 1)).toNat = _
      have hsub : (({ toBitVec := 1 } <<< (a * { toBitVec := 8 } + { toBitVec := 7 })) -
          UInt256.ofNat 1).toNat = 2 ^ t - 1 := by
        rw [sub_toNat_of_le, hsign, toNat_ofNat_of_lt (by decide : 1 < UInt256.size)]
        rw [hsign, toNat_ofNat_of_lt (by decide : 1 < UInt256.size)]; omega
      rw [land_toNat, hsub, Nat.and_two_pow_sub_one_eq_mod]
      have hlt_rem : b.toNat % 2 ^ (t + 1) < 2 ^ t := by omega
      have hdvd : 2 ^ t ∣ 2 ^ (t + 1) := Nat.pow_dvd_pow 2 (by omega)
      rw [← Nat.mod_mod_of_dvd b.toNat hdvd, Nat.mod_eq_of_lt hlt_rem]
  · rw [ite_eq_right ha, ite_eq_right ha]

theorem signextend_int256 {a b : UInt256} (ha : a.toNat ≤ 31) :
    int256 (UInt256.signextend a b).toNat =
      if b.toNat % 2 ^ (8 * (a.toNat + 1)) < 2 ^ (8 * a.toNat + 7) then
        ((b.toNat % 2 ^ (8 * (a.toNat + 1)) : Nat) : Int)
      else
        ((b.toNat % 2 ^ (8 * (a.toNat + 1)) : Nat) : Int) - 2 ^ (8 * (a.toNat + 1)) := by
  rw [signextend_toNat, ite_eq_left ha]
  have hk_le : 8 * (a.toNat + 1) ≤ 256 := by omega
  have hpow_2 : 2 ^ (8 * (a.toNat + 1)) = 2 * 2 ^ (8 * a.toNat + 7) := by
    rw [show 8 * (a.toNat + 1) = (8 * a.toNat + 7) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hpow_half : 2 ^ (8 * a.toNat + 7) ≤ 2 ^ 255 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  generalize 8 * (a.toNat + 1) = k at hk_le hpow_2 ⊢
  generalize 8 * a.toNat + 7 = half at hpow_2 hpow_half ⊢
  have hpow_le : 2 ^ k ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) hk_le
  have hmod_lt : b.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  by_cases hpos : b.toNat % 2 ^ k < 2 ^ half
  · rw [ite_eq_left hpos, ite_eq_left hpos, int256_of_lt (by omega)]
  · rw [ite_eq_right hpos, ite_eq_right hpos]
    have hge : 2 ^ 255 ≤ 2 ^ 256 - 2 ^ k + b.toNat % 2 ^ k := by omega
    rw [int256_of_ge hge]
    have hcast : ((2 ^ 256 - 2 ^ k + b.toNat % 2 ^ k : Nat) : Int) =
        2 ^ 256 - (2 : Int) ^ k + ((b.toNat % 2 ^ k : Nat) : Int) := by
      have hpow_cast : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := rfl
      omega
    rw [hcast]
    omega

theorem signextend_of_int_range {a b : UInt256}
    (h1 : -(2 ^ (8 * a.toNat + 7)) ≤ int256 b.toNat)
    (h2 : int256 b.toNat < 2 ^ (8 * a.toNat + 7)) :
    UInt256.signextend a b = b := by
  apply eq_of_toNat_eq
  rw [signextend_toNat]
  by_cases ha : a.toNat ≤ 31
  · rw [ite_eq_left ha]
    have hb := toNat_lt_pow256 b
    have hk_le : 8 * (a.toNat + 1) ≤ 256 := by omega
    have hpow_2 : 2 ^ (8 * (a.toNat + 1)) = 2 * 2 ^ (8 * a.toNat + 7) := by
      rw [show 8 * (a.toNat + 1) = (8 * a.toNat + 7) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hpow_half_le : 2 ^ (8 * a.toNat + 7) ≤ 2 ^ 255 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    generalize 8 * (a.toNat + 1) = k at hk_le hpow_2 ⊢
    generalize 8 * a.toNat + 7 = half at h1 h2 hpow_2 hpow_half_le ⊢
    have hpow_le : 2 ^ k ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) hk_le
    have hhalf_cast : ((2 ^ half : Nat) : Int) = (2 : Int) ^ half := rfl
    by_cases hsmall : b.toNat < 2 ^ 255
    · rw [int256_of_lt hsmall] at h2
      have hblt : b.toNat < 2 ^ half := by omega
      have hmod : b.toNat % 2 ^ k = b.toNat := Nat.mod_eq_of_lt (by omega)
      rw [hmod, ite_eq_left hblt]
    · rw [int256_of_ge (by omega)] at h1
      have hge_low : 2 ^ 256 - 2 ^ half ≤ b.toNat := by omega
      have hr_ge : 2 ^ half ≤ b.toNat - (2 ^ 256 - 2 ^ k) := by omega
      have hr_lt : b.toNat - (2 ^ 256 - 2 ^ k) < 2 ^ k := by omega
      generalize hr_eq : b.toNat - (2 ^ 256 - 2 ^ k) = r at hr_ge hr_lt
      have hdvd : 2 ^ k ∣ 2 ^ 256 - 2 ^ k := by
        obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 hk_le
        refine ⟨q - 1, ?_⟩
        rw [Nat.mul_sub, Nat.mul_one, ← hq]
      have hmod : b.toNat % 2 ^ k = r := by
        obtain ⟨q, hq⟩ := hdvd
        have hdecomp : b.toNat = 2 ^ k * q + r := by omega
        rw [hdecomp, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr_lt]
      rw [hmod, ite_eq_right (by omega)]
      omega
  · rw [ite_eq_right ha]

/-! ## Constant masks and packed bit fields -/

private theorem shifted_field_lt {value width shift : Nat}
    (hwidth : shift + width ≤ 256) (hv : value < 2 ^ width) :
    value * 2 ^ shift < 2 ^ 256 := by
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos shift))
  rw [← Nat.pow_add, Nat.add_comm]
  exact Nat.pow_le_pow_right (by decide) hwidth

/-- `(1 <<< k) - 1 = 2ᵏ − 1` for every shift width `k < 256`. -/
theorem one_shiftLeft_sub_one {k : Nat} (hk : k < 256) :
    (UInt256.ofNat 1).shiftLeft (UInt256.ofNat k) - UInt256.ofNat 1 =
      UInt256.ofNat (2 ^ k - 1) := by
  have hk256 : k < 2 ^ 256 := Nat.lt_trans hk (by decide)
  have hpow_lt : 2 ^ k < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) hk
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  apply eq_of_toNat_eq
  have h1 : (UInt256.ofNat 1).toNat = 1 := toNat_ofNat_of_lt (by decide)
  have hk' : (UInt256.ofNat k).toNat = k := toNat_ofNat_of_lt hk256
  have hshl : ((UInt256.ofNat 1).shiftLeft (UInt256.ofNat k)).toNat = 2 ^ k := by
    rw [shiftLeft_toNat_of_lt (by rw [h1, hk', Nat.one_mul]; exact hpow_lt), h1, hk', Nat.one_mul]
  rw [sub_toNat_of_le (by rw [hshl, h1]; omega), hshl, h1,
    toNat_ofNat_of_lt (by unfold UInt256.size; omega)]

/-- The mask `2ᵏ − 1` leaves a word below `2ᵏ` unchanged. -/
theorem land_mask_of_toNat_lt {a : UInt256} {k : Nat} (h : a.toNat < 2 ^ k) :
    UInt256.land a (UInt256.ofNat (2 ^ k - 1)) = a :=
  land_mask_of_lt (Nat.sub_add_cancel (Nat.two_pow_pos k)) h

/-- Extracting a `width`-bit field at bit offset `shift` via `(w >>> shift) &&& mask`. -/
theorem shiftRight_land_mask_toNat {w shift : UInt256} {m width : Nat}
    (hm : m + 1 = 2 ^ width) :
    (UInt256.land (UInt256.shiftRight w shift) (UInt256.ofNat m)).toNat =
      w.toNat / 2 ^ shift.toNat % 2 ^ width := by
  rw [land_mask_toNat hm, shiftRight_toNat]

private theorem testBit_land_lnot_shiftLeft_mask {x shift : UInt256} {m w i : Nat}
    (hm : m + 1 = 2 ^ w) (hsw : shift.toNat + w ≤ 256) :
    (UInt256.land x (UInt256.lnot (UInt256.shiftLeft (UInt256.ofNat m) shift))).toNat.testBit i =
      if shift.toNat ≤ i ∧ i < shift.toNat + w then false else x.toNat.testBit i := by
  have hx := toNat_lt_pow256 x
  have hpow_pos := Nat.two_pow_pos w
  have hm_eq : m = 2 ^ w - 1 := by omega
  have hw_le : w ≤ 256 := by omega
  have hm_lt : m < 2 ^ 256 := Nat.lt_of_lt_of_le (by omega : m < 2 ^ w)
    (Nat.pow_le_pow_right (by decide) hw_le)
  have hshl_lt := shifted_field_lt (value := m) hsw (by omega)
  have hshl : (UInt256.shiftLeft (UInt256.ofNat m) shift).toNat = m * 2 ^ shift.toNat := by
    rw [shiftLeft_toNat_of_lt (by rw [toNat_ofNat_of_lt hm_lt]; exact hshl_lt),
      toNat_ofNat_of_lt hm_lt]
  rw [land_toNat, lnot_toNat, UInt256.size, hshl, Nat.testBit_and]
  by_cases hi256 : i < 256
  · rw [nat_testBit_two_pow_sub_one_sub hshl_lt hi256, ← Nat.shiftLeft_eq,
      Nat.testBit_shiftLeft, hm_eq, Nat.testBit_two_pow_sub_one]
    by_cases hin : shift.toNat ≤ i ∧ i < shift.toNat + w
    · have h2 : decide (i - shift.toNat < w) = true := decide_eq_true (by omega)
      simp [hin, h2]
    · rw [ite_eq_right hin]
      by_cases hge : shift.toNat ≤ i
      · have h1 : decide (shift.toNat ≤ i) = true := decide_eq_true hge
        have h2 : decide (i - shift.toNat < w) = false := decide_eq_false (by omega)
        simp [h1, h2]
      · have h1 : decide (shift.toNat ≤ i) = false := decide_eq_false hge
        simp [h1]
  · have hnot : ¬ (shift.toNat ≤ i ∧ i < shift.toNat + w) := by omega
    have hx0 : x.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [ite_eq_right hnot, hx0, Bool.false_and]

private theorem testBit_bitfield_insert {x shift v : UInt256} {m w i : Nat}
    (hm : m + 1 = 2 ^ w) (hsw : shift.toNat + w ≤ 256) (hv : v.toNat < 2 ^ w) :
    (UInt256.lor
      (UInt256.land x (UInt256.lnot (UInt256.shiftLeft (UInt256.ofNat m) shift)))
      (UInt256.shiftLeft v shift)).toNat.testBit i =
      if shift.toNat ≤ i ∧ i < shift.toNat + w then v.toNat.testBit (i - shift.toNat)
      else x.toNat.testBit i := by
  have hv_lt := shifted_field_lt hsw hv
  rw [lor_toNat, Nat.testBit_or, testBit_land_lnot_shiftLeft_mask hm hsw,
    shiftLeft_toNat_of_lt hv_lt, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  by_cases hin : shift.toNat ≤ i ∧ i < shift.toNat + w
  · simp [hin]
  · rw [ite_eq_right hin, ite_eq_right hin]
    by_cases hge : shift.toNat ≤ i
    · have hv0 : v.toNat.testBit (i - shift.toNat) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hv0]
    · have h1 : decide (shift.toNat ≤ i) = false := decide_eq_false hge
      simp [h1]

/-- Clearing the `w`-bit field at bit offset `shift` via `x &&& ~~~(mask <<< shift)`. -/
theorem land_lnot_shiftLeft_mask_toNat {x shift : UInt256} {m w : Nat}
    (hm : m + 1 = 2 ^ w) (hsw : shift.toNat + w ≤ 256) :
    (UInt256.land x (UInt256.lnot (UInt256.shiftLeft (UInt256.ofNat m) shift))).toNat =
      x.toNat - x.toNat / 2 ^ shift.toNat % 2 ^ w * 2 ^ shift.toNat := by
  let cleared := (UInt256.land x (UInt256.lnot (UInt256.shiftLeft (UInt256.ofNat m) shift))).toNat
  let field := x.toNat / 2 ^ shift.toNat % 2 ^ w * 2 ^ shift.toNat
  have hfield_tb : ∀ i, field.testBit i =
      if shift.toNat ≤ i ∧ i < shift.toNat + w then x.toNat.testBit i else false := by
    intro i
    change ((x.toNat / 2 ^ shift.toNat % 2 ^ w) * 2 ^ shift.toNat).testBit i = _
    rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
      ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    by_cases hin : shift.toNat ≤ i ∧ i < shift.toNat + w
    · have h2 : decide (i - shift.toNat < w) = true := decide_eq_true (by omega)
      have h3 : shift.toNat + (i - shift.toNat) = i := by omega
      simp [hin, h2, h3]
    · rw [ite_eq_right hin]
      by_cases hge : shift.toNat ≤ i
      · have h2 : decide (i - shift.toNat < w) = false := decide_eq_false (by omega)
        simp [h2]
      · have h1 : decide (shift.toNat ≤ i) = false := decide_eq_false hge
        simp [h1]
  have hsum : cleared + field = x.toNat := by
    rw [← nat_or_eq_add_of_disjoint]
    · apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_or, testBit_land_lnot_shiftLeft_mask hm hsw, hfield_tb]
      split <;> simp
    · intro i ⟨h1, h2⟩
      rw [testBit_land_lnot_shiftLeft_mask hm hsw] at h1
      rw [hfield_tb] at h2
      by_cases hin : shift.toNat ≤ i ∧ i < shift.toNat + w
      · rw [ite_eq_left hin] at h1; cases h1
      · rw [ite_eq_right hin] at h2; cases h2
  change cleared = x.toNat - field
  omega

/-- Clearing the low `w` bits of `x` via `x &&& ~~~mask` (the `shift = 0` specialization). -/
theorem land_lnot_mask_toNat {x : UInt256} {m w : Nat}
    (hm : m + 1 = 2 ^ w) (hw : w ≤ 256) :
    (UInt256.land x (UInt256.lnot (UInt256.ofNat m))).toNat = x.toNat / 2 ^ w * 2 ^ w := by
  have h0 : (UInt256.ofNat 0).toNat = 0 := by decide
  have h := land_lnot_shiftLeft_mask_toNat (x := x) (shift := UInt256.ofNat 0) hm (by rw [h0]; omega)
  rw [shiftLeft_zero, h0, Nat.pow_zero, Nat.div_one, Nat.mul_one] at h
  have hdm := Nat.div_add_mod x.toNat (2 ^ w)
  rw [Nat.mul_comm] at hdm
  omega

/-- Replacing the low `w` bits of `x` with `v < 2ʷ` via `(x &&& ~~~mask) ||| v`. -/
theorem lor_land_lnot_mask_toNat {x v : UInt256} {m w : Nat}
    (hm : m + 1 = 2 ^ w) (hw : w ≤ 256) (hv : v.toNat < 2 ^ w) :
    (UInt256.lor (UInt256.land x (UInt256.lnot (UInt256.ofNat m))) v).toNat =
      x.toNat / 2 ^ w * 2 ^ w + v.toNat := by
  rw [lor_toNat, land_lnot_mask_toNat hm hw, nat_mul_two_pow_or_eq_add _ hv]

/-- Replacing a `w`-bit field at bit offset `shift` with `v < 2ʷ`:
`((x &&& ~~~(mask <<< shift)) ||| (v <<< shift)).toNat`. -/
theorem bitfield_insert_toNat {x shift v : UInt256} {m w : Nat}
    (hm : m + 1 = 2 ^ w) (hsw : shift.toNat + w ≤ 256) (hv : v.toNat < 2 ^ w) :
    (UInt256.lor
      (UInt256.land x (UInt256.lnot (UInt256.shiftLeft (UInt256.ofNat m) shift)))
      (UInt256.shiftLeft v shift)).toNat =
      x.toNat - x.toNat / 2 ^ shift.toNat % 2 ^ w * 2 ^ shift.toNat +
        v.toNat * 2 ^ shift.toNat := by
  have hv_lt := shifted_field_lt hsw hv
  rw [lor_toNat, nat_or_eq_add_of_disjoint, land_lnot_shiftLeft_mask_toNat hm hsw,
    shiftLeft_toNat_of_lt hv_lt]
  intro i ⟨h1, h2⟩
  rw [testBit_land_lnot_shiftLeft_mask hm hsw] at h1
  rw [shiftLeft_toNat_of_lt hv_lt, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft] at h2
  rw [Bool.and_eq_true, decide_eq_true_eq] at h2
  have hlt : i - shift.toNat < w := by
    apply Nat.lt_of_not_ge
    intro hge
    have hz := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv
      (Nat.pow_le_pow_right (by decide) hge))
    exact Bool.false_ne_true (hz.symm.trans h2.2)
  have hin : shift.toNat ≤ i ∧ i < shift.toNat + w := ⟨h2.1, by omega⟩
  rw [ite_eq_left hin] at h1
  cases h1

/-- Extracting a bit field immediately after inserting `v < 2ʷ` into the same slot returns `v`. -/
theorem bitfield_extract_insert_self {x shift v : UInt256} {m w : Nat}
    (hm : m + 1 = 2 ^ w) (hsw : shift.toNat + w ≤ 256) (hv : v.toNat < 2 ^ w) :
    (UInt256.land
      (UInt256.shiftRight
        (UInt256.lor
          (UInt256.land x (UInt256.lnot (UInt256.shiftLeft (UInt256.ofNat m) shift)))
          (UInt256.shiftLeft v shift))
        shift)
      (UInt256.ofNat m)).toNat = v.toNat := by
  rw [shiftRight_land_mask_toNat hm]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
    testBit_bitfield_insert hm hsw hv]
  by_cases hi : i < w
  · have h1 : decide (i < w) = true := decide_eq_true hi
    have hin : shift.toNat ≤ shift.toNat + i ∧ shift.toNat + i < shift.toNat + w := by omega
    simp [h1, hin]
  · have h1 : decide (i < w) = false := decide_eq_false hi
    have hv0 : v.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h1, hv0]

/-- Extracting a bit field at `[s₂, s₂ + w₂)` after inserting into a disjoint field
`[s₁, s₁ + w₁)` returns the original field from `x`. -/
theorem bitfield_extract_insert_disjoint {x s₁ s₂ v : UInt256} {m₁ w₁ m₂ w₂ : Nat}
    (hm₁ : m₁ + 1 = 2 ^ w₁) (hm₂ : m₂ + 1 = 2 ^ w₂)
    (hsw₁ : s₁.toNat + w₁ ≤ 256) (hv : v.toNat < 2 ^ w₁)
    (hdisj : s₁.toNat + w₁ ≤ s₂.toNat ∨ s₂.toNat + w₂ ≤ s₁.toNat) :
    (UInt256.land
      (UInt256.shiftRight
        (UInt256.lor
          (UInt256.land x (UInt256.lnot (UInt256.shiftLeft (UInt256.ofNat m₁) s₁)))
          (UInt256.shiftLeft v s₁))
        s₂)
      (UInt256.ofNat m₂)).toNat = x.toNat / 2 ^ s₂.toNat % 2 ^ w₂ := by
  rw [shiftRight_land_mask_toNat hm₂]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    testBit_bitfield_insert hm₁ hsw₁ hv]
  by_cases hi : i < w₂
  · have h1 : decide (i < w₂) = true := decide_eq_true hi
    have hnot : ¬ (s₁.toNat ≤ s₂.toNat + i ∧ s₂.toNat + i < s₁.toNat + w₁) := by omega
    simp [h1, hnot]
  · have h1 : decide (i < w₂) = false := decide_eq_false hi
    simp [h1]

end EvmYul.UInt256
