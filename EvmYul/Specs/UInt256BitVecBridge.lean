import EvmYul.UInt256

namespace EvmYul.UInt256

open BitVec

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

theorem ofNat_toNat (a : UInt256) : UInt256.ofNat a.toNat = a := by
  cases a with
  | mk bv =>
    apply UInt256.ext
    change BitVec.ofNat 256 bv.toNat = bv
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem toNat_ofNat (n : Nat) : (UInt256.ofNat n).toNat = n % UInt256.size := by
  simp [UInt256.ofNat, UInt256.toNat, UInt256.size, BitVec.toNat_ofNat]

theorem eq0_zero : UInt256.eq0 ⟨0⟩ = true := by
  rfl

theorem eq0_one : UInt256.eq0 ⟨1⟩ = false := by
  rfl

theorem xor_two_pow_sub_one {n u : ℕ} (h : u < 2 ^ n) :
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
    have h256 : (2 : ℕ) ^ 256 = 2 * 2 ^ 255 := Nat.pow_succ'
    change a.toNat < 2 ^ 255 ↔ 2 * a.toNat < 2 ^ 256
    rw [h256]
    generalize (2 : ℕ) ^ 255 = H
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
    change - ((Nat.xor (UInt256.size - 1) a.val.val : ℕ) : ℤ) - 1 =
      (a.toNat : ℤ) - ((2 ^ 256 : ℕ) : ℤ)
    rw [hxor]
    generalize (2 : ℕ) ^ 256 = S at hlt ⊢
    omega

theorem toSigned_eq_ofInt {i : ℤ} (hlo : -(UInt256.size : ℤ) ≤ i) :
    UInt256.toSigned i = ⟨BitVec.ofInt 256 i⟩ := by
  cases i with
  | ofNat n => rfl
  | negSucc n =>
    apply UInt256.ext
    apply BitVec.eq_of_toNat_eq
    have hn : n < 2 ^ 256 := by
      rw [UInt256.size, Int.negSucc_eq] at hlo
      generalize (2 : ℕ) ^ 256 = S at hlo ⊢
      omega
    have hsub : 2 ^ 256 - 1 - n < 2 ^ 256 := by
      generalize (2 : ℕ) ^ 256 = S at hn ⊢
      omega
    change (BitVec.ofNat 256 (2 ^ 256 - 1 - n)).toNat = (BitVec.ofInt 256 (.negSucc n)).toNat
    rw [BitVec.ofInt_negSucc_eq_not_ofNat, BitVec.toNat_not, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsub, Nat.mod_eq_of_lt hn]

theorem toSigned_eq_ofNat_add (i : ℤ) :
    UInt256.toSigned i =
      if 0 ≤ i then UInt256.ofNat i.toNat else UInt256.ofNat (((UInt256.size : ℤ) + i).toNat) := by
  cases i with
  | ofNat n =>
    have h0 : (0 : ℤ) ≤ Int.ofNat n := Int.natCast_nonneg n
    rw [ite_eq_left h0]
    rfl
  | negSucc n =>
    have h0 : ¬ ((0 : ℤ) ≤ Int.negSucc n) := by
      rw [Int.negSucc_eq]; omega
    rw [ite_eq_right h0]
    change UInt256.ofNat (UInt256.size - 1 - n) =
      UInt256.ofNat (((UInt256.size : ℤ) + Int.negSucc n).toNat)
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

end EvmYul.UInt256
