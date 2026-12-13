import Mathlib.Data.Nat.Notation
import Mathlib.Data.Int.Notation
import Mathlib.Order.Defs.PartialOrder

namespace EvmYul

/-- The size of type `UInt256`, that is, `2^256`. -/
@[reducible]
def UInt256.size : ℕ := 2 ^ 256

instance : NeZero UInt256.size where
  out := by decide

/-- 256-bit EVM/Yul word backed directly by Lean 4 `BitVec 256`. -/
structure UInt256 where
  toBitVec : BitVec 256
  deriving BEq, DecidableEq, Hashable

namespace UInt256

/-- Zero-cost projection to `Fin UInt256.size` (`BitVec.toFin`), preserving 100% compatibility
    with existing `Fin`-based proofs while exposing `toBitVec : BitVec 256` for `bv_decide`. -/
@[inline, reducible]
def val (a : UInt256) : Fin UInt256.size := a.toBitVec.toFin

@[inline, reducible]
def ofBitVec (bv : BitVec 256) : UInt256 := ⟨bv⟩

instance : Coe (Fin UInt256.size) (BitVec 256) := ⟨BitVec.ofFin⟩

theorem ext {a b : UInt256} (h : a.toBitVec = b.toBitVec) : a = b := by
  cases a; cases b; congr

theorem toBitVec_inj {a b : UInt256} : a.toBitVec = b.toBitVec ↔ a = b :=
  ⟨ext, fun h => h ▸ rfl⟩

theorem ext_val {a b : UInt256} (h : a.val = b.val) : a = b := by
  cases a with | mk a =>
  cases b with | mk b =>
  cases a; cases b
  simp only [val] at h
  congr

@[simp]
theorem toBitVec_ofBitVec (bv : BitVec 256) : (ofBitVec bv).toBitVec = bv := rfl

@[simp]
theorem ofBitVec_toBitVec (a : UInt256) : ofBitVec a.toBitVec = a := rfl

instance : ToString UInt256 where
  toString a := toString a.val

def ofNat (n : ℕ) : UInt256 :=
  ⟨BitVec.ofNat 256 n⟩

def toNat (u : UInt256) : ℕ := u.toBitVec.toNat

@[simp]
theorem val_mk (bv : BitVec 256) : (UInt256.mk bv).val = bv.toFin := rfl

@[simp]
theorem toNat_mk (bv : BitVec 256) : (UInt256.mk bv).toNat = bv.toNat := rfl

theorem toNat_eq_val (u : UInt256) : u.toNat = u.val.val := rfl

theorem toBitVec_toNat (u : UInt256) : u.toBitVec.toNat = u.toNat := rfl

instance : Repr UInt256 where
  reprPrec n _ := repr n.toNat

instance : LawfulBEq UInt256 where
  eq_of_beq {a b} h := by
    cases a with | mk a =>
    cases b with | mk b =>
    exact congrArg UInt256.mk (LawfulBEq.eq_of_beq (α := BitVec 256) (a := a) (b := b) h)
  rfl {a} := by
    cases a with | mk a =>
    exact ReflBEq.rfl (α := BitVec 256) (a := a)

/-- Order `UInt256` by the underlying bitvector's natural value.
This is definitionally `compare` on `Nat`, so the tree-map laws apply. -/
@[reducible]
def uint256Cmp (a b : UInt256) : Ordering := compare a.toBitVec.toNat b.toBitVec.toNat

@[reducible]
instance : Ord UInt256 where
  compare := uint256Cmp

instance : Std.TransCmp uint256Cmp where
  eq_swap {a b} := by
    unfold uint256Cmp
    exact Std.OrientedCmp.eq_swap (cmp := (compare : Nat → Nat → Ordering))
      (a := a.toBitVec.toNat) (b := b.toBitVec.toNat)
  isLE_trans {a b c} h₁ h₂ := by
    unfold uint256Cmp at *
    exact Std.TransCmp.isLE_trans (cmp := (compare : Nat → Nat → Ordering))
      (a := a.toBitVec.toNat) (b := b.toBitVec.toNat) (c := c.toBitVec.toNat) h₁ h₂

instance : Std.LawfulEqCmp uint256Cmp where
  eq_of_compare {a b} h := by
    unfold uint256Cmp at h
    have hnat := Std.LawfulEqCmp.eq_of_compare
      (cmp := (compare : Nat → Nat → Ordering))
      (a := a.toBitVec.toNat) (b := b.toBitVec.toNat) h
    apply UInt256.ext
    exact BitVec.eq_of_toNat_eq hnat
  compare_self {a} := by
    unfold uint256Cmp
    exact Std.ReflCmp.compare_self (cmp := (compare : Nat → Nat → Ordering)) (a := a.toBitVec.toNat)

instance : Std.LawfulBEqCmp uint256Cmp where
  compare_eq_iff_beq {a b} := by
    unfold uint256Cmp
    constructor
    · intro h
      have hnat := Std.LawfulEqCmp.eq_of_compare
        (cmp := (compare : Nat → Nat → Ordering))
        (a := a.toBitVec.toNat) (b := b.toBitVec.toNat) h
      have hab : a = b := UInt256.ext (BitVec.eq_of_toNat_eq hnat)
      subst hab
      exact ReflBEq.rfl (α := UInt256) (a := a)
    · intro h
      have hab : a = b := LawfulBEq.eq_of_beq h
      subst hab
      exact Std.ReflCmp.compare_self (cmp := (compare : Nat → Nat → Ordering)) (a := a.toBitVec.toNat)

instance {n : ℕ} : OfNat (Fin UInt256.size) n := ⟨Fin.ofNat _ n⟩
instance {n : ℕ} : OfNat UInt256 n := ⟨ofNat n⟩
instance : Inhabited UInt256 := ⟨ofNat 0⟩

end UInt256

export UInt256 (uint256Cmp)

end EvmYul

section CastUtils

open EvmYul UInt256

abbrev Nat.toUInt256 : ℕ → UInt256 := ofNat
abbrev UInt8.toUInt256 (a : UInt8) : UInt256 :=
  ⟨BitVec.ofFin ⟨a.toNat, Nat.lt_trans a.toFin.2 (by decide)⟩⟩
def Bool.toUInt256 (b : Bool) : UInt256 :=
  if b then UInt256.ofNat 1 else UInt256.ofNat 0

@[simp]
lemma Bool.toUInt256_true : true.toUInt256 = UInt256.ofNat 1 := rfl

@[simp]
lemma Bool.toUInt256_false : false.toUInt256 = UInt256.ofNat 0 := rfl

end CastUtils

namespace EvmYul

namespace UInt256

def add (a b : UInt256) : UInt256 := ⟨a.toBitVec + b.toBitVec⟩
def sub (a b : UInt256) : UInt256 := ⟨a.toBitVec - b.toBitVec⟩
def mul (a b : UInt256) : UInt256 := ⟨a.toBitVec * b.toBitVec⟩
def div (a b : UInt256) : UInt256 := ⟨a.toBitVec / b.toBitVec⟩
def mod (a b : UInt256) : UInt256 := if b.val == 0 then ⟨0⟩ else ⟨a.toBitVec % b.toBitVec⟩
def modn (a : UInt256) (n : ℕ) : UInt256 := ⟨BitVec.ofFin (Fin.modn a.val n)⟩
def land (a b : UInt256) : UInt256  := ⟨BitVec.ofFin (Fin.land a.val b.val)⟩
def lor (a b : UInt256) : UInt256   := ⟨BitVec.ofFin (Fin.lor a.val b.val)⟩
def xor (a b : UInt256) : UInt256   := ⟨BitVec.ofFin (Fin.xor a.val b.val)⟩
def shiftLeft (a b : UInt256) : UInt256  :=
  if b.val >= 256 then ⟨0⟩ else ⟨BitVec.ofFin (a.val <<< b.val)⟩
def shiftRight (a b : UInt256) : UInt256 :=
  if b.val >= 256 then ⟨0⟩ else ⟨BitVec.ofFin (a.val >>> b.val)⟩
def log2 (a : UInt256) : UInt256 := ⟨BitVec.ofFin (Fin.log2 a.val)⟩

/-- Counts leading zero bits in a 256-bit word (EIP-7939); returns `256` for `0`. -/
def clz (a : UInt256) : UInt256 :=
  if a.toNat = 0 then ofNat 256 else ofNat (255 - Nat.log2 a.toNat)

instance : Add UInt256 := ⟨UInt256.add⟩
instance : Sub UInt256 := ⟨UInt256.sub⟩
instance : Mul UInt256 := ⟨UInt256.mul⟩
instance : Div UInt256 := ⟨UInt256.div⟩
instance : Mod UInt256 := ⟨UInt256.mod⟩
instance : HMod UInt256 ℕ UInt256 := ⟨UInt256.modn⟩

@[simp] theorem add_toBitVec (a b : UInt256) : (a + b).toBitVec = a.toBitVec + b.toBitVec := rfl
@[simp] theorem sub_toBitVec (a b : UInt256) : (a - b).toBitVec = a.toBitVec - b.toBitVec := rfl
@[simp] theorem mul_toBitVec (a b : UInt256) : (a * b).toBitVec = a.toBitVec * b.toBitVec := rfl
@[simp] theorem div_toBitVec (a b : UInt256) : (a / b).toBitVec = a.toBitVec / b.toBitVec := rfl

instance : LT UInt256 where
  lt a b := LT.lt a.val b.val

instance : LE UInt256 where
  le a b := LE.le a.val b.val

instance : Preorder UInt256 where
  le_refl := by intro; apply Nat.le_refl
  le_trans := by intro _ _ _ h₁ h₂ ; apply Nat.le_trans h₁ h₂
  lt := fun a b => a ≤ b ∧ ¬b ≤ a
  lt_iff_le_not_ge := by intros; rfl

def complement (a : UInt256) : UInt256 := ⟨BitVec.ofFin (0 - (a.val + 1))⟩

def lnot (a : UInt256) : UInt256 := ofNat (UInt256.size - 1) - a

def abs (a : UInt256) : UInt256 :=
  if 2 ^ 255 <= a.toNat
  then ⟨BitVec.ofFin (a.val * (-1))⟩
  else a

def fromSigned (a : UInt256) : ℤ :=
  if a.toNat < 2^255 then a.val else - (Nat.xor (UInt256.size - 1) a.val) - 1

def toSigned (i : ℤ) : UInt256 :=
  match i with
    | .ofNat n => ofNat n
    | .negSucc n => ofNat (UInt256.size - 1 - n)

instance : Complement UInt256 := ⟨EvmYul.UInt256.complement⟩

/-- Binary exponentiation accumulator. Made public for downstream verification. -/
def powAux (a : UInt256) (c : UInt256) : ℕ → UInt256
  | 0 => a
  | n@(_ + 1) => if n % 2 == 1
                 then powAux (a * c) (c * c) (n / 2)
                 else powAux a       (c * c) (n / 2)

def pow (b : UInt256) (n : UInt256) := powAux ⟨1⟩ b n.val

instance : HPow UInt256 UInt256 UInt256 := ⟨pow⟩
instance : AndOp UInt256 := ⟨UInt256.land⟩
instance : OrOp UInt256 := ⟨UInt256.lor⟩
instance : XorOp UInt256 := ⟨UInt256.xor⟩
instance : ShiftLeft UInt256 := ⟨UInt256.shiftLeft⟩
instance : ShiftRight UInt256 := ⟨UInt256.shiftRight⟩

def decLt (a b : UInt256) : Decidable (a < b) :=
  match a, b with
    | n, m => inferInstanceAs (Decidable (n < m))

def decLe (a b : UInt256) : Decidable (a ≤ b) :=
  match a, b with
    | n, m => inferInstanceAs (Decidable (n <= m))

instance (a b : UInt256) : Decidable (a < b) := decLt _ _
instance (a b : UInt256) : Decidable (a ≤ b) := UInt256.decLe a b
instance : Max UInt256 := maxOfLe
instance : Min UInt256 := minOfLe

/-- Zero test via propositional equality so `simp` discharges `a ≠ ⟨0⟩` goals directly. -/
def eq0 (a : UInt256) : Bool := decide (a = ⟨0⟩)

def byteAt (a b : UInt256) : UInt256 :=
  if a > ⟨31⟩ then ⟨0⟩ else
    b >>> (UInt256.ofNat ((31 - a.toNat) * 8)) &&& ⟨0xFF⟩

def sgn (a : UInt256) : ℤ :=
  if 2 ^ 255 <= a.toNat then
    -1
  else
    if eq0 a then 0 else 1

def bigUInt : UInt256 := ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

def sdiv (a b : UInt256) : UInt256 :=
  if 2 ^ 255 <= a.toNat then
    if 2 ^ 255 <= b.toNat then
      abs a / abs b
    else ⟨BitVec.ofFin ((abs a / b).val * -1)⟩
  else
    if 2 ^ 255 <= b.toNat then
      ⟨BitVec.ofFin ((a / abs b).val * -1)⟩
    else a / b

def smod (a b : UInt256) : UInt256 :=
  if b.toNat == 0 then ⟨0⟩
  else
    toSigned <| sgn a * (abs a % abs b).toNat

def sltBool (a b : UInt256) : Bool :=
  if a.toNat ≥ 2 ^ 255 then
    if b.toNat ≥ 2 ^ 255 then
      a < b
    else true
  else
    if b.toNat ≥ 2 ^ 255 then false
    else a < b

def sgtBool (a b : UInt256) : Bool :=
  if a.toNat ≥ 2 ^ 255 then
    if b.toNat ≥ 2 ^ 255 then
      a > b
    else false
  else
    if b.toNat ≥ 2 ^ 255 then true
    else a > b

abbrev fromBool := Bool.toUInt256

def slt (a b : UInt256) :=
  fromBool (sltBool a b)

def sgt (a b : UInt256) :=
  fromBool (sgtBool a b)

def sar (a b : UInt256) : UInt256 :=
  if sltBool b ⟨0⟩
  then UInt256.complement (UInt256.complement b >>> a)
  else b >>> a

def signextend (a b : UInt256) : UInt256 :=
  if a.toNat ≤ 31 then
    let test_bit := a * ⟨8⟩ + ⟨7⟩
    let sign_bit := ⟨1⟩ <<< test_bit
    if b &&& sign_bit ≠ ⟨0⟩ then
      b ||| (UInt256.size.toUInt256 - sign_bit)
    else b &&& (sign_bit - ⟨1⟩)
  else b

def addMod (a b c : UInt256) : UInt256 :=
  -- "All intermediate calculations of this operation are **not** subject to the 2^256 modulo."
  if eq0 c then ⟨0⟩ else
    ofNat <| Nat.mod (a.val + b.val) c.toNat

def mulMod (a b c : UInt256) : UInt256 :=
  -- "All intermediate calculations of this operation are **not** subject to the 2^256 modulo."
  if eq0 c then ⟨0⟩ else
    ofNat <| Nat.mod (a.val * b.val) c.toNat

def exp (a b : UInt256) : UInt256 := pow a b

def lt (a b : UInt256) := fromBool (a < b)

def gt (a b : UInt256) := fromBool (a > b)

def eq (a b : UInt256) := fromBool (a = b)

def isZero (a : UInt256) :=
  fromBool (eq0 a)

end UInt256

/-- Two's-complement signed value in `[−2²⁵⁵, 2²⁵⁵ − 1]` of an unsigned 256-bit word `w`. -/
def int256 (w : Nat) : Int :=
  if w < 2 ^ 255 then (w : Int) else (w : Int) - 2 ^ 256

/-- Unsigned 256-bit two's-complement encoding in `[0, 2²⁵⁶ − 1]` of an integer `x`. -/
def uint256OfInt (x : Int) : Nat :=
  (x % (2 ^ 256 : Int)).toNat

-- | Convert from a list of little-endian bytes to a natural number.
def fromBytes' : List UInt8 → ℕ
| [] => 0
| b :: bs => b.toFin.val + 2^8 * fromBytes' bs

private def packUInt64LE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  b0.toUInt64 |||
  (b1.toUInt64 <<< 8) |||
  (b2.toUInt64 <<< 16) |||
  (b3.toUInt64 <<< 24) |||
  (b4.toUInt64 <<< 32) |||
  (b5.toUInt64 <<< 40) |||
  (b6.toUInt64 <<< 48) |||
  (b7.toUInt64 <<< 56)

private def fromBytesTail : List UInt8 → ℕ
  | [] => 0
  | b :: bs => b.toNat + (fromBytesTail bs <<< 8)

def fromBytesFast : List UInt8 → ℕ
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    (packUInt64LE b0 b1 b2 b3 b4 b5 b6 b7).toNat + (fromBytesFast rest <<< 64)
  | bs => fromBytesTail bs

private lemma uint8_shiftLeft_toNat (b : UInt8) (k : UInt64) (m : ℕ)
    (hkm : k.toNat = m) (hm : m ≤ 56) :
    (b.toUInt64 <<< k).toNat = 2 ^ m * b.toNat := by
  rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, hkm,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hm (by decide)), Nat.shiftLeft_eq, Nat.mul_comm]
  apply Nat.mod_eq_of_lt
  have hb : b.toNat < 2 ^ 8 := b.toBitVec.isLt
  have hpow : 2 ^ m * 2 ^ 8 ≤ 2 ^ 64 := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hb (Nat.two_pow_pos _)) hpow

private lemma or_two_pow_mul_eq_add {a k : ℕ} (ha : a < 2 ^ k) (b : ℕ) :
    a ||| (2 ^ k * b) = a + 2 ^ k * b := by
  rw [Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt ha b, Nat.add_comm]

private lemma add_two_pow_mul_lt {a b k : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ 8) :
    a + 2 ^ k * b < 2 ^ (k + 8) := by
  have h1 : b + 1 ≤ 2 ^ 8 := hb
  have h2 : 2 ^ k * (b + 1) ≤ 2 ^ k * 2 ^ 8 := Nat.mul_le_mul_left (2 ^ k) h1
  rw [Nat.mul_add, Nat.mul_one, Nat.add_comm] at h2
  rw [Nat.pow_add]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right ha (2 ^ k * b)) h2

private lemma packUInt64LE_toNat (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (packUInt64LE b0 b1 b2 b3 b4 b5 b6 b7).toNat =
      b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat +
      2 ^ 32 * b4.toNat + 2 ^ 40 * b5.toNat + 2 ^ 48 * b6.toNat + 2 ^ 56 * b7.toNat := by
  simp only [packUInt64LE, UInt64.toNat_or, UInt8.toNat_toUInt64,
    uint8_shiftLeft_toNat b1 8  8  rfl (by decide),
    uint8_shiftLeft_toNat b2 16 16 rfl (by decide),
    uint8_shiftLeft_toNat b3 24 24 rfl (by decide),
    uint8_shiftLeft_toNat b4 32 32 rfl (by decide),
    uint8_shiftLeft_toNat b5 40 40 rfl (by decide),
    uint8_shiftLeft_toNat b6 48 48 rfl (by decide),
    uint8_shiftLeft_toNat b7 56 56 rfl (by decide)]
  have h0 : b0.toNat < 2 ^ 8 := b0.toBitVec.isLt
  rw [or_two_pow_mul_eq_add h0]
  have h1 : b0.toNat + 2 ^ 8 * b1.toNat < 2 ^ 16 := add_two_pow_mul_lt h0 b1.toBitVec.isLt
  rw [or_two_pow_mul_eq_add h1]
  have h2 : b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat < 2 ^ 24 :=
    add_two_pow_mul_lt h1 b2.toBitVec.isLt
  rw [or_two_pow_mul_eq_add h2]
  have h3 : b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat < 2 ^ 32 :=
    add_two_pow_mul_lt h2 b3.toBitVec.isLt
  rw [or_two_pow_mul_eq_add h3]
  have h4 : b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat +
      2 ^ 32 * b4.toNat < 2 ^ 40 := add_two_pow_mul_lt h3 b4.toBitVec.isLt
  rw [or_two_pow_mul_eq_add h4]
  have h5 : b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat +
      2 ^ 32 * b4.toNat + 2 ^ 40 * b5.toNat < 2 ^ 48 := add_two_pow_mul_lt h4 b5.toBitVec.isLt
  rw [or_two_pow_mul_eq_add h5]
  have h6 : b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat +
      2 ^ 32 * b4.toNat + 2 ^ 40 * b5.toNat + 2 ^ 48 * b6.toNat < 2 ^ 56 :=
    add_two_pow_mul_lt h5 b6.toBitVec.isLt
  rw [or_two_pow_mul_eq_add h6]

private lemma fromBytesTail_eq (bs : List UInt8) : fromBytes' bs = fromBytesTail bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [fromBytes', fromBytesTail]
    rw [ih, UInt8.toFin_val, Nat.shiftLeft_eq, Nat.mul_comm (2 ^ 8)]

private lemma fromBytes'_8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (rest : List UInt8) :
    fromBytes' (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) =
      (b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat +
       2 ^ 32 * b4.toNat + 2 ^ 40 * b5.toNat + 2 ^ 48 * b6.toNat + 2 ^ 56 * b7.toNat) +
      2 ^ 64 * fromBytes' rest := by
  have s1 : ∀ (x y p : ℕ), 2 ^ p * (x + 2 ^ 8 * y) = 2 ^ p * x + 2 ^ (p + 8) * y := by
    intro x y p
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add]
  change b0.toNat + 2 ^ 8 * (b1.toNat + 2 ^ 8 * (b2.toNat + 2 ^ 8 * (b3.toNat +
    2 ^ 8 * (b4.toNat + 2 ^ 8 * (b5.toNat + 2 ^ 8 * (b6.toNat +
    2 ^ 8 * (b7.toNat + 2 ^ 8 * fromBytes' rest))))))) = _
  rw [s1 _ _ 8, ← Nat.add_assoc]
  rw [s1 _ _ 16, ← Nat.add_assoc]
  rw [s1 _ _ 24, ← Nat.add_assoc]
  rw [s1 _ _ 32, ← Nat.add_assoc]
  rw [s1 _ _ 40, ← Nat.add_assoc]
  rw [s1 _ _ 48, ← Nat.add_assoc]
  rw [s1 _ _ 56, ← Nat.add_assoc]

private lemma fromBytes'_eq_fromBytesFast : ∀ bs : List UInt8, fromBytes' bs = fromBytesFast bs
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest => by
    have ih := fromBytes'_eq_fromBytesFast rest
    have hstep : fromBytesFast (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) =
        (packUInt64LE b0 b1 b2 b3 b4 b5 b6 b7).toNat + (fromBytesFast rest <<< 64) := rfl
    rw [fromBytes'_8, hstep, packUInt64LE_toNat, ← ih, Nat.shiftLeft_eq,
      Nat.mul_comm (fromBytes' rest) (2 ^ 64)]
  | [] => rfl
  | [b0] => fromBytesTail_eq _
  | [b0, b1] => fromBytesTail_eq _
  | [b0, b1, b2] => fromBytesTail_eq _
  | [b0, b1, b2, b3] => fromBytesTail_eq _
  | [b0, b1, b2, b3, b4] => fromBytesTail_eq _
  | [b0, b1, b2, b3, b4, b5] => fromBytesTail_eq _
  | [b0, b1, b2, b3, b4, b5, b6] => fromBytesTail_eq _

@[csimp] theorem fromBytes'_eq_fast : @fromBytes' = @fromBytesFast :=
  funext fromBytes'_eq_fromBytesFast

def fromBytesBigEndian : List UInt8 → ℕ := fromBytes' ∘ List.reverse
def fromByteArrayBigEndian (b : ByteArray) : ℕ := fromBytesBigEndian b.data.toList

variable {bs : List UInt8}
         {n : ℕ}

-- | A bound for the natural number value of a list of bytes.
lemma fromBytes'_le : fromBytes' bs < 2^(8 * bs.length) := by
  induction bs with
  | nil => unfold fromBytes'; simp
  | cons b bs ih =>
    unfold fromBytes'
    have h : b.toFin.val < 256 := b.toFin.isLt
    simp only [List.length_cons, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (8 * bs.length))]
    have h8 : (2 ^ 8 : ℕ) = 256 := rfl
    rw [h8]
    omega

-- | The natural number value of a length 32 list of bytes is < 2^256.
lemma fromBytes'_UInt256_le (h : bs.length = 32) : fromBytes' bs < 2^256 := by
    have h' := @fromBytes'_le bs
    rw [h] at h'
    exact h'

-- | Convert a natural number into a list of bytes.
private def toBytes' : ℕ → List UInt8
  | 0 => []
  | n@(.succ n') =>
    let byte : UInt8 := ⟨Nat.mod n UInt8.size, Nat.mod_lt _ (by decide)⟩
    have : n / UInt8.size < n' + 1 := by
      rename_i h
      rw [h]
      exact Nat.div_lt_self (Nat.zero_lt_succ n') (by decide)
    byte :: toBytes' (n / UInt8.size)

private lemma toBytes'_pos {m : ℕ} (hm : 0 < m) :
    toBytes' m = UInt8.ofNat m :: toBytes' (m / 256) := by
  cases m with
  | zero => contradiction
  | succ m' =>
    rw [toBytes']
    refine congrArg (· :: _) ?_
    refine UInt8.toNat_inj.mp ?_
    show (m' + 1) % UInt8.size = (UInt8.ofNat (m' + 1)).toNat
    exact (UInt8.toNat_ofNat' (n := m' + 1)).symm

private def toBytesUInt64 (w : UInt64) : List UInt8 :=
  if _h : w = 0 then []
  else
    w.toUInt8 :: toBytesUInt64 (w >>> 8)
termination_by w.toNat
decreasing_by
  have hw : 0 < w.toNat :=
    Nat.pos_of_ne_zero fun h0 => _h (UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; exact h0))
  rw [UInt64.toNat_shiftRight]
  have h8 : (8 : UInt64).toNat % 64 = 8 := rfl
  rw [h8, Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_self hw (by decide)

def toBytesFast (n : ℕ) : List UInt8 :=
  let q := n >>> 64
  if _hq : q = 0 then
    toBytesUInt64 (UInt64.ofNat n)
  else
    let w := UInt64.ofNat n
    w.toUInt8 ::
    (w >>> 8).toUInt8 ::
    (w >>> 16).toUInt8 ::
    (w >>> 24).toUInt8 ::
    (w >>> 32).toUInt8 ::
    (w >>> 40).toUInt8 ::
    (w >>> 48).toUInt8 ::
    (w >>> 56).toUInt8 ::
    toBytesFast q
termination_by n
decreasing_by
  have hq' : 0 < n >>> 64 := Nat.pos_of_ne_zero _hq
  change n >>> 64 < n
  rw [Nat.shiftRight_eq_div_pow] at hq' ⊢
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hq'
  exact Nat.div_lt_self hn (by decide)

private lemma toBytesUInt64_eq (w : UInt64) : toBytes' w.toNat = toBytesUInt64 w := by
  unfold toBytesUInt64
  split
  · rename_i h
    rw [h, UInt64.toNat_zero]
    simp [toBytes']
  · rename_i h
    have hw : 0 < w.toNat :=
      Nat.pos_of_ne_zero fun h0 => h (UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; exact h0))
    rw [toBytes'_pos hw]
    have hhead : UInt8.ofNat w.toNat = w.toUInt8 := rfl
    have hshift : (w >>> 8).toNat = w.toNat / 256 :=
      calc (w >>> 8).toNat
          = w.toNat >>> ((8 : UInt64).toNat % 64) := UInt64.toNat_shiftRight w 8
        _ = w.toNat >>> 8 := rfl
        _ = w.toNat / 2 ^ 8 := Nat.shiftRight_eq_div_pow w.toNat 8
        _ = w.toNat / 256 := rfl
    have hlt : (w >>> 8).toNat < w.toNat := by
      rw [hshift]
      exact Nat.div_lt_self hw (by decide)
    rw [hhead, ← hshift, toBytesUInt64_eq (w >>> 8)]
termination_by w.toNat

private lemma uint64_ofNat_toUInt8 (n : ℕ) :
    (UInt64.ofNat n).toUInt8 = UInt8.ofNat n := by
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_ofNat', UInt8.toNat_ofNat']
  exact Nat.mod_mod_of_dvd n ⟨2 ^ 56, by rw [← Nat.pow_add]⟩

private lemma uint64_shiftRight_toUInt8 (n : ℕ) (k : UInt64) (m : ℕ)
    (hkm : k.toNat = m) (hm : m ≤ 56) :
    (UInt64.ofNat n >>> k).toUInt8 = UInt8.ofNat (n / 2 ^ m) := by
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt8.toNat_ofNat', UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
    hkm, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hm (by decide)), Nat.shiftRight_eq_div_pow]
  have h64 : 2 ^ 64 = 2 ^ m * (2 ^ 8 * 2 ^ (56 - m)) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  have hdecomp : n = n % 2 ^ 64 + 2 ^ m * (2 ^ 8 * 2 ^ (56 - m) * (n / 2 ^ 64)) :=
    calc n = n % 2 ^ 64 + 2 ^ 64 * (n / 2 ^ 64) := (Nat.mod_add_div n (2 ^ 64)).symm
      _ = n % 2 ^ 64 + 2 ^ m * (2 ^ 8 * 2 ^ (56 - m) * (n / 2 ^ 64)) := by
          rw [h64, Nat.mul_assoc]
  have hdiv : n / 2 ^ m = (n % 2 ^ 64) / 2 ^ m + 2 ^ 8 * (2 ^ (56 - m) * (n / 2 ^ 64)) := by
    calc n / 2 ^ m
        = (n % 2 ^ 64 + 2 ^ m * (2 ^ 8 * 2 ^ (56 - m) * (n / 2 ^ 64))) / 2 ^ m :=
            congrArg (· / 2 ^ m) hdecomp
      _ = (n % 2 ^ 64) / 2 ^ m + 2 ^ 8 * 2 ^ (56 - m) * (n / 2 ^ 64) :=
            Nat.add_mul_div_left _ _ (Nat.two_pow_pos m)
      _ = (n % 2 ^ 64) / 2 ^ m + 2 ^ 8 * (2 ^ (56 - m) * (n / 2 ^ 64)) := by
            rw [Nat.mul_assoc]
  rw [hdiv, Nat.add_mul_mod_self_left]

private lemma toBytes'_eq_toBytesFast (n : ℕ) : toBytes' n = toBytesFast n := by
  unfold toBytesFast
  dsimp only
  split
  · rename_i hq
    rw [Nat.shiftRight_eq_div_pow] at hq
    have hlt : n < 2 ^ 64 := Decidable.by_contra fun hge =>
      Nat.ne_of_gt (Nat.div_pos (Nat.le_of_not_lt hge) (Nat.two_pow_pos 64)) hq
    rw [← toBytesUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  · rename_i hq
    have hqpos : 0 < n / 2 ^ 64 := by
      have h' := Nat.pos_of_ne_zero hq
      rw [Nat.shiftRight_eq_div_pow] at h'
      exact h'
    have hge : 2 ^ 64 ≤ n := Decidable.by_contra fun hlt =>
      Nat.ne_of_gt hqpos (Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt))
    have hdiv_pos : ∀ k : ℕ, k ≤ 56 → 0 < n / 2 ^ k := fun k hk =>
      Nat.div_pos (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hge) (Nat.two_pow_pos k)
    have h0 : 0 < n := Nat.lt_of_lt_of_le (Nat.two_pow_pos 64) hge
    have hstep : ∀ k m : ℕ, k + 8 = m → n / 2 ^ k / 256 = n / 2 ^ m := fun k m hkm => by
      rw [Nat.div_div_eq_div_mul, show (256 : ℕ) = 2 ^ 8 from rfl, ← Nat.pow_add, hkm]
    rw [toBytes'_pos h0, show n / 256 = n / 2 ^ 8 from rfl]
    rw [toBytes'_pos (hdiv_pos 8 (by decide)), hstep 8 16 rfl]
    rw [toBytes'_pos (hdiv_pos 16 (by decide)), hstep 16 24 rfl]
    rw [toBytes'_pos (hdiv_pos 24 (by decide)), hstep 24 32 rfl]
    rw [toBytes'_pos (hdiv_pos 32 (by decide)), hstep 32 40 rfl]
    rw [toBytes'_pos (hdiv_pos 40 (by decide)), hstep 40 48 rfl]
    rw [toBytes'_pos (hdiv_pos 48 (by decide)), hstep 48 56 rfl]
    rw [toBytes'_pos (hdiv_pos 56 (by decide)), hstep 56 64 rfl]
    have hlt_q : n >>> 64 < n := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_self h0 (by decide)
    rw [← toBytes'_eq_toBytesFast (n >>> 64), Nat.shiftRight_eq_div_pow]
    rw [uint64_ofNat_toUInt8,
      uint64_shiftRight_toUInt8 n 8  8  rfl (by decide),
      uint64_shiftRight_toUInt8 n 16 16 rfl (by decide),
      uint64_shiftRight_toUInt8 n 24 24 rfl (by decide),
      uint64_shiftRight_toUInt8 n 32 32 rfl (by decide),
      uint64_shiftRight_toUInt8 n 40 40 rfl (by decide),
      uint64_shiftRight_toUInt8 n 48 48 rfl (by decide),
      uint64_shiftRight_toUInt8 n 56 56 rfl (by decide)]
termination_by n

@[csimp] theorem toBytes'_eq_fast : @toBytes' = @toBytesFast :=
  funext toBytes'_eq_toBytesFast

def toBytesBigEndian : ℕ → List UInt8 := List.reverse ∘ toBytes'

@[simp]
lemma toBytesBigEndian_128 : toBytesBigEndian 128 = [UInt8.ofNat 128] := by
  simp [toBytesBigEndian, toBytes', UInt8.size]
  decide

-- | If n < 2⁸ᵏ, then (toBytes' n).length ≤ k.
lemma toBytes'_le {k : ℕ} (h : n < 2 ^ (8 * k)) : (toBytes' n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    simp at h
    rw [h]
    simp [toBytes']
  | succ e ih =>
    match n with
    | .zero => simp [toBytes']
    | .succ n =>
      unfold toBytes'
      simp
      apply ih (Nat.div_lt_of_lt_mul _)
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm] at h
      exact h

-- | If n < 2²⁵⁶, then (toBytes' n).length ≤ 32.
lemma toBytes'_UInt256_le (h : n < UInt256.size) : (toBytes' n).length ≤ 32 := toBytes'_le h

/-- The big-endian byte expansion of a value below `UInt256.size` fits in 32 bytes.

`toBytes'` is private to this module, so downstream files cannot derive this from
`toBytes'_UInt256_le` themselves; it is exported here because `UInt256.toByteArray`
zero-pads against exactly this bound. -/
theorem length_toBytesBigEndian_le (h : n < UInt256.size) :
    (toBytesBigEndian n).length ≤ 32 := by
  simpa [toBytesBigEndian] using toBytes'_UInt256_le h

lemma toBytesBigEndian_UInt256_len_le (val : UInt256) :
    (toBytesBigEndian val.toNat).length ≤ 32 :=
  length_toBytesBigEndian_le val.val.isLt

-- | Zero-pad a list of bytes up to some length, adding the zeroes on the right.
private def zeroPadBytes (n : ℕ) (bs : List UInt8) : List UInt8 :=
  bs ++ (List.replicate (n - bs.length)) 0

-- | The length of a `zeroPadBytes` call is its first argument.
lemma zeroPadBytes_len (h : bs.length ≤ n) : (zeroPadBytes n bs).length = n := by
  simp only [zeroPadBytes, List.length_append, List.length_replicate]
  omega

-- | Appending a bunch of zeroes to a little-endian list of bytes doesn't change its value.
lemma extend_bytes_zero : fromBytes' (bs ++ List.replicate n 0) = fromBytes' bs := by
  induction bs with
  | nil =>
    simp only [List.nil_append, fromBytes']
    induction n with
    | zero => rfl
    | succ m ih =>
      change (0 : UInt8).toFin.val + 2 ^ 8 * fromBytes' (List.replicate m 0) = 0
      rw [ih]
      rfl
  | cons _ _ ih => simp [fromBytes', ih]

-- | The ℕ value of a little-endian list of bytes is invariant under right zero-padding up to length 32.
@[simp]
lemma fromBytes'_zeroPadBytes_32_eq : fromBytes' (zeroPadBytes 32 bs) = fromBytes' bs := extend_bytes_zero

-- | Casting a natural number to a list of bytes and back is the identity.
@[simp]
lemma fromBytes'_toBytes' {x : ℕ} : fromBytes' (toBytes' x) = x := by
  match x with
  | .zero => simp [toBytes', fromBytes']
  | .succ n =>
    unfold toBytes' fromBytes'
    simp
    have := Nat.div_lt_self (Nat.zero_lt_succ n) (by decide : 1 < UInt8.size)
    rw [fromBytes'_toBytes']
    exact Nat.mod_add_div (n + 1) 256

@[simp]
lemma fromBytesBigEndian_toBytesBigEndian (x : ℕ) :
    fromBytesBigEndian (toBytesBigEndian x) = x := by
  unfold fromBytesBigEndian toBytesBigEndian
  simp [fromBytes'_toBytes']

@[simp]
lemma fromBytesBigEndian_zeroes_append (n : ℕ) (bs : List UInt8) :
    fromBytesBigEndian (List.replicate n 0 ++ bs) = fromBytesBigEndian bs := by
  unfold fromBytesBigEndian
  change fromBytes' ((List.replicate n 0 ++ bs).reverse) = fromBytes' bs.reverse
  rw [List.reverse_append]
  simp [extend_bytes_zero]

def fromBytes! (bs : List UInt8) : ℕ := fromBytes' (bs.take 32)

private lemma fromBytes_was_good_all_year_long
    (h : bs.length ≤ 32) : fromBytes' bs < 2^256 :=
  Nat.lt_of_lt_of_le fromBytes'_le (Nat.pow_le_pow_right (by decide) (by omega))

@[simp]
lemma fromBytes_wasnt_naughty : fromBytes! bs < 2^256 :=
  fromBytes_was_good_all_year_long (by simp [Nat.min_le_left])

-- Convenience function for spooning into UInt256.
-- Given that I 'accept' UInt8, might as well live with UInt256.
def fromBytes_if_you_really_must? (bs : List UInt8) : UInt256 :=
  ⟨BitVec.ofFin ⟨fromBytes! bs, fromBytes_wasnt_naughty⟩⟩

def toBytes! (n : UInt256) : List UInt8 := zeroPadBytes 32 (toBytes' n.toNat)

/-! ## Byte *contents* of the big-endian encoding

`toBytes'` is private, well-founded, and variable-length, so downstream files can
say how *long* an encoding is but not what is *in* it. The definitions below are
the public, fixed-width, structurally recursive counterparts, and
`toBeBytesFixed_eq_zeroPad` is the bridge that identifies them with
`toBytesBigEndian` under left zero-padding. Everything a consumer needs about
individual bytes then follows from `getElem_toLeBytesFixed` without ever
mentioning `toBytes'`. -/

/-- The width-`w` little-endian base-256 expansion of `n`. Structural in the
width, hence unfoldable by consumers, unlike `toBytes'`. -/
def toLeBytesFixed : ℕ → ℕ → List UInt8
  | _, 0 => []
  | n, w + 1 => UInt8.ofNat (n % 256) :: toLeBytesFixed (n / 256) w

/-- The width-`w` big-endian base-256 expansion of `n`. -/
def toBeBytesFixed (n w : ℕ) : List UInt8 := (toLeBytesFixed n w).reverse

@[simp] lemma length_toLeBytesFixed (n w : ℕ) : (toLeBytesFixed n w).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [toLeBytesFixed, ih]

@[simp] lemma length_toBeBytesFixed (n w : ℕ) : (toBeBytesFixed n w).length = w := by
  simp [toBeBytesFixed]

/-- **Every digit of the little-endian expansion, in closed form.** -/
lemma getElem_toLeBytesFixed (n w i : ℕ) (h : i < (toLeBytesFixed n w).length) :
    (toLeBytesFixed n w)[i] = UInt8.ofNat (n / 256 ^ i % 256) := by
  induction w generalizing n i with
  | zero => simp at h
  | succ w ih =>
    match i with
    | 0 => simp [toLeBytesFixed]
    | i + 1 =>
      have h' : i < (toLeBytesFixed (n / 256) w).length := by
        simp only [length_toLeBytesFixed] at h ⊢; omega
      have : n / 256 / 256 ^ i = n / 256 ^ (i + 1) := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      simpa [toLeBytesFixed, this] using ih (n / 256) i h'

/-- **Every digit of the big-endian expansion, in closed form.** Index `i`
counts from the most significant end, so it names the `w - 1 - i`-th power. -/
lemma getElem_toBeBytesFixed (n w i : ℕ) (h : i < (toBeBytesFixed n w).length) :
    (toBeBytesFixed n w)[i] = UInt8.ofNat (n / 256 ^ (w - 1 - i) % 256) := by
  have hi : i < w := by simpa using h
  show (toLeBytesFixed n w).reverse[i]'(by simpa using hi) = _
  rw [List.getElem_reverse (by simp; omega), getElem_toLeBytesFixed]
  simp only [length_toLeBytesFixed]

/-- `getElem_toLeBytesFixed` with the byte read as a `ℕ`. -/
lemma toNat_getElem_toLeBytesFixed (n w i : ℕ) (h : i < (toLeBytesFixed n w).length) :
    ((toLeBytesFixed n w)[i]).toNat = n / 256 ^ i % 256 := by
  rw [getElem_toLeBytesFixed]
  simp

/-- `getElem_toBeBytesFixed` with the byte read as a `ℕ`. This is the form a
consumer working with a `List ℕ` of published bytes wants. -/
lemma toNat_getElem_toBeBytesFixed (n w i : ℕ) (h : i < (toBeBytesFixed n w).length) :
    ((toBeBytesFixed n w)[i]).toNat = n / 256 ^ (w - 1 - i) % 256 := by
  rw [getElem_toBeBytesFixed]
  simp

@[simp] lemma toLeBytesFixed_zero (w : ℕ) : toLeBytesFixed 0 w = List.replicate w 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [toLeBytesFixed, ih, List.replicate_succ]

/-- `zeroPadBytes` commutes with `cons` once the width has a successor to spend. -/
private lemma zeroPadBytes_cons (w : ℕ) (b : UInt8) (bs : List UInt8) :
    zeroPadBytes (w + 1) (b :: bs) = b :: zeroPadBytes w bs := by
  simp [zeroPadBytes]

/-- The equation for `toBytes'` at a successor, restated with `UInt8.ofNat` in
place of the raw `UInt8` constructor the definition uses. -/
private lemma toBytes'_succ (m : ℕ) :
    toBytes' (m + 1) = UInt8.ofNat ((m + 1) % 256) :: toBytes' ((m + 1) / 256) := by
  rw [toBytes']
  refine congrArg (· :: _) ?_
  refine UInt8.toNat_inj.mp ?_
  show (m + 1) % UInt8.size = _
  simp [UInt8.size, Nat.mod_eq_of_lt (Nat.mod_lt (m + 1) (by decide : 0 < 256))]

/-- The one place `toBytes'` still appears: the variable-length private expansion
is the fixed-width public one with the leading zeroes dropped. -/
private lemma zeroPadBytes_toBytes' (w : ℕ) :
    ∀ n : ℕ, n < 256 ^ w → zeroPadBytes w (toBytes' n) = toLeBytesFixed n w := by
  induction w with
  | zero =>
    intro n h
    have hn : n = 0 := by simpa using h
    subst hn
    simp [toBytes', zeroPadBytes, toLeBytesFixed]
  | succ w ih =>
    intro n h
    match n with
    | 0 => simp [toBytes', zeroPadBytes, toLeBytesFixed, List.replicate_succ]
    | m + 1 =>
      have hlt : (m + 1) / 256 < 256 ^ w :=
        Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ']; exact h)
      rw [toBytes'_succ, zeroPadBytes_cons, ih _ hlt]
      rfl

/-- **The bridge.** The fixed-width big-endian expansion is the variable-length
one (`toBytesBigEndian`) left-padded with zeroes — which is exactly the shape
`UInt256.toByteArray` is built in. -/
theorem toBeBytesFixed_eq_zeroPad (n w : ℕ) (h : n < 256 ^ w) :
    toBeBytesFixed n w
      = List.replicate (w - (toBytesBigEndian n).length) 0 ++ toBytesBigEndian n := by
  unfold toBeBytesFixed
  rw [← zeroPadBytes_toBytes' w n h]
  simp [zeroPadBytes, toBytesBigEndian, List.reverse_append]

private lemma two_five_six_pow_32 : (256 : ℕ) ^ 32 = UInt256.size := by
  calc (256 : ℕ) ^ 32
      = (2 ^ 8) ^ 32 := rfl
    _ = 2 ^ (8 * 32) := (Nat.pow_mul 2 8 32).symm
    _ = UInt256.size := rfl

/-- `toBytes!` — the public 32-wide little-endian encoder — is `toLeBytesFixed`,
so its digits are given by `getElem_toLeBytesFixed`. -/
theorem toBytes!_eq_toLeBytesFixed (v : UInt256) :
    toBytes! v = toLeBytesFixed v.toNat 32 :=
  zeroPadBytes_toBytes' 32 v.toNat (by rw [two_five_six_pow_32]; exact v.val.isLt)

private lemma toLeBytesFixed_fromBytes' :
    ∀ (ls : List UInt8), toLeBytesFixed (fromBytes' ls) ls.length = ls
  | [] => rfl
  | b :: ls => by
    simp only [List.length_cons, toLeBytesFixed, fromBytes']
    have hb : b.toFin.val < 256 := b.toFin.isLt
    have hmod : (b.toFin.val + 2 ^ 8 * fromBytes' ls) % 256 = b.toFin.val := by
      rw [show (2 ^ 8 : ℕ) = 256 from rfl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    have hdiv : (b.toFin.val + 2 ^ 8 * fromBytes' ls) / 256 = fromBytes' ls := by
      rw [show (2 ^ 8 : ℕ) = 256 from rfl, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt hb, Nat.zero_add]
    rw [hmod, hdiv, toLeBytesFixed_fromBytes' ls]
    have hbyte : UInt8.ofNat b.toFin.val = b := by
      rw [UInt8.toFin_val, UInt8.ofNat_toNat]
    rw [hbyte]

theorem fromBytesBigEndian_lt_UInt256_size_of_length_le_32 (h : bs.length ≤ 32) :
    fromBytesBigEndian bs < UInt256.size := by
  have hrev : bs.reverse.length ≤ 32 := by simpa using h
  exact fromBytes_was_good_all_year_long hrev

theorem UInt256.toNat_ofNat_of_lt (h : n < UInt256.size) :
    (UInt256.ofNat n).toNat = n := by
  simp only [UInt256.ofNat, UInt256.toNat, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

theorem UInt256.toNat_ofNat_fromBytesBigEndian_of_length_le_32 (h : bs.length ≤ 32) :
    (UInt256.ofNat (fromBytesBigEndian bs)).toNat = fromBytesBigEndian bs :=
  UInt256.toNat_ofNat_of_lt (fromBytesBigEndian_lt_UInt256_size_of_length_le_32 h)

theorem zeroPadBytes_toBytesBigEndian_fromBytesBigEndian_eq_of_length_eq_32 (h : bs.length = 32) :
    List.replicate (32 - (toBytesBigEndian (fromBytesBigEndian bs)).length) 0 ++
      toBytesBigEndian (fromBytesBigEndian bs) = bs := by
  have hlt : fromBytesBigEndian bs < 256 ^ 32 := by
    rw [two_five_six_pow_32]
    exact fromBytesBigEndian_lt_UInt256_size_of_length_le_32 (by omega)
  rw [← toBeBytesFixed_eq_zeroPad (fromBytesBigEndian bs) 32 hlt]
  unfold toBeBytesFixed fromBytesBigEndian
  change (toLeBytesFixed (fromBytes' bs.reverse) 32).reverse = bs
  have hrev : bs.reverse.length = 32 := by rw [List.length_reverse, h]
  rw [← hrev, toLeBytesFixed_fromBytes' bs.reverse, List.reverse_reverse]

theorem zeroPadBytes_toBytesBigEndian_ofNat_fromBytesBigEndian_eq_of_length_eq_32
    (h : bs.length = 32) :
    List.replicate (32 - (toBytesBigEndian (UInt256.ofNat (fromBytesBigEndian bs)).toNat).length) 0 ++
      toBytesBigEndian (UInt256.ofNat (fromBytesBigEndian bs)).toNat = bs := by
  rw [UInt256.toNat_ofNat_fromBytesBigEndian_of_length_le_32 (by omega)]
  exact zeroPadBytes_toBytesBigEndian_fromBytesBigEndian_eq_of_length_eq_32 h

def uInt256OfByteArray (arr : ByteArray) : UInt256 :=
  .ofNat <| fromBytes' arr.data.toList.reverse

end EvmYul

section HicSuntDracones

def ByteArray.copySlice' (src : ByteArray) (srcOff : Nat) (dest : ByteArray) (destOff len : Nat) (exact : Bool := true) : ByteArray :=
  if false -- srcOff < 2^64 && destOff < 2^64 && len < 2^64
  then src.copySlice srcOff dest destOff len exact -- NB only when `srcOff`, `destOff` and `len` are sufficiently small
  else let srcData := src.data
       let destData := dest.data
       let sourceChunk := srcData.extract srcOff (srcOff + len)
       let destBegin := destData.extract 0 destOff
       let destEnd := destData.extract (destOff + len) destData.size
       ⟨destBegin ++ sourceChunk ++ destEnd⟩

end HicSuntDracones
