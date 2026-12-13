import EvmYul.SpongeHash.Keccak256Proof
import EvmYul.MachineStateOps
import EvmYul.EVM.Proof.Memory

/-!
# Pure Keccak-256 Specification & FIPS 202 Equivalence

States the machine-checked equivalence of `EvmYul.SpongeHash.Keccak256.keccak256`
with NIST FIPS 202 `KECCAK[512](M, 256)` (`EvmYul.SpongeHash.Fips202.Spec.keccak256`),
along with memory-slice specifications connected to `MachineState.keccak256` and
concrete test vectors verified by kernel `rfl`.
-/

namespace EvmYul

namespace Specs

/-- `EvmYul.SpongeHash.Keccak256.keccak256` matches NIST FIPS 202 `KECCAK[512](M, 256)`
    on all `ByteArray` inputs. -/
theorem keccak256_eq_fips202 (msg : ByteArray) :
    EvmYul.SpongeHash.Keccak256.keccak256 msg =
      ⟨⟨EvmYul.SpongeHash.Fips202.Spec.keccak256 msg.data.toList⟩⟩ :=
  EvmYul.SpongeHash.Keccak256.keccak256_eq_fips202 msg

/-- `EvmYul.SpongeHash.Keccak256.keccak256` always returns a 32-byte digest. -/
theorem keccak256_size (msg : ByteArray) :
    (EvmYul.SpongeHash.Keccak256.keccak256 msg).size = 32 :=
  EvmYul.SpongeHash.Keccak256.keccak256_size msg

/-- Extract the zero-padded memory slice `[offset, offset + size)` hashed by `KECCAK256` (`0x20`).
    When `size = 0`, EVM `KECCAK256` hashes `ByteArray.empty` without reading memory. -/
def extractKeccakMemorySlice (mem : ByteArray) (offset size : Nat) : ByteArray :=
  if size = 0 then ByteArray.empty else mem.readWithPadding offset size

/-- `extractKeccakMemorySlice` agrees with `ByteArray.readWithPadding` for all sizes,
    including `size = 0`. -/
theorem extractKeccakMemorySlice_eq_readWithPadding (mem : ByteArray) (offset size : Nat) :
    extractKeccakMemorySlice mem offset size = mem.readWithPadding offset size := by
  by_cases h : size = 0
  · subst h
    have hread : mem.readWithoutPadding offset 0 = ByteArray.empty := by
      unfold ByteArray.readWithoutPadding
      split
      · rfl
      · rfl
    change ByteArray.empty = mem.readWithPadding offset 0
    unfold ByteArray.readWithPadding
    rw [ite_eq_right (by decide : ¬ (0 ≥ 2 ^ 64)), hread]
    rfl
  · simp [extractKeccakMemorySlice, h]

/-- Total, pure specification of EVM `KECCAK256` over a memory slice parameterized by a digest function. -/
def evalKeccak256SliceWith (hashFn : ByteArray → ByteArray) (mem : ByteArray) (offset size : Nat) : ByteArray :=
  hashFn (extractKeccakMemorySlice mem offset size)

/-- Pure kernel-reducible `KECCAK256` slice evaluation. -/
def keccak256MemorySlice (mem : ByteArray) (offset size : Nat) : ByteArray :=
  evalKeccak256SliceWith EvmYul.SpongeHash.Keccak256.keccak256 mem offset size

/-- For `size = 0`, `extractKeccakMemorySlice` returns `ByteArray.empty`
    independently of `mem` and `offset`. -/
theorem extractKeccakMemorySlice_zero_size (mem : ByteArray) (offset : Nat) :
    extractKeccakMemorySlice mem offset 0 = ByteArray.empty :=
  rfl

/-- For `size = 0`, any hash function `hashFn` evaluates `evalKeccak256SliceWith`
    to `hashFn ByteArray.empty` regardless of `mem` and `offset`. -/
theorem evalKeccak256SliceWith_zero_size
    (hashFn : ByteArray → ByteArray) (mem₁ mem₂ : ByteArray) (off₁ off₂ : Nat) :
    evalKeccak256SliceWith hashFn mem₁ off₁ 0 = evalKeccak256SliceWith hashFn mem₂ off₂ 0 :=
  rfl

/-- `keccak256MemorySlice` matches FIPS 202 `KECCAK[512](M, 256)` on the extracted slice. -/
theorem keccak256MemorySlice_eq_fips202 (mem : ByteArray) (offset size : Nat) :
    keccak256MemorySlice mem offset size =
      ⟨⟨EvmYul.SpongeHash.Fips202.Spec.keccak256
        (extractKeccakMemorySlice mem offset size).data.toList⟩⟩ :=
  keccak256_eq_fips202 (extractKeccakMemorySlice mem offset size)

/-- `MachineState.keccak256` produces the big-endian `UInt256` decoding of `keccak256MemorySlice`. -/
theorem keccak256MemorySlice_eq_machineState (m : MachineState) (offset size : UInt256) :
    (m.keccak256 offset size).1 =
      UInt256.ofNat (fromByteArrayBigEndian (keccak256MemorySlice m.memory offset.toNat size.toNat)) := by
  unfold MachineState.keccak256 keccak256MemorySlice evalKeccak256SliceWith
  rw [extractKeccakMemorySlice_eq_readWithPadding]

/-- `MachineState.keccak256` hashes `EvmYul.EVM.Proof.paddedBytes` and updates `activeWords`
    via `MachineState.M`. -/
theorem machine_keccak256_result (state : MachineState) (offset size : UInt256)
    (h64 : size.toNat < 2 ^ 64) :
    state.keccak256 offset size =
      (UInt256.ofNat (fromByteArrayBigEndian
        (EvmYul.SpongeHash.Keccak256.keccak256
          (EvmYul.EVM.Proof.paddedBytes state.memory offset.toNat size.toNat))),
       { state with
           activeWords := UInt256.ofNat
             (MachineState.M state.activeWords.toNat offset.toNat size.toNat) }) := by
  unfold MachineState.keccak256
  dsimp only
  rw [EvmYul.EVM.Proof.read_paddedBytes state.memory offset.toNat size.toNat h64]

/-! ## Concrete Keccak-256 test vectors (verified by kernel `rfl`) -/

/-- Empty input `""`. -/
theorem keccak256_test_empty :
    EvmYul.SpongeHash.Keccak256.keccak256 ByteArray.empty =
      ⟨#[0xc5, 0xd2, 0x46, 0x01, 0x86, 0xf7, 0x23, 0x3c,
         0x92, 0x7e, 0x7d, 0xb2, 0xdc, 0xc7, 0x03, 0xc0,
         0xe5, 0x00, 0xb6, 0x53, 0xca, 0x82, 0x27, 0x3b,
         0x7b, 0xfa, 0xd8, 0x04, 0x5d, 0x85, 0xa4, 0x70]⟩ :=
  rfl

/-- Short ASCII input `"abc"`. -/
theorem keccak256_test_abc :
    EvmYul.SpongeHash.Keccak256.keccak256 "abc".toUTF8 =
      ⟨#[0x4e, 0x03, 0x65, 0x7a, 0xea, 0x45, 0xa9, 0x4f,
         0xc7, 0xd4, 0x7b, 0xa8, 0x26, 0xc8, 0xd6, 0x67,
         0xc0, 0xd1, 0xe6, 0xe3, 0x3a, 0x64, 0xa0, 0x36,
         0xec, 0x44, 0xf5, 0x8f, 0xa1, 0x2d, 0x6c, 0x45]⟩ :=
  rfl

/-- ERC-7201 / domain-separator string `"OrderTree.contiguous_4k"`. -/
theorem keccak256_test_order_tree :
    EvmYul.SpongeHash.Keccak256.keccak256 "OrderTree.contiguous_4k".toUTF8 =
      ⟨#[0xc4, 0x64, 0x82, 0xe2, 0xd9, 0x13, 0x3a, 0xe9,
         0xf4, 0x70, 0xff, 0xfb, 0x12, 0xbb, 0xdb, 0xcc,
         0xf0, 0xf2, 0x80, 0x05, 0x04, 0x50, 0x21, 0xd9,
         0x84, 0x84, 0x41, 0x79, 0x88, 0xb2, 0xb6, 0x48]⟩ :=
  rfl

/-- Rate boundary minus one: 135 `'a'` (`0x61`) bytes (single-byte `0x81` pad). -/
theorem keccak256_test_135_a :
    EvmYul.SpongeHash.Keccak256.keccak256 ⟨Array.replicate 135 0x61⟩ =
      ⟨#[0x34, 0x36, 0x7d, 0xc2, 0x48, 0xbb, 0xd8, 0x32,
         0xf4, 0xe3, 0xe6, 0x9d, 0xfa, 0xac, 0x2f, 0x92,
         0x63, 0x8b, 0xd0, 0xbb, 0xd1, 0x8f, 0x29, 0x12,
         0xba, 0x4e, 0xf4, 0x54, 0x91, 0x9c, 0xf4, 0x46]⟩ :=
  rfl

/-- Exact rate boundary: 136 `'a'` (`0x61`) bytes (two absorbed blocks). -/
theorem keccak256_test_136_a :
    EvmYul.SpongeHash.Keccak256.keccak256 ⟨Array.replicate 136 0x61⟩ =
      ⟨#[0xa6, 0xc4, 0xd4, 0x03, 0x27, 0x9f, 0xe3, 0xe0,
         0xaf, 0x03, 0x72, 0x9c, 0xaa, 0xda, 0x83, 0x74,
         0xb5, 0xca, 0x54, 0xd8, 0x06, 0x53, 0x29, 0xa3,
         0xeb, 0xca, 0xeb, 0x4b, 0x60, 0xaa, 0x38, 0x6e]⟩ :=
  rfl

/-- Multi-block input: 200 bytes `[0, 1, ..., 199]`. -/
theorem keccak256_test_200_bytes :
    EvmYul.SpongeHash.Keccak256.keccak256 ⟨⟨(List.range 200).map UInt8.ofNat⟩⟩ =
      ⟨#[0xbf, 0xb0, 0xaa, 0x97, 0x86, 0x3e, 0x79, 0x79,
         0x43, 0xcf, 0x7c, 0x33, 0xbb, 0x7e, 0x88, 0x0b,
         0xb4, 0x54, 0x3f, 0x3d, 0x27, 0x03, 0xc0, 0x92,
         0x3c, 0x69, 0x01, 0xc2, 0xaf, 0x57, 0xb8, 0x90]⟩ :=
  rfl

end Specs

end EvmYul
