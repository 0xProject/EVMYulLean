import Std.Data.TreeSet
import EvmYul.UInt256
import EvmYul.Wheels
import EvmYul.State.Account
import EvmYul.SpongeHash.Keccak256

namespace EvmYul

/--
Not important for reasoning about Substate, this is currently done to get some nice performance properties
of the `Std.TreeSet`.

TODO - to reason about the model, we will be better off with `Finset` or some such -
without the requirement of ordering.

The current goal is to make sure that the model is executable and conformance-testable
before we make it easy to reason about.
-/
def Substate.storageKeysCmp (sk₁ sk₂ : AccountAddress × UInt256) : Ordering :=
  lexOrd.compare sk₁ sk₂

instance : Std.TransCmp Substate.storageKeysCmp where
  eq_swap {a b} :=
    Std.OrientedCmp.eq_swap
      (cmp := compareLex
        (compareOn (fun sk : AccountAddress × UInt256 => sk.1.val))
        (compareOn (fun sk : AccountAddress × UInt256 => sk.2.toBitVec.toNat)))
      (a := a) (b := b)
  isLE_trans {a b c} h₁ h₂ :=
    Std.TransCmp.isLE_trans
      (cmp := compareLex
        (compareOn (fun sk : AccountAddress × UInt256 => sk.1.val))
        (compareOn (fun sk : AccountAddress × UInt256 => sk.2.toBitVec.toNat)))
      (a := a) (b := b) (c := c) h₁ h₂

instance : Std.LawfulEqCmp Substate.storageKeysCmp where
  compare_self {a} :=
    Std.ReflCmp.compare_self
      (cmp := compareLex
        (compareOn (fun sk : AccountAddress × UInt256 => sk.1.val))
        (compareOn (fun sk : AccountAddress × UInt256 => sk.2.toBitVec.toNat)))
      (a := a)
  eq_of_compare {a b} h := by
    cases a with | mk a₁ a₂ =>
    cases b with | mk b₁ b₂ =>
    change (compare a₁.val b₁.val).then (compare a₂.toBitVec.toNat b₂.toBitVec.toNat) = .eq at h
    rw [Ordering.then_eq_eq] at h
    have h₁ : a₁ = b₁ :=
      Fin.eq_of_val_eq
        (Std.LawfulEqCmp.eq_of_compare
          (cmp := (compare : Nat → Nat → Ordering)) (a := a₁.val) (b := b₁.val) h.1)
    have h₂ : a₂ = b₂ :=
      UInt256.ext
        (BitVec.eq_of_toNat_eq
          (Std.LawfulEqCmp.eq_of_compare
            (cmp := (compare : Nat → Nat → Ordering))
            (a := a₂.toBitVec.toNat) (b := b₂.toBitVec.toNat) h.2))
    rw [h₁, h₂]

structure LogEntry where
  address : AccountAddress
  topics  : Array UInt256
  data    : ByteArray
deriving BEq, Inhabited, Repr

def LogEntry.to𝕋 : LogEntry → 𝕋
  | ⟨address, topics, data⟩ =>
    .𝕃
      [ .𝔹 address.toByteArray
      , .𝕃 <| topics.toList.map (.𝔹 ∘ UInt256.toByteArray)
      , .𝔹 data
      ]

abbrev LogSeries := Array LogEntry

def LogSeries.to𝕋 (logSeries : LogSeries) : 𝕋 :=
  .𝕃 (logSeries.toList.map LogEntry.to𝕋)

/--
The `Substate` `A`. Section 6.1.
- `selfDestructSet`    `Aₛ`
- `touchedAccounts`    `Aₜ`
- `refundBalance`      `Aᵣ`
- `accessedAccounts`   `Aₐ`
- `accessedStorageKey` `Aₖ`
- `logSeries`          `Aₗ`
-/
structure Substate where
  selfDestructSet     : Std.TreeSet AccountAddress compare
  touchedAccounts     : Std.TreeSet AccountAddress compare
  refundBalance       : UInt256
  accessedAccounts    : Std.TreeSet AccountAddress compare
  accessedStorageKeys : Std.TreeSet (AccountAddress × UInt256) Substate.storageKeysCmp
  logSeries           : LogSeries
  deriving BEq, Inhabited, Repr

/--
  (63) `A0 ≡ (∅, (), ∅, 0, π, ∅)`
-/
def A0 : Substate := { (default : Substate) with accessedAccounts := π }

-- See the Bloom filter function M
def bloomFilter (a : Array ByteArray) : ByteArray  :=
  let zeroes : ByteArray := ⟨Array.replicate 256 0⟩
  a.foldl set3Bits zeroes
 where
  setBit (bytes256 : ByteArray) (bitIndex : Nat) : ByteArray :=
    let byteIndex := 255 - bitIndex / 8
    let mask : UInt8 := .ofNat <| 1 <<< (bitIndex % 8)
    let newByte := bytes256[byteIndex]! ||| mask
    bytes256.set! byteIndex newByte
  bitIndices (x : ByteArray) : List Nat :=
    let kec := EvmYul.SpongeHash.Keccak256.keccak256 x
    let lowOrder11Bits := λ b ↦ b &&& (1<<<11 - 1)
    [ kec.readWithPadding 0 2
    , kec.readWithPadding 2 2
    , kec.readWithPadding 4 2
    ].map (lowOrder11Bits ∘ fromByteArrayBigEndian)
  set3Bits acc b := bitIndices b |>.foldl setBit acc

def Substate.joinLogs (substate : Substate) : Array ByteArray :=
  Array.flatten <|
    substate.logSeries.map
      λ ⟨a, as, _⟩ ↦ (as.map UInt256.toByteArray).push a.toByteArray

end EvmYul
