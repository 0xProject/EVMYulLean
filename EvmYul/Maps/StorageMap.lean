import Std.Data.TreeMap

import EvmYul.Wheels

/-!
Account storage map backed by `Std.TreeMap UInt256 UInt256 uint256Cmp`, together
with `Finmap` conversion.
-/

namespace EvmYul

section RemoveLater

abbrev Storage : Type := Std.TreeMap UInt256 UInt256 uint256Cmp

def Storage.toFinmap (self : Storage) : Finmap (λ _ : UInt256 ↦ UInt256) :=
  self.foldl (init := ∅) λ acc k v ↦ acc.insert (UInt256.ofNat k.toNat) v

def Storage.toEvmYulStorage (self : Storage) : EvmYul.Storage :=
  self.foldl (init := ∅) λ acc k v ↦ acc.insert (UInt256.ofNat k.toNat) v

end RemoveLater

end EvmYul
