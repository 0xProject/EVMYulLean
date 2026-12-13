import Std.Data.TreeMap

import EvmYul.Wheels

/-!
Account storage map backed by `Std.TreeMap UInt256 UInt256 uint256Cmp`.
-/

namespace EvmYul

section RemoveLater

abbrev Storage : Type := Std.TreeMap UInt256 UInt256 uint256Cmp

def Storage.toEvmYulStorage (self : Storage) : EvmYul.Storage :=
  self.foldl (init := ∅) λ acc k v ↦ acc.insert (UInt256.ofNat k.toNat) v

end RemoveLater

end EvmYul
