import Std.Data.TreeMap

import EvmYul.Wheels
import EvmYul.State.TrieRoot
import EvmYul.SpongeHash.Keccak256

/-!
Account storage map backed by `Std.TreeMap UInt256 UInt256 uint256Cmp`, together
with `Finmap` conversion and Merkle Patricia trie root computation.
-/

namespace EvmYul

section RemoveLater

abbrev Storage : Type := Std.TreeMap UInt256 UInt256 uint256Cmp

def Storage.toFinmap (self : Storage) : Finmap (λ _ : UInt256 ↦ UInt256) :=
  self.foldl (init := ∅) λ acc k v ↦ acc.insert (UInt256.ofNat k.toNat) v

def Storage.toEvmYulStorage (self : Storage) : EvmYul.Storage :=
  self.foldl (init := ∅) λ acc k v ↦ acc.insert (UInt256.ofNat k.toNat) v

def toBlobs (pair : UInt256 × UInt256) : Option (String × String) := do
  let kec := EvmYul.SpongeHash.Keccak256.keccak256 pair.1.toByteArray
  let rlp ← RLP (.𝔹 (BE pair.2.toNat))
  pure (EvmYul.toHex kec, EvmYul.toHex rlp)

def computeTrieRoot (storage : Storage) : Option ByteArray :=
  match Array.mapM toBlobs storage.toArray with
    | none => .none
    | some pairs => (ByteArray.ofBlob (blobComputeTrieRoot pairs)).toOption

end RemoveLater

end EvmYul
