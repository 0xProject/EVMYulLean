import EvmYul.State.Transaction
import EvmYul.State.BlockHeader
import EvmYul.State.ExecutionEnv

namespace EvmYul

def Transaction.to? : Transaction → Option AccountAddress
  | .legacy t | .access t | .dynamic t | .blob t | .setCode t => t.recipient

def Transaction.data : Transaction → ByteArray
  | .legacy t | .access t | .dynamic t | .blob t | .setCode t => t.data

def GAS_PER_BLOB : Nat := 131072
def maxBlobGasPerBlock (isPragueOrLater : Bool := false) : Nat :=
  if isPragueOrLater then 9 * GAS_PER_BLOB else 6 * GAS_PER_BLOB
def VERSIONED_HASH_VERSION_KZG : UInt8 := 1

def getTotalBlobGas (t : Transaction) : Nat :=
  match t with
  | .blob t => GAS_PER_BLOB * t.blobVersionedHashes.length
  | _ => 0

def Transaction.blobVersionedHashes (t : Transaction) : List ByteArray :=
  match t with
  | .blob t => t.blobVersionedHashes
  | _ => []

def calcBlobFee (header: BlockHeader) (t : Transaction) : Nat :=
  let totalBlobGas := getTotalBlobGas t
  totalBlobGas * header.getBlobGasprice

end EvmYul
