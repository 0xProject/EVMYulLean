import EvmYul.PerformIO
import EvmYul.Wheels
import EvmYul.Maps.StorageMap
import EvmYul.Maps.AccountMap
import EvmYul.State.Transaction
import EvmYul.State.Withdrawal
import EvmYul.SpongeHash.Keccak256

def blobComputeTrieRoot (ws : Array (String × String)) : String :=
  -- dbg_trace s!"called blobComputeTrieRoot with an array of size {ws.size}"
  -- dbg_trace s!"called blobComputeTrieRoot with data {ws[0]!.2.length}"

  totallySafePerformIO do
    /-
      Yes, this makes testing in parallel technically nondeterministic, but it is also the
      fastest to implement.

      This 'using a file trick' to get around big command line arguments should probably go
      at some point.
    -/
    let entropy ← IO.getRandomBytes 3
    let entropy' ← IO.monoNanosNow
    let inputFile := s!"EvmYul/EllipticCurvesPy/trieInput_{entropy}{entropy'}.txt"
    try
      IO.FS.withFile inputFile .write λ h ↦
        forM ws.toList λ s ↦ do
          h.putStrLn s.1
          h.putStrLn s.2
      IO.Process.run (pythonCommandOfInput inputFile ws)
    finally
      if ← System.FilePath.pathExists inputFile then
        IO.FS.removeFile inputFile
 where
  pythonCommandOfInput (inputFile : String) (ws : Array (String × String)) : IO.Process.SpawnArgs := {
    cmd := "python3",
    args :=
      #["EvmYul/EllipticCurvesPy/trie_root.py"]
        ++ #[inputFile]
        ++ #[ws.size.repr]
        -- ++ (ws.map (λ (i, w) ↦ #[i, w])).join
  }

def Withdrawal.toBlobs (w : Nat × ByteArray) : Option (String × String) := do
  let rlpᵢ ← RLP (.𝔹 (BE w.1))
  let rlp ← w.2
  pure (EvmYul.toHex rlpᵢ, EvmYul.toHex rlp)

-- EIP-4895
def Withdrawal.computeTrieRoot (ws : Array ByteArray) : Option ByteArray := do
  match Array.mapM Withdrawal.toBlobs ((Array.range ws.size).zip ws) with
    | none => .none
    | some ws => (ByteArray.ofBlob (blobComputeTrieRoot ws)).toOption

namespace EvmYul

def toBlobs (pair : UInt256 × UInt256) : Option (String × String) := do
  let kec := EvmYul.SpongeHash.Keccak256.keccak256 pair.1.toByteArray
  let rlp ← RLP (.𝔹 (BE pair.2.toNat))
  pure (EvmYul.toHex kec, EvmYul.toHex rlp)

def computeTrieRoot (storage : Storage) : Option ByteArray :=
  match Array.mapM toBlobs storage.toArray with
    | none => .none
    | some pairs => (ByteArray.ofBlob (blobComputeTrieRoot pairs)).toOption

def L_S (σ : PersistentAccountMap .EVM) : Array (ByteArray × ByteArray) :=
  σ.foldl
    (λ arr (addr : AccountAddress) acc ↦
      arr.push (p addr acc)
    )
    .empty
 where
  p (addr : AccountAddress) (acc : PersistentAccountState .EVM) : ByteArray × ByteArray :=
    (EvmYul.SpongeHash.Keccak256.keccak256 addr.toByteArray, rlp acc)
  rlp (acc : PersistentAccountState .EVM) :=
    Option.get! <|
      RLP <|
        .𝕃
          [ .𝔹 (BE acc.nonce.toNat)
          , .𝔹 (BE acc.balance.toNat)
          , .𝔹 <| (computeTrieRoot acc.storage).getD .empty
          , .𝔹 acc.codeHash.toByteArray
          ]

def stateTrieRoot (σ : PersistentAccountMap .EVM) : Option ByteArray :=
  let a := Array.map toBlobPair (L_S σ)
  (ByteArray.ofBlob (blobComputeTrieRoot a)).toOption
 where
  toBlobPair entry : String × String :=
    let b₁ := EvmYul.toHex entry.1
    let b₂ := EvmYul.toHex entry.2
    (b₁, b₂)

def Transaction.toBlobs (t : Nat × ByteArray) : Option (String × String) := do
  let rlpᵢ ← RLP (.𝔹 (BE t.1))
  let rlp := t.2
  pure (EvmYul.toHex rlpᵢ, EvmYul.toHex rlp)

def Transaction.computeTrieRoot (ts : Array ByteArray) : Option ByteArray := do
  match Array.mapM Transaction.toBlobs ((Array.range ts.size).zip ts) with
    | none => .none
    | some ws => (ByteArray.ofBlob (blobComputeTrieRoot ws)).toOption

def TransactionReceipt.toBlobs (w : Nat × ByteArray) : Option (String × String) := do
  let rlpᵢ ← RLP (.𝔹 (BE w.1))
  let rlp ← w.2
  pure (EvmYul.toHex rlpᵢ, EvmYul.toHex rlp)

-- EIP-4895
def TransactionReceipt.computeTrieRoot (ws : Array ByteArray) : Option ByteArray := do
  match Array.mapM TransactionReceipt.toBlobs ((Array.range ws.size).zip ws) with
    | none => .none
    | some ws => (ByteArray.ofBlob (blobComputeTrieRoot ws)).toOption

end EvmYul
