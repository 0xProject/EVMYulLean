import EvmYul.State.Block
import EvmYul.State.TrieRoot
import EvmYul.SpongeHash.Keccak256

namespace EvmYul

private def mkBlockHeader
  (parentHash uncleHash coinbase stateRoot transactionsTrie receiptTrie bloom
   difficulty number gasLimit gasUsed timestamp extraData mixHash nonce
   baseFeePerGas withdrawalsRoot blobGasUsed excessBlobGas parentBeaconBlockRoot : ByteArray)
  (requestsHash : Option ByteArray)
  : BlockHeader :=
  { parentHash := .ofNat <| fromByteArrayBigEndian parentHash
  , ommersHash := .ofNat <| fromByteArrayBigEndian uncleHash
  , beneficiary := .ofNat <| fromByteArrayBigEndian coinbase
  , stateRoot := .ofNat <| fromByteArrayBigEndian stateRoot
  , transRoot := transactionsTrie
  , receiptRoot := receiptTrie
  , logsBloom := bloom
  , difficulty := fromByteArrayBigEndian difficulty
  , number := fromByteArrayBigEndian number
  , gasLimit := fromByteArrayBigEndian gasLimit
  , gasUsed := fromByteArrayBigEndian gasUsed
  , timestamp := fromByteArrayBigEndian timestamp
  , extraData := extraData
  , nonce := .ofNat <| fromByteArrayBigEndian nonce
  , prevRandao := .ofNat <| fromByteArrayBigEndian mixHash
  , baseFeePerGas := fromByteArrayBigEndian baseFeePerGas
  , parentBeaconBlockRoot := parentBeaconBlockRoot
  , withdrawalsRoot := withdrawalsRoot
  , blobGasUsed := .ofNat <| fromByteArrayBigEndian blobGasUsed
  , excessBlobGas := .ofNat <| fromByteArrayBigEndian excessBlobGas
  , requestsHash := requestsHash
  }

def deserializeBlock
  (rlp : ByteArray)
  : Except EVM.Exception (UInt256 × BlockHeader × Transactions × Withdrawals)
:= do
  let (hash, header, transactionTrieRoot, ts, withdrawalTrieRoot, ws) ←
    Option.toExceptWith (.BlockException .RLP_STRUCTURES_ENCODING) do
      let .inr [headerRLP, transactionsRLP, _, withdrawalsRLP] ← oneStepRLP rlp | none
      let hash : UInt256 := .ofNat <| fromByteArrayBigEndian <| EvmYul.SpongeHash.Keccak256.keccak256 headerRLP
      let header ← parseExactRLP headerRLP
      let (.inr transactions) ← oneStepRLP transactionsRLP | none
      let getTrieSnd (t : ByteArray) : Option ByteArray := do
        match ← oneStepRLP t with
          | .inl typePlusPayload => typePlusPayload
          | .inr _ => t
      let transactionTrieRoot ←
        Transaction.computeTrieRoot (← transactions.toArray.mapM getTrieSnd)
      let ts ← transactions.mapM parseExactRLP
      let (.inr withdrawals) ← oneStepRLP withdrawalsRLP | none
      let withdrawalTrieRoot ← Withdrawal.computeTrieRoot withdrawals.toArray
      let ws ← withdrawals.mapM parseExactRLP
      pure (hash, header, transactionTrieRoot, ts, withdrawalTrieRoot, ws)
  let header ← parseHeader header
  let transactions ← parseTransactions (.𝕃 ts)
  let withdrawals ← parseWithdrawals (.𝕃 ws)
  pure (hash, header, ⟨transactionTrieRoot, Array.mk transactions⟩, ⟨withdrawalTrieRoot, Array.mk withdrawals⟩)
 where
  parseWithdrawal : 𝕋 → Except EVM.Exception Withdrawal
    | .𝕃 [.𝔹 globalIndex, .𝔹 validatorIndex, .𝔹 recipient, .𝔹 amount] => do
      pure <|
        .mk
          (← validateUInt64 globalIndex (.BlockException .RLP_INVALID_FIELD_OVERFLOW_64))
          (← validateUInt64 validatorIndex (.BlockException .RLP_INVALID_FIELD_OVERFLOW_64))
          (← validateAccountAddress recipient (.BlockException .RLP_INVALID_ADDRESS))
          (← validateUInt64 amount (.BlockException .RLP_INVALID_FIELD_OVERFLOW_64))
    | _ =>
      dbg_trace "RLP error: parseWithdrawal"
      throw <| .BlockException .RLP_STRUCTURES_ENCODING
  parseWithdrawals : 𝕋 → Except EVM.Exception (List Withdrawal)
    | .𝕃 withdrawals => withdrawals.mapM parseWithdrawal
    | .𝔹 ⟨#[]⟩ => pure []
    | _ =>
      dbg_trace "RLP error: parseWithdrawals"
      throw <| .BlockException .RLP_STRUCTURES_ENCODING
  parseTransactions : 𝕋 → Except EVM.Exception (List Transaction)
    | .𝕃 transactions => transactions.mapM parseTransaction
    | .𝔹 ⟨#[]⟩ => pure []
    | _ =>
      dbg_trace "RLP error: parseTransactions"
      throw <| .BlockException .RLP_STRUCTURES_ENCODING
  parseHeader : 𝕋 → Except EVM.Exception BlockHeader
    | .𝕃
      [ .𝔹 parentHash
      , .𝔹 uncleHash
      , .𝔹 coinbase
      , .𝔹 stateRoot
      , .𝔹 transactionsTrie
      , .𝔹 receiptTrie
      , .𝔹 bloom
      , .𝔹 difficulty
      , .𝔹 number
      , .𝔹 gasLimit
      , .𝔹 gasUsed
      , .𝔹 timestamp
      , .𝔹 extraData
      , .𝔹 mixHash
      , .𝔹 nonce
      , .𝔹 baseFeePerGas
      , .𝔹 withdrawalsRoot
      , .𝔹 blobGasUsed
      , .𝔹 excessBlobGas
      , .𝔹 parentBeaconBlockRoot
      ] => pure <|
        mkBlockHeader
          parentHash uncleHash coinbase stateRoot transactionsTrie receiptTrie bloom
          difficulty number gasLimit gasUsed timestamp extraData mixHash nonce
          baseFeePerGas withdrawalsRoot blobGasUsed excessBlobGas parentBeaconBlockRoot
          none
    | .𝕃
      [ .𝔹 parentHash
      , .𝔹 uncleHash
      , .𝔹 coinbase
      , .𝔹 stateRoot
      , .𝔹 transactionsTrie
      , .𝔹 receiptTrie
      , .𝔹 bloom
      , .𝔹 difficulty
      , .𝔹 number
      , .𝔹 gasLimit
      , .𝔹 gasUsed
      , .𝔹 timestamp
      , .𝔹 extraData
      , .𝔹 mixHash
      , .𝔹 nonce
      , .𝔹 baseFeePerGas
      , .𝔹 withdrawalsRoot
      , .𝔹 blobGasUsed
      , .𝔹 excessBlobGas
      , .𝔹 parentBeaconBlockRoot
      , .𝔹 requestsHash
      ] => pure <|
        mkBlockHeader
          parentHash uncleHash coinbase stateRoot transactionsTrie receiptTrie bloom
          difficulty number gasLimit gasUsed timestamp extraData mixHash nonce
          baseFeePerGas withdrawalsRoot blobGasUsed excessBlobGas parentBeaconBlockRoot
          (some requestsHash)
    | _ =>
      dbg_trace "Block header has wrong RLP structure"
      throw <| .BlockException .RLP_STRUCTURES_ENCODING

end EvmYul
