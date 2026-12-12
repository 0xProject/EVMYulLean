import EvmYul.State.BlockHeader
import EvmYul.State.Transaction
import EvmYul.State.Withdrawal
import EvmYul.SpongeHash.Keccak256

namespace EvmYul

structure Transactions where
  trieRoot : ByteArray
  array : Array Transaction
deriving BEq, Inhabited, Repr

structure Withdrawals where
  trieRoot : ByteArray
  array : Array Withdrawal
deriving BEq, Inhabited, Repr

structure RawBlock where
  rlp          : ByteArray
  exception    : List String
deriving BEq, Inhabited, Repr

abbrev RawBlocks := Array RawBlock

structure DeserializedBlock where
  hash         : UInt256
  blockHeader  : BlockHeader
  transactions : Transactions
  withdrawals  : Withdrawals
  exception    : List String
deriving BEq, Inhabited, Repr

abbrev DeserializedBlocks := Array DeserializedBlock

structure ProcessedBlock where
  hash        : UInt256
  blockHeader : BlockHeader
  σ           : AccountMap .EVM
deriving Inhabited

abbrev ProcessedBlocks := Array ProcessedBlock

def validateUInt256
  (b : ByteArray)
  (e : EVM.Exception)
  : Except EVM.Exception UInt256
:= do
  let b := fromByteArrayBigEndian b
  if b ≥ UInt256.size then throw e
  pure (.ofNat b)

def validateUInt64
  (b : ByteArray)
  (e : EVM.Exception)
  : Except EVM.Exception UInt64
:= do
  let b := fromByteArrayBigEndian b
  if b ≥ UInt64.size then throw e
  pure (.ofNat b)

def validateAccountAddress
  (a : ByteArray)
  (e : EVM.Exception)
  : Except EVM.Exception AccountAddress
:= do
  if a.size ≠ 20 then throw e
  pure (.ofNat (fromByteArrayBigEndian a))

def parseExactRLP (rlp : ByteArray) : Option 𝕋 :=
  if lengthRLP rlp == some rlp.size then deserializeRLP rlp else none

def parseRecipient (recipient : ByteArray) : Except EVM.Exception (Option AccountAddress) := do
  if recipient.isEmpty then
    pure none
  else
    pure (some (← validateAccountAddress recipient (.BlockException .RLP_INVALID_ADDRESS)))

private def parseUInt64AsUInt256 (b : ByteArray) : Except EVM.Exception UInt256 := do
  let v ← validateUInt64 b (.BlockException .RLP_INVALID_FIELD_OVERFLOW_64)
  pure (.ofNat v.toNat)

private def hasLeadingZeroByte (b : ByteArray) : Bool :=
  !b.isEmpty && b.get? 0 == some 0

def parseStorageKey : 𝕋 → Except EVM.Exception UInt256
  | .𝔹 key => pure <| .ofNat <| fromByteArrayBigEndian key
  | _ =>
    dbg_trace "RLP error: parseStorageKey"
    throw <| .BlockException .RLP_STRUCTURES_ENCODING

def parseAccessListEntry : 𝕋 → Except EVM.Exception (AccountAddress × Array UInt256)
  | .𝕃 [.𝔹 accountAddress, .𝕃 storageKeys] => do
    let storageKeys ← storageKeys.mapM parseStorageKey
    let accountAddress : AccountAddress := .ofNat <| fromByteArrayBigEndian accountAddress
    pure (accountAddress, Array.mk storageKeys)
  | _ =>
    dbg_trace "RLP error: parseAccessListEntry"
    throw <| .BlockException .RLP_STRUCTURES_ENCODING

def parseBlobVersionHash : 𝕋 → Except EVM.Exception ByteArray
  | .𝔹 hash => pure hash
  | _ =>
    dbg_trace "RLP error: parseBlobVersionHash"
    throw <| .BlockException .RLP_STRUCTURES_ENCODING

def parseAuthorizationTuple : 𝕋 → Except EVM.Exception AuthorizationTuple
  | .𝕃 [.𝔹 chainId, .𝔹 address, .𝔹 nonce, .𝔹 yParity, .𝔹 r, .𝔹 s] => do
    if hasLeadingZeroByte chainId || hasLeadingZeroByte nonce || hasLeadingZeroByte yParity ||
       hasLeadingZeroByte r || hasLeadingZeroByte s then
      throw <| .TransactionException .TYPE_4_INVALID_AUTHORIZATION_FORMAT
    let chainIdVal ←
      validateUInt256 chainId (.TransactionException .TYPE_4_INVALID_AUTHORIZATION_FORMAT)
    let addressVal ←
      validateAccountAddress address (.TransactionException .TYPE_4_INVALID_AUTHORIZATION_FORMAT)
    let nonceVal ←
      validateUInt64 nonce (.TransactionException .TYPE_4_INVALID_AUTHORIZATION_FORMAT)
    let yParityNat := fromByteArrayBigEndian yParity
    if yParityNat ≥ 2 ^ 8 then
      throw <| .TransactionException .TYPE_4_INVALID_AUTHORIZATION_FORMAT
    if r.size > 32 ∨ fromByteArrayBigEndian r ≥ UInt256.size then
      throw <| .TransactionException .TYPE_4_INVALID_AUTHORIZATION_FORMAT
    if s.size > 32 ∨ fromByteArrayBigEndian s ≥ UInt256.size then
      throw <| .TransactionException .TYPE_4_INVALID_AUTHORIZATION_FORMAT
    pure
      { chainId := chainIdVal
      , address := addressVal
      , nonce := .ofNat nonceVal.toNat
      , yParity := .ofNat yParityNat
      , r := r
      , s := s
      }
  | _ =>
    dbg_trace "RLP error: parseAuthorizationTuple"
    throw <| .BlockException .RLP_STRUCTURES_ENCODING

def parseTransaction : 𝕋 → Except EVM.Exception Transaction
  | .𝔹 typePlusPayload =>
    if typePlusPayload.isEmpty then
      throw <| .BlockException .RLP_STRUCTURES_ENCODING
    else
      let payload := typePlusPayload.extract 1 typePlusPayload.size
      match typePlusPayload.get? 0, parseExactRLP payload with
      | some 0x01, some
        (.𝕃
          [ .𝔹 chainId
          , .𝔹 nonce
          , .𝔹 gasPrice
          , .𝔹 gasLimit
          , .𝔹 recipient
          , .𝔹 value
          , .𝔹 p
          , .𝕃 accessList
          , .𝔹 y
          , .𝔹 r
          , .𝔹 s
          ]
        ) => do
          let recipient ← parseRecipient recipient
          let accessList ← accessList.mapM parseAccessListEntry
          let base : Transaction.Base :=
            .mk
              (← parseUInt64AsUInt256 nonce)
              (← parseUInt64AsUInt256 gasLimit)
              recipient
              (← validateUInt256 value (.TransactionException .RLP_INVALID_VALUE))
              r
              s
              p
          let withAccessList : Transaction.WithAccessList :=
            .mk
              (.ofNat <| fromByteArrayBigEndian chainId)
              accessList
              (.ofNat <| fromByteArrayBigEndian y)
          let gasPrice := .ofNat <| fromByteArrayBigEndian gasPrice
          pure <| .access <| AccessListTransaction.mk base withAccessList ⟨gasPrice⟩
      | some 0x02, some
        (.𝕃
          [ .𝔹 chainId
          , .𝔹 nonce
          , .𝔹 maxPriorityFeePerGas
          , .𝔹 maxFeePerGas
          , .𝔹 gasLimit
          , .𝔹 recipient
          , .𝔹 value
          , .𝔹 p
          , .𝕃 accessList
          , .𝔹 y
          , .𝔹 r
          , .𝔹 s
          ]
        ) => do
          let recipient ← parseRecipient recipient
          let accessList ← accessList.mapM parseAccessListEntry
          let base : Transaction.Base :=
            .mk
              (← parseUInt64AsUInt256 nonce)
              (← parseUInt64AsUInt256 gasLimit)
              recipient
              (← validateUInt256 value (.TransactionException .RLP_INVALID_VALUE))
              r
              s
              p
          let withAccessList : Transaction.WithAccessList :=
            .mk
              (.ofNat <| fromByteArrayBigEndian chainId)
              accessList
              (.ofNat <| fromByteArrayBigEndian y)
          let maxPriorityFeePerGas := .ofNat <| fromByteArrayBigEndian maxPriorityFeePerGas
          let maxFeePerGas := .ofNat <| fromByteArrayBigEndian maxFeePerGas
          pure <| .dynamic <|
            DynamicFeeTransaction.mk
              base
              withAccessList
              maxFeePerGas maxPriorityFeePerGas
      | some 0x03, some
        (.𝕃
          [ .𝔹 chainId
          , .𝔹 nonce
          , .𝔹 maxPriorityFeePerGas
          , .𝔹 maxFeePerGas
          , .𝔹 gasLimit
          , .𝔹 recipient
          , .𝔹 value
          , .𝔹 p
          , .𝕃 accessList
          , .𝔹 maxFeePerBlobGas
          , .𝕃 blobVersionedHashes
          , .𝔹 y
          , .𝔹 r
          , .𝔹 s
          ]
        ) => do
          let recipient ← parseRecipient recipient
          let accessList ← accessList.mapM parseAccessListEntry
          let base : Transaction.Base :=
            .mk
              (← parseUInt64AsUInt256 nonce)
              (← parseUInt64AsUInt256 gasLimit)
              recipient
              (← validateUInt256 value (.TransactionException .RLP_INVALID_VALUE))
              r
              s
              p
          let withAccessList : Transaction.WithAccessList :=
            .mk
              (.ofNat <| fromByteArrayBigEndian chainId)
              accessList
              (.ofNat <| fromByteArrayBigEndian y)
          let maxPriorityFeePerGas := .ofNat <| fromByteArrayBigEndian maxPriorityFeePerGas
          let maxFeePerGas := .ofNat <| fromByteArrayBigEndian maxFeePerGas
          let maxFeePerBlobGas := .ofNat <| fromByteArrayBigEndian maxFeePerBlobGas
          let blobVersionedHashes ← blobVersionedHashes.mapM parseBlobVersionHash
          let dynamicFeeTransaction : DynamicFeeTransaction :=
            .mk base withAccessList maxFeePerGas maxPriorityFeePerGas
          pure <| .blob <|
            BlobTransaction.mk
              dynamicFeeTransaction
              maxFeePerBlobGas
              blobVersionedHashes
      | some 0x04, some
        (.𝕃
          [ .𝔹 chainId
          , .𝔹 nonce
          , .𝔹 maxPriorityFeePerGas
          , .𝔹 maxFeePerGas
          , .𝔹 gasLimit
          , .𝔹 recipient
          , .𝔹 value
          , .𝔹 p
          , .𝕃 accessList
          , .𝕃 authorizationList
          , .𝔹 y
          , .𝔹 r
          , .𝔹 s
          ]
        ) => do
          let recipient ← parseRecipient recipient
          let accessList ← accessList.mapM parseAccessListEntry
          let authorizationList ← authorizationList.mapM parseAuthorizationTuple
          let base : Transaction.Base :=
            .mk
              (← parseUInt64AsUInt256 nonce)
              (← parseUInt64AsUInt256 gasLimit)
              recipient
              (← validateUInt256 value (.TransactionException .RLP_INVALID_VALUE))
              r
              s
              p
          let withAccessList : Transaction.WithAccessList :=
            .mk
              (.ofNat <| fromByteArrayBigEndian chainId)
              accessList
              (.ofNat <| fromByteArrayBigEndian y)
          let maxPriorityFeePerGas := .ofNat <| fromByteArrayBigEndian maxPriorityFeePerGas
          let maxFeePerGas := .ofNat <| fromByteArrayBigEndian maxFeePerGas
          let dynamicFeeTransaction : DynamicFeeTransaction :=
            .mk base withAccessList maxFeePerGas maxPriorityFeePerGas
          pure <| .setCode <|
            SetCodeTransaction.mk
              dynamicFeeTransaction
              authorizationList
      | _, _ =>
        dbg_trace "RLP error: deserializeRLP could not parse non-legacy transaction"
        throw <| .BlockException .RLP_STRUCTURES_ENCODING
  | .𝕃
    [ .𝔹 nonce
    , .𝔹 gasPrice
    , .𝔹 gasLimit
    , .𝔹 recipient
    , .𝔹 value
    , .𝔹 p
    , .𝔹 w
    , .𝔹 r
    , .𝔹 s
    ] => do
      let recipient ← parseRecipient recipient
      let base : Transaction.Base :=
        Transaction.Base.mk
          (← parseUInt64AsUInt256 nonce)
          (← parseUInt64AsUInt256 gasLimit)
          recipient
          (← validateUInt256 value (.TransactionException .RLP_INVALID_VALUE))
          r
          s
          p
      let gasPrice := .ofNat <| fromByteArrayBigEndian gasPrice
      let w := .ofNat <| fromByteArrayBigEndian w
      pure <| .legacy <| LegacyTransaction.mk base ⟨gasPrice⟩ w
  | _ =>
    dbg_trace "RLP error: parseTransaction"
    throw <| .BlockException .RLP_STRUCTURES_ENCODING

def decodeStandaloneTx (bytes : ByteArray) : Except EVM.Exception Transaction :=
  match bytes.get? 0 with
  | none => throw <| .BlockException .RLP_STRUCTURES_ENCODING
  | some firstByte =>
    if firstByte ≥ 0xc0 then
      match parseExactRLP bytes with
      | some (.𝕃 elems) => parseTransaction (.𝕃 elems)
      | _ => throw <| .BlockException .RLP_STRUCTURES_ENCODING
    else
      parseTransaction (.𝔹 bytes)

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
