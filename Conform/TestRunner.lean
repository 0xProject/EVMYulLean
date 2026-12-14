import EvmYul.EVM.State
import EvmYul.EVM.Semantics
import EvmYul.EVM.Gas
import Conform.MultiFork
import EvmYul.Wheels

import EvmYul.State.TransactionOps
import EvmYul.State.Withdrawal
import EvmYul.State.TrieRoot
import EvmYul.State.BlockRLP

import EvmYul.Maps.AccountMap
import EvmYul.SpongeHash.Keccak256

import EvmYul.Pretty

import Conform.Exception
import Conform.Model
import Conform.TestParser

namespace EvmYul

namespace Conform

private def conformChainId : Nat := 1

def VerySlowTests : Array String := #[]

def GlobalBlacklist : Array String := VerySlowTests

abbrev TestId : Type := System.FilePath × String

def PersistentAccountMap.toAccountMap (self : PersistentAccountMap .EVM) : AccountMap .EVM :=
  self.foldl addAccount default
  where addAccount s addr acc :=
    let account : Account .EVM :=
      {
        tstorage := ∅
        nonce    := acc.nonce
        balance  := acc.balance
        code     := acc.code
        storage  := acc.storage.toEvmYulStorage
      }
    s.insert addr account

def PersistentAccountMap.toEVMState (self : PersistentAccountMap .EVM) : EVM.State :=
  self.foldl addAccount default
  where addAccount s addr acc :=
    let account : Account .EVM :=
      {
        tstorage := ∅
        nonce    := acc.nonce
        balance  := acc.balance
        code     := acc.code
        storage  := acc.storage.toEvmYulStorage
      }
    { s with toState := s.setAccount addr account }

def Pre.toEVMState : Pre → EVM.State := PersistentAccountMap.toEVMState

def TestMap.toTests (self : TestMap) : List (String × TestEntry) := self.toList

def Post.toEVMState : Post → EVM.State := PersistentAccountMap.toEVMState

local instance : Inhabited EVM.Transformer where
  default := λ _ ↦ default

private def compareWithEVMdefaults (s₁ s₂ : EvmYul.Storage) : Bool :=
  withDefault s₁ == withDefault s₂
  where
    withDefault (s : EvmYul.Storage) : EvmYul.Storage := if s.contains ⟨0⟩ then s else s.insert ⟨0⟩ ⟨0⟩

/--
TODO - This should be a generic map complement, but we are not trying to write a library here.

Now that this is not a `Finmap`, this is probably defined somewhere in the API, fix later.
-/
def storageComplement (m₁ m₂ : PersistentAccountMap .EVM) : PersistentAccountMap .EVM := Id.run do
  let mut result : PersistentAccountMap .EVM := m₁
  for ⟨k₂, v₂⟩ in m₂.toList do
    match m₁.get? k₂ with
    | .none => continue
    | .some v₁ => if v₁ == v₂ then result := result.erase k₂ else continue
  return result

/--
Difference between `m₁` and `m₂`.
Effectively `m₁ / m₂ × m₂ / m₁`.

- if the `Δ = (∅, ∅)`, then `m₁ = m₂`
- used for reporting delta between expected post state and the actual state post execution

Now that this is not a `Finmap`, this is probably defined somewhere in the API, fix later.
-/
def storageΔ (m₁ m₂ : PersistentAccountMap .EVM) : PersistentAccountMap .EVM × PersistentAccountMap .EVM :=
  (storageComplement m₁ m₂, storageComplement m₂ m₁)

section

/--
This section exists for debugging / testing mostly. It's somewhat ad-hoc.
-/

private def almostBEqButNotQuiteEvmYulState (s₁ s₂ : PersistentAccountMap .EVM) : Except String Bool := do
  if s₁ == s₂ then .ok true else throw "state mismatch"

/--
NB it is ever so slightly more convenient to be in `Except String Bool` here rather than `Option String`.

This is morally `s₁ == s₂` except we get a convenient way to both tune what is being compared
as well as report fine grained errors.
-/
private def almostBEqButNotQuite (s₁ s₂ : PersistentAccountMap .EVM) : Except String Bool := do
  discard <| almostBEqButNotQuiteEvmYulState s₁ s₂
  pure true -- Yes, we never return false, because we throw along the way. Yes, this is `Option`.

end

def executeTransaction
  (transaction : Transaction)
  (sender : AccountAddress)
  (s : EVM.State)
  (header : BlockHeader)
  (fork : EVM.Fork := .Cancun)
  : Except EVM.Exception EVM.State
:= do
  let _fuel : Nat := transaction.base.gasLimit.toNat + 5

  let (ypState, substate, statusCode, totalGasUsed) ←
    EVM.Υ _fuel
      s.accountMap
      header.baseFeePerGas
      header
      s.genesisBlockHeader
      s.blocks
      transaction
      sender
      (chainId := UInt256.ofNat conformChainId)
      (fork := fork)

  let result : EVM.State :=
    { s with
      accountMap := ypState
      totalGasUsedInBlock := s.totalGasUsedInBlock + totalGasUsed.toNat
      transactionReceipts :=
        s.transactionReceipts.push
          ⟨ transaction.type
          , statusCode
          , s.totalGasUsedInBlock + totalGasUsed.toNat
          , bloomFilter substate.joinLogs
          , substate.logSeries
          ⟩
      substate
    }
  pure result

/-
  `baseFeePerGas`, `gasLimit` and `excessBlobGas` are used in transaction
  validation, so have to validated before.
-/
def validateHeaderBeforeTransactions
  (blocks : ProcessedBlocks)
  (header : BlockHeader)
  : Except EVM.Exception ProcessedBlock
:= do
  if header.parentHash = ⟨0⟩ then
    throw <| .BlockException .UNKNOWN_PARENT_ZERO

  let (some parent : Option ProcessedBlock) :=
    -- Usually the parent is the last processed block
    blocks.findRev? λ b ↦ b.hash = header.parentHash
    | throw <| .BlockException .UNKNOWN_PARENT

  let P_Hₗ := parent.blockHeader.gasLimit

  let ρ := 2; let τ := P_Hₗ / ρ; let ε := 8
  let νStar :=
    if parent.blockHeader.gasUsed < τ then
      (parent.blockHeader.baseFeePerGas * (τ - parent.blockHeader.gasUsed)) / τ
    else
      (parent.blockHeader.baseFeePerGas * (parent.blockHeader.gasUsed - τ)) / τ
  let ν :=
    if parent.blockHeader.gasUsed < τ then νStar / ε else max (νStar / ε) 1
  let expectedBaseFeePerGas :=
    if parent.blockHeader.gasUsed = τ then parent.blockHeader.baseFeePerGas else
    if parent.blockHeader.gasUsed < τ then parent.blockHeader.baseFeePerGas - ν else
      parent.blockHeader.baseFeePerGas + ν
  if
    header.gasLimit < 5000
      ∨ header.gasLimit ≥ P_Hₗ + P_Hₗ / 1024
      ∨ header.gasLimit ≤ P_Hₗ - P_Hₗ / 1024
  then
    throw <| .BlockException .INVALID_GASLIMIT
  if header.gasUsed > header.gasLimit then
    throw <| .BlockException .GAS_USED_OVERFLOW
  if header.baseFeePerGas ≠ expectedBaseFeePerGas then
    throw <| .BlockException .INVALID_BASEFEE_PER_GAS
  if calcExcessBlobGas parent.blockHeader != header.excessBlobGas then
    throw <| .BlockException .INCORRECT_EXCESS_BLOB_GAS
  pure parent

def validateTransaction
  (σ : AccountMap .EVM)
  (chainId : Nat)
  (header : BlockHeader)
  (totalGasUsedInBlock : Nat)
  (T : Transaction)
  (fork : EVM.Fork := .Cancun)
  (blobGasUsedInBlock : Nat := 0)
  : Except EVM.Exception AccountAddress
:= do
  match T with
  | .setCode st =>
    if !fork.hasEIP7702 then
      throw <| .TransactionException .TYPE_4_TX_PRE_FORK
    if T.base.recipient = none then
      throw <| .TransactionException .TYPE_4_TX_CONTRACT_CREATION
    if st.authorizationList.isEmpty then
      throw <| .TransactionException .TYPE_4_EMPTY_AUTHORIZATION_LIST
    if st.authorizationList.any (fun a => !a.hasValidFormat) then
      throw <| .TransactionException .TYPE_4_INVALID_AUTHORIZATION_FORMAT
  | _ => pure ()

  let H_f := header.baseFeePerGas
  if T.base.gasLimit.toNat + totalGasUsedInBlock > header.gasLimit then
    throw <| .TransactionException .GAS_ALLOWANCE_EXCEEDED
  if T.base.nonce.toNat ≥ 2^64-1 then
    throw <| .TransactionException .NONCE_IS_MAX

  let maxFeePerGas :=
    /-
      The test `lowGasPriceOldTypes_d0g0v0_Cancun` expects an
      `INSUFFICIENT_MAX_FEE_PER_GAS`, but its transaction doesn't have a
      `maxFeePerGas` field. We use `gasPrice` instead.
      See the 7th test for intrinsic validity, Yellow Paper, Chapter 7
    -/
    match T with
      | .dynamic t | .blob t | .setCode t => t.maxFeePerGas
      | .legacy t | .access t => t.gasPrice
  if H_f > maxFeePerGas.toNat then
    throw <| .TransactionException .INSUFFICIENT_MAX_FEE_PER_GAS

  let g₀ : Nat := EVM.intrinsicGas T fork
  if T.base.gasLimit.toNat < g₀ then
    throw <| .TransactionException .INTRINSIC_GAS_TOO_LOW
  match T with
    | .dynamic t =>
      if t.maxPriorityFeePerGas > t.maxFeePerGas then
        throw <| .TransactionException .PRIORITY_GREATER_THAN_MAX_FEE_PER_GAS
    | .setCode st =>
      if st.maxPriorityFeePerGas > st.maxFeePerGas then
        throw <| .TransactionException .PRIORITY_GREATER_THAN_MAX_FEE_PER_GAS
    | .blob bt => do
      if T.base.recipient = none then
        throw <| .TransactionException .TYPE_3_TX_CONTRACT_CREATION
      if bt.maxPriorityFeePerGas > bt.maxFeePerGas then
        throw <| .TransactionException .PRIORITY_GREATER_THAN_MAX_FEE_PER_GAS
      if bt.maxFeePerBlobGas.toNat < header.getBlobGasprice then
        .error (.TransactionException .INSUFFICIENT_MAX_FEE_PER_BLOB_GAS)
      let maxBlobGas := maxBlobGasPerBlock fork.hasEIP7702
      let txBlobGas := bt.blobVersionedHashes.length * GAS_PER_BLOB
      if txBlobGas > maxBlobGas then
        throw <| .TransactionException .TYPE_3_TX_BLOB_COUNT_EXCEEDED
      if blobGasUsedInBlock + txBlobGas > maxBlobGas then
        throw <| .TransactionException .TYPE_3_TX_MAX_BLOB_GAS_ALLOWANCE_EXCEEDED
      if bt.blobVersionedHashes.length = 0 then
        throw <| .TransactionException .TYPE_3_TX_ZERO_BLOBS
      if bt.blobVersionedHashes.any (λ h ↦ h[0]? != .some VERSIONED_HASH_VERSION_KZG) then
        throw <| .TransactionException .TYPE_3_TX_INVALID_BLOB_VERSIONED_HASH
    | _ => pure ()

  match T.base.recipient with
    | none => do
      let MAX_CODE_SIZE := 24576
      let MAX_INITCODE_SIZE := 2 * MAX_CODE_SIZE
      if T.base.data.size > MAX_INITCODE_SIZE then
        throw <| .TransactionException .INITCODE_SIZE_EXCEEDED
    | some _ => pure ()

  let some T_RLP := RLP (← (L_X T)) | throw <| .TransactionException .IllFormedRLP

  let r : Nat := fromByteArrayBigEndian T.base.r
  let s : Nat := fromByteArrayBigEndian T.base.s
  if 0 ≥ r ∨ r ≥ secp256k1n then throw <| .TransactionException .INVALID_SIGNATURE_VRS
  if 0 ≥ s ∨ s > secp256k1n / 2 then throw <| .TransactionException .INVALID_SIGNATURE_VRS
  let v : Nat := -- (324)
    match T with
      | .legacy t =>
        let w := t.w.toNat
        if w ∈ [27, 28] then
          w - 27
        else
          if w = 35 + chainId * 2 ∨ w = 36 + chainId * 2 then
            (w - 35) % 2
          else
            w
      | .access t | .dynamic t | .blob t | .setCode t => t.yParity.toNat
  if v ∉ [0, 1] then throw <| .TransactionException .INVALID_SIGNATURE_VRS

  let h_T := -- (318)
    match T with
      | .legacy _ => EvmYul.SpongeHash.Keccak256.keccak256 T_RLP
      | _ => EvmYul.SpongeHash.Keccak256.keccak256 <| ByteArray.mk #[T.type] ++ T_RLP

  let (S_T : AccountAddress) ← -- (323)
    match ECDSARECOVER h_T (ByteArray.mk #[.ofNat v]) T.base.r T.base.s with
      | .ok s =>
        pure <| Fin.ofNat _ <| fromByteArrayBigEndian <|
          (EvmYul.SpongeHash.Keccak256.keccak256 s).extract 12 32 /- 160 bits = 20 bytes -/
      | .error s => throw <| .SenderRecoverError s

  -- "Also, with a slight abuse of notation ... "
  let (senderCode, senderNonce, senderBalance) :=
    match σ.get? S_T with
      | some sender => (sender.code, sender.nonce, sender.balance)
      | none => (.empty, ⟨0⟩, ⟨0⟩)

  if !senderCode.isEmpty && !(fork.hasEIP7702 && isDelegationDesignationCode senderCode) then
    throw <| .TransactionException .SENDER_NOT_EOA
  if T.base.nonce < senderNonce then
    throw <| .TransactionException .NONCE_MISMATCH_TOO_LOW
  if T.base.nonce > senderNonce then
    throw <| .TransactionException .NONCE_MISMATCH_TOO_HIGH
  let v₀ : Nat ← do
    match T with
      | .legacy t | .access t =>
        if t.gasLimit.toNat * t.gasPrice.toNat > 2^256 then
          throw <| .TransactionException .GASLIMIT_PRICE_PRODUCT_OVERFLOW
        pure <| t.gasLimit.toNat * t.gasPrice.toNat + t.value.toNat
      | .dynamic t | .setCode t =>
        pure <| t.gasLimit.toNat * t.maxFeePerGas.toNat + t.value.toNat
      | .blob t =>
        pure <|
          t.gasLimit.toNat * t.maxFeePerGas.toNat
          + t.value.toNat
          + getTotalBlobGas T * t.maxFeePerBlobGas.toNat
  if v₀ > senderBalance.toNat then
    throw <| .TransactionException .INSUFFICIENT_ACCOUNT_FUNDS

  pure S_T

 where
  L_X (T : Transaction) : Except EVM.Exception 𝕋 := -- (317)
    let accessEntryRLP : AccountAddress × Array UInt256 → 𝕋
      | ⟨a, s⟩ => .𝕃 [.𝔹 a.toByteArray, .𝕃 (s.map (.𝔹 ∘ UInt256.toByteArray)).toList]
    let accessEntriesRLP (aEs : List (AccountAddress × Array UInt256)) : 𝕋 :=
      .𝕃 (aEs.map accessEntryRLP)
    let authorizationTupleRLP (a : AuthorizationTuple) : 𝕋 :=
      .𝕃
        [ .𝔹 (BE a.chainId.toNat)
        , .𝔹 a.address.toByteArray
        , .𝔹 (BE a.nonce.toNat)
        , .𝔹 (BE a.yParity.toNat)
        , .𝔹 (BE (fromByteArrayBigEndian a.r))
        , .𝔹 (BE (fromByteArrayBigEndian a.s))
        ]
    let authorizationListRLP (aLs : List AuthorizationTuple) : 𝕋 :=
      .𝕃 (aLs.map authorizationTupleRLP)
    match T with
      | /- 0 -/ .legacy t =>
        if t.w.toNat ∈ [27, 28] then
          .ok ∘ .𝕃 ∘ List.map .𝔹 <|
            [ BE t.nonce.toNat -- Tₙ
            , BE t.gasPrice.toNat -- Tₚ
            , BE t.gasLimit.toNat -- T_g
            , -- If Tₜ is ∅ it becomes the RLP empty byte sequence and thus the member of 𝔹₀
              t.recipient.option .empty AccountAddress.toByteArray -- Tₜ
            , BE t.value.toNat -- Tᵥ
            , t.data
            ]
        else
          if t.w = .ofNat (35 + chainId * 2) ∨ t.w = .ofNat (36 + chainId * 2) then
            .ok ∘ .𝕃 ∘ List.map .𝔹 <|
              [ BE t.nonce.toNat -- Tₙ
              , BE t.gasPrice.toNat -- Tₚ
              , BE t.gasLimit.toNat -- T_g
              , -- If Tₜ is ∅ it becomes the RLP empty byte sequence and thus the member of 𝔹₀
                t.recipient.option .empty AccountAddress.toByteArray -- Tₜ
              , BE t.value.toNat -- Tᵥ
              , t.data -- p
              , BE chainId
              , .empty
              , .empty
              ]
          else
            dbg_trace "IllFormedRLP legacy transacion: Tw = {t.w}; chainId = {chainId}"
            throw <| .TransactionException .IllFormedRLP

      | /- 1 -/ .access t =>
        .ok ∘ .𝕃 <|
          [ .𝔹 (BE t.chainId.toNat) -- T_c
          , .𝔹 (BE t.nonce.toNat) -- Tₙ
          , .𝔹 (BE t.gasPrice.toNat) -- Tₚ
          , .𝔹 (BE t.gasLimit.toNat) -- T_g
          , -- If Tₜ is ∅ it becomes the RLP empty byte sequence and thus the member of 𝔹₀
            .𝔹 (t.recipient.option .empty AccountAddress.toByteArray) -- Tₜ
          , .𝔹 (BE t.value.toNat) -- T_v
          , .𝔹 t.data  -- p
          , accessEntriesRLP t.accessList -- T_A
          ]
      | /- 2 -/ .dynamic t =>
        .ok ∘ .𝕃 <|
          [ .𝔹 (BE t.chainId.toNat) -- T_c
          , .𝔹 (BE t.nonce.toNat) -- Tₙ
          , .𝔹 (BE t.maxPriorityFeePerGas.toNat) -- T_f
          , .𝔹 (BE t.maxFeePerGas.toNat) -- Tₘ
          , .𝔹 (BE t.gasLimit.toNat) -- T_g
          , -- If Tₜ is ∅ it becomes the RLP empty byte sequence and thus the member of 𝔹₀
            .𝔹 (t.recipient.option .empty AccountAddress.toByteArray) -- Tₜ
          , .𝔹 (BE t.value.toNat) -- Tᵥ
          , .𝔹 t.data -- p
          , accessEntriesRLP t.accessList -- T_A
          ]
      | /- 3 -/ .blob t =>
        .ok ∘ .𝕃 <|
          [ .𝔹 (BE t.chainId.toNat) -- T_c
          , .𝔹 (BE t.nonce.toNat) -- Tₙ
          , .𝔹 (BE t.maxPriorityFeePerGas.toNat) -- T_f
          , .𝔹 (BE t.maxFeePerGas.toNat) -- Tₘ
          , .𝔹 (BE t.gasLimit.toNat) -- T_g
          , -- If Tₜ is ∅ it becomes the RLP empty byte sequence and thus the member of 𝔹₀
            .𝔹 (t.recipient.option .empty AccountAddress.toByteArray) -- Tₜ
          , .𝔹 (BE t.value.toNat) -- Tᵥ
          , .𝔹 t.data -- p
          , accessEntriesRLP t.accessList -- T_A
          , .𝔹 (BE t.maxFeePerBlobGas.toNat)
          , .𝕃 (t.blobVersionedHashes.map .𝔹)
          ]
      | /- 4 -/ .setCode t =>
        .ok ∘ .𝕃 <|
          [ .𝔹 (BE t.chainId.toNat)
          , .𝔹 (BE t.nonce.toNat)
          , .𝔹 (BE t.maxPriorityFeePerGas.toNat)
          , .𝔹 (BE t.maxFeePerGas.toNat)
          , .𝔹 (BE t.gasLimit.toNat)
          , .𝔹 (t.recipient.option .empty AccountAddress.toByteArray)
          , .𝔹 (BE t.value.toNat)
          , .𝔹 t.data
          , accessEntriesRLP t.accessList
          , authorizationListRLP t.authorizationList
          ]

def validateBlock
  (state : EVM.State)
  (parentHeader : BlockHeader)
  (block : DeserializedBlock)
  (fork : EVM.Fork := .Cancun)
  : Except EVM.Exception Unit
:= do

  let MAX_BLOB_GAS_PER_BLOCK := maxBlobGasPerBlock fork.hasEIP7702
  let blobGasUsed ← block.transactions.array.foldlM (init := 0) λ blobSum t ↦ do
    let blobSum := blobSum + getTotalBlobGas t
    if blobSum > MAX_BLOB_GAS_PER_BLOCK then
      throw <| .TransactionException .TYPE_3_TX_MAX_BLOB_GAS_ALLOWANCE_EXCEEDED
    pure blobSum

  if state.totalGasUsedInBlock ≠ block.blockHeader.gasUsed then
    throw <| .BlockException .INVALID_GAS_USED
  if block.blockHeader.timestamp ≤ parentHeader.timestamp then
    throw <| .BlockException .INVALID_BLOCK_TIMESTAMP_OLDER_THAN_PARENT
  if block.blockHeader.number ≠ parentHeader.number + 1 then
    throw <| .BlockException .INVALID_BLOCK_NUMBER
  if block.blockHeader.extraData.size > 32 then
    throw <| .BlockException .EXTRA_DATA_TOO_BIG
  if block.blockHeader.gasLimit > 0x7fffffffffffffff then
    throw <| .BlockException .GASLIMIT_TOO_BIG
  if block.blockHeader.difficulty != 0 then
    throw <| .BlockException .IMPORT_IMPOSSIBLE_DIFFICULTY_OVER_PARIS
  -- KEC (RLP []) = 0x1dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d49347
  if
    0x1dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d49347
      != block.blockHeader.ommersHash.toNat
  then
    throw <| .BlockException .IMPORT_IMPOSSIBLE_UNCLES_OVER_PARIS

  if blobGasUsed != block.blockHeader.blobGasUsed.toNat then
      throw <| .BlockException .INCORRECT_BLOB_GAS_USED

  if blobGasUsed > MAX_BLOB_GAS_PER_BLOCK then
    throw <| .BlockException .BLOB_GAS_USED_ABOVE_LIMIT

  if block.withdrawals.trieRoot ≠ block.blockHeader.withdrawalsRoot then
    throw <| .BlockException .INVALID_WITHDRAWALS_ROOT

  let computedStateHash : UInt256 :=
    stateTrieRoot state.accountMap.toPersistentAccountMap
    |>.option 0 fromByteArrayBigEndian
    |> .ofNat
  if block.blockHeader.stateRoot ≠ computedStateHash then
    throw <| .BlockException .INVALID_STATE_ROOT

  let expectedBloom := block.blockHeader.logsBloom
  let actualBloom := bloomFilter state.substate.joinLogs
  if expectedBloom ≠ actualBloom then
    throw <| .BlockException .INVALID_LOG_BLOOM
  if block.transactions.trieRoot ≠ block.blockHeader.transRoot then
    throw <| .BlockException .INVALID_TRANSACTIONS_ROOT

  let receiptsRoot :=
    TransactionReceipt.computeTrieRoot <|
      state.transactionReceipts.map TransactionReceipt.toTrieValue
  if receiptsRoot ≠ some block.blockHeader.receiptRoot then
    throw <| .BlockException .INVALID_RECEIPTS_ROOT

  pure ()

def deserializeRawBlock (rawBlock : RawBlock)
  : Except EVM.Exception DeserializedBlock
:= do
  let (blockHash, blockHeader, transactions, withdrawals) ← deserializeBlock rawBlock.rlp
  pure <| .mk blockHash blockHeader transactions withdrawals rawBlock.exception

def runSystemCall
  (s : EVM.State)
  (target : AccountAddress)
  (input : ByteArray)
  (header : BlockHeader)
  (fork : EVM.Fork)
  : EVM.State
:=
  let SYSTEM_ADDRESS : AccountAddress :=
    0xfffffffffffffffffffffffffffffffffffffffe
  match s.accountMap.get? target with
  | none => s
  | some acc =>
    if acc.code.isEmpty then s
    else
      let systemCallGas : Nat := 30000000
      let fuel : Nat := systemCallGas + 5
      let callResult :=
        EVM.Θ fuel
          []
          .empty
          s.genesisBlockHeader
          s.blocks
          s.accountMap
          s.accountMap
          default
          SYSTEM_ADDRESS
          SYSTEM_ADDRESS
          target
          (.Code acc.code)
          (UInt256.ofNat systemCallGas)
          ⟨0⟩
          ⟨0⟩
          ⟨0⟩
          input
          0
          header
          true
          (chainId := UInt256.ofNat conformChainId)
          (fork := fork)
      match callResult with
      | .ok (_, σ, _, _, true, _) =>
        let σ' : AccountMap .EVM :=
          σ.foldl (fun state addr acc => state.insert addr { acc with tstorage := .empty }) ∅
        { s with accountMap := σ' }
      | _ => s

/--
This assumes that the `transactions` are ordered, as they should be in the test suit.
-/
def processBlocks
  (pre : Pre)
  (blocks : RawBlocks)
  (genesisRLP : ByteArray)
  (fork : EVM.Fork := .Cancun)
  (network : Option String := none)
  : Except EVM.Exception EVM.State
:= do
  let (genesisHash, genesisBlockHeader, _) ← deserializeBlock genesisRLP
  let state₀ :=
    { pre.toEVMState with
        genesisBlockHeader := genesisBlockHeader
        blocks :=
          #[
            ⟨ genesisHash
            , genesisBlockHeader
            , PersistentAccountMap.toAccountMap pre
            ⟩
          ]
    }
  let state ←
    blocks.foldlM (init := state₀)
      λ accState rawBlock ↦ do
        try
          let block ← deserializeRawBlock rawBlock
          let blockFork : EVM.Fork :=
            match network >>= fun net => EVM.Fork.transitionFork? net block.blockHeader.timestamp with
            | some f => f
            | none => fork
          let parent ←
            validateHeaderBeforeTransactions accState.blocks block.blockHeader
          let accState ← processBlock {accState with accountMap := parent.σ} block blockFork
          validateBlock accState parent.blockHeader block blockFork
          if ¬block.exception.isEmpty then
            throw <| .MissedExpectedException block.exception
          pure
            { accState with
                blocks :=
                  accState.blocks.push
                    ⟨block.hash, block.blockHeader, accState.accountMap⟩
            }
        catch e =>
          match e with
            | .MissedExpectedException _  => throw e
            | _ =>
              if rawBlock.exception.contains (repr e).pretty then
                pure accState
              else
                throw e
  pure state
 where
  processBlock
    (s₀ : EVM.State)
    (block : DeserializedBlock)
    (fork : EVM.Fork)
    : Except EVM.Exception EVM.State
  := do
    let BLOCK_HASH_STORAGE_ADDRESS : AccountAddress :=
      AccountAddress.ofNat 0x0000F90827F1C53A10CB7A02335B175320002935
    let BEACON_ROOTS_ADDRESS : AccountAddress :=
      AccountAddress.ofNat 0x000F3df6D732807Ef1319fB7B8bB8522d0Beac02
    let s :=
      if fork.hasEIP7702 then
        runSystemCall s₀ BLOCK_HASH_STORAGE_ADDRESS block.blockHeader.parentHash.toByteArray block.blockHeader fork
      else
        s₀
    let s :=
      runSystemCall s BEACON_ROOTS_ADDRESS block.blockHeader.parentBeaconBlockRoot block.blockHeader fork

    -- Transactions execution
    let (s, _) ←
      block.transactions.array.foldlM
        (λ (s', blobGasUsedInBlock) trans ↦ do
          let S_T ←
            validateTransaction
              s'.accountMap
              conformChainId
              block.blockHeader
              s'.totalGasUsedInBlock
              trans
              fork
              blobGasUsedInBlock
          let s'' ← executeTransaction trans S_T s' block.blockHeader fork
          pure (s'', blobGasUsedInBlock + getTotalBlobGas trans)
        )
        ({s with totalGasUsedInBlock := 0, transactionReceipts := .empty}, 0)

    -- Withdrawals execution
    let σ := applyWithdrawals s.accountMap block.withdrawals.array

    pure { s with accountMap := σ }

/--
- `.none` on success
- `.some endState` on failure

NB we can throw away the final state if it coincided with the expected one, hence `.none`.
-/
def preImpliesPost (entry : TestEntry) (fork : EVM.Fork := .Cancun)
  : Except EVM.Exception (Option (PersistentAccountMap .EVM))
:= do
    let resultState ← processBlocks entry.pre entry.blocks entry.genesisRLP fork (some entry.network)
    let lastAccountMap :=
      resultState.blocks.findRev? (·.hash == entry.lastblockhash)
      |>.option resultState.accountMap ProcessedBlock.σ
    let result : PersistentAccountMap .EVM :=
      lastAccountMap.foldl
        (λ r addr ⟨⟨nonce, balance, storage, code⟩, _, _⟩ ↦ r.insert addr ⟨nonce, balance, storage, code⟩) default
    let persistentAccountMap := resultState.accountMap.toPersistentAccountMap
    match entry.postState with
      | .Map post =>
        match almostBEqButNotQuite post result with
          | .error e =>
            dbg_trace e
            pure (.some persistentAccountMap) -- Feel free to inspect this error from `almostBEqButNotQuite`.
          | .ok _ => pure .none
      | .Hash h =>
        if stateTrieRoot persistentAccountMap ≠ h then
          dbg_trace "state hash mismatch"
          pure (.some persistentAccountMap)
        else
          pure .none

instance (priority := high) : Repr (PersistentAccountMap .EVM) := ⟨λ m _ ↦
  Id.run do
    let mut result := ""
    for (k, v) in m do
      result := result ++ s!"\nAccount[...{(EvmYul.toHex k.toByteArray) /-|>.takeRight 5-/}]\n"
      result := result ++ s!"balance: {v.balance}\nnonce: {v.nonce}\nstorage: \n"
      for (sk, sv) in v.storage do
        result := result ++ s!"{sk} → {sv}\n"
    return result⟩
 
def processTest (entry : TestEntry) (isTimed : Option (Nat × TestId) := .none) (verbose := true) (fork : EVM.Fork := .Cancun) : IO TestResult := do
  let tα ← if isTimed.isSome then IO.monoMsNow else pure 0
  let result := preImpliesPost entry fork
  let tω ← if isTimed.isSome then IO.monoMsNow else pure 0
  if let .some (thread, filepath, testname) := isTimed then
    IO.eprint s!"#{if thread / 10 == 1 then "" else " "}{thread} "
    IO.eprint s!"{testname} FROM {System.FilePath.mk (filepath.components.drop 3 |>.intersperse "/" |>.foldl (·++·) "")} "
    IO.eprintln s!"took: {(tω - tα).toFloat / 1000.0}s"
  pure <|
    match result with
    | .error err => .mkFailed s!"{repr err}"
    | .ok result => errorF <$> result
  where discardError : PersistentAccountMap .EVM → String := λ _ ↦ "ERROR."
        verboseError : PersistentAccountMap .EVM → String := λ σ ↦
          match entry.postState with
            | .Map post =>
              let (postSubActual, actualSubPost) := storageΔ post σ
              s!"\npost / actual: {repr postSubActual} \nactual / post: {repr actualSubPost}"
            | .Hash h =>
              s!"\npost: {EvmYul.toHex h} \nactual: {EvmYul.toHex <$> stateTrieRoot σ}"
        errorF := if verbose then verboseError else discardError

def processTests (tests : Array TestId) (isTimed : Option Nat := .none) :
                 IO (Array TestId × Array (TestId × TestResult)) := do
  let mut discarded : Array TestId := .empty
  let mut results : Array (TestId × TestResult) := .empty
  let mut lastFile : Option (System.FilePath × Lean.Json) := .none
  for testId@(path, testName) in tests do
    let file ←
      match lastFile with
      | .some (p, json) =>
        if p == path then
          pure json
        else
          let json ← Lean.Json.fromFile path
          lastFile := .some (path, json)
          pure json
      | .none =>
        let json ← Lean.Json.fromFile path
        lastFile := .some (path, json)
        pure json
    let test := Except.mapError Conform.Exception.CannotParse <| file.getObjValAs? TestEntry testName
    match test with
    | .error _ => IO.eprintln s!"Cannot parse: {testId}"
                  discarded := discarded.push testId
    | .ok test =>
      match EVM.Fork.ofNetworkString test.network with
      | none => pure ()
      | some fork =>
        results := results.push
          (testId, ←processTest test (isTimed <&> (·, testId)) (fork := fork))
  return (discarded, results)

end Conform

end EvmYul
