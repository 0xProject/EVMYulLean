import Lean.Data.Json

import EvmYul.Wheels
import EvmYul.Operations
import EvmYul.EVM.Semantics
import EvmYul.State.Withdrawal

import Conform.Model
import Conform.Wheels

namespace EvmYul

namespace Conform

namespace Parser

section FromJson

open Lean (FromJson Json)

@[instance_reducible]
private def fromBlobString {α} (f : Blob → Except String α) : FromJson α :=
  {
    fromJson? := λ json ↦ json.getStr? >>= (getBlob? · >>= f)
  }

instance : FromJson UInt256 := fromBlobString UInt256.fromBlob?
instance : FromJson Nat := fromBlobString Nat.fromBlob?

instance : FromJson AccountAddress := fromBlobString AccountAddress.fromBlob?

instance : FromJson Storage where
  fromJson? json := json.getObjVals? UInt256 UInt256

instance : FromJson ByteArray := fromBlobString (ByteArray.ofBlob)

instance : FromJson (PersistentAccountState .EVM) where
  fromJson? json := do
    pure {
      balance := ← json.getObjValAs? UInt256 "balance"
      nonce   := ← json.getObjValAs? UInt256 "nonce"
      code    := ← json.getObjValAs? Code    "code"
      storage := ← json.getObjValAs? Storage "storage"
    }

instance : FromJson Pre where
  fromJson? json := json.getObjVals? AccountAddress (PersistentAccountState .EVM)

instance : FromJson Post where
  fromJson? json := json.getObjVals? AccountAddress PostEntry

instance : FromJson BlockHeader where
  fromJson? json := do
    try
      pure {
        parentHash            := ← json.getObjValAsD! UInt256        "parentHash"
        ommersHash            := ← json.getObjValAsD! UInt256        "uncleHash"
        beneficiary           := ← json.getObjValAsD! AccountAddress "coinbase"
        stateRoot             := ← json.getObjValAsD! UInt256        "stateRoot"
        transRoot             := ← json.getObjValAsD! ByteArray      "transactionsTrie"
        receiptRoot           := ← json.getObjValAsD! ByteArray      "receiptTrie"
        logsBloom             := ← json.getObjValAsD! ByteArray      "bloom"
        difficulty            := ← json.getObjValAsD! Nat              "difficulty"
        number                := ← json.getObjValAsD! Nat              "number"
        gasLimit              := ← json.getObjValAsD! Nat              "gasLimit"
        gasUsed               := ← json.getObjValAsD! Nat              "gasUsed"
        timestamp             := ← json.getObjValAsD! Nat              "timestamp"
        extraData             := ← json.getObjValAsD! ByteArray      "extraData"
        nonce                 := 0 -- [deprecated] 0.
        baseFeePerGas         := ← json.getObjValAsD! Nat              "baseFeePerGas"
        parentBeaconBlockRoot := ← json.getObjValAsD! ByteArray      "parentBeaconBlockRoot"
        prevRandao            := ← json.getObjValAsD! UInt256        "mixHash"
        withdrawalsRoot       := ← json.getObjValAsD! ByteArray      "withdrawalsRoot"
        blobGasUsed           := ← json.getObjValAsD! UInt64         "blobGasUsed"
        excessBlobGas         := ← json.getObjValAsD! UInt64         "excessBlobGas"
        requestsHash          := (json.getObjValAs? ByteArray        "requestsHash").toOption
      }
    catch ε => dbg_trace s!"Cannot parse BlockHeader: {ε}\n json: {json}"
               default

instance : FromJson AccessListEntry where
  fromJson? json := do
    let address     := ← json.getObjValAs? AccountAddress "address"
    let storageKeys := ← json.getObjValAs? (Array UInt256) "storageKeys"
    pure (address, storageKeys)

private def parseHexBytesD (json : Json) (key : String) : Except String ByteArray :=
  match json.getObjVal? key with
  | .error _ => pure .empty
  | .ok val => do
    let str ← val.getStr?
    let blob ← getBlob? str
    let hex := blob.toString
    if hex.length % 2 == 1 then
      ByteArray.ofBlob (← getBlob? ("0x0" ++ hex))
    else
      ByteArray.ofBlob blob

instance : FromJson AuthorizationTuple where
  fromJson? json := do
    let yParity ←
      match json.getObjVal? "yParity" with
      | .ok v => if v.isNull then json.getObjValAsD! UInt256 "v" else FromJson.fromJson? v
      | .error _ => json.getObjValAsD! UInt256 "v"
    pure {
      chainId := ← json.getObjValAsD! UInt256        "chainId"
      address := ← json.getObjValAsD! AccountAddress "address"
      nonce   := ← json.getObjValAsD! UInt256        "nonce"
      yParity := yParity
      r       := ← parseHexBytesD json "r"
      s       := ← parseHexBytesD json "s"
    }

instance : FromJson Withdrawal where
  fromJson? json := do
    pure {
      index          := ← json.getObjValAs? UInt64         "index"
      validatorIndex := ← json.getObjValAs? UInt64         "validatorIndex"
      address        := ← json.getObjValAs? AccountAddress "address"
      amount         := ← json.getObjValAs? UInt64         "amount"
    }

instance : FromJson Transaction where
  fromJson? json := do
    let baseTransaction : Transaction.Base := {
      nonce          := ← json.getObjValAsD! UInt256 "nonce"
      gasLimit       := ← json.getObjValAsD! UInt256 "gasLimit"
      recipient      := ← match json.getObjVal? "to" with
                          | .error _ => .ok .none
                          | .ok ok => do let str ← ok.getStr?
                                         if str.isEmpty then .ok .none else FromJson.fromJson? str
      value          := ← json.getObjValAsD! UInt256   "value"
      r              := ← json.getObjValAsD! ByteArray "r"
      s              := ← json.getObjValAsD! ByteArray "s"
      data           := ← json.getObjValAsD! ByteArray "data"
    }
    let parseYParity : Except String UInt256 :=
      match json.getObjVal? "yParity" with
      | .ok v => if v.isNull then json.getObjValAsD! UInt256 "v" else FromJson.fromJson? v
      | .error _ => json.getObjValAsD! UInt256 "v"
    let authListOpt : Option Json :=
      match json.getObjVal? "authorizationList" with
      | .ok v => if v.isNull then none else some v
      | .error _ => none

    match json.getObjVal? "accessList", authListOpt with
      | .error _, none => do
        return .legacy ⟨baseTransaction, ⟨← json.getObjValAsD! UInt256 "gasPrice"⟩, ← json.getObjValAsD! UInt256 "v"⟩
      | accessListRes, authListOpt => do
        let accessList : List AccessListEntry ←
          match accessListRes with
          | .ok v => FromJson.fromJson? v
          | .error _ => pure []
        let accessListTransaction : Transaction.WithAccessList :=
          {
            chainId    := ← json.getObjValAsD UInt256 "chainId" ⟨1⟩
            accessList := accessList
            yParity    := ← parseYParity
          }
        match authListOpt with
        | some authorizationList =>
          let dynamic : DynamicFeeTransaction :=
            ⟨ baseTransaction
            , accessListTransaction
            , ← json.getObjValAsD! UInt256 "maxFeePerGas"
            , ← json.getObjValAsD! UInt256 "maxPriorityFeePerGas"
            ⟩
          let authorizationList : List AuthorizationTuple ← FromJson.fromJson? authorizationList
          pure <| .setCode ⟨dynamic, authorizationList⟩
        | none =>
          match json.getObjVal? "gasPrice" with
            | .ok gasPrice => do
              return .access ⟨baseTransaction, accessListTransaction, ⟨← FromJson.fromJson? gasPrice⟩⟩
            | .error _ =>
              let dynamic : DynamicFeeTransaction :=
                ⟨ baseTransaction
                , accessListTransaction
                , ← json.getObjValAsD! UInt256 "maxFeePerGas"
                , ← json.getObjValAsD! UInt256 "maxPriorityFeePerGas"
                ⟩
              match json.getObjVal? "maxFeePerBlobGas" with
              | .error _ =>
                pure <| .dynamic dynamic
              | .ok maxFeePerBlobGas =>
                pure <|
                  .blob
                    ⟨ dynamic
                    , ← FromJson.fromJson? maxFeePerBlobGas
                    , ← json.getObjValAsD! (List ByteArray) "blobVersionedHashes"
                    ⟩

/--
- Format₀: `EthereumTests/BlockchainTests/GeneralStateTests/VMTests/vmArithmeticTest/add.json`
- Format₁: `EthereumTests/BlockchainTests/GeneralStateTests/Pyspecs/cancun/eip4844_blobs/invalid_static_excess_blob_gas.json`
-/
private def blockOfJson (json : Json) : Except String RawBlock := do
  -- The exception, if exists, is always in the outermost object regardless of the `<Format>` (see this function's docs).
  let exception ← json.getObjValAsD! (Option String) "expectException"
  let rlp ← json.getObjValAsD! ByteArray "rlp"
  pure {
    rlp
    exception := exception.option [] (·.splitOn "|")
  }
  where
    tryParseBlocknumber (s : String) : Except String Nat :=
      s.toNat?.elim (.error "Cannot parse `blocknumber`.") .ok

instance : FromJson RawBlock := ⟨blockOfJson⟩

instance : FromJson TestEntry where
  fromJson? json := do
    let post : PostState ←
      match json.getObjVal? "postStateHash" with
        | .error _ =>
          .Map <$> json.getObjValAsD! (PersistentAccountMap .EVM) "postState"
        | .ok postStateHash =>
          .Hash <$> FromJson.fromJson? postStateHash
    pure {
      info               := ← json.getObjValAs? Json "info"
      blocks             := ← json.getObjValAs? RawBlocks "blocks"
      genesisRLP         := ← json.getObjValAs? ByteArray "genesisRLP"
      lastblockhash      := ← json.getObjValAs? UInt256 "lastblockhash"
      network            := ← json.getObjValAs? String "network"
      postState          := post
      pre                := ← json.getObjValAs? Pre "pre"
      sealEngine         := ← json.getObjValAs? Json "sealEngine"
    }

instance : FromJson TestMap where
  fromJson? json := json.getObjVals? String TestEntry

end FromJson

def testNamesOfTest (test : Lean.Json) : Except String (Array String) :=
  test.getObj? <&> Std.TreeMap.Raw.keysArray

section PrettyPrinter

instance : ToString (PersistentAccountState .EVM) := ⟨ToString.toString ∘ repr⟩

instance : ToString Pre := ⟨ToString.toString ∘ repr⟩

instance : ToString PostEntry := ⟨ToString.toString ∘ repr⟩

instance : ToString Post := ⟨ToString.toString ∘ repr⟩

instance : ToString AccessListEntry := ⟨ToString.toString ∘ repr⟩

instance : ToString Transaction := ⟨λ _ ↦ "Some transaction."⟩

end PrettyPrinter

end Parser

end Conform

end EvmYul
