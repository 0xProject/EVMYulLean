import EvmYul.Maps.StorageMap
import EvmYul.SpongeHash.Keccak256

import EvmYul.UInt256
import EvmYul.Wheels

import EvmYul.Yul.Ast
import Std.Data.TreeSet

namespace EvmYul

inductive PrecompiledContract where
  | ecrec
  | sha256
  | rip160
  | identity
  | expmod
  | bnAdd
  | bnMul
  | snarkv
  | blake2F
  | pointEval
  deriving DecidableEq, BEq, Repr, Inhabited

def PrecompiledContract.address : PrecompiledContract → AccountAddress
  | .ecrec => AccountAddress.ofNat 1
  | .sha256 => AccountAddress.ofNat 2
  | .rip160 => AccountAddress.ofNat 3
  | .identity => AccountAddress.ofNat 4
  | .expmod => AccountAddress.ofNat 5
  | .bnAdd => AccountAddress.ofNat 6
  | .bnMul => AccountAddress.ofNat 7
  | .snarkv => AccountAddress.ofNat 8
  | .blake2F => AccountAddress.ofNat 9
  | .pointEval => AccountAddress.ofNat 10

def PrecompiledContract.all : List PrecompiledContract :=
  [.ecrec, .sha256, .rip160, .identity, .expmod, .bnAdd, .bnMul, .snarkv, .blake2F, .pointEval]

def PrecompiledContract.ofAddress? (a : AccountAddress) : Option PrecompiledContract :=
  match a.val with
  | 1 => some .ecrec
  | 2 => some .sha256
  | 3 => some .rip160
  | 4 => some .identity
  | 5 => some .expmod
  | 6 => some .bnAdd
  | 7 => some .bnMul
  | 8 => some .snarkv
  | 9 => some .blake2F
  | 10 => some .pointEval
  | _ => none

/--
  Precompiled contract addresses.
  (142) `π ≡ {1, 2, 3, 4, 5, 6, 7, 8, 9, 10}`
-/
def π : Std.TreeSet AccountAddress compare :=
  Std.TreeSet.ofList (PrecompiledContract.all.map PrecompiledContract.address) compare

inductive ToExecute (τ : OperationType) where
  | Code (code : Yul.Ast.contractCode τ)
  | Precompiled (precompiled : PrecompiledContract)

def eip7702DelegationPrefix : List UInt8 :=
  [0xef, 0x01, 0x00]

def isDelegationDesignationCode (code : ByteArray) : Bool :=
  code.size == 23 &&
    code.get? 0 == some 0xef &&
    code.get? 1 == some 0x01 &&
    code.get? 2 == some 0x00

def delegationTargetOfCode? (code : ByteArray) : Option AccountAddress :=
  if isDelegationDesignationCode code then
    some (AccountAddress.ofNat (fromByteArrayBigEndian (code.readWithoutPadding 3 20)))
  else
    none

structure PersistentAccountState (τ : OperationType) where
  nonce    : UInt256
  balance  : UInt256
  storage  : Storage
  code     : (Yul.Ast.contractCode τ)
  deriving BEq, Inhabited, Repr

/--
The `Account` data. Section 4.1.

Suppose `a` is some address.

- `nonce`    -- σ[a]ₙ.
- `balance`  -- σ[a]_b.

In the yellow paper it is supposed to be a 256-bit hash of the root node of
a Merkle Tree. KEVM implemets it as just an key/value map.
- `storage`  -- σ[a]_s.
- `tstorage` -- Transiont storage; added in EIP-1153
- `codeHash` -- σ[a]_c.

For now, we assume no global map `GM` with which `GM[code_hash] ≡ code`.
- `code`
-/
structure Account (τ : OperationType) extends PersistentAccountState τ where
  tstorage : Storage
deriving BEq, Inhabited

def PersistentAccountState.codeHash (self : PersistentAccountState .EVM) : UInt256 :=
  .ofNat <| fromByteArrayBigEndian (EvmYul.SpongeHash.Keccak256.keccak256 self.code)

def Account.codeHash (self : (Account .EVM)) : UInt256 :=
  self.toPersistentAccountState.codeHash

end EvmYul
