import Std.Data.TreeMap

import EvmYul.Wheels

import EvmYul.Maps.StorageMap

import EvmYul.State.Account
import EvmYul.State.AccountOps

/-!
Account maps keyed by `AccountAddress` using `Std.TreeMap`, together with balance transfer and
execution target resolution (including EIP-7702 single-hop delegation).
-/

namespace EvmYul

section RemoveLater

abbrev AddrMap (α : Type) [Inhabited α] := Std.TreeMap AccountAddress α compare
abbrev AccountMap (τ : OperationType) := AddrMap (Account τ)
abbrev PersistentAccountMap (τ : OperationType) := AddrMap (PersistentAccountState τ)
def AccountMap.toPersistentAccountMap (τ : OperationType) (a : AccountMap τ) : PersistentAccountMap τ :=
  a.map (fun _ acc => acc.toPersistentAccountState)

def AccountMap.increaseBalance (τ : OperationType) (σ : AccountMap τ) (addr : AccountAddress) (amount : UInt256)
  : AccountMap τ
:=
  match σ.get? addr with
    | none => σ.insert addr {(default : Account τ) with balance := amount}
    | some acc => σ.insert addr {acc with balance := acc.balance + amount}

/--
  Returns `none` in the case of an overflow below zero.
-/
def AccountMap.decreaseBalance (τ : OperationType) (σ : AccountMap τ) (addr : AccountAddress) (amount : UInt256)
  : Option (AccountMap τ)
:=
  match σ.get? addr with
    | none => .none
    | some acc =>
      if acc.balance < amount then .none else .some (σ.insert addr {acc with balance := acc.balance - amount})

/-- Under Yellow Paper equation 125 and EIP-161, a transfer of `0` wei leaves `σ` unchanged: it
succeeds even when `from_addr` is absent, and it does not create an empty account at `to_addr`.
Returns `none` when a positive transfer exceeds `from_addr`'s balance or `from_addr` is absent. -/
def AccountMap.transferBalance (τ : OperationType) (σ : AccountMap τ) (from_addr to_addr : AccountAddress) (amount : UInt256)
  : Option (AccountMap τ)
:=
  if amount = ⟨0⟩ then .some σ else
    match (σ.decreaseBalance τ from_addr amount) with
      | .none => .none
      | .some σ' => σ'.increaseBalance τ to_addr amount

def toExecute (τ : OperationType) (σ : AccountMap τ) (t : AccountAddress) : ToExecute τ :=
  match PrecompiledContract.ofAddress? t with
  | some p => ToExecute.Precompiled p
  | none =>
    match σ.get? t with
    | none => ToExecute.Code default
    | some tDirect => ToExecute.Code tDirect.code

def AccountMap.delegatedTarget? (σ : AccountMap .EVM) (target : AccountAddress) : Option AccountAddress :=
  σ.get? target >>= fun acc => delegationTargetOfCode? acc.code

def effectiveToExecute (σ : AccountMap .EVM) (target : AccountAddress)
    (hasEIP7702 : Bool := false) : ToExecute .EVM :=
  match PrecompiledContract.ofAddress? target with
  | some p => ToExecute.Precompiled p
  | none =>
    if hasEIP7702 then
      match σ.delegatedTarget? target with
      | some delegated =>
        if (PrecompiledContract.ofAddress? delegated).isSome then
          ToExecute.Code default
        else
          ToExecute.Code ((σ.get? delegated).option default (·.code))
      | none => toExecute .EVM σ target
    else
      toExecute .EVM σ target

end RemoveLater

end EvmYul
