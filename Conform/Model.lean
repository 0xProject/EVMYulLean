import Lean.Data.Json

import EvmYul.Maps.AccountMap
import EvmYul.Wheels
import EvmYul.State.Withdrawal
import EvmYul.State.Block

namespace EvmYul

namespace Conform

section Model

open Lean

def AddrMap.keys {α : Type} [Inhabited α] (self : AddrMap α) : Multiset AccountAddress :=
  .ofList <| self.toList.map Prod.fst

abbrev Code := ByteArray

abbrev Pre := PersistentAccountMap .EVM

abbrev PostEntry := PersistentAccountState .EVM

abbrev Post := PersistentAccountMap .EVM

abbrev Transactions := Array Transaction

abbrev Withdrawals := Array Withdrawal

private local instance : Repr Json := ⟨λ s _ ↦ Json.pretty s⟩

/--
In theory, parts of the TestEntry could deserialise immediately into the underlying `EVM.State`.
-/

inductive PostState where
  | Hash : ByteArray → PostState
  | Map : Post → PostState
  deriving Inhabited

structure TestEntry where
  info               : Json := ""
  blocks             : RawBlocks
  genesisRLP         : ByteArray
  lastblockhash      : UInt256
  network            : String
  postState          : PostState
  pre                : Pre
  sealEngine         : Json := ""
  deriving Inhabited

abbrev TestMap := Std.TreeMap String TestEntry compare

abbrev AccessListEntry := AccountAddress × Array UInt256

abbrev AccessList := Array AccessListEntry

def TestResult := Option String
  deriving Repr, Inhabited

namespace TestResult

def isSuccess (self : TestResult) : Bool := self matches none

def isFailure (self : TestResult) : Bool := !self.isSuccess

def mkFailed (reason : String := "") : TestResult := .some reason

def mkSuccess : TestResult := .none

def ofBool (success : Bool) (reason : String := "Semantics error.") : TestResult :=
  if success then mkSuccess else mkFailed reason

end TestResult

end Model
