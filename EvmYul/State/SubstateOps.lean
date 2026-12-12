import EvmYul.State.Substate

namespace EvmYul

namespace Substate

def addAccessedAccount (self : Substate) (addr : AccountAddress) : Substate :=
  { self with accessedAccounts := self.accessedAccounts.insert addr }

def addAccessedStorageKey (self : Substate) (sk : AccountAddress × UInt256) : Substate :=
  { self with accessedStorageKeys := self.accessedStorageKeys.insert sk }

def addTouchedAccount (self : Substate) (addr : AccountAddress) : Substate :=
  { self with touchedAccounts := self.touchedAccounts.insert addr }

end Substate

end EvmYul
