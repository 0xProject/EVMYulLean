import EvmYul.UInt256

namespace GasConstants

section FeeSchedule

def Gzero : Nat              := 0
def Gjumpdest : Nat          := 1
def Gbase : Nat              := 2
def Gverylow : Nat           := 3
def Glow : Nat               := 5
def Gmid : Nat               := 8
def Ghigh : Nat              := 10
def Gwarmaccess : Nat        := 100
def Gaccesslistaddress : Nat := 2400
def Gaccessliststorage : Nat := 1900
def Gcoldaccountaccess : Nat := 2600
def Gcoldsload : Nat         := 2100
def Gsset : Nat              := 20000
def Gsreset : Nat            := 2900
def Rsclear : Nat            := 4800
def Gselfdestruct : Nat      := 5000
def Gcreate : Nat            := 32000
def Gcodedeposit : Nat       := 200
def Ginitcodeword : Nat      := 2
def Gcallvalue : Nat         := 9000
def Gcallstipend : Nat       := 2300
def Gnewaccount : Nat        := 25000
def Gexp : Nat               := 10
def Gexpbyte : Nat           := 50
def Gmemory : Nat            := 3
def Gtxcreate : Nat          := 32000
def Gtxdatazero : Nat        := 4
def Gtxdatanonzero : Nat     := 16
def Gtransaction : Nat       := 21000
def Glog : Nat               := 375
def Glogdata : Nat           := 8
def Glogtopic : Nat          := 375
def Gkeccak256 : Nat         := 30
def Gkeccak256word : Nat     := 6
def Gcopy : Nat              := 3
def Gblockhash : Nat         := 20
def HASH_OPCODE_GAS : Nat    := 3
def PER_AUTH_BASE_COST : Nat := 12500
def PER_EMPTY_ACCOUNT_COST : Nat := 25000

end FeeSchedule

end GasConstants
