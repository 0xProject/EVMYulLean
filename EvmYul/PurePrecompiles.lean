import EvmYul.Wheels
import EvmYul.UInt256

namespace EvmYul.PurePrecompiles

/-- Short-circuits zero slices so an out-of-bounds read with a large `width` never shifts. -/
def nat_of_slice (B : ByteArray) (start width : Nat) : Nat :=
  let slice := B.readWithoutPadding start width
  let v := fromByteArrayBigEndian slice
  if v == 0 then 0 else v <<< (8 * (width - slice.size))

def expModAux (m a c : Nat) : Nat → Nat
  | 0 => a % m
  | n@(_ + 1) =>
    if n % 2 == 1 then
      expModAux m (a * c % m) (c * c % m) (n / 2)
    else
      expModAux m (a % m)     (c * c % m) (n / 2)

/-- Reduces `b` modulo `m` up front so the first squaring operates on a reduced residue. -/
def expMod (m b n : Nat) : Nat := expModAux m 1 (b % m) n

/-- EIP-7823 byte cap on each `MODEXP` length field. -/
def expModLengthLimit : Nat := 1024

def expModLengthsWithinLimit (data : ByteArray) : Bool :=
  let base_length := nat_of_slice data 0 32
  let exp_length := nat_of_slice data 32 32
  let modulus_length := nat_of_slice data 64 32
  decide (base_length ≤ expModLengthLimit) &&
  decide (exp_length ≤ expModLengthLimit) &&
  decide (modulus_length ≤ expModLengthLimit)

/-- EIP-2565 (`isOsaka = false`) and EIP-7883 (`isOsaka = true`) gas formula for `MODEXP` (`0x05`). -/
def expModGasCost (data : ByteArray) (isOsaka : Bool := false) : Nat :=
  let base_length := nat_of_slice data 0 32
  let exp_length := nat_of_slice data 32 32
  let modulus_length := nat_of_slice data 64 32
  let max_length := max base_length modulus_length
  let words := (max_length + 7) / 8
  let multiplication_complexity :=
    if isOsaka then
      if max_length > 32 then 2 * words ^ 2 else 16
    else
      words ^ 2
  let adjusted_exp_length :=
    if exp_length ≤ 32 then
      Nat.log2 (nat_of_slice data (96 + base_length) exp_length)
    else
      let exp_head := nat_of_slice data (96 + base_length) 32
      let length_mult := if isOsaka then 16 else 8
      length_mult * (exp_length - 32) + Nat.log2 exp_head
  let iterations := max adjusted_exp_length 1
  if isOsaka then
    max 500 (multiplication_complexity * iterations)
  else
    max 200 (multiplication_complexity * iterations / 3)

def expModOutput (data : ByteArray) : ByteArray :=
  let base_length := nat_of_slice data 0 32
  let exp_length := nat_of_slice data 32 32
  let modulus_length := nat_of_slice data 64 32
  if modulus_length == 0 then
    ByteArray.mk #[]
  else
    let modulus := nat_of_slice data (96 + base_length + exp_length) modulus_length
    if modulus == 0 then
      ByteArray.mk (Array.replicate modulus_length 0)
    else
      let base := nat_of_slice data 96 base_length
      let exp := nat_of_slice data (96 + base_length) exp_length
      let expmod_base := BE (expMod modulus base exp)
      ByteArray.mk (Array.replicate (modulus_length - expmod_base.size) 0) ++ expmod_base

def identityOutput (data : ByteArray) : ByteArray := data

/-- Enforces the EIP-7823 length limit without charging gas, for Yul execution. -/
def runYulExpMod (data : ByteArray) : Option ByteArray :=
  if expModLengthsWithinLimit data then some (expModOutput data) else none

end EvmYul.PurePrecompiles
