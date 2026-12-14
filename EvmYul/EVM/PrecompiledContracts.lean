import EvmYul.Maps.AccountMap
import EvmYul.UInt256
import EvmYul.State.Substate
import EvmYul.State.ExecutionEnv
import EvmYul.EVM.Exception
import EvmYul.Wheels
import EvmYul.PurePrecompiles

import EvmYul.EllipticCurves
import EvmYul.RIP160
import EvmYul.BN_ADD
import EvmYul.BN_MUL
import EvmYul.SNARKV
import EvmYul.PointEval
import EvmYul.SpongeHash.Keccak256

import EvmYul.FFI.ffi

open EvmYul

def Ξ_ECREC
  (σ : (AccountMap .EVM))
  (g : UInt256)
  (A : Substate)
  (I : ExecutionEnv .EVM)
    :
  (Bool × AccountMap .EVM × UInt256 × Substate × ByteArray)
:=
  let gᵣ : Nat := 3000

  if g.toNat < gᵣ then
    (false, ∅, ⟨0⟩, A, .empty)
  else
    let d := I.calldata
    let h := d.readBytes 0 32
    let v := d.readBytes 32 32
    let r := d.readBytes 64 32
    let s := d.readBytes 96 32
    let v' : Nat := fromByteArrayBigEndian v
    let r' : Nat := fromByteArrayBigEndian r
    let s' : Nat := fromByteArrayBigEndian s
    let o : ByteArray :=
      if v' < 27 || 28 < v' || r' = 0 || r' >= secp256k1n || s' = 0 || s' >= secp256k1n then
        .empty
      else
        match ECDSARECOVER h ⟨#[.ofNat v' - 27]⟩ r s with
          | .ok s =>
              (⟨Array.replicate 12 0⟩ : ByteArray) ++
                (EvmYul.SpongeHash.Keccak256.keccak256 s).extract 12 32
          | .error _ => .empty
    (true, σ, g - .ofNat gᵣ, A, o)

def Ξ_SHA256
  (σ : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (I : ExecutionEnv .EVM)
    :
  (Bool × AccountMap .EVM × UInt256 × Substate × ByteArray)
:=
  let gᵣ : Nat :=
    let l := I.calldata.size
    let ceil := ( l + 31 ) / 32
    60 + 12 * ceil

  if g.toNat < gᵣ then
    (false, ∅, ⟨0⟩, A, .empty)
  else
    let o :=
      match ffi.SHA256 I.calldata with
        | .ok s => s
        | .error _ => .empty
    (true, σ, g - .ofNat gᵣ, A, o)

def Ξ_RIP160
  (σ : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (I : ExecutionEnv .EVM)
    :
  (Bool × AccountMap .EVM × UInt256 × Substate × ByteArray)
:=
  let gᵣ : Nat :=
    let l := I.calldata.size
    let ceil := ( l + 31 ) / 32
    600 + 120 * ceil

  if g.toNat < gᵣ then
    (false, ∅, ⟨0⟩, A, .empty)
  else
    let o :=
      match RIP160 I.calldata with
        | .ok s => s
        | .error _ => .empty
    (true, σ, g - .ofNat gᵣ, A, o)

def Ξ_ID
  (σ : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (I : ExecutionEnv .EVM)
    :
  (Bool × AccountMap .EVM × UInt256 × Substate × ByteArray)
:=
  let gᵣ : Nat :=
    let l := I.calldata.size
    let ceil := ( l + 31 ) / 32
    15 + 3 * ceil

  if g.toNat < gᵣ then
    (false, ∅, ⟨0⟩, A, .empty)
  else
    let o := I.calldata
    (true, σ, g - .ofNat gᵣ, A, o)

abbrev nat_of_slice := PurePrecompiles.nat_of_slice

abbrev expModAux := PurePrecompiles.expModAux

abbrev expMod := PurePrecompiles.expMod

def Ξ_EXPMOD_gasRequired (data : ByteArray) (isOsaka : Bool := false) : Nat :=
  PurePrecompiles.expModGasCost data isOsaka

def Ξ_EXPMOD
  (σ : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (I : ExecutionEnv .EVM)
  (isOsaka : Bool := false)
    :
  (Bool × AccountMap .EVM × UInt256 × Substate × ByteArray)
:=
  let data := I.calldata
  -- Enforce EIP-7823 length bounds before computing gas so oversized lengths cannot trigger huge shifts.
  if isOsaka && !PurePrecompiles.expModLengthsWithinLimit data then
    (false, ∅, ⟨0⟩, A, .empty)
  else
    let gᵣ := Ξ_EXPMOD_gasRequired data isOsaka
    if g.toNat < gᵣ then
      (false, ∅, ⟨0⟩, A, .empty)
    else
      let o := PurePrecompiles.expModOutput data
      (true, σ, g - .ofNat gᵣ, A, o)

def Ξ_BN_ADD
  (σ : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (I : ExecutionEnv .EVM)
    :
  (Bool × AccountMap .EVM × UInt256 × Substate × ByteArray)
:=
  let gᵣ : Nat := 150

  if g.toNat < gᵣ then
    (false, ∅, ⟨0⟩, A, .empty)
  else
    let d := I.calldata
    let x := (d.readBytes 0 32, d.readBytes 32 32)
    let y := (d.readBytes 64 32, d.readBytes 96 32)
    let o := BN_ADD x.1 x.2 y.1 y.2
    match o with
      | .ok o => (true, σ, g - .ofNat gᵣ, A, o)
      | .error _ => (false, ∅, ⟨0⟩, A, .empty)

def Ξ_BN_MUL
  (σ : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (I : ExecutionEnv .EVM)
    :
  (Bool × AccountMap .EVM × UInt256 × Substate × ByteArray)
:=
  let gᵣ : Nat := 6000

  if g.toNat < gᵣ then
    (false, ∅, ⟨0⟩, A, .empty)
  else
    let d := I.calldata
    let x := (d.readBytes 0 32, d.readBytes 32 32)
    let n := d.readBytes 64 32
    let o := BN_MUL x.1 x.2 n
    match o with
      | .ok o => (true, σ, g - .ofNat gᵣ, A, o)
      | .error _ => (false, ∅, ⟨0⟩, A, .empty)

def Ξ_SNARKV
  (σ : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (I : ExecutionEnv .EVM)
    :
  (Bool × AccountMap .EVM × UInt256 × Substate × ByteArray)
:=
  let d := I.calldata
  let k := d.size / 192
  let gᵣ : Nat := 34000 * k + 45000

  if g.toNat < gᵣ then
    (false, ∅, ⟨0⟩, A, .empty)
  else
    let o := SNARKV d
    match o with
      | .ok o => (true, σ, g - .ofNat gᵣ, A, o)
      | .error _ => (false, ∅, ⟨0⟩, A, .empty)

def Ξ_BLAKE2_F
  (σ : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (I : ExecutionEnv .EVM)
    :
  (Bool × AccountMap .EVM × UInt256 × Substate × ByteArray)
:=
  let d := I.calldata
  let gᵣ : Nat := fromByteArrayBigEndian (d.extract 0 4)

  if g.toNat < gᵣ then
    (false, ∅, ⟨0⟩, A, .empty)
  else
    let o := ffi.BLAKE2 d
    match o with
      | .ok o => (true, σ, g - .ofNat gᵣ, A, o)
      | .error _ => (false, ∅, ⟨0⟩, A, .empty)

def Ξ_PointEval
  (σ : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (I : ExecutionEnv .EVM)
    :
  (Bool × AccountMap .EVM × UInt256 × Substate × ByteArray)
:=
  let d := I.calldata
  let gᵣ : Nat := 50000

  if g.toNat < gᵣ then
    (false, ∅, ⟨0⟩, A, .empty)
  else if d.size != 192 then
    (false, ∅, ⟨0⟩, A, .empty)
  else
    let o := PointEval d
    match o with
      | .ok o => (true, σ, g - .ofNat gᵣ, A, o)
      | .error _ => (false, ∅, ⟨0⟩, A, .empty)
