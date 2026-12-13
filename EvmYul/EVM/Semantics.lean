import Mathlib.Data.BitVec
import Mathlib.Data.Finmap
import Mathlib.Data.List.Defs
import EvmYul.Data.Stack

import EvmYul.Maps.AccountMap

import EvmYul.State.AccountOps
import EvmYul.State.ExecutionEnv
import EvmYul.State.Substate
import EvmYul.State.SubstateOps
import EvmYul.State.TransactionOps

import EvmYul.EVM.Exception
import EvmYul.EVM.Gas
import EvmYul.EVM.GasConstants
import EvmYul.EVM.State
import EvmYul.EVM.StateOps
import EvmYul.EVM.Instr
import EvmYul.EVM.PrecompiledContracts

import EvmYul.Operations
import EvmYul.Pretty
import EvmYul.SharedStateOps
import EvmYul.Semantics
import EvmYul.Wheels
import EvmYul.EllipticCurves
import EvmYul.SpongeHash.Keccak256
import EvmYul.UInt256
import EvmYul.MachineState

import Conform.Wheels

open EvmYul.DebuggingAndProfiling

namespace EvmYul

namespace EVM

def argOnNBytesOfInstr : Operation .EVM → ℕ
  -- | .Push .PUSH0 => 0 is handled as default.
  | .Push .PUSH1 => 1
  | .Push .PUSH2 => 2
  | .Push .PUSH3 => 3
  | .Push .PUSH4 => 4
  | .Push .PUSH5 => 5
  | .Push .PUSH6 => 6
  | .Push .PUSH7 => 7
  | .Push .PUSH8 => 8
  | .Push .PUSH9 => 9
  | .Push .PUSH10 => 10
  | .Push .PUSH11 => 11
  | .Push .PUSH12 => 12
  | .Push .PUSH13 => 13
  | .Push .PUSH14 => 14
  | .Push .PUSH15 => 15
  | .Push .PUSH16 => 16
  | .Push .PUSH17 => 17
  | .Push .PUSH18 => 18
  | .Push .PUSH19 => 19
  | .Push .PUSH20 => 20
  | .Push .PUSH21 => 21
  | .Push .PUSH22 => 22
  | .Push .PUSH23 => 23
  | .Push .PUSH24 => 24
  | .Push .PUSH25 => 25
  | .Push .PUSH26 => 26
  | .Push .PUSH27 => 27
  | .Push .PUSH28 => 28
  | .Push .PUSH29 => 29
  | .Push .PUSH30 => 30
  | .Push .PUSH31 => 31
  | .Push .PUSH32 => 32
  | _ => 0

theorem argOnNBytesOfInstr_le (o : Operation .EVM) : argOnNBytesOfInstr o ≤ 32 := by
  cases o with
  | Push p => cases p <;> decide
  | _ => exact Nat.zero_le 32

def N (pc : UInt256) (instr : Operation .EVM) := pc + ⟨1⟩ + .ofNat (argOnNBytesOfInstr instr)

/--
Returns the instruction from `arr` at `pc` assuming it is valid.

The `Push` instruction also returns the argument as an EVM word along with the width of the instruction.
-/
def decode (arr : ByteArray) (pc : UInt256) :
  Option (Operation .EVM × Option (UInt256 × Nat)) := do
  let instr ← arr.get? pc.toNat >>= EvmYul.EVM.parseInstr
  let argWidth := argOnNBytesOfInstr instr
  .some (
    instr,
    if argWidth == 0
    then .none
    else .some (EvmYul.uInt256OfByteArray (arr.readBytes pc.toNat.succ argWidth), argWidth)
  )

def fetchInstr (I : EvmYul.ExecutionEnv .EVM) (pc : UInt256) :
               Except EVM.ExecutionException (Operation .EVM × Option (UInt256 × Nat)) :=
  decode I.code pc |>.option (.error .StackUnderflow) Except.ok

def D_J_aux (c : ByteArray) : (fuel : Nat) → (i : Nat) → (result : Array UInt256) → Array UInt256
  | 0, _, result => result
  | fuel + 1, i, result =>
    if h : i < c.size then
      match EvmYul.EVM.parseInstr c[i] with
      | none => result
      | some cᵢ =>
        D_J_aux c fuel (i + 1 + argOnNBytesOfInstr cᵢ)
          (if cᵢ = .JUMPDEST then result.push (.ofNat i) else result)
    else
      result

def D_J (c : ByteArray) (i : UInt256) : Array UInt256 :=
  D_J_aux c c.size i.toNat #[]

example : D_J ⟨#[0x5b, 0x60, 0x5b, 0x5b]⟩ ⟨0⟩ = #[⟨0⟩, ⟨3⟩] := by decide

private def BitVec.ofFn {k} (x : Fin k → Bool) : BitVec k :=
  BitVec.ofNat k (natOfBools (Vector.ofFn x))
  where natOfBools (vec : Vector Bool k) : Nat :=
          (·.1) <| vec.toList.foldl (init := (0, 0)) λ (res, i) bit ↦ (res + 2^i * bit.toNat, i + 1)

def byteAt (μ₀ μ₁ : UInt256) : UInt256 :=
  let v₁ : BitVec 256 := μ₁.toBitVec
  let vᵣ : BitVec 256 := BitVec.ofFn (λ i => if i >= 248 && μ₀ < ⟨32⟩
                                             then v₁.getLsbD i
                                             else false)
  EvmYul.UInt256.ofNat (BitVec.toNat vᵣ)

/-- Static-mode state-modification predicate `W` (Yellow Paper Eq. 159). -/
def X_W (w : Operation .EVM) (s : Stack UInt256) : Bool :=
  match w with
  | .CREATE | .CREATE2 | .SSTORE | .SELFDESTRUCT
  | .LOG0 | .LOG1 | .LOG2 | .LOG3 | .LOG4 | .TSTORE => true
  | .CALL => s[2]? ≠ some ⟨0⟩
  | _ => false

def X_belongs (o : Option UInt256) (arr : Array UInt256) : Bool :=
  match o with
  | none => false
  | some n => arr.contains n

def X_notIn (o : Option UInt256) (arr : Array UInt256) : Bool :=
  !(X_belongs o arr)

/-- Exceptional halting check `Z` (Yellow Paper Eq. 158), charging memory expansion and returning
the dynamic gas cost `C'`. Instruction validity and stack depth are checked before reading operands
for gas computation. -/
def X_Z (validJumps : Array UInt256) (w : Operation .EVM) (evmState : State)
    (fork : Fork := .Cancun) : Except EVM.ExecutionException (State × ℕ) :=
  if δ w = none then
    .error .InvalidInstruction
  else if evmState.stack.length < (δ w).getD 0 then
    .error .StackUnderflow
  else
    let cost₁ := memoryExpansionCost evmState w
    if evmState.gasAvailable.toNat < cost₁ then
      .error .OutOfGass
    else
      let gasAvailable := evmState.gasAvailable - .ofNat cost₁
      let evmState := { evmState with gasAvailable := gasAvailable }
      let cost₂ := C' evmState w fork
      if evmState.gasAvailable.toNat < cost₂ then
        .error .OutOfGass
      else
        let invalidJump := X_notIn evmState.stack[0]? validJumps
        if w = .JUMP ∧ invalidJump then
          .error .BadJumpDestination
        else if w = .JUMPI ∧ (evmState.stack[1]? ≠ some ⟨0⟩) ∧ invalidJump then
          .error .BadJumpDestination
        else if w = .RETURNDATACOPY ∧
            (evmState.stack.getD 1 ⟨0⟩).toNat + (evmState.stack.getD 2 ⟨0⟩).toNat > evmState.returnData.size then
          .error .InvalidMemoryAccess
        else if evmState.stack.length - (δ w).getD 0 + (α w).getD 0 > 1024 then
          .error .StackOverflow
        else if (¬ evmState.executionEnv.perm) ∧ X_W w evmState.stack then
          .error .StaticModeViolation
        else if (w = .SSTORE) ∧ evmState.gasAvailable.toNat ≤ GasConstants.Gcallstipend then
          .error .OutOfGass
        else if w.isCreate ∧ evmState.stack.getD 2 ⟨0⟩ > ⟨49152⟩ then
          .error .OutOfGass
        else
          .ok (evmState, cost₂)

/-- Halting output projection `H` (Yellow Paper Eq. 160). -/
def X_H (μ : MachineState) (w : Operation .EVM) : Option ByteArray :=
  match w with
  | .RETURN | .REVERT => some μ.H_return
  | .STOP | .SELFDESTRUCT => some .empty
  | _ => none

/-- Outcome of a single non-exceptional EVM step. -/
inductive StepOutcome where
  | continue (state : State)
  | success (state : State) (output : ByteArray)
  | revert (gasAvailable : UInt256) (output : ByteArray)

/-- Exhaustive precompiled contract dispatch. -/
def applyPrecompile (p : PrecompiledContract) (σ₁ : AccountMap .EVM) (g : UInt256)
    (A : Substate) (I : ExecutionEnv .EVM) (fork : Fork := .Cancun) :
    (Bool × AccountMap .EVM × UInt256 × Substate × ByteArray) :=
  match p with
  | .ecrec     => Ξ_ECREC σ₁ g A I
  | .sha256    => Ξ_SHA256 σ₁ g A I
  | .rip160    => Ξ_RIP160 σ₁ g A I
  | .identity  => Ξ_ID σ₁ g A I
  | .expmod    => Ξ_EXPMOD σ₁ g A I (isOsaka := fork.isOsaka)
  | .bnAdd     => Ξ_BN_ADD σ₁ g A I
  | .bnMul     => Ξ_BN_MUL σ₁ g A I
  | .snarkv    => Ξ_SNARKV σ₁ g A I
  | .blake2F   => Ξ_BLAKE2_F σ₁ g A I
  | .pointEval => Ξ_PointEval σ₁ g A I

/-- Preimage for `CREATE` / `CREATE2` address derivation (Yellow Paper Eq. 96). -/
def L_A (s : AccountAddress) (n : UInt256) (ζ : Option ByteArray) (i : ByteArray) :
    Option ByteArray :=
  let s := s.toByteArray
  let n := BE n.toNat
  match ζ with
  | none   => RLP <| .𝕃 [.𝔹 s, .𝔹 n]
  | some ζ => .some <| BE 255 ++ s ++ ζ ++ EvmYul.SpongeHash.Keccak256.keccak256 i

mutual

def call (fuel : Nat)
  (gasCost : Nat)
  (blobVersionedHashes : List ByteArray)
  (gas source recipient t value value' inOffset inSize outOffset outSize : UInt256)
  (permission : Bool)
  (evmState : State)
  (fork : Fork := .Cancun)
    :
  Except EVM.ExecutionException (UInt256 × State)
:=
  match fuel with
    | 0 => .error .OutOfFuel
    | .succ f => do
      let t : AccountAddress := AccountAddress.ofUInt256 t
      let recipient : AccountAddress := AccountAddress.ofUInt256 recipient
      let source : AccountAddress := AccountAddress.ofUInt256 source
      let Iₐ := evmState.executionEnv.codeOwner
      let σ := evmState.accountMap
      let Iₑ := evmState.executionEnv.depth
      let callgas := Ccallgas t recipient value gas σ evmState.toMachineState evmState.substate fork
      let evmState := { evmState with gasAvailable := evmState.gasAvailable - UInt256.ofNat gasCost }
      let i := evmState.memory.readWithPadding inOffset.toNat inSize.toNat
      let A' := (evmState.addAccessedAccount t).substate
      let A' :=
        if fork.hasEIP7702 && (PrecompiledContract.ofAddress? t).isNone then
          match σ.delegatedTarget? t with
          | some delegated => A'.addAccessedAccount delegated
          | none => A'
        else A'
      let (cA, σ', g', A', z, o) ←
        if value ≤ (σ.get? Iₐ |>.option ⟨0⟩ (·.balance)) ∧ Iₑ < 1024 then
          Θ (fuel := f)
            blobVersionedHashes
            (createdAccounts := evmState.createdAccounts)
            (genesisBlockHeader := evmState.genesisBlockHeader)
            (blocks := evmState.blocks)
            (σ  := σ)
            (σ₀ := evmState.σ₀)
            (A  := A')
            (s  := source)
            (o  := evmState.executionEnv.sender)
            (r  := recipient)
            (c  := effectiveToExecute σ t fork.hasEIP7702)
            (g  := .ofNat callgas)
            (p  := .ofNat evmState.executionEnv.gasPrice)
            (v  := value)
            (v' := value')
            (d  := i)
            (e  := Iₑ + 1)
            (H  := evmState.executionEnv.header)
            (w  := permission)
            (chainId := evmState.executionEnv.chainId)
            (fork := fork)
        else
          .ok
            (evmState.createdAccounts, evmState.toState.accountMap, .ofNat callgas, A', false, .empty)
      let n : UInt256 := min outSize (.ofNat o.size)

      let μ'ₘ := writeBytes o 0 evmState.toMachineState outOffset.toNat n.toNat
      let μ'ₒ := o
      let μ'_g := μ'ₘ.gasAvailable + g'

      let codeExecutionFailed   : Bool := !z
      let notEnoughFunds        : Bool := value > (σ.get? evmState.executionEnv.codeOwner |>.elim ⟨0⟩ (·.balance))
      let callDepthLimitReached : Bool := evmState.executionEnv.depth == 1024
      let x : UInt256 := if codeExecutionFailed || notEnoughFunds || callDepthLimitReached then ⟨0⟩ else ⟨1⟩

      let μ'incomplete : MachineState :=
        { μ'ₘ with
            returnData   := μ'ₒ
            gasAvailable := μ'_g
            activeWords :=
              let m : ℕ := MachineState.M evmState.toMachineState.activeWords.toNat inOffset.toNat inSize.toNat
              .ofNat <| MachineState.M m outOffset.toNat outSize.toNat
        }

      let result : State := { evmState with accountMap := σ', substate := A', createdAccounts := cA }
      let result := { result with toMachineState := μ'incomplete }
      .ok (x, result)

def step (fuel : ℕ) (gasCost : ℕ)
  (instr : Option (Operation .EVM × Option (UInt256 × Nat)) := .none)
  (evmState : EVM.State)
  (fork : Fork := .Cancun)
    : Except EVM.ExecutionException EVM.State
:=
  match fuel with
    | 0 => .error .OutOfFuel
    | .succ f => do
    let (instr, arg) ←
      match instr with
        | .none => fetchInstr evmState.toState.executionEnv evmState.pc
        | .some (instr, arg) => pure (instr, arg)
    let evmState := { evmState with execLength := evmState.execLength + 1 }
    match instr with
      | .CREATE =>
        let evmState := { evmState with gasAvailable := evmState.gasAvailable - UInt256.ofNat gasCost }
        match evmState.stack.pop3 with
          | some ⟨stack, μ₀, μ₁, μ₂⟩ => do
            let i := evmState.memory.readWithPadding μ₁.toNat μ₂.toNat
            let ζ := none
            let I := evmState.executionEnv
            let Iₐ := evmState.executionEnv.codeOwner
            let Iₒ := evmState.executionEnv.sender
            let Iₑ := evmState.executionEnv.depth
            let σ := evmState.accountMap
            let σ_Iₐ : Account .EVM := σ.get? Iₐ |>.getD default
            let σStar := σ.insert Iₐ { σ_Iₐ with nonce := σ_Iₐ.nonce + ⟨1⟩ }

            let createRes : AccountAddress × EVM.State × UInt256 × Bool × ByteArray ←
              if σ_Iₐ.nonce.toNat ≥ 2^64-1 then
                .ok (default, evmState, .ofNat (L evmState.gasAvailable.toNat), false, .empty)
              else if μ₀ ≤ (σ.get? Iₐ |>.option ⟨0⟩ (·.balance)) ∧ Iₑ < 1024 ∧ i.size ≤ 49152 then do
                let (a, cA, σ', g', A', z, o) ←
                  Lambda f
                    evmState.executionEnv.blobVersionedHashes
                    evmState.createdAccounts
                    evmState.genesisBlockHeader
                    evmState.blocks
                    σStar
                    evmState.σ₀
                    evmState.toState.substate
                    Iₐ
                    Iₒ
                    (.ofNat <| L evmState.gasAvailable.toNat)
                    (.ofNat I.gasPrice)
                    μ₀
                    i
                    (.ofNat <| Iₑ + 1)
                    ζ
                    I.header
                    I.perm
                    I.chainId
                    fork
                .ok
                  ( a
                  , { evmState with
                        accountMap := σ'
                        substate := A'
                        createdAccounts := cA
                    }
                  , g'
                  , z
                  , o
                  )
              else
                .ok (0, evmState, .ofNat (L evmState.gasAvailable.toNat), false, .empty)
            let (a, evmState', g', z, o) := createRes
            let x : UInt256 :=
              let balance := σ.get? Iₐ |>.option ⟨0⟩ (·.balance)
              if z = false ∨ Iₑ = 1024 ∨ μ₀ > balance ∨ i.size > 49152 then ⟨0⟩ else .ofNat a
            let newReturnData : ByteArray := if z then .empty else o
            if (evmState.gasAvailable + g').toNat < L (evmState.gasAvailable.toNat) then
              .error .OutOfGass
            else
              let evmState' :=
                { evmState' with
                    activeWords := .ofNat <| MachineState.M evmState.activeWords.toNat μ₁.toNat μ₂.toNat
                    returnData := newReturnData
                    gasAvailable :=
                      .ofNat <| evmState.gasAvailable.toNat - L (evmState.gasAvailable.toNat) + g'.toNat
                }
              .ok <| evmState'.replaceStackAndIncrPC (stack.push x)
          | _ =>
            .error .StackUnderflow
      | .CREATE2 =>
        let evmState := { evmState with gasAvailable := evmState.gasAvailable - UInt256.ofNat gasCost }
        match evmState.stack.pop4 with
          | some ⟨stack, μ₀, μ₁, μ₂, μ₃⟩ => do
            let i := evmState.memory.readWithPadding μ₁.toNat μ₂.toNat
            let ζ := EvmYul.UInt256.toByteArray μ₃
            let I := evmState.executionEnv
            let Iₐ := evmState.executionEnv.codeOwner
            let Iₒ := evmState.executionEnv.sender
            let Iₑ := evmState.executionEnv.depth
            let σ := evmState.accountMap
            let σ_Iₐ : Account .EVM := σ.get? Iₐ |>.getD default
            let σStar := σ.insert Iₐ { σ_Iₐ with nonce := σ_Iₐ.nonce + ⟨1⟩ }
            let createRes : AccountAddress × EVM.State × UInt256 × Bool × ByteArray ←
              if σ_Iₐ.nonce.toNat ≥ 2^64-1 then
                .ok (default, evmState, .ofNat (L evmState.gasAvailable.toNat), false, .empty)
              else if μ₀ ≤ (σ.get? Iₐ |>.option ⟨0⟩ (·.balance)) ∧ Iₑ < 1024 ∧ i.size ≤ 49152 then do
                let (a, cA, σ', g', A', z, o) ←
                  Lambda f
                    evmState.executionEnv.blobVersionedHashes
                    evmState.createdAccounts
                    evmState.genesisBlockHeader
                    evmState.blocks
                    σStar
                    evmState.σ₀
                    evmState.toState.substate
                    Iₐ
                    Iₒ
                    (.ofNat <| L evmState.gasAvailable.toNat)
                    (.ofNat I.gasPrice)
                    μ₀
                    i
                    (.ofNat <| Iₑ + 1)
                    ζ
                    I.header
                    I.perm
                    I.chainId
                    fork
                .ok
                  ( a
                  , { evmState with
                        accountMap := σ'
                        substate := A'
                        createdAccounts := cA
                    }
                  , g'
                  , z
                  , o
                  )
              else
                .ok (0, evmState, .ofNat (L evmState.gasAvailable.toNat), false, .empty)
            let (a, evmState', g', z, o) := createRes
            let x : UInt256 :=
              let balance := σ.get? Iₐ |>.option ⟨0⟩ (·.balance)
              if z = false ∨ Iₑ = 1024 ∨ μ₀ > balance ∨ i.size > 49152 then ⟨0⟩ else .ofNat a
            let newReturnData : ByteArray := if z then .empty else o
            if (evmState.gasAvailable + g').toNat < L evmState.gasAvailable.toNat then
              .error .OutOfGass
            else
              let evmState' :=
                { evmState' with
                  activeWords := .ofNat <| MachineState.M evmState.activeWords.toNat μ₁.toNat μ₂.toNat
                  returnData := newReturnData
                  gasAvailable := .ofNat <| evmState.gasAvailable.toNat - L (evmState.gasAvailable.toNat) + g'.toNat
                }
              .ok <| evmState'.replaceStackAndIncrPC (stack.push x)
          | _ =>
            .error .StackUnderflow
      | .CALL =>
        match evmState.stack.pop7 with
          | some (stack, μ₀, μ₁, μ₂, μ₃, μ₄, μ₅, μ₆) => do
            let (x, state') ←
              call f gasCost evmState.executionEnv.blobVersionedHashes μ₀
                (.ofNat evmState.executionEnv.codeOwner) μ₁ μ₁ μ₂ μ₂ μ₃ μ₄ μ₅ μ₆
                evmState.executionEnv.perm evmState fork
            let μ'ₛ := stack.push x
            let evmState' := state'.replaceStackAndIncrPC μ'ₛ
            .ok evmState'
          | none => .error .StackUnderflow
      | .CALLCODE =>
        match evmState.stack.pop7 with
          | some (stack, μ₀, μ₁, μ₂, μ₃, μ₄, μ₅, μ₆) => do
            let (x, state') ←
              call f gasCost evmState.executionEnv.blobVersionedHashes μ₀
                (.ofNat evmState.executionEnv.codeOwner) (.ofNat evmState.executionEnv.codeOwner)
                μ₁ μ₂ μ₂ μ₃ μ₄ μ₅ μ₆ evmState.executionEnv.perm evmState fork
            let μ'ₛ := stack.push x
            let evmState' := state'.replaceStackAndIncrPC μ'ₛ
            .ok evmState'
          | none => .error .StackUnderflow
      | .DELEGATECALL =>
        match evmState.stack.pop6 with
          | some (stack, μ₀, μ₁, μ₃, μ₄, μ₅, μ₆) => do
            let (x, state') ←
              call f gasCost evmState.executionEnv.blobVersionedHashes μ₀
                (.ofNat evmState.executionEnv.source) (.ofNat evmState.executionEnv.codeOwner)
                μ₁ ⟨0⟩ evmState.executionEnv.weiValue μ₃ μ₄ μ₅ μ₆
                evmState.executionEnv.perm evmState fork
            let μ'ₛ := stack.push x
            let evmState' := state'.replaceStackAndIncrPC μ'ₛ
            .ok evmState'
          | none => .error .StackUnderflow
      | .STATICCALL =>
        match evmState.stack.pop6 with
          | some (stack, μ₀, μ₁, μ₃, μ₄, μ₅, μ₆) => do
            let (x, state') ←
              call f gasCost evmState.executionEnv.blobVersionedHashes μ₀
                (.ofNat evmState.executionEnv.codeOwner) μ₁ μ₁ ⟨0⟩ ⟨0⟩ μ₃ μ₄ μ₅ μ₆
                false evmState fork
            let μ'ₛ := stack.push x
            let evmState' := state'.replaceStackAndIncrPC μ'ₛ
            .ok evmState'
          | none => .error .StackUnderflow
      | instr => EvmYul.step instr arg { evmState with gasAvailable := evmState.gasAvailable - UInt256.ofNat gasCost }

/--
  Iterative progression of `step`.
-/
def X (fuel : ℕ) (validJumps : Array UInt256) (evmState : State) (fork : Fork := .Cancun)
  : Except EVM.ExecutionException (ExecutionResult State)
:=
  match fuel with
    | 0 => .error .OutOfFuel
    | .succ f =>
      let instr := (decode evmState.toState.executionEnv.code evmState.pc).getD (.STOP, .none)
      let w := instr.1
      match X_Z validJumps w evmState fork with
        | .error e =>
          .error e
        | .ok (evmState, cost₂) =>
          match step f cost₂ (some instr) evmState fork with
            | .error e => .error e
            | .ok evmState' =>
              match X_H evmState'.toMachineState w with
                | none => X f validJumps evmState' fork
                | some o =>
                  -- `REVERT` executes its step semantics so return-data buffers match EELS.
                  if w == .REVERT then
                    .ok <| .revert evmState'.gasAvailable o
                  else
                    .ok <| .success evmState' o

/--
  The code execution function `Ξ`.
-/
def Ξ
  (fuel : ℕ)
  (createdAccounts : Std.TreeSet AccountAddress compare)
  (genesisBlockHeader : BlockHeader)
  (blocks : ProcessedBlocks)
  (σ : AccountMap .EVM)
  (σ₀ : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (I : ExecutionEnv .EVM)
  (fork : Fork := .Cancun)
    :
  Except
    EVM.ExecutionException
    (ExecutionResult (Std.TreeSet AccountAddress compare × AccountMap .EVM × UInt256 × Substate))
:=
  match fuel with
    | 0 => .error .OutOfFuel
    | .succ f => do
      let defState : EVM.State := default
      let freshEvmState : EVM.State :=
        { defState with
            accountMap := σ
            σ₀ := σ₀
            executionEnv := I
            substate := A
            createdAccounts := createdAccounts
            gasAvailable := g
            blocks := blocks
            genesisBlockHeader := genesisBlockHeader
        }
      let result ← X f (D_J I.code ⟨0⟩) freshEvmState fork
      match result with
        | .success evmState' o =>
          let finalGas := evmState'.gasAvailable
          .ok (ExecutionResult.success (evmState'.createdAccounts, evmState'.accountMap, finalGas, evmState'.substate) o)
        | .revert g' o => .ok (ExecutionResult.revert g' o)

def Lambda
  (fuel : ℕ)
  (blobVersionedHashes : List ByteArray)
  (createdAccounts : Std.TreeSet AccountAddress compare)
  (genesisBlockHeader : BlockHeader)
  (blocks : ProcessedBlocks)
  (σ : AccountMap .EVM)
  (σ₀ : AccountMap .EVM)
  (A : Substate)
  (s : AccountAddress)
  (o : AccountAddress)
  (g : UInt256)
  (p : UInt256)
  (v : UInt256)
  (i : ByteArray)
  (e : UInt256)
  (ζ : Option ByteArray)
  (H : BlockHeader)
  (w : Bool)
  (chainId : UInt256 := ⟨1⟩)
  (fork : Fork := .Cancun)
  :
  Except EVM.ExecutionException
    ( AccountAddress
    × Std.TreeSet AccountAddress compare
    × AccountMap .EVM
    × UInt256
    × Substate
    × Bool
    × ByteArray
    )
:=
  match fuel with
    | 0 => .error .OutOfFuel
    | .succ f =>
      let n : UInt256 := (σ.get? s |>.option ⟨0⟩ (·.nonce)) - ⟨1⟩
      match L_A s n ζ i with
      | none => .error .StackUnderflow
      | some lₐ =>
        let a : AccountAddress :=
          (EvmYul.SpongeHash.Keccak256.keccak256 lₐ).extract 12 32
            |> fromByteArrayBigEndian |> Fin.ofNat _

        let rollbackSubstate := A.addAccessedAccount a
        let A₁ := rollbackSubstate.addTouchedAccount s |>.addTouchedAccount a
        let existentAccount := σ.getD a default
        let originalCreatedAccounts := createdAccounts

        /-
          Osaka follows EIP-684: only a nonzero nonce or nonempty code causes a
          creation collision. A storage-only preexisting account is replaced with
          fresh persistent storage when constructor execution succeeds.
        -/
        let (i, createdAccounts) :=
          if
            existentAccount.nonce ≠ ⟨0⟩
              || existentAccount.code.size ≠ 0
          then
            (⟨#[0xfe]⟩, createdAccounts)
          else (i, createdAccounts.insert a)

        let newAccount : Account .EVM :=
          { existentAccount with
              nonce := existentAccount.nonce + ⟨1⟩
              balance := if s == a then existentAccount.balance else v + existentAccount.balance
              storage := default
          }

        let σStar :=
          if v == ⟨0⟩ || s == a then
            σ.insert a newAccount
          else
            match σ.get? s with
              | none => σ.insert a newAccount
              | some ac =>
                σ.insert s { ac with balance := ac.balance - v }
                  |>.insert a newAccount

        let exEnv : ExecutionEnv .EVM :=
          { codeOwner := a
          , sender    := o
          , source    := s
          , weiValue  := v
          , calldata  := default
          , code      := i
          , gasPrice  := p.toNat
          , header    := H
          , depth     := e.toNat
          , perm      := w
          , blobVersionedHashes := blobVersionedHashes
          , chainId   := chainId
          }
        match Ξ f createdAccounts genesisBlockHeader blocks σStar σ₀ g A₁ exEnv fork with
          | .error e =>
            if e == .OutOfFuel then .error .OutOfFuel
            else .ok (a, originalCreatedAccounts, σ, ⟨0⟩, rollbackSubstate, false, .empty)
          | .ok res =>
            match res with
            | .revert g' o =>
              .ok (a, originalCreatedAccounts, σ, g', rollbackSubstate, false, o)
            | .success (createdAccounts', σStarStar, gStarStar, AStarStar) returnedData =>
              let c := GasConstants.Gcodedeposit * returnedData.size
              let F₀ : Bool :=
                match σ.get? a with
                | .some ac => ac.code ≠ .empty ∨ ac.nonce ≠ ⟨0⟩
                | .none => false
              let F₂ : Bool := gStarStar.toNat < c
              let MAX_CODE_SIZE := 24576
              let F₃ : Bool := returnedData.size > MAX_CODE_SIZE
              let F₄ : Bool := ¬F₃ && returnedData[0]? = some 0xef
              let F : Bool := F₀ ∨ F₂ ∨ F₃ ∨ F₄

              let σ' : AccountMap .EVM :=
                if F then σ else
                  let newAccount' := σStarStar.getD a default
                  σStarStar.insert a { newAccount' with code := returnedData }

              let g' := if F then 0 else gStarStar.toNat - c
              let A' := if F then rollbackSubstate else AStarStar
              let cA' := if F then originalCreatedAccounts else createdAccounts'
              let z := not F
              .ok (a, cA', σ', .ofNat g', A', z, .empty)

/--
Message call `Θ` (Yellow Paper Section 8).
- `σ`  - world state
- `A`  - accrued substate
- `s`  - sender
- `o`  - transaction originator
- `r`  - recipient
- `c`  - executable code or precompile
- `g`  - available gas
- `p`  - effective gas price
- `v`  - value transferred
- `v'` - value in the execution context
- `d`  - input data
- `e`  - call depth
- `w`  - state-modification permission
-/
def Θ (fuel : Nat)
      (blobVersionedHashes : List ByteArray)
      (createdAccounts : Std.TreeSet AccountAddress compare)
      (genesisBlockHeader : BlockHeader)
      (blocks : ProcessedBlocks)
      (σ  : AccountMap .EVM)
      (σ₀ : AccountMap .EVM)
      (A  : Substate)
      (s  : AccountAddress)
      (o  : AccountAddress)
      (r  : AccountAddress)
      (c  : ToExecute .EVM)
      (g  : UInt256)
      (p  : UInt256)
      (v  : UInt256)
      (v' : UInt256)
      (d  : ByteArray)
      (e  : Nat)
      (H  : BlockHeader)
      (w  : Bool)
      (chainId : UInt256 := ⟨1⟩)
      (fork : Fork := .Cancun)
        :
      Except EVM.ExecutionException (Std.TreeSet AccountAddress compare × AccountMap .EVM × UInt256 × Substate × Bool × ByteArray)
:=
  match fuel with
    | 0 => .error .OutOfFuel
    | fuel + 1 => do

  -- Zero-value and self-transfers leave `σ` unchanged (Yellow Paper Eq. 124–126, EIP-161).
  let σ₁ :=
    if v == ⟨0⟩ || s == r then σ
    else
      let σ'₁ :=
        match σ.get? r with
          | none => σ.insert r { (default : Account .EVM) with balance := v }
          | some acc => σ.insert r { acc with balance := acc.balance + v }
      match σ'₁.get? s with
        | none => σ'₁
        | some acc => σ'₁.insert s { acc with balance := acc.balance - v }

  -- EIP-161 touches `s` and `r` only when state modifications are permitted (`w = true`).
  let A₁ := if w then A.addTouchedAccount s |>.addTouchedAccount r else A

  let I : ExecutionEnv .EVM :=
    {
      codeOwner := r
      sender    := o
      gasPrice  := p.toNat
      calldata  := d
      source    := s
      weiValue  := v'
      depth     := e
      perm      := w
      code      :=
        match c with
          | ToExecute.Precompiled _ => default
          | ToExecute.Code code => code
      header    := H
      blobVersionedHashes := blobVersionedHashes
      chainId   := chainId
    }

  let (createdAccounts, z, σ'', g', A'', out) ←
    match c with
      | ToExecute.Precompiled p =>
        .ok (createdAccounts, applyPrecompile p σ₁ g A₁ I fork)
      | ToExecute.Code _ =>
        match Ξ fuel createdAccounts genesisBlockHeader blocks σ₁ σ₀ g A₁ I fork with
          | .error e =>
            if e == .OutOfFuel then .error .OutOfFuel
            else .ok (createdAccounts, false, σ, ⟨0⟩, A, .empty)
          | .ok res =>
            match res with
            | .revert g' o =>
              .ok (createdAccounts, false, σ, g', A, o)
            | .success (a, b, c, d) o =>
              .ok (a, true, b, c, d, o)

  let σ' := if z then σ'' else σ
  let A' := if z then A'' else A

  .ok (createdAccounts, σ', g', A', z, out)

end

/-- Single iteration of `X` at inner fuel `f`. -/
def Xstep (f : ℕ) (validJumps : Array UInt256) (evmState : State) (fork : Fork := .Cancun)
    : Except EVM.ExecutionException StepOutcome :=
  let instr := (decode evmState.toState.executionEnv.code evmState.pc).getD (.STOP, .none)
  let w := instr.1
  match X_Z validJumps w evmState fork with
  | .error e => .error e
  | .ok (evmState, cost₂) =>
    match step f cost₂ (some instr) evmState fork with
    | .error e => .error e
    | .ok evmState' =>
      match X_H evmState'.toMachineState w with
      | none => .ok (.continue evmState')
      | some o =>
        if w == .REVERT then
          .ok (.revert evmState'.gasAvailable o)
        else
          .ok (.success evmState' o)

theorem X_succ_eq_Xstep (f : ℕ) (validJumps : Array UInt256) (evmState : State)
    (fork : Fork := .Cancun) :
    X (f + 1) validJumps evmState fork =
      match Xstep f validJumps evmState fork with
      | .error e => .error e
      | .ok (.continue evmState') => X f validJumps evmState' fork
      | .ok (.success evmState' o) => .ok (.success evmState' o)
      | .ok (.revert g o) => .ok (.revert g o) := by
  rw [X.eq_def]
  unfold Xstep
  dsimp only
  cases X_Z validJumps
      ((decode evmState.toState.executionEnv.code evmState.pc).getD (.STOP, .none)).1
      evmState fork with
  | error e => rfl
  | ok zres =>
    rcases zres with ⟨s₁, cost₂⟩
    dsimp only
    cases step f cost₂
        (some ((decode evmState.toState.executionEnv.code evmState.pc).getD (.STOP, .none)))
        s₁ fork with
    | error e => rfl
    | ok evmState' =>
      dsimp only
      cases X_H evmState'.toMachineState
          ((decode evmState.toState.executionEnv.code evmState.pc).getD (.STOP, .none)).1 with
      | none => rfl
      | some o =>
        dsimp only
        cases ((decode evmState.toState.executionEnv.code evmState.pc).getD (.STOP, .none)).1 == .REVERT <;> rfl

open Std (TreeMap TreeSet)

/-- EIP-7702 domain-separation magic byte for authorization tuple signing. -/
def EIP7702_MAGIC : UInt8 := 0x05

/-- Signing digest `keccak256(0x05 || rlp([chain_id, address, nonce]))` for an EIP-7702 tuple. -/
def compute_auth_hash (tuple : AuthorizationTuple) : Option ByteArray :=
  match RLP (.𝕃 [.𝔹 (BE tuple.chainId.toNat), .𝔹 tuple.address.toByteArray, .𝔹 (BE tuple.nonce.toNat)]) with
  | none => none
  | some payload =>
    some (EvmYul.SpongeHash.Keccak256.keccak256 (ByteArray.mk #[EIP7702_MAGIC] ++ payload))

/-- Recovers the signing authority address of an EIP-7702 authorization tuple, enforcing low-`s`
and canonical `yParity ∈ {0, 1}`. -/
def recover_authority (tuple : AuthorizationTuple) : Option AccountAddress :=
  if tuple.yParity.toNat > 1 || tuple.r.size > 32 || tuple.s.size > 32 then
    none
  else
    let rNat := fromByteArrayBigEndian tuple.r
    let sNat := fromByteArrayBigEndian tuple.s
    if !(0 < rNat && rNat < secp256k1n && 0 < sNat && sNat ≤ secp256k1n / 2) then
      none
    else
      match compute_auth_hash tuple with
      | none => none
      | some authHash =>
        let r32 : ByteArray := ByteArray.mk (Array.replicate (32 - tuple.r.size) 0) ++ tuple.r
        let s32 : ByteArray := ByteArray.mk (Array.replicate (32 - tuple.s.size) 0) ++ tuple.s
        let vByte : ByteArray := ByteArray.mk #[UInt8.ofNat tuple.yParity.toNat]
        match ECDSARECOVER authHash vByte r32 s32 with
        | .error _ => none
        | .ok pubKey =>
          let addrBytes := (EvmYul.SpongeHash.Keccak256.keccak256 pubKey).extract 12 32
          some (AccountAddress.ofNat (fromByteArrayBigEndian addrBytes))

/-- Processes an EIP-7702 authorization list in order. Invalid tuples are skipped without
reverting prior tuples; once an authority is recovered, it remains warm in `A.accessedAccounts`
even if subsequent code or nonce checks fail. -/
def process_authorizations
    (currentChainId : UInt256)
    (σ : AccountMap .EVM)
    (A : Substate)
    (auths : List AuthorizationTuple) :
    (AccountMap .EVM × Substate) :=
  auths.foldl (init := (σ, A)) fun (σ, A) tuple =>
    if !(tuple.chainId == ⟨0⟩ || tuple.chainId == currentChainId) then
      (σ, A)
    else if tuple.nonce.toNat ≥ 2 ^ 64 - 1 then
      (σ, A)
    else if fromByteArrayBigEndian tuple.s > secp256k1n / 2 then
      (σ, A)
    else
      match recover_authority tuple with
      | none => (σ, A)
      | some authority =>
        let A := A.addAccessedAccount authority
        let acc := σ.getD authority default
        if !(acc.code.isEmpty || isDelegationDesignationCode acc.code) then
          (σ, A)
        else if tuple.nonce != acc.nonce then
          (σ, A)
        else
          let A :=
            if !(acc.nonce == ⟨0⟩ && acc.balance == ⟨0⟩ && acc.code.isEmpty) then
              { A with
                  refundBalance :=
                    A.refundBalance +
                      .ofNat (GasConstants.PER_EMPTY_ACCOUNT_COST - GasConstants.PER_AUTH_BASE_COST) }
            else A
          let newCode : ByteArray :=
            if tuple.address == 0 then .empty
            else ByteArray.mk #[0xef, 0x01, 0x00] ++ tuple.address.toByteArray
          let newAcc : Account .EVM :=
            { acc with
                code := newCode
                nonce := acc.nonce + ⟨1⟩
            }
          (σ.insert authority newAcc, A.addTouchedAccount authority)

/-- Transaction execution function `Υ` (Yellow Paper Section 6). -/
def Υ (fuel : ℕ)
  (σ : AccountMap .EVM)
  (H_f : ℕ)
  (H : BlockHeader)
  (genesisBlockHeader : BlockHeader)
  (blocks : ProcessedBlocks)
  (T : Transaction)
  (S_T : AccountAddress)
  (chainId : UInt256 := ⟨1⟩)
  (fork : Fork := .Cancun)
  : Except EVM.Exception (AccountMap .EVM × Substate × Bool × UInt256)
:=
  let g₀ : ℕ := EVM.intrinsicGas T fork
  let senderAccount := σ.getD S_T default
  let f :=
    match T with
      | .legacy t | .access t =>
            t.gasPrice - .ofNat H_f
      | .dynamic t | .blob t | .setCode t =>
            min t.maxPriorityFeePerGas (t.maxFeePerGas - .ofNat H_f)
  let p :=
    match T with
      | .legacy t | .access t => t.gasPrice
      | .dynamic _ | .blob _ | .setCode _ => f + .ofNat H_f
  let senderAccount :=
    { senderAccount with
        -- EIP-4844: blob fee is deducted upfront and burned regardless of transaction failure.
        balance := senderAccount.balance - T.base.gasLimit * p - .ofNat (calcBlobFee H T)
        nonce := senderAccount.nonce + ⟨1⟩
    }
  let σ₀ := σ.insert S_T senderAccount
  let accessList := T.getAccessList
  let AStar_K : List (AccountAddress × UInt256) := do
    let ⟨Eₐ, Eₛ⟩ ← accessList
    let eₛ ← Eₛ.toList
    pure (Eₐ, eₛ)
  let a :=
    A0.accessedAccounts.insert S_T
      |>.insert H.beneficiary
      |>.union <| Std.TreeSet.ofList (accessList.map Prod.fst) compare
  let g := .ofNat <| T.base.gasLimit.toNat - g₀
  let AStarₐ :=
    match T.base.recipient with
      | some t => a.insert t
      | none => a
  let AStar :=
    { A0 with accessedAccounts := AStarₐ, accessedStorageKeys := Std.TreeSet.ofList AStar_K Substate.storageKeysCmp }
  let (σ_auth, A_auth) :=
    match T with
    | .setCode t =>
      if fork.hasEIP7702 then
        process_authorizations chainId σ₀ AStar t.authorizationList
      else (σ₀, AStar)
    | _ => (σ₀, AStar)
  let createdAccounts : Std.TreeSet AccountAddress compare := .empty
  let execRes : Except EVM.Exception (AccountMap .EVM × UInt256 × Substate × Bool) :=
    match T.base.recipient with
      | none =>
        match
          Lambda fuel
            T.blobVersionedHashes
            createdAccounts
            genesisBlockHeader
            blocks
            σ_auth
            σ_auth
            A_auth
            S_T
            S_T
            g
            p
            T.base.value
            T.base.data
            ⟨0⟩
            none
            H
            true
            chainId
            fork
        with
          | .ok res => .ok (res.2.2.1, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2.1)
          | .error e => .error <| .ExecutionException e
      | some t =>
        let A_exec :=
          if fork.hasEIP7702 && (PrecompiledContract.ofAddress? t).isNone then
            match σ_auth.delegatedTarget? t with
            | some delegated => A_auth.addAccessedAccount delegated
            | none => A_auth
          else A_auth
        match
          Θ fuel
            T.blobVersionedHashes
            createdAccounts
            genesisBlockHeader
            blocks
            σ_auth
            σ_auth
            A_exec
            S_T
            S_T
            t
            (effectiveToExecute σ_auth t fork.hasEIP7702)
            g
            p
            T.base.value
            T.base.value
            T.base.data
            0
            H
            true
            chainId
            fork
        with
          | .ok res => .ok (res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1)
          | .error e => .error <| .ExecutionException e
  match execRes with
  | .error e => .error e
  | .ok res =>
    let (σ_P, g', A, z) := res
    let gStar := g' + min ((T.base.gasLimit - g') / ⟨5⟩) A.refundBalance
    let gStar :=
      if fork.hasEIP7623 then
        let floorGas := calldataFloorGas T
        let usedAfterRefund := T.base.gasLimit.toNat - gStar.toNat
        if usedAfterRefund < floorGas then
          UInt256.ofNat (T.base.gasLimit.toNat - floorGas)
        else gStar
      else gStar
    let σStar :=
      σ_P.increaseBalance .EVM S_T (gStar * p)
    let beneficiaryFee := (T.base.gasLimit - gStar) * f
    let (σStar', A) :=
      if beneficiaryFee != UInt256.ofNat 0 then
        (σStar.increaseBalance .EVM H.beneficiary beneficiaryFee, A.addTouchedAccount H.beneficiary)
      else (σStar, A)
    let σ' := A.selfDestructSet.foldl (fun state addr => state.erase addr) σStar'
    let deadAccounts := A.touchedAccounts.filter (State.dead σStar' ·)
    let σ' := deadAccounts.foldl (fun state addr => state.erase addr) σ'
    let σ' := σ'.map fun _ acc => { acc with tstorage := .empty }
    .ok (σ', A, z, T.base.gasLimit - gStar)

end EVM

end EvmYul
