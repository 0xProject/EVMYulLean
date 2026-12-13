import EvmYul.EVM.Proof.Execution
import EvmYul.Proof.Storage

/-! # Observations and frames

A correspondence proof between two executions never needs the whole post-state:
it needs to know *what an instruction can be observed to change*, and — far more
often — what it cannot. This file supplies both halves for the instructions whose
effects are localized: `SSTORE`, `MSTORE`, `MSTORE8`, `LOG0`–`LOG4`, `RETURN` and
`REVERT`.

The pattern throughout is a pair of theorems per instruction:

* a *step equation*, computing `EvmYul.EVM.step` on a state whose stack is
  explicitly `μ₀ :: μ₁ :: rest`, and
* *frame theorems*, reading each observation off that equation — the one
  component that moves, and the components that do not.

The step equations are stated for a state written `{ pre with stack := … }`
rather than for an arbitrary `pre` constrained by `pre.stack = …`. That is not
cosmetic: with the stack a literal, the `popₙ` in the operation's implementation
reduces, and the whole equation is closed by `rfl`. With the stack behind a
hypothesis it does not reduce, and the proof has to fight `X`'s `CREATE`/`CALL`
branches.
-/

namespace EvmYul.EVM.Proof.Observation

open EvmYul EvmYul.EVM EvmYul.EVM.Proof

/-! ## Post-states

`EvmYul.EVM.step` reaches the instructions treated here through three shapes of
combinator: one that rewrites the machine state, one that rewrites the shared
state, and one that appends a log. Naming the three post-states once means each
frame theorem is proved once for a whole family of instructions rather than
once per opcode. -/

/-- The post-state of an instruction that pops two words and rewrites only the
machine state: `MSTORE`, `MSTORE8`, `RETURN`, `REVERT`. -/
def afterMachineOp (gasCost : Nat) (pre : State)
    (op : MachineState → UInt256 → UInt256 → MachineState) (μ₀ μ₁ : UInt256)
    (rest : Stack UInt256) : State :=
  State.replaceStackAndIncrPC
    { stepPre gasCost pre with
        toMachineState := op (stepPre gasCost pre).toMachineState μ₀ μ₁ } rest

/-- The post-state of an instruction that pops two words and rewrites only the
shared state: `SSTORE`. -/
def afterStateOp (gasCost : Nat) (pre : State)
    (op : EvmYul.State .EVM → UInt256 → UInt256 → EvmYul.State .EVM) (μ₀ μ₁ : UInt256)
    (rest : Stack UInt256) : State :=
  State.replaceStackAndIncrPC
    { stepPre gasCost pre with toState := op (stepPre gasCost pre).toState μ₀ μ₁ } rest

/-- The post-state of `LOGₙ`, which pops the memory range plus `n` topics. -/
def afterLogOp (gasCost : Nat) (pre : State) (t : Array UInt256) (μ₀ μ₁ : UInt256)
    (rest : Stack UInt256) : State :=
  State.replaceStackAndIncrPC
    { stepPre gasCost pre with
        toSharedState := SharedState.logOp μ₀ μ₁ t (stepPre gasCost pre).toSharedState } rest

/-! ## Step equations

Each of these computes `step` on a state whose stack has the required depth. The
hypothesis form is the one a caller wants, but it is *derived*: the underlying
`rfl` needs the stack as a literal, which `hstack` supplies by rewriting `pre`
into `{ pre with stack := … }` first. -/

theorem step_MSTORE {fuel gasCost : Nat} {arg : Option (UInt256 × Nat)} {pre : State}
    {μ₀ μ₁ : UInt256} {rest : Stack UInt256} (hstack : pre.stack = μ₀ :: μ₁ :: rest) :
    EvmYul.EVM.step (fuel + 1) gasCost (some (.MSTORE, arg)) pre
      = .ok (afterMachineOp gasCost pre MachineState.mstore μ₀ μ₁ rest) := by
  conv => lhs; rw [show pre = { pre with stack := μ₀ :: μ₁ :: rest } by rw [← hstack]]
  rfl

theorem step_MSTORE8 {fuel gasCost : Nat} {arg : Option (UInt256 × Nat)} {pre : State}
    {μ₀ μ₁ : UInt256} {rest : Stack UInt256} (hstack : pre.stack = μ₀ :: μ₁ :: rest) :
    EvmYul.EVM.step (fuel + 1) gasCost (some (.MSTORE8, arg)) pre
      = .ok (afterMachineOp gasCost pre MachineState.mstore8 μ₀ μ₁ rest) := by
  conv => lhs; rw [show pre = { pre with stack := μ₀ :: μ₁ :: rest } by rw [← hstack]]
  rfl

theorem step_RETURN {fuel gasCost : Nat} {arg : Option (UInt256 × Nat)} {pre : State}
    {μ₀ μ₁ : UInt256} {rest : Stack UInt256} (hstack : pre.stack = μ₀ :: μ₁ :: rest) :
    EvmYul.EVM.step (fuel + 1) gasCost (some (.RETURN, arg)) pre
      = .ok (afterMachineOp gasCost pre MachineState.evmReturn μ₀ μ₁ rest) := by
  conv => lhs; rw [show pre = { pre with stack := μ₀ :: μ₁ :: rest } by rw [← hstack]]
  rfl

theorem step_REVERT {fuel gasCost : Nat} {arg : Option (UInt256 × Nat)} {pre : State}
    {μ₀ μ₁ : UInt256} {rest : Stack UInt256} (hstack : pre.stack = μ₀ :: μ₁ :: rest) :
    EvmYul.EVM.step (fuel + 1) gasCost (some (.REVERT, arg)) pre
      = .ok (afterMachineOp gasCost pre MachineState.evmRevert μ₀ μ₁ rest) := by
  conv => lhs; rw [show pre = { pre with stack := μ₀ :: μ₁ :: rest } by rw [← hstack]]
  rfl

theorem step_SSTORE {fuel gasCost : Nat} {arg : Option (UInt256 × Nat)} {pre : State}
    {μ₀ μ₁ : UInt256} {rest : Stack UInt256} (hstack : pre.stack = μ₀ :: μ₁ :: rest) :
    EvmYul.EVM.step (fuel + 1) gasCost (some (.SSTORE, arg)) pre
      = .ok (afterStateOp gasCost pre EvmYul.State.sstore μ₀ μ₁ rest) := by
  conv => lhs; rw [show pre = { pre with stack := μ₀ :: μ₁ :: rest } by rw [← hstack]]
  rfl

theorem step_LOG0 {fuel gasCost : Nat} {arg : Option (UInt256 × Nat)} {pre : State}
    {μ₀ μ₁ : UInt256} {rest : Stack UInt256} (hstack : pre.stack = μ₀ :: μ₁ :: rest) :
    EvmYul.EVM.step (fuel + 1) gasCost (some (.LOG0, arg)) pre
      = .ok (afterLogOp gasCost pre #[] μ₀ μ₁ rest) := by
  conv => lhs; rw [show pre = { pre with stack := μ₀ :: μ₁ :: rest } by rw [← hstack]]
  rfl

theorem step_LOG1 {fuel gasCost : Nat} {arg : Option (UInt256 × Nat)} {pre : State}
    {μ₀ μ₁ μ₂ : UInt256} {rest : Stack UInt256} (hstack : pre.stack = μ₀ :: μ₁ :: μ₂ :: rest) :
    EvmYul.EVM.step (fuel + 1) gasCost (some (.LOG1, arg)) pre
      = .ok (afterLogOp gasCost pre #[μ₂] μ₀ μ₁ rest) := by
  conv => lhs; rw [show pre = { pre with stack := μ₀ :: μ₁ :: μ₂ :: rest } by rw [← hstack]]
  rfl

theorem step_LOG2 {fuel gasCost : Nat} {arg : Option (UInt256 × Nat)} {pre : State}
    {μ₀ μ₁ μ₂ μ₃ : UInt256} {rest : Stack UInt256}
    (hstack : pre.stack = μ₀ :: μ₁ :: μ₂ :: μ₃ :: rest) :
    EvmYul.EVM.step (fuel + 1) gasCost (some (.LOG2, arg)) pre
      = .ok (afterLogOp gasCost pre #[μ₂, μ₃] μ₀ μ₁ rest) := by
  conv => lhs; rw [show pre = { pre with stack := μ₀ :: μ₁ :: μ₂ :: μ₃ :: rest } by rw [← hstack]]
  rfl

theorem step_LOG3 {fuel gasCost : Nat} {arg : Option (UInt256 × Nat)} {pre : State}
    {μ₀ μ₁ μ₂ μ₃ μ₄ : UInt256} {rest : Stack UInt256}
    (hstack : pre.stack = μ₀ :: μ₁ :: μ₂ :: μ₃ :: μ₄ :: rest) :
    EvmYul.EVM.step (fuel + 1) gasCost (some (.LOG3, arg)) pre
      = .ok (afterLogOp gasCost pre #[μ₂, μ₃, μ₄] μ₀ μ₁ rest) := by
  conv =>
    lhs
    rw [show pre = { pre with stack := μ₀ :: μ₁ :: μ₂ :: μ₃ :: μ₄ :: rest } by rw [← hstack]]
  rfl

theorem step_LOG4 {fuel gasCost : Nat} {arg : Option (UInt256 × Nat)} {pre : State}
    {μ₀ μ₁ μ₂ μ₃ μ₄ μ₅ : UInt256} {rest : Stack UInt256}
    (hstack : pre.stack = μ₀ :: μ₁ :: μ₂ :: μ₃ :: μ₄ :: μ₅ :: rest) :
    EvmYul.EVM.step (fuel + 1) gasCost (some (.LOG4, arg)) pre
      = .ok (afterLogOp gasCost pre #[μ₂, μ₃, μ₄, μ₅] μ₀ μ₁ rest) := by
  conv =>
    lhs
    rw [show pre = { pre with stack := μ₀ :: μ₁ :: μ₂ :: μ₃ :: μ₄ :: μ₅ :: rest } by rw [← hstack]]
  rfl

/-! ## Frames for machine-state instructions

`MSTORE`, `MSTORE8`, `RETURN` and `REVERT` all leave the world outside the
machine state completely alone, whatever `op` does. These are the theorems that
let a correspondence proof skip such an instruction on the state side. -/

section MachineOpFrame

variable {gasCost : Nat} {pre : State} {op : MachineState → UInt256 → UInt256 → MachineState}
  {μ₀ μ₁ : UInt256} {rest : Stack UInt256}

/-- **Unrelated accounts.** No machine-state instruction touches any account. -/
@[simp] theorem afterMachineOp_accountMap :
    (afterMachineOp gasCost pre op μ₀ μ₁ rest).accountMap = pre.accountMap := rfl

@[simp] theorem afterMachineOp_substate :
    (afterMachineOp gasCost pre op μ₀ μ₁ rest).substate = pre.substate := rfl

/-- **Logs.** No machine-state instruction emits a log. -/
@[simp] theorem afterMachineOp_logSeries :
    (afterMachineOp gasCost pre op μ₀ μ₁ rest).substate.logSeries = pre.substate.logSeries := rfl

@[simp] theorem afterMachineOp_executionEnv :
    (afterMachineOp gasCost pre op μ₀ μ₁ rest).executionEnv = pre.executionEnv := rfl

@[simp] theorem afterMachineOp_stack :
    (afterMachineOp gasCost pre op μ₀ μ₁ rest).stack = rest := rfl

@[simp] theorem afterMachineOp_pc :
    (afterMachineOp gasCost pre op μ₀ μ₁ rest).pc = pre.pc + UInt256.ofNat 1 := rfl

/-- The machine state is the whole of the effect. -/
@[simp] theorem afterMachineOp_toMachineState :
    (afterMachineOp gasCost pre op μ₀ μ₁ rest).toMachineState
      = op (stepPre gasCost pre).toMachineState μ₀ μ₁ := rfl

end MachineOpFrame

/-! ### `MSTORE` and `MSTORE8`

Memory is the only thing that moves, alongside the active-word count that prices
it. In particular neither writes return data: an `MSTORE` cannot be mistaken for
a halt. -/

section MemoryFrame

variable {gasCost : Nat} {pre : State} {μ₀ μ₁ : UInt256} {rest : Stack UInt256}

@[simp] theorem afterMachineOp_mstore_memory :
    (afterMachineOp gasCost pre MachineState.mstore μ₀ μ₁ rest).memory
      = (pre.toMachineState.writeWord μ₀ μ₁).memory := rfl

@[simp] theorem afterMachineOp_mstore_activeWords :
    (afterMachineOp gasCost pre MachineState.mstore μ₀ μ₁ rest).activeWords
      = UInt256.ofNat (MachineState.M pre.activeWords.toNat μ₀.toNat 32) := rfl

@[simp] theorem afterMachineOp_mstore_returnData :
    (afterMachineOp gasCost pre MachineState.mstore μ₀ μ₁ rest).returnData = pre.returnData := rfl

@[simp] theorem afterMachineOp_mstore_H_return :
    (afterMachineOp gasCost pre MachineState.mstore μ₀ μ₁ rest).H_return = pre.H_return := rfl

@[simp] theorem afterMachineOp_mstore8_activeWords :
    (afterMachineOp gasCost pre MachineState.mstore8 μ₀ μ₁ rest).activeWords
      = UInt256.ofNat (MachineState.M pre.activeWords.toNat μ₀.toNat 1) := rfl

@[simp] theorem afterMachineOp_mstore8_returnData :
    (afterMachineOp gasCost pre MachineState.mstore8 μ₀ μ₁ rest).returnData = pre.returnData := rfl

@[simp] theorem afterMachineOp_mstore8_H_return :
    (afterMachineOp gasCost pre MachineState.mstore8 μ₀ μ₁ rest).H_return = pre.H_return := rfl

end MemoryFrame

/-! ### `RETURN` and `REVERT`

Both publish a slice of memory as `H_return` and leave memory itself untouched.
They differ only in how `X` reads that slice back out, which is the next section. -/

section ReturnFrame

variable {gasCost : Nat} {pre : State} {μ₀ μ₁ : UInt256} {rest : Stack UInt256}

/-- `RETURN` publishes exactly the requested memory slice. -/
@[simp] theorem afterMachineOp_evmReturn_H_return :
    (afterMachineOp gasCost pre MachineState.evmReturn μ₀ μ₁ rest).H_return
      = pre.memory.readWithPadding μ₀.toNat μ₁.toNat := rfl

@[simp] theorem afterMachineOp_evmReturn_memory :
    (afterMachineOp gasCost pre MachineState.evmReturn μ₀ μ₁ rest).memory = pre.memory := rfl

/-- `REVERT` publishes the same slice as `RETURN`. -/
@[simp] theorem afterMachineOp_evmRevert_H_return :
    (afterMachineOp gasCost pre MachineState.evmRevert μ₀ μ₁ rest).H_return
      = pre.memory.readWithPadding μ₀.toNat μ₁.toNat := rfl

@[simp] theorem afterMachineOp_evmRevert_memory :
    (afterMachineOp gasCost pre MachineState.evmRevert μ₀ μ₁ rest).memory = pre.memory := rfl

/-- Neither halt refunds gas beyond the cost already charged, so the gas `X`
reports on a `REVERT` is the pre-state gas less this instruction's cost. -/
@[simp] theorem afterMachineOp_evmRevert_gasAvailable :
    (afterMachineOp gasCost pre MachineState.evmRevert μ₀ μ₁ rest).gasAvailable
      = pre.gasAvailable - UInt256.ofNat gasCost := rfl

end ReturnFrame

/-! ## Frames for `SSTORE`

`SSTORE` moves the shared state and nothing else: memory, return data and the
published halting data are all untouched. -/

section StateOpFrame

variable {gasCost : Nat} {pre : State}
  {op : EvmYul.State .EVM → UInt256 → UInt256 → EvmYul.State .EVM}
  {μ₀ μ₁ : UInt256} {rest : Stack UInt256}

@[simp] theorem afterStateOp_toState :
    (afterStateOp gasCost pre op μ₀ μ₁ rest).toState = op pre.toState μ₀ μ₁ := rfl

@[simp] theorem afterStateOp_memory :
    (afterStateOp gasCost pre op μ₀ μ₁ rest).memory = pre.memory := rfl

@[simp] theorem afterStateOp_returnData :
    (afterStateOp gasCost pre op μ₀ μ₁ rest).returnData = pre.returnData := rfl

@[simp] theorem afterStateOp_H_return :
    (afterStateOp gasCost pre op μ₀ μ₁ rest).H_return = pre.H_return := rfl

@[simp] theorem afterStateOp_stack :
    (afterStateOp gasCost pre op μ₀ μ₁ rest).stack = rest := rfl

/-- **Storage key locality, at the level of a step.** An `SSTORE` step is
invisible at every other key of the executing account. -/
theorem storageAt_afterStateOp_sstore_of_ne_key {k : UInt256} (h : μ₀ ≠ k) :
    (afterStateOp gasCost pre EvmYul.State.sstore μ₀ μ₁ rest).toState.storageAt
        pre.executionEnv.codeOwner k
      = pre.toState.storageAt pre.executionEnv.codeOwner k := by
  rw [afterStateOp_toState]
  exact EvmYul.State.storageAt_sstore_of_ne_key h

/-- **Unrelated accounts, at the level of a step.** An `SSTORE` step writes only
the executing account. -/
theorem lookupAccount_afterStateOp_sstore_of_ne {a : AccountAddress}
    (h : a ≠ pre.executionEnv.codeOwner) :
    (afterStateOp gasCost pre EvmYul.State.sstore μ₀ μ₁ rest).toState.lookupAccount a
      = pre.toState.lookupAccount a := by
  rw [afterStateOp_toState]
  exact EvmYul.State.lookupAccount_sstore_of_ne h

/-- An `SSTORE` step writes the key it was given. -/
theorem storageAt_afterStateOp_sstore_self {acc : Account .EVM}
    (hacc : pre.toState.lookupAccount pre.executionEnv.codeOwner = some acc) :
    (afterStateOp gasCost pre EvmYul.State.sstore μ₀ μ₁ rest).toState.storageAt
        pre.executionEnv.codeOwner μ₀
      = μ₁ := by
  rw [afterStateOp_toState]
  exact EvmYul.State.storageAt_sstore_self hacc

/-- **Logs.** `SSTORE` emits no log. -/
@[simp] theorem afterStateOp_sstore_logSeries :
    (afterStateOp gasCost pre EvmYul.State.sstore μ₀ μ₁ rest).substate.logSeries
      = pre.substate.logSeries := by
  show (EvmYul.State.sstore pre.toState μ₀ μ₁).substate.logSeries = _
  exact EvmYul.State.sstore_logSeries ..

end StateOpFrame

/-! ## Frames for `LOGₙ`

A log is *appended*: the entry carries the executing account, the topics popped
from the stack, and the memory slice. Nothing else in the substate moves, and no
account does. -/

section LogFrame

variable {gasCost : Nat} {pre : State} {t : Array UInt256} {μ₀ μ₁ : UInt256} {rest : Stack UInt256}

/-- **Logs.** `LOGₙ` appends exactly one entry, and it is this one. -/
@[simp] theorem afterLogOp_logSeries :
    (afterLogOp gasCost pre t μ₀ μ₁ rest).substate.logSeries
      = pre.substate.logSeries.push
          ⟨pre.executionEnv.codeOwner, t, pre.memory.readWithPadding μ₀.toNat μ₁.toNat⟩ := rfl

/-- **Unrelated accounts.** `LOGₙ` touches no account. -/
@[simp] theorem afterLogOp_accountMap :
    (afterLogOp gasCost pre t μ₀ μ₁ rest).accountMap = pre.accountMap := rfl

@[simp] theorem afterLogOp_memory :
    (afterLogOp gasCost pre t μ₀ μ₁ rest).memory = pre.memory := rfl

@[simp] theorem afterLogOp_returnData :
    (afterLogOp gasCost pre t μ₀ μ₁ rest).returnData = pre.returnData := rfl

@[simp] theorem afterLogOp_H_return :
    (afterLogOp gasCost pre t μ₀ μ₁ rest).H_return = pre.H_return := rfl

@[simp] theorem afterLogOp_executionEnv :
    (afterLogOp gasCost pre t μ₀ μ₁ rest).executionEnv = pre.executionEnv := rfl

@[simp] theorem afterLogOp_refundBalance :
    (afterLogOp gasCost pre t μ₀ μ₁ rest).substate.refundBalance
      = pre.substate.refundBalance := rfl

@[simp] theorem afterLogOp_accessedAccounts :
    (afterLogOp gasCost pre t μ₀ μ₁ rest).substate.accessedAccounts
      = pre.substate.accessedAccounts := rfl

@[simp] theorem afterLogOp_selfDestructSet :
    (afterLogOp gasCost pre t μ₀ μ₁ rest).substate.selfDestructSet
      = pre.substate.selfDestructSet := rfl

@[simp] theorem afterLogOp_stack :
    (afterLogOp gasCost pre t μ₀ μ₁ rest).stack = rest := rfl

/-- The log series only ever grows. -/
theorem afterLogOp_logSeries_size :
    (afterLogOp gasCost pre t μ₀ μ₁ rest).substate.logSeries.size
      = pre.substate.logSeries.size + 1 := by
  rw [afterLogOp_logSeries]; exact Array.size_push ..

end LogFrame

/-! ## Halting classification

`H` — mirrored from `X` in `EvmYul.EVM.Proof.Execution` — decides whether `X`
stops after an instruction. Storing to memory or storage and emitting a log all
continue; `RETURN` and `REVERT` halt, publishing `H_return`. -/

@[simp] theorem H_RETURN (μ : MachineState) : H μ .RETURN = some μ.H_return := rfl
@[simp] theorem H_REVERT (μ : MachineState) : H μ .REVERT = some μ.H_return := rfl
@[simp] theorem H_MSTORE (μ : MachineState) : H μ .MSTORE = none := rfl
@[simp] theorem H_MSTORE8 (μ : MachineState) : H μ .MSTORE8 = none := rfl
@[simp] theorem H_SSTORE (μ : MachineState) : H μ .SSTORE = none := rfl
@[simp] theorem H_LOG0 (μ : MachineState) : H μ .LOG0 = none := rfl
@[simp] theorem H_LOG1 (μ : MachineState) : H μ .LOG1 = none := rfl
@[simp] theorem H_LOG2 (μ : MachineState) : H μ .LOG2 = none := rfl
@[simp] theorem H_LOG3 (μ : MachineState) : H μ .LOG3 = none := rfl
@[simp] theorem H_LOG4 (μ : MachineState) : H μ .LOG4 = none := rfl

/-! ## `X`-level consequences

The step equations and `H` above compose with the decomposition theorems of
`EvmYul.EVM.Proof.Execution` to fix `X`'s result outright. These are the shapes a
`Ξ` correspondence proof consumes: the returned bytes are a named slice of the
pre-state's memory rather than an existential. -/

/-- A `RETURN` that `Z` accepts ends `X` with the memory slice it names. -/
theorem X_RETURN {fuel gasCost : Nat} {validJumps : Array UInt256} {pre mid : State}
    {arg : Option (UInt256 × Nat)} {μ₀ μ₁ : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.RETURN, arg))
    (hZ : Z validJumps .RETURN pre = .ok (mid, gasCost))
    (hstack : mid.stack = μ₀ :: μ₁ :: rest) :
    X (fuel + 2) validJumps pre
      = .ok (.success (afterMachineOp gasCost mid MachineState.evmReturn μ₀ μ₁ rest)
              (mid.memory.readWithPadding μ₀.toNat μ₁.toNat)) :=
  X_succ_of_halt hdec hZ (step_RETURN hstack) rfl (by simp)

/-- A `REVERT` that `Z` accepts ends `X` with the same slice, reported as a
revert carrying the gas left after the instruction was paid for. -/
theorem X_REVERT {fuel gasCost : Nat} {validJumps : Array UInt256} {pre mid : State}
    {arg : Option (UInt256 × Nat)} {μ₀ μ₁ : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.REVERT, arg))
    (hZ : Z validJumps .REVERT pre = .ok (mid, gasCost))
    (hstack : mid.stack = μ₀ :: μ₁ :: rest) :
    X (fuel + 2) validJumps pre
      = .ok (.revert (mid.gasAvailable - UInt256.ofNat gasCost)
              (mid.memory.readWithPadding μ₀.toNat μ₁.toNat)) :=
  X_succ_of_revert (fuel := fuel + 1) hdec hZ (step_REVERT hstack)
    (o := mid.memory.readWithPadding μ₀.toNat μ₁.toNat) rfl rfl

/-- `SSTORE`, `MSTORE`, `MSTORE8` and `LOGₙ` do not halt, so each is one
non-halting iteration of `X` and the run continues at one less fuel. -/
theorem xStepAt_SSTORE {fuel gasCost : Nat} {validJumps : Array UInt256} {pre mid : State}
    {arg : Option (UInt256 × Nat)} {μ₀ μ₁ : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.SSTORE, arg))
    (hZ : Z validJumps .SSTORE pre = .ok (mid, gasCost))
    (hstack : mid.stack = μ₀ :: μ₁ :: rest) :
    XStepAt validJumps (fuel + 1) gasCost pre
      (afterStateOp gasCost mid EvmYul.State.sstore μ₀ μ₁ rest) := by
  refine ⟨mid, ?_, ?_, ?_⟩
  · rw [hdec]; exact hZ
  · rw [hdec]; exact step_SSTORE hstack
  · rw [hdec]; simp

theorem xStepAt_MSTORE {fuel gasCost : Nat} {validJumps : Array UInt256} {pre mid : State}
    {arg : Option (UInt256 × Nat)} {μ₀ μ₁ : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.MSTORE, arg))
    (hZ : Z validJumps .MSTORE pre = .ok (mid, gasCost))
    (hstack : mid.stack = μ₀ :: μ₁ :: rest) :
    XStepAt validJumps (fuel + 1) gasCost pre
      (afterMachineOp gasCost mid MachineState.mstore μ₀ μ₁ rest) := by
  refine ⟨mid, ?_, ?_, ?_⟩
  · rw [hdec]; exact hZ
  · rw [hdec]; exact step_MSTORE hstack
  · rw [hdec]; simp

theorem xStepAt_LOG0 {fuel gasCost : Nat} {validJumps : Array UInt256} {pre mid : State}
    {arg : Option (UInt256 × Nat)} {μ₀ μ₁ : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.LOG0, arg))
    (hZ : Z validJumps .LOG0 pre = .ok (mid, gasCost))
    (hstack : mid.stack = μ₀ :: μ₁ :: rest) :
    XStepAt validJumps (fuel + 1) gasCost pre (afterLogOp gasCost mid #[] μ₀ μ₁ rest) := by
  refine ⟨mid, ?_, ?_, ?_⟩
  · rw [hdec]; exact hZ
  · rw [hdec]; exact step_LOG0 hstack
  · rw [hdec]; simp

theorem xStepAt_MSTORE8 {fuel gasCost : Nat} {validJumps : Array UInt256} {pre mid : State}
    {arg : Option (UInt256 × Nat)} {μ₀ μ₁ : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.MSTORE8, arg))
    (hZ : Z validJumps .MSTORE8 pre = .ok (mid, gasCost))
    (hstack : mid.stack = μ₀ :: μ₁ :: rest) :
    XStepAt validJumps (fuel + 1) gasCost pre
      (afterMachineOp gasCost mid MachineState.mstore8 μ₀ μ₁ rest) := by
  refine ⟨mid, ?_, ?_, ?_⟩
  · rw [hdec]; exact hZ
  · rw [hdec]; exact step_MSTORE8 hstack
  · rw [hdec]; simp

theorem xStepAt_LOG1 {fuel gasCost : Nat} {validJumps : Array UInt256} {pre mid : State}
    {arg : Option (UInt256 × Nat)} {μ₀ μ₁ μ₂ : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.LOG1, arg))
    (hZ : Z validJumps .LOG1 pre = .ok (mid, gasCost))
    (hstack : mid.stack = μ₀ :: μ₁ :: μ₂ :: rest) :
    XStepAt validJumps (fuel + 1) gasCost pre (afterLogOp gasCost mid #[μ₂] μ₀ μ₁ rest) := by
  refine ⟨mid, ?_, ?_, ?_⟩
  · rw [hdec]; exact hZ
  · rw [hdec]; exact step_LOG1 hstack
  · rw [hdec]; simp

theorem xStepAt_LOG2 {fuel gasCost : Nat} {validJumps : Array UInt256} {pre mid : State}
    {arg : Option (UInt256 × Nat)} {μ₀ μ₁ μ₂ μ₃ : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.LOG2, arg))
    (hZ : Z validJumps .LOG2 pre = .ok (mid, gasCost))
    (hstack : mid.stack = μ₀ :: μ₁ :: μ₂ :: μ₃ :: rest) :
    XStepAt validJumps (fuel + 1) gasCost pre (afterLogOp gasCost mid #[μ₂, μ₃] μ₀ μ₁ rest) := by
  refine ⟨mid, ?_, ?_, ?_⟩
  · rw [hdec]; exact hZ
  · rw [hdec]; exact step_LOG2 hstack
  · rw [hdec]; simp

theorem xStepAt_LOG3 {fuel gasCost : Nat} {validJumps : Array UInt256} {pre mid : State}
    {arg : Option (UInt256 × Nat)} {μ₀ μ₁ μ₂ μ₃ μ₄ : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.LOG3, arg))
    (hZ : Z validJumps .LOG3 pre = .ok (mid, gasCost))
    (hstack : mid.stack = μ₀ :: μ₁ :: μ₂ :: μ₃ :: μ₄ :: rest) :
    XStepAt validJumps (fuel + 1) gasCost pre
      (afterLogOp gasCost mid #[μ₂, μ₃, μ₄] μ₀ μ₁ rest) := by
  refine ⟨mid, ?_, ?_, ?_⟩
  · rw [hdec]; exact hZ
  · rw [hdec]; exact step_LOG3 hstack
  · rw [hdec]; simp

theorem xStepAt_LOG4 {fuel gasCost : Nat} {validJumps : Array UInt256} {pre mid : State}
    {arg : Option (UInt256 × Nat)} {μ₀ μ₁ μ₂ μ₃ μ₄ μ₅ : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.LOG4, arg))
    (hZ : Z validJumps .LOG4 pre = .ok (mid, gasCost))
    (hstack : mid.stack = μ₀ :: μ₁ :: μ₂ :: μ₃ :: μ₄ :: μ₅ :: rest) :
    XStepAt validJumps (fuel + 1) gasCost pre
      (afterLogOp gasCost mid #[μ₂, μ₃, μ₄, μ₅] μ₀ μ₁ rest) := by
  refine ⟨mid, ?_, ?_, ?_⟩
  · rw [hdec]; exact hZ
  · rw [hdec]; exact step_LOG4 hstack
  · rw [hdec]; simp

end EvmYul.EVM.Proof.Observation
