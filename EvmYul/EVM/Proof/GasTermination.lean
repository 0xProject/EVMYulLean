import EvmYul.EVM.Semantics
import EvmYul.EVM.Proof.Fuel
import EvmYul.Proof.UInt256

/-!
# Extrinsic Gas-Bounded Termination for the EVM Interpreter

Every non-halting valid EVM opcode charges strictly positive gas (`C'_pos_of_non_halting`),
every message-call opcode passes strictly less gas to its child frame than it charges the parent
(`Ccallgas_lt_Ccall`), every precompiled contract never increases available gas
(`applyPrecompile_gas_le`), and every non-call/non-create opcode in `EvmYul.step` preserves
`gasAvailable` (`evm_step_preserves_gas_of_not_call_create`).

By induction on fuel, available gas never increases across `X`, `Ξ`, `Θ`, and `Lambda` and
strictly decreases across every non-halting iteration of `X`. By strong induction on available
gas, supplying `gas + 2 < f` (for `X`), `gas + 3 < f` (for `Ξ`), and `gas + 4 < f` (for `Θ`,
`Lambda`, and `Υ`) guarantees the interpreter never returns `OutOfFuel`. This yields total,
fuel-free wrappers `Ξ_total` and `Υ_total` equivalent to `XiExec` and `UpsilonExec`.
-/

namespace EvmYul.EVM.Proof

open EvmYul EvmYul.EVM

/-! ## Arithmetic and gas-schedule lower bounds -/

private theorem uint256_zero_toNat : (⟨0⟩ : UInt256).toNat = 0 := by
  simp [UInt256.toNat]

private theorem uint256_ofNat_zero_toNat : (UInt256.ofNat 0).toNat = 0 := by
  simp [UInt256.ofNat, UInt256.toNat]

private theorem uint256_ofNat_ite_zero_sub_le (p : Prop) [Decidable p]
    {g₁ g : UInt256} (c : Nat) (hgas : g₁.toNat ≤ g.toNat) :
    (UInt256.ofNat (if p then 0 else g₁.toNat - c)).toNat ≤ g.toNat := by
  by_cases hp : p
  · rw [ite_eq_left hp, uint256_ofNat_zero_toNat]; exact Nat.zero_le _
  · rw [ite_eq_right hp, UInt256.toNat_ofNat_of_lt
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt hgas g.toNat_lt_size))]
    exact Nat.le_trans (Nat.sub_le _ _) hgas

private theorem uint256_sub_ofNat_toNat_eq (g : UInt256) (cost : Nat) (h : cost ≤ g.toNat) :
    (g - UInt256.ofNat cost).toNat = g.toNat - cost := by
  have hlt : cost < UInt256.size := Nat.lt_of_le_of_lt h g.toNat_lt_size
  have hcost : (UInt256.ofNat cost).toNat = cost := UInt256.toNat_ofNat_of_lt hlt
  rw [UInt256.sub_toNat_of_le (by rw [hcost]; exact h), hcost]

private theorem uint256_sub_ofNat_toNat_le (g : UInt256) (cost : Nat) (h : cost ≤ g.toNat) :
    (g - UInt256.ofNat cost).toNat ≤ g.toNat := by
  rw [uint256_sub_ofNat_toNat_eq g cost h]
  exact Nat.sub_le _ _

private theorem ofUInt256_ofNat_accountAddress (a : AccountAddress) :
    AccountAddress.ofUInt256 (UInt256.ofNat a.val) = a := by
  apply Fin.ext
  unfold AccountAddress.ofUInt256
  change ((UInt256.ofNat a.val).toNat % AccountAddress.size) % AccountAddress.size = a.val
  have hlt1 : a.val < AccountAddress.size := a.isLt
  have hlt2 : AccountAddress.size < UInt256.size := by decide
  rw [UInt256.toNat_ofNat_of_lt (Nat.lt_trans hlt1 hlt2),
    Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt1]

private theorem beq_outOfFuel_eq_false {e : EVM.ExecutionException} (h : e ≠ .OutOfFuel) :
    (e == .OutOfFuel) = false := by
  cases e <;> first | exact absurd rfl h | rfl

theorem L_lt_of_pos {g cost : Nat} (hg : 0 < g) (hcost : 0 < cost) :
    L (g - cost) < g := by
  unfold L
  omega

private theorem Caccess_ge (a : AccountAddress) (A : Substate) :
    GasConstants.Gwarmaccess ≤ Caccess a A := by
  unfold Caccess GasConstants.Gwarmaccess GasConstants.Gcoldaccountaccess
  split <;> omega

private theorem Cextra_ge (t r : AccountAddress) (val : UInt256)
    (σ : AccountMap .EVM) (A : Substate) (fork : Fork) :
    GasConstants.Gwarmaccess + Cxfer val ≤ Cextra t r val σ A fork := by
  have hacc := Caccess_ge t A
  unfold Cextra
  omega

private theorem Ccallgas_add_le_Ccall (t r : AccountAddress) (val g : UInt256)
    (σ : AccountMap .EVM) (μ : MachineState) (A : Substate) (fork : Fork) :
    Ccallgas t r val g σ μ A fork + GasConstants.Gwarmaccess ≤
      Ccall t r val g σ μ A fork := by
  have hextra := Cextra_ge t r val σ A fork
  simp only [Ccallgas, Ccall, Cxfer, GasConstants.Gwarmaccess, GasConstants.Gcallvalue,
    GasConstants.Gcallstipend] at hextra ⊢
  by_cases hv : val = ⟨0⟩
  · subst hv
    simp only [↓reduceIte, bne_self_eq_false, Bool.false_eq_true] at hextra ⊢
    omega
  · have hne : (val != ⟨0⟩) = true := bne_iff_ne.mpr hv
    simp only [hv, hne, ↓reduceIte] at hextra ⊢
    omega

theorem Ccallgas_lt_Ccall (t r : AccountAddress) (val g : UInt256)
    (σ : AccountMap .EVM) (μ : MachineState) (A : Substate) (fork : Fork := .Cancun) :
    Ccallgas t r val g σ μ A fork < Ccall t r val g σ μ A fork := by
  have h := Ccallgas_add_le_Ccall t r val g σ μ A fork
  unfold GasConstants.Gwarmaccess at h
  omega

private theorem Ccall_pos (t r : AccountAddress) (val g : UInt256)
    (σ : AccountMap .EVM) (μ : MachineState) (A : Substate) (fork : Fork) :
    0 < Ccall t r val g σ μ A fork := by
  have h := Ccallgas_lt_Ccall t r val g σ μ A fork
  omega

/-! ## Strict positivity of `C'` on all non-halting valid opcodes -/

private theorem csstorePure_pos (fork : Fork) (v₀ v v' : UInt256) (isWarm : Bool) :
    0 < CsstorePure fork v₀ v v' isWarm := by
  unfold CsstorePure GasConstants.Gwarmaccess GasConstants.Gsset GasConstants.Gsreset
  dsimp only
  refine Nat.lt_of_lt_of_le ?_ (Nat.le_add_left _ _)
  split
  · omega
  · split <;> omega

private theorem C'_pos_StopArith (s : State) (a : Operation.SAOp .EVM) (fork : Fork)
    (h : Operation.StopArith a ≠ .STOP) :
    0 < C' s (.StopArith a) fork := by
  cases a with
  | STOP => exact absurd rfl h
  | EXP =>
    unfold C'
    dsimp only
    exact Nat.lt_of_lt_of_le (by decide : 0 < GasConstants.Gexp) (cexpPure_ge_gexp _)
  | ADD | MUL | SUB | DIV | SDIV | MOD | SMOD | ADDMOD | MULMOD | SIGNEXTEND =>
    exact Nat.zero_lt_succ _

private theorem C'_pos_CompBit (s : State) (c : Operation.CBLOp .EVM) (fork : Fork) :
    0 < C' s (.CompBit c) fork := by
  cases c <;> exact Nat.zero_lt_succ _

private theorem C'_pos_Keccak (s : State) (k : Operation.KOp .EVM) (fork : Fork) :
    0 < C' s (.Keccak k) fork := by
  cases k
  unfold C' Ckeccak256Pure GasConstants.Gkeccak256
  dsimp only
  omega

private theorem C'_pos_Env (s : State) (e : Operation.EOp .EVM) (fork : Fork) :
    0 < C' s (.Env e) fork := by
  cases e with
  | ADDRESS | ORIGIN | CALLER | CALLVALUE | CALLDATALOAD | CALLDATASIZE
  | CODESIZE | GASPRICE | RETURNDATASIZE =>
    exact Nat.zero_lt_succ _
  | CALLDATACOPY | CODECOPY | RETURNDATACOPY =>
    unfold C' CcopyPure GasConstants.Gverylow
    dsimp only
    omega
  | BALANCE | EXTCODESIZE | EXTCODEHASH | EXTCODECOPY =>
    simp only [C', Caccess, GasConstants.Gwarmaccess, GasConstants.Gcoldaccountaccess]
    split <;> omega

private theorem C'_pos_Block (s : State) (b : Operation.BOp .EVM) (fork : Fork) :
    0 < C' s (.Block b) fork := by
  cases b <;> exact Nat.zero_lt_succ _

private theorem C'_pos_StackMemFlow (s : State) (m : Operation.SMSFOp .EVM) (fork : Fork) :
    0 < C' s (.StackMemFlow m) fork := by
  cases m with
  | POP | MLOAD | MSTORE | MSTORE8 | JUMP | JUMPI | PC | MSIZE | GAS | JUMPDEST | TLOAD | TSTORE =>
    exact Nat.zero_lt_succ _
  | SLOAD =>
    unfold C' Csload
    exact csloadPure_pos _ _
  | SSTORE =>
    unfold C' Csstore
    exact csstorePure_pos _ _ _ _ _
  | MCOPY =>
    unfold C' CcopyPure GasConstants.Gverylow
    dsimp only
    omega

private theorem C'_pos_Push (s : State) (p : Operation.POp) (fork : Fork) :
    0 < C' s (.Push p) fork := by
  cases p <;> exact Nat.zero_lt_succ _

private theorem C'_pos_Dup (s : State) (d : Operation.DOp) (fork : Fork) :
    0 < C' s (.Dup d) fork := by
  cases d <;> exact Nat.zero_lt_succ _

private theorem C'_pos_Exchange (s : State) (e : Operation.ExOp) (fork : Fork) :
    0 < C' s (.Exchange e) fork := by
  cases e <;> exact Nat.zero_lt_succ _

private theorem C'_pos_Log (s : State) (l : Operation.LOp .EVM) (fork : Fork) :
    0 < C' s (.Log l) fork := by
  cases l <;> (unfold C' ClogPure GasConstants.Glog; dsimp only; omega)

private theorem C'_pos_System (s : State) (sys : Operation.SOp .EVM) (fork : Fork)
    (hδ : δ (.System sys) ≠ none)
    (hnh : Operation.System sys ∉ ([.STOP, .RETURN, .REVERT, .SELFDESTRUCT] : List (Operation .EVM))) :
    0 < C' s (.System sys) fork := by
  cases sys with
  | CREATE | CREATE2 =>
    unfold C' GasConstants.Gcreate
    dsimp only
    omega
  | CALL | CALLCODE | DELEGATECALL | STATICCALL =>
    unfold C'
    dsimp only
    exact Ccall_pos _ _ _ _ _ _ _ _
  | RETURN => exact absurd (by simp) hnh
  | REVERT => exact absurd (by simp) hnh
  | SELFDESTRUCT => exact absurd (by simp) hnh
  | INVALID => exact absurd rfl hδ

theorem C'_pos_of_non_halting (s : State) (w : Operation .EVM) (fork : Fork := .Cancun)
    (hδ : δ w ≠ none)
    (hnh : w ∉ ([.STOP, .RETURN, .REVERT, .SELFDESTRUCT] : List (Operation .EVM))) :
    0 < C' s w fork := by
  cases w with
  | StopArith a =>
    exact C'_pos_StopArith s a fork fun h => hnh (by rw [h]; simp)
  | CompBit c => exact C'_pos_CompBit s c fork
  | Keccak k => exact C'_pos_Keccak s k fork
  | Env e => exact C'_pos_Env s e fork
  | Block b => exact C'_pos_Block s b fork
  | StackMemFlow m => exact C'_pos_StackMemFlow s m fork
  | Push p => exact C'_pos_Push s p fork
  | Dup d => exact C'_pos_Dup s d fork
  | Exchange e => exact C'_pos_Exchange s e fork
  | Log l => exact C'_pos_Log s l fork
  | System sys => exact C'_pos_System s sys fork hδ hnh

/-! ## Gas preservation and non-`OutOfFuel` for `EvmYul.step` -/

private theorem execUnOp_ok_gas (f : Primop.Unary) {s s' : State}
    (h : execUnOp f s = .ok s') : s'.gasAvailable = s.gasAvailable := by
  unfold execUnOp at h
  cases hpop : s.stack.pop with
  | none => rw [hpop] at h; cases h
  | some p => rcases p with ⟨st, μ₀⟩; rw [hpop] at h; cases h; rfl

private theorem execBinOp_ok_gas (f : Primop.Binary) {s s' : State}
    (h : execBinOp f s = .ok s') : s'.gasAvailable = s.gasAvailable := by
  unfold execBinOp at h
  cases hpop : s.stack.pop2 with
  | none => rw [hpop] at h; cases h
  | some p => rcases p with ⟨st, μ₀, μ₁⟩; rw [hpop] at h; cases h; rfl

private theorem execTriOp_ok_gas (f : Primop.Ternary) {s s' : State}
    (h : execTriOp f s = .ok s') : s'.gasAvailable = s.gasAvailable := by
  unfold execTriOp at h
  cases hpop : s.stack.pop3 with
  | none => rw [hpop] at h; cases h
  | some p => rcases p with ⟨st, μ₀, μ₁, μ₂⟩; rw [hpop] at h; cases h; rfl

private theorem executionEnvOp_ok_gas (op : ExecutionEnv .EVM → UInt256) {s s' : State}
    (h : executionEnvOp op s = .ok s') : s'.gasAvailable = s.gasAvailable := by
  unfold executionEnvOp at h; cases h; rfl

private theorem unaryExecutionEnvOp_ok_gas (op : ExecutionEnv .EVM → UInt256 → UInt256) {s s' : State}
    (h : unaryExecutionEnvOp op s = .ok s') : s'.gasAvailable = s.gasAvailable := by
  unfold unaryExecutionEnvOp at h
  cases hpop : s.stack.pop with
  | none => rw [hpop] at h; cases h
  | some p => rcases p with ⟨st, μ₀⟩; rw [hpop] at h; cases h; rfl

private theorem machineStateOp_ok_gas (op : MachineState → UInt256) {s s' : State}
    (h : machineStateOp op s = .ok s') : s'.gasAvailable = s.gasAvailable := by
  unfold machineStateOp at h; cases h; rfl

private theorem binaryMachineStateOp_ok_gas (op : MachineState → UInt256 → UInt256 → MachineState)
    (hop : ∀ μ a b, (op μ a b).gasAvailable = μ.gasAvailable) {s s' : State}
    (h : binaryMachineStateOp op s = .ok s') : s'.gasAvailable = s.gasAvailable := by
  unfold binaryMachineStateOp at h
  cases hpop : s.stack.pop2 with
  | none => rw [hpop] at h; cases h
  | some p => rcases p with ⟨st, μ₀, μ₁⟩; rw [hpop] at h; cases h; exact hop _ _ _

private theorem binaryMachineStateOp'_ok_gas (op : MachineState → UInt256 → UInt256 → UInt256 × MachineState)
    (hop : ∀ μ a b, (op μ a b).2.gasAvailable = μ.gasAvailable) {s s' : State}
    (h : binaryMachineStateOp' op s = .ok s') : s'.gasAvailable = s.gasAvailable := by
  unfold binaryMachineStateOp' at h
  cases hpop : s.stack.pop2 with
  | none => rw [hpop] at h; cases h
  | some p => rcases p with ⟨st, μ₀, μ₁⟩; rw [hpop] at h; cases h; exact hop _ _ _

private theorem ternaryMachineStateOp_ok_gas (op : MachineState → UInt256 → UInt256 → UInt256 → MachineState)
    (hop : ∀ μ a b c, (op μ a b c).gasAvailable = μ.gasAvailable) {s s' : State}
    (h : ternaryMachineStateOp op s = .ok s') : s'.gasAvailable = s.gasAvailable := by
  unfold ternaryMachineStateOp at h
  cases hpop : s.stack.pop3 with
  | none => rw [hpop] at h; cases h
  | some p => rcases p with ⟨st, μ₀, μ₁, μ₂⟩; rw [hpop] at h; cases h; exact hop _ _ _ _

private theorem binaryStateOp_ok_gas (op : EvmYul.State .EVM → UInt256 → UInt256 → EvmYul.State .EVM)
    {s s' : State} (h : binaryStateOp op s = .ok s') : s'.gasAvailable = s.gasAvailable := by
  unfold binaryStateOp at h
  cases hpop : s.stack.pop2 with
  | none => rw [hpop] at h; cases h
  | some p => rcases p with ⟨st, μ₀, μ₁⟩; rw [hpop] at h; cases h; rfl

private theorem stateOp_ok_gas (op : EvmYul.State .EVM → UInt256) {s s' : State}
    (h : stateOp op s = .ok s') : s'.gasAvailable = s.gasAvailable := by
  unfold stateOp at h; cases h; rfl

private theorem unaryStateOp_ok_gas (op : EvmYul.State .EVM → UInt256 → EvmYul.State .EVM × UInt256)
    {s s' : State} (h : unaryStateOp op s = .ok s') : s'.gasAvailable = s.gasAvailable := by
  unfold unaryStateOp at h
  cases hpop : s.stack.pop with
  | none => rw [hpop] at h; cases h
  | some p => rcases p with ⟨st, μ₀⟩; rw [hpop] at h; cases h; rfl

private theorem ternaryCopyOp_ok_gas (op : SharedState .EVM → UInt256 → UInt256 → UInt256 → SharedState .EVM)
    (hop : ∀ ss a b c, (op ss a b c).gasAvailable = ss.gasAvailable) {s s' : State}
    (h : ternaryCopyOp op s = .ok s') : s'.gasAvailable = s.gasAvailable := by
  unfold ternaryCopyOp at h
  cases hpop : s.stack.pop3 with
  | none => rw [hpop] at h; cases h
  | some p => rcases p with ⟨st, μ₀, μ₁, μ₂⟩; rw [hpop] at h; cases h; exact hop _ _ _ _

private theorem quaternaryCopyOp_ok_gas
    (op : SharedState .EVM → UInt256 → UInt256 → UInt256 → UInt256 → SharedState .EVM)
    (hop : ∀ ss a b c d, (op ss a b c d).gasAvailable = ss.gasAvailable) {s s' : State}
    (h : quaternaryCopyOp op s = .ok s') : s'.gasAvailable = s.gasAvailable := by
  unfold quaternaryCopyOp at h
  cases hpop : s.stack.pop4 with
  | none => rw [hpop] at h; cases h
  | some p => rcases p with ⟨st, μ₀, μ₁, μ₂, μ₃⟩; rw [hpop] at h; cases h; exact hop _ _ _ _ _

private theorem log0Op_ok_gas {s s' : State} (h : log0Op s = .ok s') :
    s'.gasAvailable = s.gasAvailable := by
  unfold log0Op at h
  cases hpop : s.stack.pop2 with
  | none => rw [hpop] at h; cases h
  | some p => rcases p with ⟨st, μ₀, μ₁⟩; rw [hpop] at h; cases h; rfl

private theorem log1Op_ok_gas {s s' : State} (h : log1Op s = .ok s') :
    s'.gasAvailable = s.gasAvailable := by
  unfold log1Op at h
  cases hpop : s.stack.pop3 with
  | none => rw [hpop] at h; cases h
  | some p => rcases p with ⟨st, μ₀, μ₁, μ₂⟩; rw [hpop] at h; cases h; rfl

private theorem log2Op_ok_gas {s s' : State} (h : log2Op s = .ok s') :
    s'.gasAvailable = s.gasAvailable := by
  unfold log2Op at h
  cases hpop : s.stack.pop4 with
  | none => rw [hpop] at h; cases h
  | some p => rcases p with ⟨st, μ₀, μ₁, μ₂, μ₃⟩; rw [hpop] at h; cases h; rfl

private theorem log3Op_ok_gas {s s' : State} (h : log3Op s = .ok s') :
    s'.gasAvailable = s.gasAvailable := by
  unfold log3Op at h
  cases hpop : s.stack.pop5 with
  | none => rw [hpop] at h; cases h
  | some p => rcases p with ⟨st, μ₀, μ₁, μ₂, μ₃, μ₄⟩; rw [hpop] at h; cases h; rfl

private theorem log4Op_ok_gas {s s' : State} (h : log4Op s = .ok s') :
    s'.gasAvailable = s.gasAvailable := by
  unfold log4Op at h
  cases hpop : s.stack.pop6 with
  | none => rw [hpop] at h; cases h
  | some p => rcases p with ⟨st, μ₀, μ₁, μ₂, μ₃, μ₄, μ₅⟩; rw [hpop] at h; cases h; rfl

private theorem dup_ok_gas (n : Nat) {s s' : State} (h : EvmYul.dup n s = .ok s') :
    s'.gasAvailable = s.gasAvailable := by
  unfold EvmYul.dup at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · cases h

private theorem swap_ok_gas (n : Nat) {s s' : State} (h : EvmYul.swap n s = .ok s') :
    s'.gasAvailable = s.gasAvailable := by
  unfold EvmYul.swap at h
  dsimp only at h
  split at h
  · cases h; rfl
  · cases h

private theorem step_RETURNDATACOPY_eq (arg : Option (UInt256 × Nat)) (s : State) :
    EvmYul.step (τ := .EVM) .RETURNDATACOPY arg s =
      match s.stack.pop3 with
      | some ⟨stack', μ₀, μ₁, μ₂⟩ =>
        if μ₁.toNat + μ₂.toNat > s.returnData.size then
          .error .InvalidMemoryAccess
        else
          let mState' := s.toMachineState.returndatacopy μ₀ μ₁ μ₂
          let evmState' := { s with toMachineState := mState' }
          .ok <| evmState'.replaceStackAndIncrPC stack'
      | _ => .error .StackUnderflow := rfl

private theorem step_POP_eq (arg : Option (UInt256 × Nat)) (s : State) :
    EvmYul.step (τ := .EVM) .POP arg s =
      match s.stack.pop with
      | some ⟨st, _⟩ => .ok <| s.replaceStackAndIncrPC st
      | _ => .error .StackUnderflow := rfl

private theorem step_MLOAD_eq (arg : Option (UInt256 × Nat)) (s : State) :
    EvmYul.step (τ := .EVM) .MLOAD arg s =
      match s.stack.pop with
      | some ⟨st, μ₀⟩ => Id.run do
        let (v, mState') := s.toMachineState.mload μ₀
        let evmState' := { s with toMachineState := mState' }
        .ok <| evmState'.replaceStackAndIncrPC (st.push v)
      | _ => .error .StackUnderflow := rfl

private theorem step_JUMP_eq (arg : Option (UInt256 × Nat)) (s : State) :
    EvmYul.step (τ := .EVM) .JUMP arg s =
      match s.stack.pop with
      | some ⟨stack, μ₀⟩ => .ok <| { s with pc := μ₀, stack := stack }
      | _ => .error .StackUnderflow := rfl

private theorem step_JUMPI_eq (arg : Option (UInt256 × Nat)) (s : State) :
    EvmYul.step (τ := .EVM) .JUMPI arg s =
      match s.stack.pop2 with
      | some ⟨stack, μ₀, μ₁⟩ =>
        .ok <| { s with pc := if μ₁ != ⟨0⟩ then μ₀ else s.pc + ⟨1⟩, stack := stack }
      | _ => .error .StackUnderflow := rfl

private theorem step_SELFDESTRUCT_eq (arg : Option (UInt256 × Nat)) (s : State) :
    EvmYul.step (τ := .EVM) .SELFDESTRUCT arg s =
      match s.stack.pop with
      | some ⟨st, a⟩ =>
        let st' := s.toState.selfDestruct (AccountAddress.ofUInt256 a)
        let evmState' := { s with toState := st' }
        .ok <| evmState'.replaceStackAndIncrPC st
      | _ => .error .StackUnderflow := rfl

private theorem evm_step_gas_StopArith (a : Operation.SAOp .EVM) (arg : Option (UInt256 × Nat))
    {s s' : State} (h : EvmYul.step (τ := .EVM) (.StopArith a) arg s = .ok s') :
    s'.gasAvailable = s.gasAvailable := by
  cases a with
  | STOP => cases h; rfl
  | ADDMOD | MULMOD => exact execTriOp_ok_gas _ h
  | ADD | MUL | SUB | DIV | SDIV | MOD | SMOD | EXP | SIGNEXTEND => exact execBinOp_ok_gas _ h

private theorem evm_step_gas_CompBit (c : Operation.CBLOp .EVM) (arg : Option (UInt256 × Nat))
    {s s' : State} (h : EvmYul.step (τ := .EVM) (.CompBit c) arg s = .ok s') :
    s'.gasAvailable = s.gasAvailable := by
  cases c with
  | ISZERO | NOT | CLZ => exact execUnOp_ok_gas _ h
  | LT | GT | SLT | SGT | EQ | AND | OR | XOR | BYTE | SHL | SHR | SAR =>
    exact execBinOp_ok_gas _ h

private theorem evm_step_gas_Env (e : Operation.EOp .EVM) (arg : Option (UInt256 × Nat))
    {s s' : State} (h : EvmYul.step (τ := .EVM) (.Env e) arg s = .ok s') :
    s'.gasAvailable = s.gasAvailable := by
  cases e with
  | ADDRESS | ORIGIN | CALLER | CALLVALUE | CALLDATASIZE | CODESIZE | GASPRICE =>
    exact executionEnvOp_ok_gas _ h
  | BALANCE => exact unaryStateOp_ok_gas EvmYul.State.balance h
  | CALLDATALOAD => exact unaryStateOp_ok_gas (fun st v => (st, EvmYul.State.calldataload st v)) h
  | EXTCODESIZE => exact unaryStateOp_ok_gas EvmYul.State.extCodeSize h
  | EXTCODEHASH => exact unaryStateOp_ok_gas EvmYul.State.extCodeHash h
  | CALLDATACOPY => exact ternaryCopyOp_ok_gas SharedState.calldatacopy (fun _ _ _ _ => rfl) h
  | CODECOPY => exact ternaryCopyOp_ok_gas SharedState.codeCopy (fun _ _ _ _ => rfl) h
  | EXTCODECOPY => exact quaternaryCopyOp_ok_gas SharedState.extCodeCopy' (fun _ _ _ _ _ => rfl) h
  | RETURNDATASIZE => exact machineStateOp_ok_gas _ h
  | RETURNDATACOPY =>
    rw [step_RETURNDATACOPY_eq] at h
    cases hpop : s.stack.pop3 with
    | none => rw [hpop] at h; cases h
    | some p =>
      rcases p with ⟨st, μ₀, μ₁, μ₂⟩
      rw [hpop] at h
      dsimp only at h
      split at h
      · cases h
      · cases h; rfl

private theorem evm_step_gas_Block (b : Operation.BOp .EVM) (arg : Option (UInt256 × Nat))
    {s s' : State} (h : EvmYul.step (τ := .EVM) (.Block b) arg s = .ok s') :
    s'.gasAvailable = s.gasAvailable := by
  cases b with
  | BLOCKHASH => exact unaryStateOp_ok_gas (fun st v => (st, EvmYul.State.blockHash st v)) h
  | COINBASE | TIMESTAMP | NUMBER | GASLIMIT | CHAINID | SELFBALANCE =>
    exact stateOp_ok_gas _ h
  | PREVRANDAO | BASEFEE | BLOBBASEFEE =>
    exact executionEnvOp_ok_gas _ h
  | BLOBHASH =>
    exact unaryExecutionEnvOp_ok_gas _ h

private theorem evm_step_gas_StackMemFlow (m : Operation.SMSFOp .EVM) (arg : Option (UInt256 × Nat))
    {s s' : State} (h : EvmYul.step (τ := .EVM) (.StackMemFlow m) arg s = .ok s') :
    s'.gasAvailable = s.gasAvailable := by
  cases m with
  | POP =>
    rw [step_POP_eq] at h
    cases hpop : s.stack.pop with
    | none => rw [hpop] at h; cases h
    | some p => rcases p with ⟨st, μ₀⟩; rw [hpop] at h; cases h; rfl
  | MLOAD =>
    rw [step_MLOAD_eq] at h
    cases hpop : s.stack.pop with
    | none => rw [hpop] at h; cases h
    | some p => rcases p with ⟨st, μ₀⟩; rw [hpop] at h; cases h; rfl
  | JUMP =>
    rw [step_JUMP_eq] at h
    cases hpop : s.stack.pop with
    | none => rw [hpop] at h; cases h
    | some p => rcases p with ⟨st, μ₀⟩; rw [hpop] at h; cases h; rfl
  | JUMPI =>
    rw [step_JUMPI_eq] at h
    cases hpop : s.stack.pop2 with
    | none => rw [hpop] at h; cases h
    | some p => rcases p with ⟨st, μ₀, μ₁⟩; rw [hpop] at h; cases h; rfl
  | PC | JUMPDEST => cases h; rfl
  | MSTORE => exact binaryMachineStateOp_ok_gas MachineState.mstore (fun _ _ _ => rfl) h
  | MSTORE8 => exact binaryMachineStateOp_ok_gas MachineState.mstore8 (fun _ _ _ => rfl) h
  | SLOAD => exact unaryStateOp_ok_gas EvmYul.State.sload h
  | TLOAD => exact unaryStateOp_ok_gas EvmYul.State.tload h
  | SSTORE | TSTORE => exact binaryStateOp_ok_gas _ h
  | MSIZE | GAS => exact machineStateOp_ok_gas _ h
  | MCOPY => exact ternaryMachineStateOp_ok_gas MachineState.mcopy (fun _ _ _ _ => rfl) h

private theorem evm_step_gas_Push (p : Operation.POp) (arg : Option (UInt256 × Nat))
    {s s' : State} (h : EvmYul.step (τ := .EVM) (.Push p) arg s = .ok s') :
    s'.gasAvailable = s.gasAvailable := by
  cases p with
  | PUSH0 => cases h; rfl
  | _ =>
    cases arg with
    | none => cases h
    | some pair => rcases pair with ⟨a, w⟩; cases h; rfl

private theorem evm_step_gas_Dup (d : Operation.DOp) (arg : Option (UInt256 × Nat))
    {s s' : State} (h : EvmYul.step (τ := .EVM) (.Dup d) arg s = .ok s') :
    s'.gasAvailable = s.gasAvailable := by
  cases d <;> exact dup_ok_gas _ h

private theorem evm_step_gas_Exchange (e : Operation.ExOp) (arg : Option (UInt256 × Nat))
    {s s' : State} (h : EvmYul.step (τ := .EVM) (.Exchange e) arg s = .ok s') :
    s'.gasAvailable = s.gasAvailable := by
  cases e <;> exact swap_ok_gas _ h

private theorem evm_step_gas_Log (l : Operation.LOp .EVM) (arg : Option (UInt256 × Nat))
    {s s' : State} (h : EvmYul.step (τ := .EVM) (.Log l) arg s = .ok s') :
    s'.gasAvailable = s.gasAvailable := by
  cases l with
  | LOG0 => exact log0Op_ok_gas h
  | LOG1 => exact log1Op_ok_gas h
  | LOG2 => exact log2Op_ok_gas h
  | LOG3 => exact log3Op_ok_gas h
  | LOG4 => exact log4Op_ok_gas h

private theorem evm_step_gas_System (sys : Operation.SOp .EVM) (arg : Option (UInt256 × Nat))
    {s s' : State}
    (hnc : (Operation.System sys).isCall = false)
    (hnr : (Operation.System sys).isCreate = false)
    (h : EvmYul.step (τ := .EVM) (.System sys) arg s = .ok s') :
    s'.gasAvailable = s.gasAvailable := by
  cases sys with
  | RETURN => exact binaryMachineStateOp_ok_gas MachineState.evmReturn (fun _ _ _ => rfl) h
  | REVERT => exact binaryMachineStateOp_ok_gas MachineState.evmRevert (fun _ _ _ => rfl) h
  | INVALID => cases h
  | SELFDESTRUCT =>
    rw [step_SELFDESTRUCT_eq] at h
    cases hpop : s.stack.pop with
    | none => rw [hpop] at h; cases h
    | some p => rcases p with ⟨st, a⟩; rw [hpop] at h; cases h; rfl
  | CREATE | CREATE2 => simp [Operation.isCreate] at hnr
  | CALL | CALLCODE | DELEGATECALL | STATICCALL => simp [Operation.isCall] at hnc

theorem evm_step_preserves_gas_of_not_call_create
    (op : Operation .EVM) (arg : Option (UInt256 × Nat)) {s s' : State}
    (hnc : op.isCall = false) (hnr : op.isCreate = false)
    (h : EvmYul.step (τ := .EVM) op arg s = .ok s') :
    s'.gasAvailable = s.gasAvailable := by
  cases op with
  | StopArith a => exact evm_step_gas_StopArith a arg h
  | CompBit c => exact evm_step_gas_CompBit c arg h
  | Keccak k => cases k; exact binaryMachineStateOp'_ok_gas MachineState.keccak256 (fun _ _ _ => rfl) h
  | Env e => exact evm_step_gas_Env e arg h
  | Block b => exact evm_step_gas_Block b arg h
  | StackMemFlow m => exact evm_step_gas_StackMemFlow m arg h
  | Push p => exact evm_step_gas_Push p arg h
  | Dup d => exact evm_step_gas_Dup d arg h
  | Exchange e => exact evm_step_gas_Exchange e arg h
  | Log l => exact evm_step_gas_Log l arg h
  | System sys => exact evm_step_gas_System sys arg hnc hnr h

private theorem execUnOp_ne_outOfFuel (f : Primop.Unary) (s : State) :
    execUnOp f s ≠ .error .OutOfFuel := by
  unfold execUnOp; cases s.stack.pop <;> (intro h; cases h)

private theorem execBinOp_ne_outOfFuel (f : Primop.Binary) (s : State) :
    execBinOp f s ≠ .error .OutOfFuel := by
  unfold execBinOp; cases s.stack.pop2 <;> (intro h; cases h)

private theorem execTriOp_ne_outOfFuel (f : Primop.Ternary) (s : State) :
    execTriOp f s ≠ .error .OutOfFuel := by
  unfold execTriOp; cases s.stack.pop3 <;> (intro h; cases h)

private theorem executionEnvOp_ne_outOfFuel (op : ExecutionEnv .EVM → UInt256) (s : State) :
    executionEnvOp op s ≠ .error .OutOfFuel := by
  unfold executionEnvOp; intro h; cases h

private theorem unaryExecutionEnvOp_ne_outOfFuel (op : ExecutionEnv .EVM → UInt256 → UInt256) (s : State) :
    unaryExecutionEnvOp op s ≠ .error .OutOfFuel := by
  unfold unaryExecutionEnvOp; cases s.stack.pop <;> (intro h; cases h)

private theorem machineStateOp_ne_outOfFuel (op : MachineState → UInt256) (s : State) :
    machineStateOp op s ≠ .error .OutOfFuel := by
  unfold machineStateOp; intro h; cases h

private theorem binaryMachineStateOp_ne_outOfFuel
    (op : MachineState → UInt256 → UInt256 → MachineState) (s : State) :
    binaryMachineStateOp op s ≠ .error .OutOfFuel := by
  unfold binaryMachineStateOp; cases s.stack.pop2 <;> (intro h; cases h)

private theorem binaryMachineStateOp'_ne_outOfFuel
    (op : MachineState → UInt256 → UInt256 → UInt256 × MachineState) (s : State) :
    binaryMachineStateOp' op s ≠ .error .OutOfFuel := by
  unfold binaryMachineStateOp'; cases s.stack.pop2 <;> (intro h; cases h)

private theorem ternaryMachineStateOp_ne_outOfFuel
    (op : MachineState → UInt256 → UInt256 → UInt256 → MachineState) (s : State) :
    ternaryMachineStateOp op s ≠ .error .OutOfFuel := by
  unfold ternaryMachineStateOp; cases s.stack.pop3 <;> (intro h; cases h)

private theorem binaryStateOp_ne_outOfFuel
    (op : EvmYul.State .EVM → UInt256 → UInt256 → EvmYul.State .EVM) (s : State) :
    binaryStateOp op s ≠ .error .OutOfFuel := by
  unfold binaryStateOp; cases s.stack.pop2 <;> (intro h; cases h)

private theorem stateOp_ne_outOfFuel (op : EvmYul.State .EVM → UInt256) (s : State) :
    stateOp op s ≠ .error .OutOfFuel := by
  unfold stateOp; intro h; cases h

private theorem unaryStateOp_ne_outOfFuel
    (op : EvmYul.State .EVM → UInt256 → EvmYul.State .EVM × UInt256) (s : State) :
    unaryStateOp op s ≠ .error .OutOfFuel := by
  unfold unaryStateOp; cases s.stack.pop <;> (intro h; cases h)

private theorem ternaryCopyOp_ne_outOfFuel
    (op : SharedState .EVM → UInt256 → UInt256 → UInt256 → SharedState .EVM) (s : State) :
    ternaryCopyOp op s ≠ .error .OutOfFuel := by
  unfold ternaryCopyOp; cases s.stack.pop3 <;> (intro h; cases h)

private theorem quaternaryCopyOp_ne_outOfFuel
    (op : SharedState .EVM → UInt256 → UInt256 → UInt256 → UInt256 → SharedState .EVM) (s : State) :
    quaternaryCopyOp op s ≠ .error .OutOfFuel := by
  unfold quaternaryCopyOp; cases s.stack.pop4 <;> (intro h; cases h)

private theorem log0Op_ne_outOfFuel (s : State) : log0Op s ≠ .error .OutOfFuel := by
  unfold log0Op; cases s.stack.pop2 <;> (intro h; cases h)

private theorem log1Op_ne_outOfFuel (s : State) : log1Op s ≠ .error .OutOfFuel := by
  unfold log1Op; cases s.stack.pop3 <;> (intro h; cases h)

private theorem log2Op_ne_outOfFuel (s : State) : log2Op s ≠ .error .OutOfFuel := by
  unfold log2Op; cases s.stack.pop4 <;> (intro h; cases h)

private theorem log3Op_ne_outOfFuel (s : State) : log3Op s ≠ .error .OutOfFuel := by
  unfold log3Op; cases s.stack.pop5 <;> (intro h; cases h)

private theorem log4Op_ne_outOfFuel (s : State) : log4Op s ≠ .error .OutOfFuel := by
  unfold log4Op; cases s.stack.pop6 <;> (intro h; cases h)

private theorem dup_ne_outOfFuel (n : Nat) (s : State) :
    EvmYul.dup n s ≠ .error .OutOfFuel := by
  unfold EvmYul.dup
  split
  · intro h; cases h
  · split <;> (intro h; cases h)

private theorem swap_ne_outOfFuel (n : Nat) (s : State) :
    EvmYul.swap n s ≠ .error .OutOfFuel := by
  unfold EvmYul.swap; dsimp only; split <;> (intro h; cases h)

private theorem evm_step_ne_outOfFuel_Env (e : Operation.EOp .EVM) (arg : Option (UInt256 × Nat)) (s : State) :
    EvmYul.step (τ := .EVM) (.Env e) arg s ≠ .error .OutOfFuel := by
  cases e with
  | ADDRESS | ORIGIN | CALLER | CALLVALUE | CALLDATASIZE | CODESIZE | GASPRICE =>
    exact executionEnvOp_ne_outOfFuel _ s
  | BALANCE => exact unaryStateOp_ne_outOfFuel EvmYul.State.balance s
  | CALLDATALOAD => exact unaryStateOp_ne_outOfFuel (fun st v => (st, EvmYul.State.calldataload st v)) s
  | EXTCODESIZE => exact unaryStateOp_ne_outOfFuel EvmYul.State.extCodeSize s
  | EXTCODEHASH => exact unaryStateOp_ne_outOfFuel EvmYul.State.extCodeHash s
  | CALLDATACOPY | CODECOPY => exact ternaryCopyOp_ne_outOfFuel _ s
  | EXTCODECOPY => exact quaternaryCopyOp_ne_outOfFuel _ s
  | RETURNDATASIZE => exact machineStateOp_ne_outOfFuel _ s
  | RETURNDATACOPY =>
    rw [step_RETURNDATACOPY_eq]
    cases s.stack.pop3 with
    | none => intro h; cases h
    | some p =>
      rcases p with ⟨st, μ₀, μ₁, μ₂⟩
      dsimp only
      split <;> (intro h; cases h)

private theorem evm_step_ne_outOfFuel_StackMemFlow (m : Operation.SMSFOp .EVM)
    (arg : Option (UInt256 × Nat)) (s : State) :
    EvmYul.step (τ := .EVM) (.StackMemFlow m) arg s ≠ .error .OutOfFuel := by
  cases m with
  | POP =>
    rw [step_POP_eq]
    cases s.stack.pop <;> (intro h; cases h)
  | MLOAD =>
    rw [step_MLOAD_eq]
    cases s.stack.pop <;> (intro h; cases h)
  | JUMP =>
    rw [step_JUMP_eq]
    cases s.stack.pop <;> (intro h; cases h)
  | JUMPI =>
    rw [step_JUMPI_eq]
    cases s.stack.pop2 <;> (intro h; cases h)
  | PC | JUMPDEST => intro h; cases h
  | MSTORE | MSTORE8 => exact binaryMachineStateOp_ne_outOfFuel _ s
  | SLOAD => exact unaryStateOp_ne_outOfFuel EvmYul.State.sload s
  | TLOAD => exact unaryStateOp_ne_outOfFuel EvmYul.State.tload s
  | SSTORE | TSTORE => exact binaryStateOp_ne_outOfFuel _ s
  | MSIZE | GAS => exact machineStateOp_ne_outOfFuel _ s
  | MCOPY => exact ternaryMachineStateOp_ne_outOfFuel _ s

private theorem evm_step_ne_outOfFuel_Push (p : Operation.POp)
    (arg : Option (UInt256 × Nat)) (s : State) :
    EvmYul.step (τ := .EVM) (.Push p) arg s ≠ .error .OutOfFuel := by
  cases p with
  | PUSH0 => intro h; cases h
  | _ =>
    cases arg with
    | none => intro h; cases h
    | some pair => rcases pair with ⟨a, w⟩; intro h; cases h

private theorem evm_step_ne_outOfFuel_Log (l : Operation.LOp .EVM)
    (arg : Option (UInt256 × Nat)) (s : State) :
    EvmYul.step (τ := .EVM) (.Log l) arg s ≠ .error .OutOfFuel := by
  cases l with
  | LOG0 => exact log0Op_ne_outOfFuel s
  | LOG1 => exact log1Op_ne_outOfFuel s
  | LOG2 => exact log2Op_ne_outOfFuel s
  | LOG3 => exact log3Op_ne_outOfFuel s
  | LOG4 => exact log4Op_ne_outOfFuel s

private theorem evm_step_ne_outOfFuel_System (sys : Operation.SOp .EVM)
    (arg : Option (UInt256 × Nat)) (s : State) :
    EvmYul.step (τ := .EVM) (.System sys) arg s ≠ .error .OutOfFuel := by
  cases sys with
  | RETURN => exact binaryMachineStateOp_ne_outOfFuel _ s
  | REVERT => exact binaryMachineStateOp_ne_outOfFuel _ s
  | INVALID | CREATE | CREATE2 | CALL | CALLCODE | DELEGATECALL | STATICCALL =>
    intro h; cases h
  | SELFDESTRUCT =>
    rw [step_SELFDESTRUCT_eq]
    cases s.stack.pop <;> (intro h; cases h)

private theorem evm_step_ne_outOfFuel (op : Operation .EVM) (arg : Option (UInt256 × Nat)) (s : State) :
    EvmYul.step (τ := .EVM) op arg s ≠ .error .OutOfFuel := by
  cases op with
  | StopArith a =>
    cases a with
    | STOP => intro h; cases h
    | ADDMOD | MULMOD => exact execTriOp_ne_outOfFuel _ s
    | ADD | MUL | SUB | DIV | SDIV | MOD | SMOD | EXP | SIGNEXTEND =>
      exact execBinOp_ne_outOfFuel _ s
  | CompBit c =>
    cases c with
    | ISZERO | NOT | CLZ => exact execUnOp_ne_outOfFuel _ s
    | LT | GT | SLT | SGT | EQ | AND | OR | XOR | BYTE | SHL | SHR | SAR =>
      exact execBinOp_ne_outOfFuel _ s
  | Keccak k => cases k; exact binaryMachineStateOp'_ne_outOfFuel MachineState.keccak256 s
  | Env e => exact evm_step_ne_outOfFuel_Env e arg s
  | Block b =>
    cases b with
    | BLOCKHASH => exact unaryStateOp_ne_outOfFuel (fun st v => (st, EvmYul.State.blockHash st v)) s
    | COINBASE | TIMESTAMP | NUMBER | GASLIMIT | CHAINID | SELFBALANCE =>
      exact stateOp_ne_outOfFuel _ s
    | PREVRANDAO | BASEFEE | BLOBBASEFEE =>
      exact executionEnvOp_ne_outOfFuel _ s
    | BLOBHASH =>
      exact unaryExecutionEnvOp_ne_outOfFuel _ s
  | StackMemFlow m => exact evm_step_ne_outOfFuel_StackMemFlow m arg s
  | Push p => exact evm_step_ne_outOfFuel_Push p arg s
  | Dup d => cases d <;> exact dup_ne_outOfFuel _ s
  | Exchange e => cases e <;> exact swap_ne_outOfFuel _ s
  | Log l => exact evm_step_ne_outOfFuel_Log l arg s
  | System sys => exact evm_step_ne_outOfFuel_System sys arg s

/-! ## Precompiled contract gas bound -/

theorem applyPrecompile_gas_le (p : PrecompiledContract) (σ : AccountMap .EVM) (g : UInt256)
    (A : Substate) (I : ExecutionEnv .EVM) (fork : Fork := .Cancun) :
    (applyPrecompile p σ g A I fork).2.2.1.toNat ≤ g.toNat := by
  cases p with
  | ecrec =>
    unfold applyPrecompile Ξ_ECREC
    dsimp only
    split
    · exact Nat.zero_le _
    · rename_i hge
      exact uint256_sub_ofNat_toNat_le g _ (Nat.le_of_not_lt hge)
  | sha256 =>
    unfold applyPrecompile Ξ_SHA256
    dsimp only
    split
    · exact Nat.zero_le _
    · rename_i hge
      exact uint256_sub_ofNat_toNat_le g _ (Nat.le_of_not_lt hge)
  | rip160 =>
    unfold applyPrecompile Ξ_RIP160
    dsimp only
    split
    · exact Nat.zero_le _
    · rename_i hge
      exact uint256_sub_ofNat_toNat_le g _ (Nat.le_of_not_lt hge)
  | identity =>
    unfold applyPrecompile Ξ_ID
    dsimp only
    split
    · exact Nat.zero_le _
    · rename_i hge
      exact uint256_sub_ofNat_toNat_le g _ (Nat.le_of_not_lt hge)
  | expmod =>
    unfold applyPrecompile Ξ_EXPMOD
    dsimp only
    split
    · exact Nat.zero_le _
    · split
      · exact Nat.zero_le _
      · rename_i hge
        exact uint256_sub_ofNat_toNat_le g _ (Nat.le_of_not_lt hge)
  | bnAdd =>
    unfold applyPrecompile Ξ_BN_ADD
    dsimp only
    split
    · exact Nat.zero_le _
    · rename_i hge
      split
      · exact uint256_sub_ofNat_toNat_le g _ (Nat.le_of_not_lt hge)
      · exact Nat.zero_le _
  | bnMul =>
    unfold applyPrecompile Ξ_BN_MUL
    dsimp only
    split
    · exact Nat.zero_le _
    · rename_i hge
      split
      · exact uint256_sub_ofNat_toNat_le g _ (Nat.le_of_not_lt hge)
      · exact Nat.zero_le _
  | snarkv =>
    unfold applyPrecompile Ξ_SNARKV
    dsimp only
    split
    · exact Nat.zero_le _
    · rename_i hge
      split
      · exact uint256_sub_ofNat_toNat_le g _ (Nat.le_of_not_lt hge)
      · exact Nat.zero_le _
  | blake2F =>
    unfold applyPrecompile Ξ_BLAKE2_F
    dsimp only
    split
    · exact Nat.zero_le _
    · rename_i hge
      split
      · exact uint256_sub_ofNat_toNat_le g _ (Nat.le_of_not_lt hge)
      · exact Nat.zero_le _
  | pointEval =>
    unfold applyPrecompile Ξ_PointEval
    dsimp only
    split
    · exact Nat.zero_le _
    · rename_i hge
      split
      · exact Nat.zero_le _
      · split
        · exact uint256_sub_ofNat_toNat_le g _ (Nat.le_of_not_lt hge)
        · exact Nat.zero_le _

/-! ## Structural helpers for `X_Z`, `X_H`, `Stack`, and `Except` -/

private theorem if_error_ne_outOfFuel {α : Type} {c : Prop} [Decidable c]
    {e : EVM.ExecutionException} {rest : Except EVM.ExecutionException α}
    (he : e ≠ .OutOfFuel) (hrest : rest ≠ .error .OutOfFuel) :
    (if c then .error e else rest) ≠ .error .OutOfFuel := by
  by_cases hc : c
  · rw [ite_eq_left hc]; intro h; exact he (Except.error.inj h)
  · rw [ite_eq_right hc]; exact hrest

private theorem X_Z_ne_outOfFuel (vj : Array UInt256) (w : Operation .EVM) (s : State)
    (fork : Fork := .Cancun) :
    X_Z vj w s fork ≠ .error .OutOfFuel := by
  unfold X_Z
  dsimp only
  repeat
    refine if_error_ne_outOfFuel ?_ ?_
    · intro h; cases h
  intro h; cases h

private theorem elim_guard_local {α ε : Type} {c : Prop} [Decidable c] {e : ε}
    {rest : Except ε α} {v : α} (h : (if c then Except.error e else rest) = Except.ok v) :
    rest = Except.ok v := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rwa [ite_eq_right hc] at h

private theorem elim_guard_not_local {α ε : Type} {c : Prop} [Decidable c] {e : ε}
    {rest : Except ε α} {v : α} (h : (if c then Except.error e else rest) = Except.ok v) : ¬ c := by
  intro hc
  rw [ite_eq_left hc] at h
  cases h

private theorem X_Z_ok_bounds {vj : Array UInt256} {w : Operation .EVM} {s mid : State}
    {cost₂ : Nat} {fork : Fork}
    (h : X_Z vj w s fork = .ok (mid, cost₂)) :
    δ w ≠ none ∧
    (δ w).getD 0 ≤ s.stack.length ∧
    memoryExpansionCost s w ≤ s.gasAvailable.toNat ∧
    mid = { s with gasAvailable := s.gasAvailable - UInt256.ofNat (memoryExpansionCost s w) } ∧
    mid.gasAvailable.toNat ≤ s.gasAvailable.toNat ∧
    cost₂ = C' mid w fork ∧
    cost₂ ≤ mid.gasAvailable.toNat := by
  simp only [X_Z] at h
  have hδ : δ w ≠ none := elim_guard_not_local h
  replace h := elim_guard_local h
  have hstack : (δ w).getD 0 ≤ s.stack.length := Nat.le_of_not_lt (elim_guard_not_local h)
  replace h := elim_guard_local h
  have hcost₁ : memoryExpansionCost s w ≤ s.gasAvailable.toNat :=
    Nat.le_of_not_lt (elim_guard_not_local h)
  replace h := elim_guard_local h
  have hcost₂ :
      C' { s with gasAvailable := s.gasAvailable - UInt256.ofNat (memoryExpansionCost s w) } w fork ≤
        ({ s with gasAvailable := s.gasAvailable - UInt256.ofNat (memoryExpansionCost s w) } : State).gasAvailable.toNat :=
    Nat.le_of_not_lt (elim_guard_not_local h)
  repeat replace h := elim_guard_local h
  have hinj := Except.ok.inj h
  have hmid : mid = { s with gasAvailable := s.gasAvailable - UInt256.ofNat (memoryExpansionCost s w) } :=
    (congrArg Prod.fst hinj).symm
  have hc2 : cost₂ = C' mid w fork := by
    rw [hmid]
    exact (congrArg Prod.snd hinj).symm
  have hmid_le : mid.gasAvailable.toNat ≤ s.gasAvailable.toNat := by
    rw [hmid]
    exact uint256_sub_ofNat_toNat_le s.gasAvailable (memoryExpansionCost s w) hcost₁
  refine ⟨hδ, hstack, hcost₁, hmid, hmid_le, hc2, ?_⟩
  rw [hc2, hmid]
  exact hcost₂

private theorem X_H_eq_none_imp_not_halting {μ : MachineState} {w : Operation .EVM}
    (h : X_H μ w = none) :
    w ∉ ([.STOP, .RETURN, .REVERT, .SELFDESTRUCT] : List (Operation .EVM)) := by
  intro hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · simp [X_H] at h
  · rcases List.mem_cons.mp hmem with rfl | hmem
    · simp [X_H] at h
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · simp [X_H] at h
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · simp [X_H] at h
        · cases hmem

private theorem pop7_eq_some_iff {s : Stack UInt256}
    {tl : Stack UInt256} {a0 a1 a2 a3 a4 a5 a6 : UInt256}
    (h : s.pop7 = some (tl, a0, a1, a2, a3, a4, a5, a6)) :
    s = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: tl := by
  rcases s with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, rest⟩⟩⟩⟩⟩⟩⟩
  all_goals cases h
  rfl

private theorem pop6_eq_some_iff {s : Stack UInt256}
    {tl : Stack UInt256} {a0 a1 a2 a3 a4 a5 : UInt256}
    (h : s.pop6 = some (tl, a0, a1, a2, a3, a4, a5)) :
    s = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: tl := by
  rcases s with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, rest⟩⟩⟩⟩⟩⟩
  all_goals cases h
  rfl

private theorem except_bind_eq_ok {α β ε : Type} {m : Except ε α} {f : α → Except ε β} {v : β}
    (h : Except.bind m f = .ok v) : ∃ x, m = .ok x ∧ f x = .ok v := by
  cases m with
  | error e => cases h
  | ok x => exact ⟨x, rfl, h⟩

private theorem except_bind_ne_outOfFuel {α β : Type}
    {m : Except EVM.ExecutionException α} {f : α → Except EVM.ExecutionException β}
    (hm : m ≠ .error .OutOfFuel)
    (hf : ∀ x, m = .ok x → f x ≠ .error .OutOfFuel) :
    Except.bind m f ≠ .error .OutOfFuel := by
  cases h : m with
  | error e =>
    dsimp only [Except.bind]
    intro he
    cases he
    exact hm h
  | ok x => exact hf x h

/-! ## Gas non-increase across all mutually recursive interpreter functions -/

private structure GasNonInc (fuel : Nat) : Prop where
  call : ∀ {gasCost blobVersionedHashes gas source recipient t value value'
      inOffset inSize outOffset outSize permission s fork x s'},
    gasCost ≤ s.gasAvailable.toNat →
    Ccallgas (AccountAddress.ofUInt256 t) (AccountAddress.ofUInt256 recipient) value gas
      s.accountMap s.toMachineState s.substate fork < gasCost →
    EVM.call fuel gasCost blobVersionedHashes gas source recipient t value value'
      inOffset inSize outOffset outSize permission s fork = .ok (x, s') →
    s'.gasAvailable.toNat < s.gasAvailable.toNat
  step : ∀ {cost₂ op arg mid fork post},
    cost₂ = C' mid op fork →
    cost₂ ≤ mid.gasAvailable.toNat →
    EVM.step fuel cost₂ (some (op, arg)) mid fork = .ok post →
    post.gasAvailable.toNat ≤ mid.gasAvailable.toNat ∧
    (δ op ≠ none →
      op ∉ ([.STOP, .RETURN, .REVERT, .SELFDESTRUCT] : List (Operation .EVM)) →
      post.gasAvailable.toNat < mid.gasAvailable.toNat)
  X : ∀ {vj s fork res},
    EVM.X fuel vj s fork = .ok res →
    match res with
    | .success s' _ => s'.gasAvailable.toNat ≤ s.gasAvailable.toNat
    | .revert g' _ => g'.toNat ≤ s.gasAvailable.toNat
  Ξ : ∀ {cA gbh blks σ σ₀ g A I fork res},
    EVM.Ξ fuel cA gbh blks σ σ₀ g A I fork = .ok res →
    match res with
    | .success (_, _, g', _) _ => g'.toNat ≤ g.toNat
    | .revert g' _ => g'.toNat ≤ g.toNat
  Lambda : ∀ {bvh cA gbh blks σ σ₀ A s o g p v i e ζ H w chainId fork a cA' σ' g' A' z out},
    EVM.Lambda fuel bvh cA gbh blks σ σ₀ A s o g p v i e ζ H w chainId fork =
      .ok (a, cA', σ', g', A', z, out) →
    g'.toNat ≤ g.toNat
  Θ : ∀ {bvh cA gbh blks σ σ₀ A s o r c g p v v' d e H w chainId fork cA' σ' g' A' z out},
    EVM.Θ fuel bvh cA gbh blks σ σ₀ A s o r c g p v v' d e H w chainId fork =
      .ok (cA', σ', g', A', z, out) →
    g'.toNat ≤ g.toNat

private theorem gasNonInc_zero : GasNonInc 0 where
  call _ _ h := by rw [EVM.call.eq_def] at h; cases h
  step _ _ h := by rw [EVM.step.eq_def] at h; cases h
  X h := by rw [EVM.X.eq_def] at h; cases h
  Ξ h := by rw [EVM.Ξ.eq_def] at h; cases h
  Lambda h := by rw [EVM.Lambda.eq_def] at h; cases h
  Θ h := by rw [EVM.Θ.eq_def] at h; cases h

private theorem gasNonInc_call_succ {fuel : Nat} (ih : GasNonInc fuel)
    {gasCost : Nat} {blobVersionedHashes : List ByteArray}
    {gas source recipient t value value' inOffset inSize outOffset outSize : UInt256}
    {permission : Bool} {s : State} {fork : Fork} {x : UInt256} {s' : State}
    (hgas : gasCost ≤ s.gasAvailable.toNat)
    (hcg_lt : Ccallgas (AccountAddress.ofUInt256 t) (AccountAddress.ofUInt256 recipient) value gas
      s.accountMap s.toMachineState s.substate fork < gasCost)
    (h : EVM.call (fuel + 1) gasCost blobVersionedHashes gas source recipient t value value'
      inOffset inSize outOffset outSize permission s fork = .ok (x, s')) :
    s'.gasAvailable.toNat < s.gasAvailable.toNat := by
  rw [EVM.call.eq_def] at h
  dsimp only [Bind.bind, Except.bind] at h
  let callgas := Ccallgas (AccountAddress.ofUInt256 t) (AccountAddress.ofUInt256 recipient)
    value gas s.accountMap s.toMachineState s.substate fork
  have hcg_toNat : (UInt256.ofNat callgas).toNat = callgas :=
    UInt256.toNat_ofNat_of_lt (Nat.lt_trans (Nat.lt_of_lt_of_le hcg_lt hgas) s.gasAvailable.toNat_lt_size)
  have hsub := uint256_sub_ofNat_toNat_eq s.gasAvailable gasCost hgas
  have hlt_size := s.gasAvailable.toNat_lt_size
  by_cases hcond :
      value ≤ (s.accountMap.get? s.executionEnv.codeOwner |>.option ⟨0⟩ (·.balance)) ∧
        s.executionEnv.depth < 1024
  · rw [ite_eq_left hcond] at h
    obtain ⟨⟨cA, σ', g', A', z, out⟩, hΘ, hpost⟩ := except_bind_eq_ok h
    have hg' : g'.toNat ≤ callgas := by
      have hle := ih.Θ hΘ
      rwa [hcg_toNat] at hle
    cases hpost
    show ((s.gasAvailable - UInt256.ofNat gasCost) + g').toNat < s.gasAvailable.toNat
    have hsum_lt : (s.gasAvailable - UInt256.ofNat gasCost).toNat + g'.toNat < UInt256.size := by
      omega
    rw [UInt256.add_toNat_of_lt hsum_lt, hsub]
    omega
  · rw [ite_eq_right hcond] at h
    cases h
    show ((s.gasAvailable - UInt256.ofNat gasCost) + UInt256.ofNat callgas).toNat < s.gasAvailable.toNat
    have hsum_lt :
        (s.gasAvailable - UInt256.ofNat gasCost).toNat + (UInt256.ofNat callgas).toNat < UInt256.size := by
      omega
    rw [UInt256.add_toNat_of_lt hsum_lt, hsub, hcg_toNat]
    omega

private theorem gasNonInc_step_succ {fuel : Nat} (ih : GasNonInc fuel)
    {cost₂ : Nat} {op : Operation .EVM} {arg : Option (UInt256 × Nat)}
    {mid : State} {fork : Fork} {post : State}
    (hcost : cost₂ = C' mid op fork)
    (hgas : cost₂ ≤ mid.gasAvailable.toNat)
    (h : EVM.step (fuel + 1) cost₂ (some (op, arg)) mid fork = .ok post) :
    post.gasAvailable.toNat ≤ mid.gasAvailable.toNat ∧
    (δ op ≠ none →
      op ∉ ([.STOP, .RETURN, .REVERT, .SELFDESTRUCT] : List (Operation .EVM)) →
      post.gasAvailable.toNat < mid.gasAvailable.toNat) := by
  rw [EVM.step.eq_def] at h
  dsimp only [Bind.bind, Except.bind, pure, Except.pure] at h
  have hsub := uint256_sub_ofNat_toNat_eq mid.gasAvailable cost₂ hgas
  have hlt_size := mid.gasAvailable.toNat_lt_size
  cases op with
  | System sys =>
    cases sys with
    | CREATE =>
      cases hpop : mid.stack.pop3 with
      | none => simp only [hpop] at h; cases h
      | some popped =>
        rcases popped with ⟨stack, μ₀, μ₁, μ₂⟩
        simp only [hpop] at h
        have hcost_ge : 32000 ≤ cost₂ := by
          rw [hcost]; unfold C' GasConstants.Gcreate; dsimp only; omega
        let g1 := mid.gasAvailable - UInt256.ofNat cost₂
        have hg1 : g1.toNat = mid.gasAvailable.toNat - cost₂ := hsub
        have hL_le : L g1.toNat ≤ g1.toNat := Nat.sub_le _ _
        have hL_toNat : (UInt256.ofNat (L g1.toNat)).toNat = L g1.toNat :=
          UInt256.toNat_ofNat_of_lt (by omega)
        split at h
        · split at h
          · cases h
          · cases h
            have hlt :
                (UInt256.ofNat (g1.toNat - L g1.toNat + (UInt256.ofNat (L g1.toNat)).toNat)).toNat <
                  mid.gasAvailable.toNat := by
              rw [hL_toNat, UInt256.toNat_ofNat_of_lt (by omega)]; omega
            exact ⟨Nat.le_of_lt hlt, fun _ _ => hlt⟩
        · split at h
          · obtain ⟨⟨a, cA, σ', g', A', z, o⟩, hΛ, hpost⟩ := except_bind_eq_ok h
            have hg' : g'.toNat ≤ L g1.toNat := by
              have hle := ih.Lambda hΛ
              rwa [hL_toNat] at hle
            dsimp only at hpost
            split at hpost
            · cases hpost
            · cases hpost
              have hlt :
                  (UInt256.ofNat (g1.toNat - L g1.toNat + g'.toNat)).toNat <
                    mid.gasAvailable.toNat := by
                rw [UInt256.toNat_ofNat_of_lt (by omega)]; omega
              exact ⟨Nat.le_of_lt hlt, fun _ _ => hlt⟩
          · split at h
            · cases h
            · cases h
              have hlt :
                  (UInt256.ofNat (g1.toNat - L g1.toNat + (UInt256.ofNat (L g1.toNat)).toNat)).toNat <
                    mid.gasAvailable.toNat := by
                rw [hL_toNat, UInt256.toNat_ofNat_of_lt (by omega)]; omega
              exact ⟨Nat.le_of_lt hlt, fun _ _ => hlt⟩
    | CREATE2 =>
      cases hpop : mid.stack.pop4 with
      | none => simp only [hpop] at h; cases h
      | some popped =>
        rcases popped with ⟨stack, μ₀, μ₁, μ₂, μ₃⟩
        simp only [hpop] at h
        have hcost_ge : 32000 ≤ cost₂ := by
          rw [hcost]; unfold C' GasConstants.Gcreate; dsimp only; omega
        let g1 := mid.gasAvailable - UInt256.ofNat cost₂
        have hg1 : g1.toNat = mid.gasAvailable.toNat - cost₂ := hsub
        have hL_le : L g1.toNat ≤ g1.toNat := Nat.sub_le _ _
        have hL_toNat : (UInt256.ofNat (L g1.toNat)).toNat = L g1.toNat :=
          UInt256.toNat_ofNat_of_lt (by omega)
        split at h
        · split at h
          · cases h
          · cases h
            have hlt :
                (UInt256.ofNat (g1.toNat - L g1.toNat + (UInt256.ofNat (L g1.toNat)).toNat)).toNat <
                  mid.gasAvailable.toNat := by
              rw [hL_toNat, UInt256.toNat_ofNat_of_lt (by omega)]; omega
            exact ⟨Nat.le_of_lt hlt, fun _ _ => hlt⟩
        · split at h
          · obtain ⟨⟨a, cA, σ', g', A', z, o⟩, hΛ, hpost⟩ := except_bind_eq_ok h
            have hg' : g'.toNat ≤ L g1.toNat := by
              have hle := ih.Lambda hΛ
              rwa [hL_toNat] at hle
            dsimp only at hpost
            split at hpost
            · cases hpost
            · cases hpost
              have hlt :
                  (UInt256.ofNat (g1.toNat - L g1.toNat + g'.toNat)).toNat <
                    mid.gasAvailable.toNat := by
                rw [UInt256.toNat_ofNat_of_lt (by omega)]; omega
              exact ⟨Nat.le_of_lt hlt, fun _ _ => hlt⟩
          · split at h
            · cases h
            · cases h
              have hlt :
                  (UInt256.ofNat (g1.toNat - L g1.toNat + (UInt256.ofNat (L g1.toNat)).toNat)).toNat <
                    mid.gasAvailable.toNat := by
                rw [hL_toNat, UInt256.toNat_ofNat_of_lt (by omega)]; omega
              exact ⟨Nat.le_of_lt hlt, fun _ _ => hlt⟩
    | CALL =>
      cases hpop : mid.stack.pop7 with
      | none => simp only [hpop] at h; cases h
      | some popped =>
        rcases popped with ⟨stack, μ₀, μ₁, μ₂, μ₃, μ₄, μ₅, μ₆⟩
        simp only [hpop] at h
        obtain ⟨⟨x, state'⟩, hcall, hpost⟩ := except_bind_eq_ok h
        have hst := pop7_eq_some_iff hpop
        have hcc :
            Ccallgas (AccountAddress.ofUInt256 μ₁) (AccountAddress.ofUInt256 μ₁) μ₂ μ₀
              mid.accountMap mid.toMachineState mid.substate fork < cost₂ := by
          rw [hcost]; unfold C'; dsimp only; rw [hst]; exact Ccallgas_lt_Ccall _ _ _ _ _ _ _ _
        have hlt := ih.call (s := { mid with execLength := mid.execLength + 1 }) hgas hcc hcall
        cases hpost
        exact ⟨Nat.le_of_lt hlt, fun _ _ => hlt⟩
    | CALLCODE =>
      cases hpop : mid.stack.pop7 with
      | none => simp only [hpop] at h; cases h
      | some popped =>
        rcases popped with ⟨stack, μ₀, μ₁, μ₂, μ₃, μ₄, μ₅, μ₆⟩
        simp only [hpop] at h
        obtain ⟨⟨x, state'⟩, hcall, hpost⟩ := except_bind_eq_ok h
        have hst := pop7_eq_some_iff hpop
        have hcc :
            Ccallgas (AccountAddress.ofUInt256 μ₁)
              (AccountAddress.ofUInt256 (UInt256.ofNat mid.executionEnv.codeOwner.val)) μ₂ μ₀
              mid.accountMap mid.toMachineState mid.substate fork < cost₂ := by
          rw [ofUInt256_ofNat_accountAddress, hcost]; unfold C'; dsimp only; rw [hst]
          exact Ccallgas_lt_Ccall _ _ _ _ _ _ _ _
        have hlt := ih.call (s := { mid with execLength := mid.execLength + 1 }) hgas hcc hcall
        cases hpost
        exact ⟨Nat.le_of_lt hlt, fun _ _ => hlt⟩
    | DELEGATECALL =>
      cases hpop : mid.stack.pop6 with
      | none => simp only [hpop] at h; cases h
      | some popped =>
        rcases popped with ⟨stack, μ₀, μ₁, μ₃, μ₄, μ₅, μ₆⟩
        simp only [hpop] at h
        obtain ⟨⟨x, state'⟩, hcall, hpost⟩ := except_bind_eq_ok h
        have hst := pop6_eq_some_iff hpop
        have hcc :
            Ccallgas (AccountAddress.ofUInt256 μ₁)
              (AccountAddress.ofUInt256 (UInt256.ofNat mid.executionEnv.codeOwner.val)) ⟨0⟩ μ₀
              mid.accountMap mid.toMachineState mid.substate fork < cost₂ := by
          rw [ofUInt256_ofNat_accountAddress, hcost]; unfold C'; dsimp only; rw [hst]
          exact Ccallgas_lt_Ccall _ _ _ _ _ _ _ _
        have hlt := ih.call (s := { mid with execLength := mid.execLength + 1 }) hgas hcc hcall
        cases hpost
        exact ⟨Nat.le_of_lt hlt, fun _ _ => hlt⟩
    | STATICCALL =>
      cases hpop : mid.stack.pop6 with
      | none => simp only [hpop] at h; cases h
      | some popped =>
        rcases popped with ⟨stack, μ₀, μ₁, μ₃, μ₄, μ₅, μ₆⟩
        simp only [hpop] at h
        obtain ⟨⟨x, state'⟩, hcall, hpost⟩ := except_bind_eq_ok h
        have hst := pop6_eq_some_iff hpop
        have hcc :
            Ccallgas (AccountAddress.ofUInt256 μ₁) (AccountAddress.ofUInt256 μ₁) ⟨0⟩ μ₀
              mid.accountMap mid.toMachineState mid.substate fork < cost₂ := by
          rw [hcost]; unfold C'; dsimp only; rw [hst]; exact Ccallgas_lt_Ccall _ _ _ _ _ _ _ _
        have hlt := ih.call (s := { mid with execLength := mid.execLength + 1 }) hgas hcc hcall
        cases hpost
        exact ⟨Nat.le_of_lt hlt, fun _ _ => hlt⟩
    | RETURN | REVERT | INVALID | SELFDESTRUCT =>
      have hpres := evm_step_preserves_gas_of_not_call_create _ arg rfl rfl h
      have hpost_gas : post.gasAvailable.toNat = mid.gasAvailable.toNat - cost₂ := by
        rw [hpres]; exact hsub
      refine ⟨by omega, fun hδ hnh => ?_⟩
      have hpos : 0 < cost₂ := by rw [hcost]; exact C'_pos_of_non_halting mid _ fork hδ hnh
      omega
  | _ =>
    have hpres := evm_step_preserves_gas_of_not_call_create _ arg rfl rfl h
    have hpost_gas : post.gasAvailable.toNat = mid.gasAvailable.toNat - cost₂ := by
      rw [hpres]; exact hsub
    refine ⟨by omega, fun hδ hnh => ?_⟩
    have hpos : 0 < cost₂ := by rw [hcost]; exact C'_pos_of_non_halting mid _ fork hδ hnh
    omega

private theorem gasNonInc_succ {fuel : Nat} (ih : GasNonInc fuel) : GasNonInc (fuel + 1) where
  call := gasNonInc_call_succ ih
  step := gasNonInc_step_succ ih
  X {vj s fork res} h := by
    rw [EVM.X.eq_def] at h
    dsimp only at h
    rcases hdec : (decode s.toState.executionEnv.code s.pc).getD (.STOP, .none) with ⟨op, arg⟩
    simp only [hdec] at h
    cases hZ : X_Z vj op s fork with
    | error _ => simp only [hZ] at h; cases h
    | ok zres =>
      rcases zres with ⟨mid, cost₂⟩
      simp only [hZ] at h
      obtain ⟨_, _, _, _, hmid_le, hcost, hgas⟩ := X_Z_ok_bounds hZ
      cases hstep : EVM.step fuel cost₂ (some (op, arg)) mid fork with
      | error _ => simp only [hstep] at h; cases h
      | ok post =>
        simp only [hstep] at h
        have hpost_le := (ih.step hcost hgas hstep).1
        cases hH : X_H post.toMachineState op with
        | none =>
          simp only [hH] at h
          have hX := ih.X h
          cases res with
          | success s' o => exact Nat.le_trans hX (Nat.le_trans hpost_le hmid_le)
          | revert g' o => exact Nat.le_trans hX (Nat.le_trans hpost_le hmid_le)
        | some o =>
          simp only [hH] at h
          split at h <;> (cases h; exact Nat.le_trans hpost_le hmid_le)
  Ξ h := by
    rw [EVM.Ξ.eq_def] at h
    dsimp only [Bind.bind, Except.bind] at h
    obtain ⟨xres, hX, hpost⟩ := except_bind_eq_ok h
    have hgas := ih.X hX
    cases xres with
    | success s' o => cases hpost; exact hgas
    | revert g' o => cases hpost; exact hgas
  Lambda {bvh cA gbh blks σ σ₀ A s o g p v i e ζ H w chainId fork a cA' σ' g' A' z out} h := by
    rw [EVM.Lambda.eq_def] at h
    dsimp only at h
    cases hL : L_A s ((σ.get? s |>.option ⟨0⟩ (·.nonce)) - ⟨1⟩) ζ i with
    | none => simp only [hL] at h; cases h
    | some lₐ =>
      simp only [hL] at h
      split at h
      · split at h
        · cases h
        · have hg' : (⟨0⟩ : UInt256) = g' := congrArg (fun t => t.2.2.2.1) (Except.ok.inj h)
          rw [← hg', uint256_zero_toNat]; exact Nat.zero_le _
      · rename_i res hΞ
        have hgas := ih.Ξ hΞ
        cases res with
        | revert g₁ o₁ =>
          have hg' : g₁ = g' := congrArg (fun t => t.2.2.2.1) (Except.ok.inj h)
          rw [← hg']; exact hgas
        | success tup ret =>
          rcases tup with ⟨cA₁, σ₁, g₁, A₁⟩
          dsimp only at hgas h
          have hg' : UInt256.ofNat _ = g' := congrArg (fun t => t.2.2.2.1) (Except.ok.inj h)
          rw [← hg']
          exact uint256_ofNat_ite_zero_sub_le _ _ hgas
  Θ {bvh cA gbh blks σ σ₀ A s o r c g p v v' d e H w chainId fork cA' σ' g' A' z out} h := by
    rw [EVM.Θ.eq_def] at h
    cases c with
    | Precompiled p =>
      dsimp only [Bind.bind, Except.bind] at h
      cases h
      exact applyPrecompile_gas_le p _ g _ _ fork
    | Code code =>
      dsimp only [Bind.bind, Except.bind] at h
      split at h
      · split at h
        · cases h
        · have hg' : (⟨0⟩ : UInt256) = g' := congrArg (fun t => t.2.2.1) (Except.ok.inj h)
          rw [← hg', uint256_zero_toNat]; exact Nat.zero_le _
      · rename_i res hΞ
        have hgas := ih.Ξ hΞ
        cases res with
        | revert g₂ o₂ =>
          have hg' : g₂ = g' := congrArg (fun t => t.2.2.1) (Except.ok.inj h)
          rw [← hg']; exact hgas
        | success tup ret =>
          rcases tup with ⟨cA₂, σ₂, g₂, A₂⟩
          have hg' : g₂ = g' := congrArg (fun t => t.2.2.1) (Except.ok.inj h)
          rw [← hg']; exact hgas

private theorem gasNonInc (fuel : Nat) : GasNonInc fuel := by
  induction fuel with
  | zero => exact gasNonInc_zero
  | succ f ih => exact gasNonInc_succ ih

/-! ## Mutual fuel adequacy by strong induction on gas -/

private theorem call_ne_outOfFuel_of_theta
    {f : Nat} {gasCost : Nat} {blobVersionedHashes : List ByteArray}
    {gas source recipient t value value' inOffset inSize outOffset outSize : UInt256}
    {permission : Bool} {s : State} {fork : Fork}
    (hΘ : ∀ (A' : Substate),
      EVM.Θ f blobVersionedHashes s.createdAccounts s.genesisBlockHeader s.blocks
        s.accountMap s.σ₀ A' (AccountAddress.ofUInt256 source) s.executionEnv.sender
        (AccountAddress.ofUInt256 recipient)
        (effectiveToExecute s.accountMap (AccountAddress.ofUInt256 t) fork.hasEIP7702)
        (UInt256.ofNat (Ccallgas (AccountAddress.ofUInt256 t) (AccountAddress.ofUInt256 recipient)
          value gas s.accountMap s.toMachineState s.substate fork))
        (UInt256.ofNat s.executionEnv.gasPrice) value value'
        (s.memory.readWithPadding inOffset.toNat inSize.toNat)
        (s.executionEnv.depth + 1) s.executionEnv.header permission s.executionEnv.chainId fork ≠
        .error .OutOfFuel) :
    EVM.call (f + 1) gasCost blobVersionedHashes gas source recipient t value value'
      inOffset inSize outOffset outSize permission s fork ≠ .error .OutOfFuel := by
  rw [EVM.call.eq_def]
  dsimp only [Bind.bind, Except.bind]
  by_cases hcond :
      value ≤ (s.accountMap.get? s.executionEnv.codeOwner |>.option ⟨0⟩ (·.balance)) ∧
        s.executionEnv.depth < 1024
  · rw [ite_eq_left hcond]
    exact except_bind_ne_outOfFuel (hΘ _) (fun ⟨_, _, _, _, _, _⟩ _ => by dsimp only; intro h; cases h)
  · rw [ite_eq_right hcond]
    intro h; cases h

private theorem X_ne_outOfFuel_aux (n : Nat) :
    ∀ (f : Nat) (vj : Array UInt256) (s : State) (fork : Fork),
      s.gasAvailable.toNat = n →
      n + 2 < f →
      EVM.X f vj s fork ≠ .error .OutOfFuel := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hΞ_lt :
        ∀ {cA gbh blks σ σ₀} {g : UInt256} {A I fork f},
          g.toNat < n → g.toNat + 3 < f →
          EVM.Ξ f cA gbh blks σ σ₀ g A I fork ≠ .error .OutOfFuel := by
      intro cA gbh blks σ σ₀ g A I fork f hlt hf
      cases f with
      | zero => omega
      | succ f' =>
        rw [EVM.Ξ.eq_def]
        dsimp only [Bind.bind, Except.bind]
        refine except_bind_ne_outOfFuel
          (ih g.toNat hlt f' (D_J I.code ⟨0⟩) _ fork rfl (by omega)) ?_
        intro r _
        cases r <;> (intro h; cases h)
    have hΘ_lt :
        ∀ {bvh cA gbh blks σ σ₀ A s o r c} {g : UInt256} {p v v' d e H w chainId fork f},
          g.toNat < n → g.toNat + 4 < f →
          EVM.Θ f bvh cA gbh blks σ σ₀ A s o r c g p v v' d e H w chainId fork ≠
            .error .OutOfFuel := by
      intro bvh cA gbh blks σ σ₀ A s o r c g p v v' d e H w chainId fork f hlt hf
      cases f with
      | zero => omega
      | succ f' =>
        rw [EVM.Θ.eq_def]
        cases c with
        | Precompiled p =>
          dsimp only [Bind.bind, Except.bind]
          intro h; cases h
        | Code code =>
          dsimp only [Bind.bind, Except.bind]
          split
          · rename_i e hΞ
            have hne : e ≠ .OutOfFuel := fun he => by
              subst he; exact hΞ_lt (f := f') hlt (by omega) hΞ
            rw [beq_outOfFuel_eq_false hne, ite_eq_right Bool.false_ne_true]
            intro h; cases h
          · rename_i res hΞ
            cases res with
            | revert _ _ => intro h; cases h
            | success tup _ => rcases tup with ⟨_, _, _, _⟩; intro h; cases h
    have hΛ_lt :
        ∀ {bvh cA gbh blks σ σ₀ A s o} {g : UInt256} {p v i e ζ H w chainId fork f},
          g.toNat < n → g.toNat + 4 < f →
          EVM.Lambda f bvh cA gbh blks σ σ₀ A s o g p v i e ζ H w chainId fork ≠
            .error .OutOfFuel := by
      intro bvh cA gbh blks σ σ₀ A s o g p v i e ζ H w chainId fork f hlt hf
      cases f with
      | zero => omega
      | succ f' =>
        rw [EVM.Lambda.eq_def]
        dsimp only
        cases L_A s ((σ.get? s |>.option ⟨0⟩ (·.nonce)) - ⟨1⟩) ζ i with
        | none => intro h; cases h
        | some lₐ =>
          dsimp only
          split
          · rename_i e hΞ
            have hne : e ≠ .OutOfFuel := fun he => by
              subst he; exact hΞ_lt (f := f') hlt (by omega) hΞ
            rw [beq_outOfFuel_eq_false hne, ite_eq_right Bool.false_ne_true]
            intro h; cases h
          · rename_i res hΞ
            cases res with
            | revert _ _ => intro h; cases h
            | success tup _ => rcases tup with ⟨_, _, _, _⟩; intro h; cases h
    intro f vj s fork hn hf
    cases f with
    | zero => omega
    | succ f' =>
      rw [EVM.X.eq_def]
      dsimp only
      rcases hdec : (decode s.toState.executionEnv.code s.pc).getD (.STOP, .none) with ⟨op, arg⟩
      dsimp only
      cases hZ : X_Z vj op s fork with
      | error e =>
        dsimp only
        intro h
        cases h
        exact X_Z_ne_outOfFuel vj op s fork hZ
      | ok zres =>
        rcases zres with ⟨mid, cost₂⟩
        dsimp only
        obtain ⟨hδ, _, _, _, hmid_le, hcost, hgas⟩ := X_Z_ok_bounds hZ
        have hstep_ne : EVM.step f' cost₂ (some (op, arg)) mid fork ≠ .error .OutOfFuel := by
          cases f' with
          | zero => omega
          | succ f'' =>
            rw [EVM.step.eq_def]
            dsimp only [Bind.bind, Except.bind, pure, Except.pure]
            have hlt_size := mid.gasAvailable.toNat_lt_size
            cases op with
            | System sys =>
              cases sys with
              | CREATE =>
                cases hpop : mid.stack.pop3 with
                | none => dsimp only; intro h; cases h
                | some popped =>
                  rcases popped with ⟨stack, μ₀, μ₁, μ₂⟩
                  dsimp only
                  have hcost_ge : 32000 ≤ cost₂ := by
                    rw [hcost]; unfold C' GasConstants.Gcreate; dsimp only; omega
                  have hsub := uint256_sub_ofNat_toNat_eq mid.gasAvailable cost₂ hgas
                  split
                  · split <;> (intro h; cases h)
                  · split
                    · refine except_bind_ne_outOfFuel ?_
                        (fun ⟨_, _, _, _, _, _, _⟩ _ => by dsimp only; split <;> (intro h; cases h))
                      have hL_le : L (mid.gasAvailable - UInt256.ofNat cost₂).toNat ≤
                          (mid.gasAvailable - UInt256.ofNat cost₂).toNat := Nat.sub_le _ _
                      have hchild : (UInt256.ofNat (L (mid.gasAvailable - UInt256.ofNat cost₂).toNat)).toNat =
                          L (mid.gasAvailable - UInt256.ofNat cost₂).toNat :=
                        UInt256.toNat_ofNat_of_lt (by omega)
                      exact hΛ_lt (by rw [hchild]; omega) (by rw [hchild]; omega)
                    · split <;> (intro h; cases h)
              | CREATE2 =>
                cases hpop : mid.stack.pop4 with
                | none => dsimp only; intro h; cases h
                | some popped =>
                  rcases popped with ⟨stack, μ₀, μ₁, μ₂, μ₃⟩
                  dsimp only
                  have hcost_ge : 32000 ≤ cost₂ := by
                    rw [hcost]; unfold C' GasConstants.Gcreate; dsimp only; omega
                  have hsub := uint256_sub_ofNat_toNat_eq mid.gasAvailable cost₂ hgas
                  split
                  · split <;> (intro h; cases h)
                  · split
                    · refine except_bind_ne_outOfFuel ?_
                        (fun ⟨_, _, _, _, _, _, _⟩ _ => by dsimp only; split <;> (intro h; cases h))
                      have hL_le : L (mid.gasAvailable - UInt256.ofNat cost₂).toNat ≤
                          (mid.gasAvailable - UInt256.ofNat cost₂).toNat := Nat.sub_le _ _
                      have hchild : (UInt256.ofNat (L (mid.gasAvailable - UInt256.ofNat cost₂).toNat)).toNat =
                          L (mid.gasAvailable - UInt256.ofNat cost₂).toNat :=
                        UInt256.toNat_ofNat_of_lt (by omega)
                      exact hΛ_lt (by rw [hchild]; omega) (by rw [hchild]; omega)
                    · split <;> (intro h; cases h)
              | CALL =>
                cases hpop : mid.stack.pop7 with
                | none => dsimp only; intro h; cases h
                | some popped =>
                  rcases popped with ⟨stack, μ₀, μ₁, μ₂, μ₃, μ₄, μ₅, μ₆⟩
                  dsimp only
                  have hst := pop7_eq_some_iff hpop
                  have hcg :
                      Ccallgas (AccountAddress.ofUInt256 μ₁) (AccountAddress.ofUInt256 μ₁) μ₂ μ₀
                        mid.accountMap mid.toMachineState mid.substate fork + 100 ≤ cost₂ := by
                    rw [hcost]; unfold C'; dsimp only; rw [hst]
                    exact Ccallgas_add_le_Ccall _ _ _ _ _ _ _ _
                  cases f'' with
                  | zero => omega
                  | succ f''' =>
                    refine except_bind_ne_outOfFuel (call_ne_outOfFuel_of_theta fun _ => ?_)
                      (fun ⟨_, _⟩ _ => by dsimp only; intro h; cases h)
                    have hchild :
                        (UInt256.ofNat (Ccallgas (AccountAddress.ofUInt256 μ₁)
                          (AccountAddress.ofUInt256 μ₁) μ₂ μ₀
                          mid.accountMap mid.toMachineState mid.substate fork)).toNat =
                        Ccallgas (AccountAddress.ofUInt256 μ₁) (AccountAddress.ofUInt256 μ₁) μ₂ μ₀
                          mid.accountMap mid.toMachineState mid.substate fork :=
                      UInt256.toNat_ofNat_of_lt (by omega)
                    exact hΘ_lt (by rw [hchild]; omega) (by rw [hchild]; omega)
              | CALLCODE =>
                cases hpop : mid.stack.pop7 with
                | none => dsimp only; intro h; cases h
                | some popped =>
                  rcases popped with ⟨stack, μ₀, μ₁, μ₂, μ₃, μ₄, μ₅, μ₆⟩
                  dsimp only
                  have hst := pop7_eq_some_iff hpop
                  have hcg :
                      Ccallgas (AccountAddress.ofUInt256 μ₁)
                        (AccountAddress.ofUInt256 (UInt256.ofNat mid.executionEnv.codeOwner.val)) μ₂ μ₀
                        mid.accountMap mid.toMachineState mid.substate fork + 100 ≤ cost₂ := by
                    rw [ofUInt256_ofNat_accountAddress, hcost]; unfold C'; dsimp only; rw [hst]
                    exact Ccallgas_add_le_Ccall _ _ _ _ _ _ _ _
                  cases f'' with
                  | zero => omega
                  | succ f''' =>
                    refine except_bind_ne_outOfFuel (call_ne_outOfFuel_of_theta fun _ => ?_)
                      (fun ⟨_, _⟩ _ => by dsimp only; intro h; cases h)
                    have hchild :
                        (UInt256.ofNat (Ccallgas (AccountAddress.ofUInt256 μ₁)
                          (AccountAddress.ofUInt256 (UInt256.ofNat mid.executionEnv.codeOwner.val)) μ₂ μ₀
                          mid.accountMap mid.toMachineState mid.substate fork)).toNat =
                        Ccallgas (AccountAddress.ofUInt256 μ₁)
                          (AccountAddress.ofUInt256 (UInt256.ofNat mid.executionEnv.codeOwner.val)) μ₂ μ₀
                          mid.accountMap mid.toMachineState mid.substate fork :=
                      UInt256.toNat_ofNat_of_lt (by omega)
                    exact hΘ_lt (by rw [hchild]; omega) (by rw [hchild]; omega)
              | DELEGATECALL =>
                cases hpop : mid.stack.pop6 with
                | none => dsimp only; intro h; cases h
                | some popped =>
                  rcases popped with ⟨stack, μ₀, μ₁, μ₃, μ₄, μ₅, μ₆⟩
                  dsimp only
                  have hst := pop6_eq_some_iff hpop
                  have hcg :
                      Ccallgas (AccountAddress.ofUInt256 μ₁)
                        (AccountAddress.ofUInt256 (UInt256.ofNat mid.executionEnv.codeOwner.val)) ⟨0⟩ μ₀
                        mid.accountMap mid.toMachineState mid.substate fork + 100 ≤ cost₂ := by
                    rw [ofUInt256_ofNat_accountAddress, hcost]; unfold C'; dsimp only; rw [hst]
                    exact Ccallgas_add_le_Ccall _ _ _ _ _ _ _ _
                  cases f'' with
                  | zero => omega
                  | succ f''' =>
                    refine except_bind_ne_outOfFuel (call_ne_outOfFuel_of_theta fun _ => ?_)
                      (fun ⟨_, _⟩ _ => by dsimp only; intro h; cases h)
                    have hchild :
                        (UInt256.ofNat (Ccallgas (AccountAddress.ofUInt256 μ₁)
                          (AccountAddress.ofUInt256 (UInt256.ofNat mid.executionEnv.codeOwner.val)) ⟨0⟩ μ₀
                          mid.accountMap mid.toMachineState mid.substate fork)).toNat =
                        Ccallgas (AccountAddress.ofUInt256 μ₁)
                          (AccountAddress.ofUInt256 (UInt256.ofNat mid.executionEnv.codeOwner.val)) ⟨0⟩ μ₀
                          mid.accountMap mid.toMachineState mid.substate fork :=
                      UInt256.toNat_ofNat_of_lt (by omega)
                    exact hΘ_lt (by rw [hchild]; omega) (by rw [hchild]; omega)
              | STATICCALL =>
                cases hpop : mid.stack.pop6 with
                | none => dsimp only; intro h; cases h
                | some popped =>
                  rcases popped with ⟨stack, μ₀, μ₁, μ₃, μ₄, μ₅, μ₆⟩
                  dsimp only
                  have hst := pop6_eq_some_iff hpop
                  have hcg :
                      Ccallgas (AccountAddress.ofUInt256 μ₁) (AccountAddress.ofUInt256 μ₁) ⟨0⟩ μ₀
                        mid.accountMap mid.toMachineState mid.substate fork + 100 ≤ cost₂ := by
                    rw [hcost]; unfold C'; dsimp only; rw [hst]
                    exact Ccallgas_add_le_Ccall _ _ _ _ _ _ _ _
                  cases f'' with
                  | zero => omega
                  | succ f''' =>
                    refine except_bind_ne_outOfFuel (call_ne_outOfFuel_of_theta fun _ => ?_)
                      (fun ⟨_, _⟩ _ => by dsimp only; intro h; cases h)
                    have hchild :
                        (UInt256.ofNat (Ccallgas (AccountAddress.ofUInt256 μ₁)
                          (AccountAddress.ofUInt256 μ₁) ⟨0⟩ μ₀
                          mid.accountMap mid.toMachineState mid.substate fork)).toNat =
                        Ccallgas (AccountAddress.ofUInt256 μ₁) (AccountAddress.ofUInt256 μ₁) ⟨0⟩ μ₀
                          mid.accountMap mid.toMachineState mid.substate fork :=
                      UInt256.toNat_ofNat_of_lt (by omega)
                    exact hΘ_lt (by rw [hchild]; omega) (by rw [hchild]; omega)
              | RETURN | REVERT | INVALID | SELFDESTRUCT =>
                exact evm_step_ne_outOfFuel _ _ _
            | _ =>
              exact evm_step_ne_outOfFuel _ _ _
        cases hstep : EVM.step f' cost₂ (some (op, arg)) mid fork with
        | error e =>
          dsimp only
          intro h
          cases h
          exact hstep_ne hstep
        | ok post =>
          dsimp only
          cases hH : X_H post.toMachineState op with
          | none =>
            dsimp only
            have hnh := X_H_eq_none_imp_not_halting hH
            have hlt : post.gasAvailable.toNat < mid.gasAvailable.toNat :=
              ((gasNonInc f').step hcost hgas hstep).2 hδ hnh
            exact ih post.gasAvailable.toNat (by omega) f' vj post fork rfl (by omega)
          | some o =>
            dsimp only
            split <;> (intro h; cases h)

theorem X_ne_outOfFuel {f : Nat} {vj : Array UInt256} {s : State} {fork : Fork}
    (hf : s.gasAvailable.toNat + 2 < f) :
    EVM.X f vj s fork ≠ .error .OutOfFuel :=
  X_ne_outOfFuel_aux s.gasAvailable.toNat f vj s fork rfl hf

theorem Ξ_ne_outOfFuel {f : Nat}
    {createdAccounts : Std.TreeSet AccountAddress compare}
    {genesisBlockHeader : BlockHeader} {blocks : ProcessedBlocks}
    {σ σ₀ : AccountMap .EVM} {g : UInt256} {A : Substate} {I : ExecutionEnv .EVM} {fork : Fork}
    (hf : g.toNat + 3 < f) :
    EVM.Ξ f createdAccounts genesisBlockHeader blocks σ σ₀ g A I fork ≠ .error .OutOfFuel := by
  cases f with
  | zero => omega
  | succ f' =>
    rw [EVM.Ξ.eq_def]
    dsimp only [Bind.bind, Except.bind]
    refine except_bind_ne_outOfFuel (X_ne_outOfFuel (by change g.toNat + 2 < f'; omega)) ?_
    intro r _
    cases r <;> (intro h; cases h)

theorem Θ_ne_outOfFuel {f : Nat}
    {blobVersionedHashes : List ByteArray}
    {createdAccounts : Std.TreeSet AccountAddress compare}
    {genesisBlockHeader : BlockHeader} {blocks : ProcessedBlocks}
    {σ σ₀ : AccountMap .EVM} {A : Substate} {s o r_addr : AccountAddress}
    {c : ToExecute .EVM} {g p v v' : UInt256} {d : ByteArray} {e : Nat}
    {H : BlockHeader} {w : Bool} {chainId : UInt256} {fork : Fork}
    (hf : g.toNat + 4 < f) :
    EVM.Θ f blobVersionedHashes createdAccounts genesisBlockHeader blocks
      σ σ₀ A s o r_addr c g p v v' d e H w chainId fork ≠ .error .OutOfFuel := by
  cases f with
  | zero => omega
  | succ f' =>
    rw [EVM.Θ.eq_def]
    cases c with
    | Precompiled p =>
      dsimp only [Bind.bind, Except.bind]
      intro h; cases h
    | Code code =>
      dsimp only [Bind.bind, Except.bind]
      split
      · rename_i e hΞ
        have hne : e ≠ .OutOfFuel := fun he => by
          subst he; exact Ξ_ne_outOfFuel (f := f') (g := g) (by omega) hΞ
        rw [beq_outOfFuel_eq_false hne, ite_eq_right Bool.false_ne_true]
        intro h; cases h
      · rename_i res hΞ
        cases res with
        | revert _ _ => intro h; cases h
        | success tup _ => rcases tup with ⟨_, _, _, _⟩; intro h; cases h

theorem Lambda_ne_outOfFuel {f : Nat}
    {blobVersionedHashes : List ByteArray}
    {createdAccounts : Std.TreeSet AccountAddress compare}
    {genesisBlockHeader : BlockHeader} {blocks : ProcessedBlocks}
    {σ σ₀ : AccountMap .EVM} {A : Substate} {s o : AccountAddress}
    {g p v : UInt256} {i : ByteArray} {e : UInt256} {ζ : Option ByteArray}
    {H : BlockHeader} {w : Bool} {chainId : UInt256} {fork : Fork}
    (hf : g.toNat + 4 < f) :
    EVM.Lambda f blobVersionedHashes createdAccounts genesisBlockHeader blocks
      σ σ₀ A s o g p v i e ζ H w chainId fork ≠ .error .OutOfFuel := by
  cases f with
  | zero => omega
  | succ f' =>
    rw [EVM.Lambda.eq_def]
    dsimp only
    cases L_A s ((σ.get? s |>.option ⟨0⟩ (·.nonce)) - ⟨1⟩) ζ i with
    | none => intro h; cases h
    | some lₐ =>
      dsimp only
      split
      · rename_i e hΞ
        have hne : e ≠ .OutOfFuel := fun he => by
          subst he; exact Ξ_ne_outOfFuel (f := f') (g := g) (by omega) hΞ
        rw [beq_outOfFuel_eq_false hne, ite_eq_right Bool.false_ne_true]
        intro h; cases h
      · rename_i res hΞ
        cases res with
        | revert _ _ => intro h; cases h
        | success tup _ => rcases tup with ⟨_, _, _, _⟩; intro h; cases h

theorem Υ_ne_outOfFuel {f : Nat}
    {σ : AccountMap .EVM} {H_f : Nat} {H : BlockHeader} {genesisBlockHeader : BlockHeader}
    {blocks : ProcessedBlocks} {T : Transaction} {S_T : AccountAddress}
    {chainId : UInt256} {fork : Fork}
    (hf : T.base.gasLimit.toNat + 4 < f) :
    EVM.Υ f σ H_f H genesisBlockHeader blocks T S_T chainId fork ≠
      .error (.ExecutionException .OutOfFuel) := by
  have hg :
      (UInt256.ofNat (T.base.gasLimit.toNat - EVM.intrinsicGas T fork)).toNat ≤
        T.base.gasLimit.toNat := by
    rw [UInt256.toNat_ofNat_of_lt
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) T.base.gasLimit.toNat_lt_size)]
    exact Nat.sub_le _ _
  unfold EVM.Υ
  dsimp only
  cases T.base.recipient with
  | none =>
    dsimp only
    split
    · rename_i e he
      intro h; cases h
      split at he
      · cases he
      · rename_i e' hΛ
        cases he
        exact Lambda_ne_outOfFuel (by omega) hΛ
    · intro h; cases h
  | some t =>
    dsimp only
    split
    · rename_i e he
      intro h; cases h
      split at he
      · cases he
      · rename_i e' hΘ
        cases he
        exact Θ_ne_outOfFuel (by omega) hΘ
    · intro h; cases h

/-! ## Total, fuel-free wrappers -/

/-- Total, fuel-free wrapper for `EVM.Ξ` supplying adequate fuel `g.toNat + 4`. -/
def Ξ_total
    (createdAccounts : Std.TreeSet AccountAddress compare)
    (genesisBlockHeader : BlockHeader)
    (blocks : ProcessedBlocks)
    (σ σ₀ : AccountMap .EVM)
    (g : UInt256)
    (A : Substate)
    (I : ExecutionEnv .EVM)
    (fork : Fork := .Cancun) :
    Except EVM.ExecutionException
      (ExecutionResult (Std.TreeSet AccountAddress compare × AccountMap .EVM × UInt256 × Substate)) :=
  EVM.Ξ (g.toNat + 4) createdAccounts genesisBlockHeader blocks σ σ₀ g A I fork

/-- Total, fuel-free wrapper for `EVM.Υ` supplying adequate fuel `T.base.gasLimit.toNat + 5`. -/
def Υ_total
    (σ : AccountMap .EVM)
    (H_f : Nat)
    (H : BlockHeader)
    (genesisBlockHeader : BlockHeader)
    (blocks : ProcessedBlocks)
    (T : Transaction)
    (S_T : AccountAddress)
    (chainId : UInt256 := ⟨1⟩)
    (fork : Fork := .Cancun) :
    Except EVM.Exception (AccountMap .EVM × Substate × Bool × UInt256) :=
  EVM.Υ (T.base.gasLimit.toNat + 5) σ H_f H genesisBlockHeader blocks T S_T chainId fork

theorem Ξ_total_ne_outOfFuel
    (createdAccounts : Std.TreeSet AccountAddress compare)
    (genesisBlockHeader : BlockHeader)
    (blocks : ProcessedBlocks)
    (σ σ₀ : AccountMap .EVM)
    (g : UInt256)
    (A : Substate)
    (I : ExecutionEnv .EVM)
    (fork : Fork := .Cancun) :
    Ξ_total createdAccounts genesisBlockHeader blocks σ σ₀ g A I fork ≠ .error .OutOfFuel :=
  Ξ_ne_outOfFuel (by omega)

theorem Ξ_total_iff_XiExec
    (createdAccounts : Std.TreeSet AccountAddress compare)
    (genesisBlockHeader : BlockHeader)
    (blocks : ProcessedBlocks)
    (σ σ₀ : AccountMap .EVM)
    (g : UInt256)
    (A : Substate)
    (I : ExecutionEnv .EVM)
    (fork : Fork := .Cancun)
    (r : Except EVM.ExecutionException
      (ExecutionResult (Std.TreeSet AccountAddress compare × AccountMap .EVM × UInt256 × Substate))) :
    XiExec createdAccounts genesisBlockHeader blocks σ σ₀ g A I fork r ↔
      Ξ_total createdAccounts genesisBlockHeader blocks σ σ₀ g A I fork = r := by
  have hne := Ξ_total_ne_outOfFuel createdAccounts genesisBlockHeader blocks σ σ₀ g A I fork
  constructor
  · intro h
    exact XiExec.unique (XiExec.of_fuel (g.toNat + 4) rfl hne) h
  · intro h
    exact h ▸ XiExec.of_fuel (g.toNat + 4) rfl hne

theorem Υ_total_ne_outOfFuel
    (σ : AccountMap .EVM)
    (H_f : Nat)
    (H : BlockHeader)
    (genesisBlockHeader : BlockHeader)
    (blocks : ProcessedBlocks)
    (T : Transaction)
    (S_T : AccountAddress)
    (chainId : UInt256 := ⟨1⟩)
    (fork : Fork := .Cancun) :
    Υ_total σ H_f H genesisBlockHeader blocks T S_T chainId fork ≠
      .error (.ExecutionException .OutOfFuel) :=
  Υ_ne_outOfFuel (by omega)

theorem Υ_total_iff_UpsilonExec
    (σ : AccountMap .EVM)
    (H_f : Nat)
    (H : BlockHeader)
    (genesisBlockHeader : BlockHeader)
    (blocks : ProcessedBlocks)
    (T : Transaction)
    (S_T : AccountAddress)
    (chainId : UInt256 := ⟨1⟩)
    (fork : Fork := .Cancun)
    (res : Except EVM.Exception (AccountMap .EVM × Substate × Bool × UInt256)) :
    UpsilonExec σ H_f H genesisBlockHeader blocks T S_T chainId fork res ↔
      Υ_total σ H_f H genesisBlockHeader blocks T S_T chainId fork = res := by
  have hne := Υ_total_ne_outOfFuel σ H_f H genesisBlockHeader blocks T S_T chainId fork
  constructor
  · intro h
    exact UpsilonExec.unique (UpsilonExec.of_fuel (T.base.gasLimit.toNat + 5) rfl hne) h
  · intro h
    exact h ▸ UpsilonExec.of_fuel (T.base.gasLimit.toNat + 5) rfl hne

end EvmYul.EVM.Proof
