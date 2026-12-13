import EvmYul.EVM.Semantics

/-!
# Fuel monotonicity and fuel-free execution predicates for EVM

The EVM interpreter functions (`call`, `step`, `X`, `Ξ`, `Lambda`, `Θ`, `Υ`) take a recursion
bound `fuel : Nat`. At `fuel = 0`, every mutually recursive function returns `.error .OutOfFuel`.

`EvmYul.EVM.Proof.Fuel.mono` proves fuel monotonicity: any result other than `.error .OutOfFuel`
at `fuel` is preserved at every `fuel' ≥ fuel`. The fuel-free predicates `XExec`, `XiExec`,
`ThetaExec`, `LambdaExec`, and `UpsilonExec` existentially quantify over `fuel` and require a
non-`OutOfFuel` result, so every execution has at most one outcome.
-/

namespace EvmYul.EVM.Proof.Fuel

open EvmYul EvmYul.EVM

/-- Either `r` is `.error .OutOfFuel`, or `r = r'`. Every mutually recursive EVM interpreter
function satisfies this relation between `fuel` and `fuel + 1`. -/
def OutOfFuelOrEq {α : Type} (r r' : Except EVM.ExecutionException α) : Prop :=
  r = .error .OutOfFuel ∨ r = r'

namespace OutOfFuelOrEq

variable {α β : Type} {a b c : Except EVM.ExecutionException α}

theorem trans (hab : OutOfFuelOrEq a b) (hbc : OutOfFuelOrEq b c) : OutOfFuelOrEq a c := by
  rcases hab with h | h
  · exact .inl h
  · rw [h]; exact hbc

/-- Any function `F` that propagates `.error .OutOfFuel` preserves `OutOfFuelOrEq`. -/
theorem map {F : Except EVM.ExecutionException α → Except EVM.ExecutionException β}
    (hF : F (.error .OutOfFuel) = .error .OutOfFuel) (h : OutOfFuelOrEq a b) :
    OutOfFuelOrEq (F a) (F b) := by
  rcases h with h | h
  · exact .inl (by rw [h, hF])
  · exact .inr (by rw [h])

theorem eq_of_ne (h : OutOfFuelOrEq a b) (ha : a ≠ .error .OutOfFuel) : b = a := by
  rcases h with h | h
  · exact absurd h ha
  · exact h.symm

/-- If `OutOfFuelOrEq (F n) (F (n + 1))` holds for every `n`, and `F fuel = r` with
`r ≠ .error .OutOfFuel`, then `F fuel' = r` for every `fuel' ≥ fuel`. -/
theorem eq_of_le {F : Nat → Except EVM.ExecutionException α}
    (hstep : ∀ n, OutOfFuelOrEq (F n) (F (n + 1))) {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {r : Except EVM.ExecutionException α} (h : F fuel = r) (hr : r ≠ .error .OutOfFuel) :
    F fuel' = r := by
  subst h
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction extra with
  | zero => rfl
  | succ extra ih =>
      have ih := ih (Nat.le_add_right fuel extra)
      rw [← ih]
      exact (hstep (fuel + extra)).eq_of_ne (by rw [ih]; exact hr)

/-- If `OutOfFuelOrEq (F n) (F (n + 1))` holds for every `n`, then `F` has at most one result
other than `.error .OutOfFuel`. -/
theorem unique {F : Nat → Except EVM.ExecutionException α}
    (hstep : ∀ n, OutOfFuelOrEq (F n) (F (n + 1)))
    {f₁ f₂ : Nat} {r₁ r₂ : Except EVM.ExecutionException α}
    (h₁ : F f₁ = r₁) (hr₁ : r₁ ≠ .error .OutOfFuel)
    (h₂ : F f₂ = r₂) (hr₂ : r₂ ≠ .error .OutOfFuel) :
    r₁ = r₂ :=
  (eq_of_le hstep (Nat.le_max_left f₁ f₂) h₁ hr₁).symm.trans
    (eq_of_le hstep (Nat.le_max_right f₁ f₂) h₂ hr₂)

end OutOfFuelOrEq

private theorem except_bind_mono {α β : Type}
    {a b : Except EVM.ExecutionException α} (h : OutOfFuelOrEq a b)
    (f : α → Except EVM.ExecutionException β) :
    OutOfFuelOrEq (Except.bind a f) (Except.bind b f) := by
  rcases h with h | h
  · exact .inl (by rw [h]; rfl)
  · exact .inr (by rw [h])

/-- For each mutually recursive EVM interpreter function: the result at `fuel` is
`.error .OutOfFuel`, or it equals the result at `fuel + 1`. -/
structure Mono (fuel : Nat) : Prop where
  call : ∀ gasCost blobVersionedHashes gas source recipient t value value'
      inOffset inSize outOffset outSize permission evmState fork,
    OutOfFuelOrEq
      (EVM.call fuel gasCost blobVersionedHashes gas source recipient t value value'
        inOffset inSize outOffset outSize permission evmState fork)
      (EVM.call (fuel + 1) gasCost blobVersionedHashes gas source recipient t value value'
        inOffset inSize outOffset outSize permission evmState fork)
  step : ∀ gasCost instr evmState fork,
    OutOfFuelOrEq
      (EVM.step fuel gasCost instr evmState fork)
      (EVM.step (fuel + 1) gasCost instr evmState fork)
  X : ∀ validJumps evmState fork,
    OutOfFuelOrEq
      (EVM.X fuel validJumps evmState fork)
      (EVM.X (fuel + 1) validJumps evmState fork)
  Ξ : ∀ createdAccounts genesisBlockHeader blocks σ σ₀ g A I fork,
    OutOfFuelOrEq
      (EVM.Ξ fuel createdAccounts genesisBlockHeader blocks σ σ₀ g A I fork)
      (EVM.Ξ (fuel + 1) createdAccounts genesisBlockHeader blocks σ σ₀ g A I fork)
  Lambda : ∀ blobVersionedHashes createdAccounts genesisBlockHeader blocks σ σ₀ A s o g p v i e ζ
      H w chainId fork,
    OutOfFuelOrEq
      (EVM.Lambda fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks σ σ₀ A s o g p
        v i e ζ H w chainId fork)
      (EVM.Lambda (fuel + 1) blobVersionedHashes createdAccounts genesisBlockHeader blocks σ σ₀ A s
        o g p v i e ζ H w chainId fork)
  Θ : ∀ blobVersionedHashes createdAccounts genesisBlockHeader blocks σ σ₀ A s o r c g p v v' d e
      H w chainId fork,
    OutOfFuelOrEq
      (EVM.Θ fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks σ σ₀ A s o r c g p
        v v' d e H w chainId fork)
      (EVM.Θ (fuel + 1) blobVersionedHashes createdAccounts genesisBlockHeader blocks σ σ₀ A s o r c
        g p v v' d e H w chainId fork)

/-! ## Base case (`fuel = 0`) -/

private theorem mono_zero : Mono 0 where
  call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := .inl (by rw [EVM.call.eq_def])
  step _ _ _ _ := .inl (by rw [EVM.step.eq_def])
  X _ _ _ := .inl (by rw [EVM.X.eq_def])
  Ξ _ _ _ _ _ _ _ _ _ := .inl (by rw [EVM.Ξ.eq_def])
  Lambda _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := .inl (by rw [EVM.Lambda.eq_def])
  Θ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := .inl (by rw [EVM.Θ.eq_def])

/-! ## Inductive step -/

section Step

variable {fuel : Nat}

private theorem call_succ (ih : Mono fuel)
    (gasCost : Nat) (blobVersionedHashes : List ByteArray)
    (gas source recipient t value value' inOffset inSize outOffset outSize : UInt256)
    (permission : Bool) (evmState : State) (fork : Fork) :
    OutOfFuelOrEq
      (EVM.call (fuel + 1) gasCost blobVersionedHashes gas source recipient t value value'
        inOffset inSize outOffset outSize permission evmState fork)
      (EVM.call (fuel + 2) gasCost blobVersionedHashes gas source recipient t value value'
        inOffset inSize outOffset outSize permission evmState fork) := by
  rw [EVM.call.eq_def, EVM.call.eq_def (fuel := fuel + 2)]
  dsimp only [Bind.bind, Except.bind]
  by_cases hcond :
      value ≤ (evmState.accountMap.get? evmState.executionEnv.codeOwner |>.option ⟨0⟩ (·.balance)) ∧
        evmState.executionEnv.depth < 1024
  · simp only [hcond]
    exact except_bind_mono (ih.Θ ..) _
  · simp only [hcond]
    exact .inr rfl

private theorem step_some_succ (ih : Mono fuel) (gasCost : ℕ)
    (op : Operation .EVM) (arg : Option (UInt256 × Nat)) (evmState : State) (fork : Fork) :
    OutOfFuelOrEq
      (EVM.step (fuel + 1) gasCost (some (op, arg)) evmState fork)
      (EVM.step (fuel + 2) gasCost (some (op, arg)) evmState fork) := by
  rw [EVM.step.eq_def, EVM.step.eq_def (fuel := fuel + 2)]
  dsimp only [Bind.bind, Except.bind, pure, Except.pure]
  cases op with
  | System s =>
    cases s with
    | CREATE =>
      dsimp only
      cases evmState.stack.pop3 with
      | none => exact .inr rfl
      | some popped =>
        rcases popped with ⟨stack, μ₀, μ₁, μ₂⟩
        dsimp only [Bind.bind]
        split
        · exact .inr rfl
        · split
          · rcases ih.Lambda evmState.executionEnv.blobVersionedHashes evmState.createdAccounts
              evmState.genesisBlockHeader evmState.blocks
              (evmState.accountMap.insert evmState.executionEnv.codeOwner
                { (evmState.accountMap.get? evmState.executionEnv.codeOwner |>.getD default) with
                  nonce := (evmState.accountMap.get? evmState.executionEnv.codeOwner |>.getD default).nonce + ⟨1⟩ })
              evmState.σ₀ evmState.toState.substate evmState.executionEnv.codeOwner
              evmState.executionEnv.sender
              (.ofNat (L (evmState.gasAvailable - UInt256.ofNat gasCost).toNat))
              (.ofNat evmState.executionEnv.gasPrice) μ₀
              (evmState.memory.readWithPadding μ₁.toNat μ₂.toNat)
              (.ofNat (evmState.executionEnv.depth + 1)) none
              evmState.executionEnv.header evmState.executionEnv.perm
              evmState.executionEnv.chainId fork with h | h
            · exact .inl (by rw [h])
            · exact .inr (by rw [h])
          · exact .inr rfl
    | CREATE2 =>
      dsimp only
      cases evmState.stack.pop4 with
      | none => exact .inr rfl
      | some popped =>
        rcases popped with ⟨stack, μ₀, μ₁, μ₂, μ₃⟩
        dsimp only [Bind.bind]
        split
        · exact .inr rfl
        · split
          · rcases ih.Lambda evmState.executionEnv.blobVersionedHashes evmState.createdAccounts
              evmState.genesisBlockHeader evmState.blocks
              (evmState.accountMap.insert evmState.executionEnv.codeOwner
                { (evmState.accountMap.get? evmState.executionEnv.codeOwner |>.getD default) with
                  nonce := (evmState.accountMap.get? evmState.executionEnv.codeOwner |>.getD default).nonce + ⟨1⟩ })
              evmState.σ₀ evmState.toState.substate evmState.executionEnv.codeOwner
              evmState.executionEnv.sender
              (.ofNat (L (evmState.gasAvailable - UInt256.ofNat gasCost).toNat))
              (.ofNat evmState.executionEnv.gasPrice) μ₀
              (evmState.memory.readWithPadding μ₁.toNat μ₂.toNat)
              (.ofNat (evmState.executionEnv.depth + 1)) (some (UInt256.toByteArray μ₃))
              evmState.executionEnv.header evmState.executionEnv.perm
              evmState.executionEnv.chainId fork with h | h
            · exact .inl (by rw [h])
            · exact .inr (by rw [h])
          · exact .inr rfl
    | CALL =>
      dsimp only
      cases evmState.stack.pop7 with
      | none => exact .inr rfl
      | some popped =>
        rcases popped with ⟨stack, μ₀, μ₁, μ₂, μ₃, μ₄, μ₅, μ₆⟩
        dsimp only [Bind.bind, Except.bind]
        exact except_bind_mono (ih.call ..) _
    | CALLCODE =>
      dsimp only
      cases evmState.stack.pop7 with
      | none => exact .inr rfl
      | some popped =>
        rcases popped with ⟨stack, μ₀, μ₁, μ₂, μ₃, μ₄, μ₅, μ₆⟩
        dsimp only [Bind.bind, Except.bind]
        exact except_bind_mono (ih.call ..) _
    | DELEGATECALL =>
      dsimp only
      cases evmState.stack.pop6 with
      | none => exact .inr rfl
      | some popped =>
        rcases popped with ⟨stack, μ₀, μ₁, μ₃, μ₄, μ₅, μ₆⟩
        dsimp only [Bind.bind, Except.bind]
        exact except_bind_mono (ih.call ..) _
    | STATICCALL =>
      dsimp only
      cases evmState.stack.pop6 with
      | none => exact .inr rfl
      | some popped =>
        rcases popped with ⟨stack, μ₀, μ₁, μ₃, μ₄, μ₅, μ₆⟩
        dsimp only [Bind.bind, Except.bind]
        exact except_bind_mono (ih.call ..) _
    | RETURN => exact .inr rfl
    | REVERT => exact .inr rfl
    | INVALID => exact .inr rfl
    | SELFDESTRUCT => exact .inr rfl
  | _ => exact .inr rfl

private theorem step_succ (ih : Mono fuel) (gasCost : ℕ)
    (instr : Option (Operation .EVM × Option (UInt256 × Nat))) (evmState : State) (fork : Fork) :
    OutOfFuelOrEq
      (EVM.step (fuel + 1) gasCost instr evmState fork)
      (EVM.step (fuel + 2) gasCost instr evmState fork) := by
  cases instr with
  | some pair =>
    rcases pair with ⟨op, arg⟩
    exact step_some_succ ih gasCost op arg evmState fork
  | none =>
    rw [EVM.step.eq_def, EVM.step.eq_def (fuel := fuel + 2)]
    dsimp only [Bind.bind, Except.bind]
    cases fetchInstr evmState.toState.executionEnv evmState.pc with
    | error e => exact .inr rfl
    | ok pair =>
      rcases pair with ⟨op, arg⟩
      have h := step_some_succ ih gasCost op arg evmState fork
      rw [EVM.step.eq_def, EVM.step.eq_def (fuel := fuel + 2)] at h
      simpa only [Bind.bind, Except.bind, pure, Except.pure] using h

private theorem X_succ (ih : Mono fuel) (validJumps : Array UInt256) (evmState : State) (fork : Fork) :
    OutOfFuelOrEq
      (EVM.X (fuel + 1) validJumps evmState fork)
      (EVM.X (fuel + 2) validJumps evmState fork) := by
  rw [EVM.X.eq_def, EVM.X.eq_def (fuel := fuel + 2)]
  dsimp only
  cases X_Z validJumps
      ((decode evmState.toState.executionEnv.code evmState.pc).getD (.STOP, .none)).1
      evmState fork with
  | error e => exact .inr rfl
  | ok zres =>
    rcases zres with ⟨s₁, cost₂⟩
    dsimp only
    rcases ih.step cost₂
        (some ((decode evmState.toState.executionEnv.code evmState.pc).getD (.STOP, .none)))
        s₁ fork with hstep | hstep
    · exact .inl (by rw [hstep])
    · rw [← hstep]
      cases EVM.step fuel cost₂
          (some ((decode evmState.toState.executionEnv.code evmState.pc).getD (.STOP, .none)))
          s₁ fork with
      | error e => exact .inr rfl
      | ok evmState' =>
        dsimp only
        cases X_H evmState'.toMachineState
            ((decode evmState.toState.executionEnv.code evmState.pc).getD (.STOP, .none)).1 with
        | none => exact ih.X validJumps evmState' fork
        | some o => exact .inr rfl

private theorem Ξ_succ (ih : Mono fuel)
    (createdAccounts : Std.TreeSet AccountAddress compare)
    (genesisBlockHeader : BlockHeader) (blocks : ProcessedBlocks)
    (σ σ₀ : AccountMap .EVM) (g : UInt256) (A : Substate) (I : ExecutionEnv .EVM) (fork : Fork) :
    OutOfFuelOrEq
      (EVM.Ξ (fuel + 1) createdAccounts genesisBlockHeader blocks σ σ₀ g A I fork)
      (EVM.Ξ (fuel + 2) createdAccounts genesisBlockHeader blocks σ σ₀ g A I fork) := by
  rw [EVM.Ξ.eq_def, EVM.Ξ.eq_def (fuel := fuel + 2)]
  dsimp only [Bind.bind, Except.bind]
  exact except_bind_mono (ih.X ..) _

private theorem Lambda_succ (ih : Mono fuel)
    (blobVersionedHashes : List ByteArray)
    (createdAccounts : Std.TreeSet AccountAddress compare)
    (genesisBlockHeader : BlockHeader) (blocks : ProcessedBlocks)
    (σ σ₀ : AccountMap .EVM) (A : Substate) (s o : AccountAddress)
    (g p v : UInt256) (i : ByteArray) (e : UInt256) (ζ : Option ByteArray)
    (H : BlockHeader) (w : Bool) (chainId : UInt256) (fork : Fork) :
    OutOfFuelOrEq
      (EVM.Lambda (fuel + 1) blobVersionedHashes createdAccounts genesisBlockHeader blocks
        σ σ₀ A s o g p v i e ζ H w chainId fork)
      (EVM.Lambda (fuel + 2) blobVersionedHashes createdAccounts genesisBlockHeader blocks
        σ σ₀ A s o g p v i e ζ H w chainId fork) := by
  rw [EVM.Lambda.eq_def, EVM.Lambda.eq_def (fuel := fuel + 2)]
  dsimp only
  cases L_A s ((σ.get? s |>.option ⟨0⟩ (·.nonce)) - ⟨1⟩) ζ i with
  | none => exact .inr rfl
  | some lₐ =>
    dsimp only
    rcases ih.Ξ _ genesisBlockHeader blocks _ σ₀ g _ _ fork with h | h
    · exact .inl (by rw [h]; rfl)
    · exact .inr (by rw [h])

private theorem Θ_succ (ih : Mono fuel)
    (blobVersionedHashes : List ByteArray)
    (createdAccounts : Std.TreeSet AccountAddress compare)
    (genesisBlockHeader : BlockHeader) (blocks : ProcessedBlocks)
    (σ σ₀ : AccountMap .EVM) (A : Substate) (s o r : AccountAddress)
    (c : ToExecute .EVM) (g p v v' : UInt256) (d : ByteArray) (e : Nat)
    (H : BlockHeader) (w : Bool) (chainId : UInt256) (fork : Fork) :
    OutOfFuelOrEq
      (EVM.Θ (fuel + 1) blobVersionedHashes createdAccounts genesisBlockHeader blocks
        σ σ₀ A s o r c g p v v' d e H w chainId fork)
      (EVM.Θ (fuel + 2) blobVersionedHashes createdAccounts genesisBlockHeader blocks
        σ σ₀ A s o r c g p v v' d e H w chainId fork) := by
  rw [EVM.Θ.eq_def, EVM.Θ.eq_def (fuel := fuel + 2)]
  cases c with
  | Precompiled p => exact .inr rfl
  | Code code =>
    dsimp only [Bind.bind, Except.bind]
    rcases ih.Ξ createdAccounts genesisBlockHeader blocks _ σ₀ g _ _ fork with h | h
    · exact .inl (by rw [h]; rfl)
    · exact .inr (by rw [h])

end Step

private theorem mono_succ {fuel : Nat} (ih : Mono fuel) : Mono (fuel + 1) where
  call := call_succ ih
  step := step_succ ih
  X := X_succ ih
  Ξ := Ξ_succ ih
  Lambda := Lambda_succ ih
  Θ := Θ_succ ih

theorem mono (fuel : Nat) : Mono fuel := by
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
      cases fuel with
      | zero => exact mono_zero
      | succ n => exact mono_succ (ih n (Nat.lt_succ_self n))

/-! ## Monotonicity for `fuel ≤ fuel'` -/

theorem X_fuel_mono {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {validJumps : Array UInt256} {evmState : State} {fork : Fork}
    {r : Except EVM.ExecutionException (ExecutionResult State)}
    (h : EVM.X fuel validJumps evmState fork = r) (hr : r ≠ .error .OutOfFuel) :
    EVM.X fuel' validJumps evmState fork = r :=
  OutOfFuelOrEq.eq_of_le (fun n => (mono n).X validJumps evmState fork) hle h hr

theorem Ξ_fuel_mono {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {createdAccounts : Std.TreeSet AccountAddress compare}
    {genesisBlockHeader : BlockHeader} {blocks : ProcessedBlocks}
    {σ σ₀ : AccountMap .EVM} {g : UInt256} {A : Substate} {I : ExecutionEnv .EVM} {fork : Fork}
    {r : Except EVM.ExecutionException
      (ExecutionResult (Std.TreeSet AccountAddress compare × AccountMap .EVM × UInt256 × Substate))}
    (h : EVM.Ξ fuel createdAccounts genesisBlockHeader blocks σ σ₀ g A I fork = r)
    (hr : r ≠ .error .OutOfFuel) :
    EVM.Ξ fuel' createdAccounts genesisBlockHeader blocks σ σ₀ g A I fork = r :=
  OutOfFuelOrEq.eq_of_le
    (fun n => (mono n).Ξ createdAccounts genesisBlockHeader blocks σ σ₀ g A I fork) hle h hr

theorem Θ_fuel_mono {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {blobVersionedHashes : List ByteArray}
    {createdAccounts : Std.TreeSet AccountAddress compare}
    {genesisBlockHeader : BlockHeader} {blocks : ProcessedBlocks}
    {σ σ₀ : AccountMap .EVM} {A : Substate} {s o r_addr : AccountAddress}
    {c : ToExecute .EVM} {g p v v' : UInt256} {d : ByteArray} {e : Nat}
    {H : BlockHeader} {w : Bool} {chainId : UInt256} {fork : Fork}
    {res : Except EVM.ExecutionException
      (Std.TreeSet AccountAddress compare × AccountMap .EVM × UInt256 × Substate × Bool × ByteArray)}
    (h : EVM.Θ fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
      σ σ₀ A s o r_addr c g p v v' d e H w chainId fork = res)
    (hr : res ≠ .error .OutOfFuel) :
    EVM.Θ fuel' blobVersionedHashes createdAccounts genesisBlockHeader blocks
      σ σ₀ A s o r_addr c g p v v' d e H w chainId fork = res :=
  OutOfFuelOrEq.eq_of_le
    (fun n => (mono n).Θ blobVersionedHashes createdAccounts genesisBlockHeader blocks
      σ σ₀ A s o r_addr c g p v v' d e H w chainId fork) hle h hr

theorem Lambda_fuel_mono {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {blobVersionedHashes : List ByteArray}
    {createdAccounts : Std.TreeSet AccountAddress compare}
    {genesisBlockHeader : BlockHeader} {blocks : ProcessedBlocks}
    {σ σ₀ : AccountMap .EVM} {A : Substate} {s o : AccountAddress}
    {g p v : UInt256} {i : ByteArray} {e : UInt256} {ζ : Option ByteArray}
    {H : BlockHeader} {w : Bool} {chainId : UInt256} {fork : Fork}
    {res : Except EVM.ExecutionException
      (AccountAddress × Std.TreeSet AccountAddress compare × AccountMap .EVM × UInt256 × Substate × Bool × ByteArray)}
    (h : EVM.Lambda fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
      σ σ₀ A s o g p v i e ζ H w chainId fork = res)
    (hr : res ≠ .error .OutOfFuel) :
    EVM.Lambda fuel' blobVersionedHashes createdAccounts genesisBlockHeader blocks
      σ σ₀ A s o g p v i e ζ H w chainId fork = res :=
  OutOfFuelOrEq.eq_of_le
    (fun n => (mono n).Lambda blobVersionedHashes createdAccounts genesisBlockHeader blocks
      σ σ₀ A s o g p v i e ζ H w chainId fork) hle h hr

private theorem Υ_step_mono (fuel : Nat)
    (σ : AccountMap .EVM) (H_f : ℕ) (H : BlockHeader) (genesisBlockHeader : BlockHeader)
    (blocks : ProcessedBlocks) (T : Transaction) (S_T : AccountAddress)
    (chainId : UInt256) (fork : Fork) :
    EVM.Υ fuel σ H_f H genesisBlockHeader blocks T S_T chainId fork =
      .error (.ExecutionException .OutOfFuel) ∨
    EVM.Υ fuel σ H_f H genesisBlockHeader blocks T S_T chainId fork =
      EVM.Υ (fuel + 1) σ H_f H genesisBlockHeader blocks T S_T chainId fork := by
  unfold EVM.Υ
  dsimp only
  cases hrec : T.base.recipient with
  | none =>
    simp only
    rcases (mono fuel).Lambda T.blobVersionedHashes .empty genesisBlockHeader blocks _ _ _
      S_T S_T _ _ T.base.value T.base.data ⟨0⟩ none H true chainId fork with h | h
    · rw [h]; exact .inl rfl
    · rw [h]; exact .inr rfl
  | some t =>
    simp only
    rcases (mono fuel).Θ T.blobVersionedHashes .empty genesisBlockHeader blocks _ _ _
      S_T S_T t _ _ _ T.base.value T.base.value T.base.data 0 H true chainId fork with h | h
    · rw [h]; exact .inl rfl
    · rw [h]; exact .inr rfl

theorem Υ_fuel_mono {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {σ : AccountMap .EVM} {H_f : ℕ} {H : BlockHeader} {genesisBlockHeader : BlockHeader}
    {blocks : ProcessedBlocks} {T : Transaction} {S_T : AccountAddress}
    {chainId : UInt256} {fork : Fork}
    {res : Except EVM.Exception (AccountMap .EVM × Substate × Bool × UInt256)}
    (h : EVM.Υ fuel σ H_f H genesisBlockHeader blocks T S_T chainId fork = res)
    (hr : res ≠ .error (.ExecutionException .OutOfFuel)) :
    EVM.Υ fuel' σ H_f H genesisBlockHeader blocks T S_T chainId fork = res := by
  subst h
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction extra with
  | zero => rfl
  | succ extra ih =>
      have ih := ih (Nat.le_add_right fuel extra)
      rw [← ih]
      rcases Υ_step_mono (fuel + extra) σ H_f H genesisBlockHeader blocks T S_T chainId fork with h0 | heq
      · exact absurd (ih.symm.trans h0) hr
      · exact heq.symm

end EvmYul.EVM.Proof.Fuel

namespace EvmYul.EVM.Proof

open EvmYul EvmYul.EVM

export Fuel (X_fuel_mono Ξ_fuel_mono Θ_fuel_mono Lambda_fuel_mono Υ_fuel_mono)

/-! ## Fuel-free execution predicates -/

/-- Executing `X` from `evmState` terminates at some fuel with `r ≠ .error .OutOfFuel`. -/
def XExec (validJumps : Array UInt256) (evmState : State) (fork : Fork := .Cancun)
    (r : Except EVM.ExecutionException (ExecutionResult State)) : Prop :=
  ∃ fuel, EVM.X fuel validJumps evmState fork = r ∧ r ≠ .error .OutOfFuel

/-- Executing `Ξ` terminates at some fuel with `r ≠ .error .OutOfFuel`. -/
def XiExec
    (createdAccounts : Std.TreeSet AccountAddress compare)
    (genesisBlockHeader : BlockHeader) (blocks : ProcessedBlocks)
    (σ σ₀ : AccountMap .EVM) (g : UInt256) (A : Substate) (I : ExecutionEnv .EVM)
    (fork : Fork := .Cancun)
    (r : Except EVM.ExecutionException
      (ExecutionResult (Std.TreeSet AccountAddress compare × AccountMap .EVM × UInt256 × Substate))) :
    Prop :=
  ∃ fuel, EVM.Ξ fuel createdAccounts genesisBlockHeader blocks σ σ₀ g A I fork = r ∧
    r ≠ .error .OutOfFuel

/-- Executing `Θ` terminates at some fuel with `res ≠ .error .OutOfFuel`. -/
def ThetaExec
    (blobVersionedHashes : List ByteArray)
    (createdAccounts : Std.TreeSet AccountAddress compare)
    (genesisBlockHeader : BlockHeader) (blocks : ProcessedBlocks)
    (σ σ₀ : AccountMap .EVM) (A : Substate) (s o r_addr : AccountAddress)
    (c : ToExecute .EVM) (g p v v' : UInt256) (d : ByteArray) (e : Nat)
    (H : BlockHeader) (w : Bool)
    (chainId : UInt256 := ⟨1⟩) (fork : Fork := .Cancun)
    (res : Except EVM.ExecutionException
      (Std.TreeSet AccountAddress compare × AccountMap .EVM × UInt256 × Substate × Bool × ByteArray)) :
    Prop :=
  ∃ fuel,
    EVM.Θ fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
      σ σ₀ A s o r_addr c g p v v' d e H w chainId fork = res ∧
    res ≠ .error .OutOfFuel

/-- Executing `Lambda` terminates at some fuel with `res ≠ .error .OutOfFuel`. -/
def LambdaExec
    (blobVersionedHashes : List ByteArray)
    (createdAccounts : Std.TreeSet AccountAddress compare)
    (genesisBlockHeader : BlockHeader) (blocks : ProcessedBlocks)
    (σ σ₀ : AccountMap .EVM) (A : Substate) (s o : AccountAddress)
    (g p v : UInt256) (i : ByteArray) (e : UInt256) (ζ : Option ByteArray)
    (H : BlockHeader) (w : Bool)
    (chainId : UInt256 := ⟨1⟩) (fork : Fork := .Cancun)
    (res : Except EVM.ExecutionException
      (AccountAddress × Std.TreeSet AccountAddress compare × AccountMap .EVM × UInt256 × Substate × Bool × ByteArray)) :
    Prop :=
  ∃ fuel,
    EVM.Lambda fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
      σ σ₀ A s o g p v i e ζ H w chainId fork = res ∧
    res ≠ .error .OutOfFuel

/-- Executing `Υ` terminates at some fuel with `res ≠ .error (.ExecutionException .OutOfFuel)`. -/
def UpsilonExec
    (σ : AccountMap .EVM) (H_f : ℕ) (H : BlockHeader) (genesisBlockHeader : BlockHeader)
    (blocks : ProcessedBlocks) (T : Transaction) (S_T : AccountAddress)
    (chainId : UInt256 := ⟨1⟩) (fork : Fork := .Cancun)
    (res : Except EVM.Exception (AccountMap .EVM × Substate × Bool × UInt256)) : Prop :=
  ∃ fuel,
    EVM.Υ fuel σ H_f H genesisBlockHeader blocks T S_T chainId fork = res ∧
    res ≠ .error (.ExecutionException .OutOfFuel)

theorem XExec.of_fuel {validJumps : Array UInt256} {evmState : State} {fork : Fork}
    {r : Except EVM.ExecutionException (ExecutionResult State)} (fuel : Nat)
    (h : EVM.X fuel validJumps evmState fork = r) (hr : r ≠ .error .OutOfFuel := by simp) :
    XExec validJumps evmState fork r :=
  ⟨fuel, h, hr⟩

theorem XiExec.of_fuel
    {createdAccounts : Std.TreeSet AccountAddress compare}
    {genesisBlockHeader : BlockHeader} {blocks : ProcessedBlocks}
    {σ σ₀ : AccountMap .EVM} {g : UInt256} {A : Substate} {I : ExecutionEnv .EVM} {fork : Fork}
    {r : Except EVM.ExecutionException
      (ExecutionResult (Std.TreeSet AccountAddress compare × AccountMap .EVM × UInt256 × Substate))}
    (fuel : Nat)
    (h : EVM.Ξ fuel createdAccounts genesisBlockHeader blocks σ σ₀ g A I fork = r)
    (hr : r ≠ .error .OutOfFuel := by simp) :
    XiExec createdAccounts genesisBlockHeader blocks σ σ₀ g A I fork r :=
  ⟨fuel, h, hr⟩

theorem ThetaExec.of_fuel
    {blobVersionedHashes : List ByteArray}
    {createdAccounts : Std.TreeSet AccountAddress compare}
    {genesisBlockHeader : BlockHeader} {blocks : ProcessedBlocks}
    {σ σ₀ : AccountMap .EVM} {A : Substate} {s o r_addr : AccountAddress}
    {c : ToExecute .EVM} {g p v v' : UInt256} {d : ByteArray} {e : Nat}
    {H : BlockHeader} {w : Bool} {chainId : UInt256} {fork : Fork}
    {res : Except EVM.ExecutionException
      (Std.TreeSet AccountAddress compare × AccountMap .EVM × UInt256 × Substate × Bool × ByteArray)}
    (fuel : Nat)
    (h : EVM.Θ fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
      σ σ₀ A s o r_addr c g p v v' d e H w chainId fork = res)
    (hr : res ≠ .error .OutOfFuel := by simp) :
    ThetaExec blobVersionedHashes createdAccounts genesisBlockHeader blocks
      σ σ₀ A s o r_addr c g p v v' d e H w chainId fork res :=
  ⟨fuel, h, hr⟩

theorem LambdaExec.of_fuel
    {blobVersionedHashes : List ByteArray}
    {createdAccounts : Std.TreeSet AccountAddress compare}
    {genesisBlockHeader : BlockHeader} {blocks : ProcessedBlocks}
    {σ σ₀ : AccountMap .EVM} {A : Substate} {s o : AccountAddress}
    {g p v : UInt256} {i : ByteArray} {e : UInt256} {ζ : Option ByteArray}
    {H : BlockHeader} {w : Bool} {chainId : UInt256} {fork : Fork}
    {res : Except EVM.ExecutionException
      (AccountAddress × Std.TreeSet AccountAddress compare × AccountMap .EVM × UInt256 × Substate × Bool × ByteArray)}
    (fuel : Nat)
    (h : EVM.Lambda fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
      σ σ₀ A s o g p v i e ζ H w chainId fork = res)
    (hr : res ≠ .error .OutOfFuel := by simp) :
    LambdaExec blobVersionedHashes createdAccounts genesisBlockHeader blocks
      σ σ₀ A s o g p v i e ζ H w chainId fork res :=
  ⟨fuel, h, hr⟩

theorem UpsilonExec.of_fuel
    {σ : AccountMap .EVM} {H_f : ℕ} {H : BlockHeader} {genesisBlockHeader : BlockHeader}
    {blocks : ProcessedBlocks} {T : Transaction} {S_T : AccountAddress}
    {chainId : UInt256} {fork : Fork}
    {res : Except EVM.Exception (AccountMap .EVM × Substate × Bool × UInt256)}
    (fuel : Nat)
    (h : EVM.Υ fuel σ H_f H genesisBlockHeader blocks T S_T chainId fork = res)
    (hr : res ≠ .error (.ExecutionException .OutOfFuel) := by simp) :
    UpsilonExec σ H_f H genesisBlockHeader blocks T S_T chainId fork res :=
  ⟨fuel, h, hr⟩

theorem XExec.unique {validJumps : Array UInt256} {evmState : State} {fork : Fork}
    {r₁ r₂ : Except EVM.ExecutionException (ExecutionResult State)}
    (h₁ : XExec validJumps evmState fork r₁) (h₂ : XExec validJumps evmState fork r₂) :
    r₁ = r₂ :=
  let ⟨_, h₁, hr₁⟩ := h₁
  let ⟨_, h₂, hr₂⟩ := h₂
  Fuel.OutOfFuelOrEq.unique (fun n => (Fuel.mono n).X validJumps evmState fork) h₁ hr₁ h₂ hr₂

theorem XiExec.unique
    {createdAccounts : Std.TreeSet AccountAddress compare}
    {genesisBlockHeader : BlockHeader} {blocks : ProcessedBlocks}
    {σ σ₀ : AccountMap .EVM} {g : UInt256} {A : Substate} {I : ExecutionEnv .EVM} {fork : Fork}
    {r₁ r₂ : Except EVM.ExecutionException
      (ExecutionResult (Std.TreeSet AccountAddress compare × AccountMap .EVM × UInt256 × Substate))}
    (h₁ : XiExec createdAccounts genesisBlockHeader blocks σ σ₀ g A I fork r₁)
    (h₂ : XiExec createdAccounts genesisBlockHeader blocks σ σ₀ g A I fork r₂) :
    r₁ = r₂ :=
  let ⟨_, h₁, hr₁⟩ := h₁
  let ⟨_, h₂, hr₂⟩ := h₂
  Fuel.OutOfFuelOrEq.unique
    (fun n => (Fuel.mono n).Ξ createdAccounts genesisBlockHeader blocks σ σ₀ g A I fork)
    h₁ hr₁ h₂ hr₂

theorem ThetaExec.unique
    {blobVersionedHashes : List ByteArray}
    {createdAccounts : Std.TreeSet AccountAddress compare}
    {genesisBlockHeader : BlockHeader} {blocks : ProcessedBlocks}
    {σ σ₀ : AccountMap .EVM} {A : Substate} {s o r_addr : AccountAddress}
    {c : ToExecute .EVM} {g p v v' : UInt256} {d : ByteArray} {e : Nat}
    {H : BlockHeader} {w : Bool} {chainId : UInt256} {fork : Fork}
    {res₁ res₂ : Except EVM.ExecutionException
      (Std.TreeSet AccountAddress compare × AccountMap .EVM × UInt256 × Substate × Bool × ByteArray)}
    (h₁ : ThetaExec blobVersionedHashes createdAccounts genesisBlockHeader blocks
      σ σ₀ A s o r_addr c g p v v' d e H w chainId fork res₁)
    (h₂ : ThetaExec blobVersionedHashes createdAccounts genesisBlockHeader blocks
      σ σ₀ A s o r_addr c g p v v' d e H w chainId fork res₂) :
    res₁ = res₂ :=
  let ⟨_, h₁, hr₁⟩ := h₁
  let ⟨_, h₂, hr₂⟩ := h₂
  Fuel.OutOfFuelOrEq.unique
    (fun n => (Fuel.mono n).Θ blobVersionedHashes createdAccounts genesisBlockHeader blocks
      σ σ₀ A s o r_addr c g p v v' d e H w chainId fork)
    h₁ hr₁ h₂ hr₂

theorem LambdaExec.unique
    {blobVersionedHashes : List ByteArray}
    {createdAccounts : Std.TreeSet AccountAddress compare}
    {genesisBlockHeader : BlockHeader} {blocks : ProcessedBlocks}
    {σ σ₀ : AccountMap .EVM} {A : Substate} {s o : AccountAddress}
    {g p v : UInt256} {i : ByteArray} {e : UInt256} {ζ : Option ByteArray}
    {H : BlockHeader} {w : Bool} {chainId : UInt256} {fork : Fork}
    {res₁ res₂ : Except EVM.ExecutionException
      (AccountAddress × Std.TreeSet AccountAddress compare × AccountMap .EVM × UInt256 × Substate × Bool × ByteArray)}
    (h₁ : LambdaExec blobVersionedHashes createdAccounts genesisBlockHeader blocks
      σ σ₀ A s o g p v i e ζ H w chainId fork res₁)
    (h₂ : LambdaExec blobVersionedHashes createdAccounts genesisBlockHeader blocks
      σ σ₀ A s o g p v i e ζ H w chainId fork res₂) :
    res₁ = res₂ :=
  let ⟨_, h₁, hr₁⟩ := h₁
  let ⟨_, h₂, hr₂⟩ := h₂
  Fuel.OutOfFuelOrEq.unique
    (fun n => (Fuel.mono n).Lambda blobVersionedHashes createdAccounts genesisBlockHeader blocks
      σ σ₀ A s o g p v i e ζ H w chainId fork)
    h₁ hr₁ h₂ hr₂

theorem UpsilonExec.unique
    {σ : AccountMap .EVM} {H_f : ℕ} {H : BlockHeader} {genesisBlockHeader : BlockHeader}
    {blocks : ProcessedBlocks} {T : Transaction} {S_T : AccountAddress}
    {chainId : UInt256} {fork : Fork}
    {res₁ res₂ : Except EVM.Exception (AccountMap .EVM × Substate × Bool × UInt256)}
    (h₁ : UpsilonExec σ H_f H genesisBlockHeader blocks T S_T chainId fork res₁)
    (h₂ : UpsilonExec σ H_f H genesisBlockHeader blocks T S_T chainId fork res₂) :
    res₁ = res₂ := by
  obtain ⟨f₁, h₁, hr₁⟩ := h₁
  obtain ⟨f₂, h₂, hr₂⟩ := h₂
  exact (Fuel.Υ_fuel_mono (Nat.le_max_left f₁ f₂) h₁ hr₁).symm.trans
    (Fuel.Υ_fuel_mono (Nat.le_max_right f₁ f₂) h₂ hr₂)

end EvmYul.EVM.Proof
