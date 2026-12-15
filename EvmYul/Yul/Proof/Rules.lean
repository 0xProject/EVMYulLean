import EvmYul.Yul.Proof.Fuel
import EvmYul.Yul.Proof.Interpreter

/-!
# Rules without fuel for statements, expressions, and calls

`EvmYul.Yul.Proof.Fuel` defines the predicates `Exec`, `Eval`, `EvalArgs`, `Call`, and
`PrimCall`. Each one says that a Yul interpreter function gives a result at some fuel number, and
does not name the number. Each rule of this module derives one such fact from the facts about
the parts of a statement, of an expression, or of a call:

- Blocks: `Exec.block_nil`, `Exec.block_cons`, `Exec.block_append`, `Exec.block_take_drop`, their
  forms for an error, `Exec.block_append_inv` for the two runs of a block `s₁ ++ s₂`, and
  `Exec.checkpoint` for the statements after `leave`, `break`, or `continue`.
- Statements and expressions without a call: `Exec.let_none`, `Exec.let_lit`, `Exec.assign_lit`,
  `Exec.let_var`, `Exec.assign_var`, `Exec.leave`, `Exec.break`, `Exec.continue`, `Eval.lit`,
  `Eval.var`, `EvalArgs.nil`, and `EvalArgs.cons`.
- A function: `Call.of_exec_body_ok` and `Call.of_exec_body_error` derive a `Call` fact from an
  `Exec` fact about the body, and `Call.change_store` and `Call.change_store_error` state a `Call`
  fact for another variable store of the caller.
- A call of a function or of an EVM instruction in a `let`, in an assignment, in a statement, or in
  an expression: `Exec.let_call`, `Exec.assign_call`, `Exec.exprstmt_call`, `Eval.call`,
  `Exec.let_prim`, `Exec.assign_prim`, `Exec.exprstmt_prim`, and `Eval.prim`, each with a form for
  an error in an argument.
- `PrimCall.*`: the result of each EVM instruction.
- `if`, `switch`, and `for`: `Exec.if_*`, `selectSwitchCase_*`, `Exec.switch_*`, and `Exec.for_*`.
- `Exec.congr` and `Call.congr`: a result that the rules computed, in the form that a theorem
  names.

## Binder-order stability

Downstream tactics and metaprograms construct raw Lean `Expr` proof terms that apply theorems in
this module (`Exec.block_cons`, `Exec.block_append`, `Call.change_store`,
`Call.change_store_error`, `Eval.*`, `EvalArgs.*`, `PrimCall.*`, etc.) passing EVERY argument
(including implicit binders `{...}`) BY POSITION. Do NOT change the implicit/explicit binder list
or binder order of any theorem in this module without updating every positional `mkApp` / `mkAppN`
call site downstream.
-/

set_option autoImplicit false

namespace EvmYul.Yul.Proof

section Rules

open EvmYul EvmYul.Yul EvmYul.Yul.Ast

/-! ## Blocks -/

/-- At `fuel + s₁.length` (with `1 ≤ fuel`), running `s₁ ++ s₂` executes `s₁` to `st₁` and then
continues with `s₂` from `st₁` at `fuel`. -/
private theorem exec_block_append_aux (s₁ s₂ : List EvmYul.Yul.Ast.Stmt) :
    ∀ (fuel : Nat) (code : Option EvmYul.Yul.Ast.YulContract) (st st₁ : EvmYul.Yul.State),
      1 ≤ fuel →
      EvmYul.Yul.exec (fuel + s₁.length) (.Block s₁) code st = .ok st₁ →
      EvmYul.Yul.exec (fuel + s₁.length) (.Block (s₁ ++ s₂)) code st =
        EvmYul.Yul.exec fuel (.Block s₂) code st₁ := by
  induction s₁ with
  | nil =>
    intro fuel code st st₁ hf h1
    obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hf
    simp only [List.length_nil, Nat.add_zero, List.nil_append] at h1 ⊢
    cases st with
    | OutOfFuel =>
      rw [EvmYul.Yul.exec.eq_def] at h1
      injection h1 with hst; rw [← hst]
    | Checkpoint j =>
      rw [Interpreter.exec_checkpoint] at h1
      injection h1 with hst; rw [← hst]
    | Ok shared store =>
      rw [Interpreter.exec_block_nil] at h1
      injection h1 with hst; rw [← hst]
  | cons a as ih =>
    intro fuel code st st₁ hf h1
    obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hf
    simp only [List.length_cons, List.cons_append] at h1 ⊢
    rw [show f + 1 + (as.length + 1) = (f + 1 + as.length).succ by omega] at h1 ⊢
    cases st with
    | OutOfFuel =>
      rw [EvmYul.Yul.exec.eq_def] at h1 ⊢
      injection h1 with hst; rw [← hst]
      rw [EvmYul.Yul.exec.eq_def]
    | Checkpoint j =>
      rw [Interpreter.exec_checkpoint] at h1 ⊢
      injection h1 with hst; rw [← hst]
      rw [Interpreter.exec_checkpoint]
    | Ok shared store =>
      rw [Interpreter.exec_block_cons] at h1 ⊢
      cases ha : EvmYul.Yul.exec (f + 1 + as.length) a code (.Ok shared store) with
      | error e => rw [ha] at h1; cases h1
      | ok st' =>
        rw [ha] at h1
        cases st' with
        | OutOfFuel =>
          injection h1 with hst; rw [← hst]
          rw [EvmYul.Yul.exec.eq_def]
        | Checkpoint j =>
          injection h1 with hst; rw [← hst]
          rw [Interpreter.exec_checkpoint]
        | Ok shared' store' =>
          exact ih (f + 1) code (.Ok shared' store') st₁ (by omega) h1

/-- When the prefix `s₁` fails with error `e`, `s₂` never runs, so `s₁ ++ s₂` returns `.error e`
at the same `fuel`. -/
private theorem exec_block_append_error_aux (s₁ s₂ : List Stmt) :
    ∀ (fuel : Nat) (code : Option YulContract) (st : Yul.State) (e : Yul.Exception),
      Yul.exec fuel (.Block s₁) code st = .error e →
      Yul.exec fuel (.Block (s₁ ++ s₂)) code st = .error e := by
  induction s₁ with
  | nil =>
    intro fuel code st e h₁
    cases fuel with
    | zero => rw [Yul.exec.eq_def] at h₁ ⊢; exact h₁
    | succ f =>
      cases st with
      | OutOfFuel => rw [Yul.exec.eq_def] at h₁; cases h₁
      | Checkpoint j => rw [Interpreter.exec_checkpoint] at h₁; cases h₁
      | Ok shared store => rw [Interpreter.exec_block_nil] at h₁; cases h₁
  | cons a as ih =>
    intro fuel code st e h₁
    cases fuel with
    | zero => rw [Yul.exec.eq_def] at h₁ ⊢; exact h₁
    | succ f =>
      cases st with
      | OutOfFuel => rw [Yul.exec.eq_def] at h₁; cases h₁
      | Checkpoint j => rw [Interpreter.exec_checkpoint] at h₁; cases h₁
      | Ok shared store =>
        simp only [List.cons_append]
        rw [Interpreter.exec_block_cons] at h₁ ⊢
        cases ha : Yul.exec f a code (.Ok shared store) with
        | error e' => rw [ha] at h₁; exact h₁
        | ok st' =>
          rw [ha] at h₁
          cases st' with
          | OutOfFuel => cases h₁
          | Checkpoint j => cases h₁
          | Ok shared' store' => exact ih f code (.Ok shared' store') e h₁

/-- Executing an empty block leaves any state unchanged. -/
theorem Exec.block_nil {code : Option YulContract} {s : Yul.State} :
    Exec (.Block []) code s (.ok s) :=
  Exec.of_fuel 1 (by cases s <;> rw [Yul.exec.eq_def])

/-- A `Checkpoint` (`leave`, `break`, or `continue`) passes through every statement unchanged.
Pass `Exec.checkpoint` as the tail hypothesis of `Exec.block_take_drop`, `Exec.block_append`, or
`Exec.block_cons` to skip trailing statements after a jump. -/
theorem Exec.checkpoint {st : Stmt} {code : Option YulContract} {j : Yul.Jump} :
    Exec st code (.Checkpoint j) (.ok (.Checkpoint j)) :=
  Exec.of_fuel 1 (Interpreter.exec_checkpoint 0 st code j)

/-- Composes two consecutive blocks `s₁` and `s₂` into `s₁ ++ s₂`. -/
theorem Exec.block_append {s₁ s₂ : List Stmt} {code : Option YulContract}
    {st st₁ : Yul.State} {r : Except Yul.Exception Yul.State}
    (h₁ : Exec (.Block s₁) code st (.ok st₁)) (h₂ : Exec (.Block s₂) code st₁ r) :
    Exec (.Block (s₁ ++ s₂)) code st r := by
  obtain ⟨f₁, h₁, hr₁⟩ := h₁
  obtain ⟨f₂, h₂, hr⟩ := h₂
  have hf₂ : 0 < f₂ := Fuel.exec_fuel_pos h₂ hr
  have hjoin := exec_block_append_aux s₁ s₂ (max f₁ f₂) code st st₁ (by omega)
    (Fuel.exec_fuel_mono (by omega) h₁ hr₁)
  exact ⟨_, hjoin.trans (Fuel.exec_fuel_mono (Nat.le_max_right f₁ f₂) h₂ hr), hr⟩

/-- Short-circuits `s₁ ++ s₂` when `s₁` fails with error `e`. `hr` states the error in the form
that the goal names. -/
theorem Exec.block_append_error {s₁ s₂ : List Stmt} {code : Option YulContract}
    {st : Yul.State} {e : Yul.Exception} {r : Except Yul.Exception Yul.State}
    (h₁ : Exec (.Block s₁) code st (.error e)) (hr : .error e = r := by rfl) :
    Exec (.Block (s₁ ++ s₂)) code st r := by
  subst hr
  obtain ⟨fuel, h₁, hne⟩ := h₁
  exact ⟨fuel, exec_block_append_error_aux s₁ s₂ fuel code st e h₁, hne⟩

/-- Composes the prefix `s.take n` and suffix `s.drop n` of a block `s` without requiring an
explicit `s = s₁ ++ s₂` split lemma. -/
theorem Exec.block_take_drop {s : List Stmt} {n : Nat} {code : Option YulContract}
    {st st₁ : Yul.State} {r : Except Yul.Exception Yul.State}
    (h₁ : Exec (.Block (s.take n)) code st (.ok st₁))
    (h₂ : Exec (.Block (s.drop n)) code st₁ r) : Exec (.Block s) code st r := by
  rw [← List.take_append_drop n s]
  exact Exec.block_append h₁ h₂

/-- Short-circuits a block `s` when its prefix `s.take n` fails with error `e`. `hr` states the
error in the form that the goal names. -/
theorem Exec.block_take_error {s : List Stmt} {n : Nat} {code : Option YulContract}
    {st : Yul.State} {e : Yul.Exception} {r : Except Yul.Exception Yul.State}
    (h₁ : Exec (.Block (s.take n)) code st (.error e)) (hr : .error e = r := by rfl) :
    Exec (.Block s) code st r := by
  rw [← List.take_append_drop n s]
  exact Exec.block_append_error h₁ hr

/-- Prepends a single statement `st` onto a block `rest`, bridging statement rules (such as
`Exec.if_true` or `Exec.let_call`) into block proofs. -/
theorem Exec.block_cons {st : Stmt} {rest : List Stmt} {code : Option YulContract}
    {s s₁ : Yul.State} {r : Except Yul.Exception Yul.State}
    (h₁ : Exec st code s (.ok s₁)) (h₂ : Exec (.Block rest) code s₁ r) :
    Exec (.Block (st :: rest)) code s r := by
  obtain ⟨f₁, h₁, hr₁⟩ := h₁
  obtain ⟨f₂, h₂, hr⟩ := h₂
  have hf₁ : 0 < f₁ := Fuel.exec_fuel_pos h₁ hr₁
  have hf₂ : 0 < f₂ := Fuel.exec_fuel_pos h₂ hr
  obtain ⟨m₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hf₁)
  obtain ⟨m₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hf₂)
  cases s with
  | OutOfFuel =>
      rw [Yul.exec.eq_def] at h₁
      injection h₁ with hs₁; subst hs₁
      rw [Yul.exec.eq_def] at h₂
      exact ⟨1, by rw [Yul.exec.eq_def]; exact h₂, hr⟩
  | Checkpoint j =>
      rw [Interpreter.exec_checkpoint] at h₁
      injection h₁ with hs₁; subst hs₁
      rw [Interpreter.exec_checkpoint] at h₂
      exact ⟨1, by rw [Interpreter.exec_checkpoint]; exact h₂, hr⟩
  | Ok shared store =>
      refine ⟨(max m₁.succ m₂.succ).succ, ?_, hr⟩
      rw [Interpreter.exec_block_cons, Fuel.exec_fuel_mono (Nat.le_max_left _ _) h₁ hr₁]
      cases s₁ with
      | Ok shared₁ store₁ => exact Fuel.exec_fuel_mono (Nat.le_max_right _ _) h₂ hr
      | OutOfFuel => rw [Yul.exec.eq_def] at h₂; exact h₂
      | Checkpoint j => rw [Interpreter.exec_checkpoint] at h₂; exact h₂

/-- Short-circuits `st :: rest` when `st` fails with error `e`. `hr` states the error in the form
that the goal names. -/
theorem Exec.block_cons_error {st : Stmt} {rest : List Stmt} {code : Option YulContract}
    {s : Yul.State} {e : Yul.Exception} {r : Except Yul.Exception Yul.State}
    (h : Exec st code s (.error e)) (hr : .error e = r := by rfl) :
    Exec (.Block (st :: rest)) code s r := by
  subst hr
  obtain ⟨fuel, h, hr⟩ := h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Fuel.exec_fuel_pos h hr))
  cases s with
  | OutOfFuel => rw [Yul.exec.eq_def] at h; cases h
  | Checkpoint j => rw [Interpreter.exec_checkpoint] at h; cases h
  | Ok shared store => exact ⟨m.succ.succ, by rw [Interpreter.exec_block_cons, h], hr⟩

/-- Wraps any single-statement `Exec` result into a one-statement block `[st]`. -/
theorem Exec.block_singleton {st : Stmt} {code : Option YulContract}
    {s : Yul.State} {r : Except Yul.Exception Yul.State}
    (h : Exec st code s r) : Exec (.Block [st]) code s r := by
  cases r with
  | ok _ => exact Exec.block_cons h Exec.block_nil
  | error _ => exact Exec.block_cons_error h rfl

theorem Exec.outOfFuel {st : Stmt} {code : Option YulContract} :
    Exec st code .OutOfFuel (.ok .OutOfFuel) :=
  Exec.of_fuel 1 (by rw [Yul.exec.eq_def])

/-- A run of `s₁ ++ s₂` is a run of `s₁` and then a run of `s₂`, or a run of `s₁` that fails. This
is the converse of `Exec.block_append` and `Exec.block_append_error`. -/
theorem Exec.block_append_inv {s₁ s₂ : List Stmt} {code : Option YulContract} {st : Yul.State}
    {r : Except Yul.Exception Yul.State} (h : Exec (.Block (s₁ ++ s₂)) code st r) :
    (∃ st₁, Exec (.Block s₁) code st (.ok st₁) ∧ Exec (.Block s₂) code st₁ r) ∨
      (∃ e, r = .error e ∧ Exec (.Block s₁) code st (.error e)) := by
  induction s₁ generalizing st with
  | nil => exact .inl ⟨st, Exec.block_nil, h⟩
  | cons a as ih =>
    obtain ⟨fuel, hexec, hr⟩ := h
    obtain ⟨f, rfl⟩ :=
      Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Fuel.exec_fuel_pos hexec hr))
    cases st with
    | OutOfFuel =>
        have hr' : r = .ok .OutOfFuel := by rw [← hexec, Yul.exec.eq_def]
        subst hr'
        exact .inl ⟨.OutOfFuel, Exec.outOfFuel, Exec.outOfFuel⟩
    | Checkpoint j =>
        have hr' : r = .ok (.Checkpoint j) := by rw [← hexec, Interpreter.exec_checkpoint]
        subst hr'
        exact .inl ⟨.Checkpoint j, Exec.checkpoint, Exec.checkpoint⟩
    | Ok shared store =>
        rw [List.cons_append, Interpreter.exec_block_cons] at hexec
        cases ha : Yul.exec f a code (.Ok shared store) with
        | error e =>
            rw [ha] at hexec
            have hr' : r = .error e := hexec.symm
            subst hr'
            exact .inr ⟨e, rfl, Exec.block_cons_error ⟨f, ha, hr⟩ rfl⟩
        | ok st' =>
            rw [ha] at hexec
            have hok : Exec a code (.Ok shared store) (.ok st') := ⟨f, ha, by simp⟩
            cases st' with
            | Ok shared' store' =>
                have hexec' :
                    Yul.exec f (.Block (as ++ s₂)) code (.Ok shared' store') = r := hexec
                rcases ih ⟨f, hexec', hr⟩ with ⟨st₁, h₁, h₂⟩ | ⟨e, rfl, h₁⟩
                · exact .inl ⟨st₁, Exec.block_cons hok h₁, h₂⟩
                · exact .inr ⟨e, rfl, Exec.block_cons hok h₁⟩
            | OutOfFuel =>
                have hr' : r = .ok .OutOfFuel := hexec.symm
                subst hr'
                exact .inl ⟨.OutOfFuel, Exec.block_cons hok Exec.outOfFuel, Exec.outOfFuel⟩
            | Checkpoint j =>
                have hr' : r = .ok (.Checkpoint j) := hexec.symm
                subst hr'
                exact .inl ⟨.Checkpoint j, Exec.block_cons hok Exec.checkpoint, Exec.checkpoint⟩

/-- States a computed result `r'` in the form `r` that a theorem names. -/
theorem Exec.congr {st : Stmt} {code : Option YulContract} {s : Yul.State}
    {r r' : Except Yul.Exception Yul.State} (h : Exec st code s r') (hr : r' = r) :
    Exec st code s r :=
  hr ▸ h

/-! ## Leaf statements and expression evaluation -/

theorem Exec.assign_of_let {vars : List Identifier} {e : Expr} {code : Option YulContract}
    {s : Yul.State} {r : Except Yul.Exception Yul.State}
    (h : Exec (.Let vars (some e)) code s r) : Exec (.Assign vars e) code s r :=
  let ⟨fuel, run, done⟩ := h
  ⟨fuel, (Interpreter.exec_assign_eq_let fuel vars e code s).trans run, done⟩

theorem Exec.block_assign_of_let {vars : List Identifier} {e : Expr} {rest : List Stmt}
    {code : Option YulContract} {s : Yul.State} {r : Except Yul.Exception Yul.State}
    (h : Exec (.Block (.Let vars (some e) :: rest)) code s r) :
    Exec (.Block (.Assign vars e :: rest)) code s r := by
  obtain ⟨fuel, run, done⟩ := h
  refine ⟨fuel, ?_, done⟩
  refine Eq.trans ?_ run
  cases fuel with
  | zero => rw [Yul.exec.eq_def, Yul.exec.eq_def 0 (.Block (.Let vars (some e) :: rest))]
  | succ fuel =>
    cases s with
    | Ok shared store =>
      rw [Interpreter.exec_block_cons, Interpreter.exec_block_cons, Interpreter.exec_assign_eq_let]
    | OutOfFuel | Checkpoint _ =>
      rw [Yul.exec.eq_def, Yul.exec.eq_def _ (.Block (.Let vars (some e) :: rest))]

/-- Casts `Except.error e ≠ .error .OutOfFuel` to another `Except` return type. -/
private theorem error_ne_outOfFuel {α β : Type} {e : Yul.Exception}
    (h : (Except.error e : Except Yul.Exception α) ≠ .error .OutOfFuel) :
    (Except.error e : Except Yul.Exception β) ≠ .error .OutOfFuel :=
  fun h' => h (congrArg Except.error (Except.error.inj h'))

/-- Executes `let vars` (default-initialized to zero) from a normal state. -/
theorem Exec.let_none {vars : List Identifier} {code : Option YulContract}
    {shared : EvmYul.SharedState .Yul} {store : VarStore} :
    Exec (.Let vars none) code (.Ok shared store)
      (.ok (List.foldr (fun var s => s.insert var (EvmYul.UInt256.ofNat 0))
        (.Ok shared store) vars)) :=
  Exec.of_fuel 1 (Interpreter.exec_let_none 0 vars code shared store)

/-- Executes `let x := v` (literal right-hand side) from a normal state. -/
theorem Exec.let_lit {x : Identifier} {v : EvmYul.UInt256} {code : Option YulContract}
    {shared : EvmYul.SharedState .Yul} {store : VarStore} :
    Exec (.Let [x] (.some (.Lit v))) code (.Ok shared store)
      (.ok ((Yul.State.Ok shared store).insert x v)) :=
  Exec.of_fuel 1 (Interpreter.exec_let_lit 0 x v code shared store)

/-- Executes `x := v` (literal right-hand side) from a normal state. -/
theorem Exec.assign_lit {x : Identifier} {v : EvmYul.UInt256} {code : Option YulContract}
    {shared : EvmYul.SharedState .Yul} {store : VarStore} :
    Exec (.Assign [x] (.Lit v)) code (.Ok shared store)
      (.ok ((Yul.State.Ok shared store).insert x v)) :=
  Exec.assign_of_let Exec.let_lit

/-- Executes `let x := id` (variable right-hand side) from a normal state. -/
theorem Exec.let_var {x : Identifier} {id : Identifier} {code : Option YulContract}
    {shared : EvmYul.SharedState .Yul} {store : VarStore} :
    Exec (.Let [x] (.some (.Var id))) code (.Ok shared store)
      (.ok ((Yul.State.Ok shared store).insert x (Yul.State.Ok shared store)[id]!)) :=
  Exec.of_fuel 1 (Interpreter.exec_let_var 0 x id code shared store)

/-- Executes `x := id` (variable right-hand side) from a normal state. -/
theorem Exec.assign_var {x : Identifier} {id : Identifier} {code : Option YulContract}
    {shared : EvmYul.SharedState .Yul} {store : VarStore} :
    Exec (.Assign [x] (.Var id)) code (.Ok shared store)
      (.ok ((Yul.State.Ok shared store).insert x (Yul.State.Ok shared store)[id]!)) :=
  Exec.assign_of_let Exec.let_var

/-- The value that the interpreter reads for the variable `id`: the value of the entry of `id`,
and zero when `store` has no entry. -/
private theorem getElem!_ok_of_lookup {id : Identifier} {shared : EvmYul.SharedState .Yul}
    {store : VarStore} {res : Option EvmYul.UInt256} (hid : store.get? id = res) :
    (Yul.State.Ok shared store)[id]! = res.getD (EvmYul.UInt256.ofNat 0) := by
  rw [Yul.State.getElem!_eq_lookup!, Yul.State.lookup!, Yul.State.lookup?_eq_get?]
  change (store.get? id).getD ⟨0⟩ = _
  rw [hid]
  rfl

/-- Executes `let x := id` from `.Ok shared store` using a `store.get? id = some v` witness. -/
theorem Exec.let_var_of_lookup {x : Identifier} {id : Identifier} {v : EvmYul.UInt256}
    {code : Option YulContract} {shared : EvmYul.SharedState .Yul} {store : VarStore}
    (hid : store.get? id = some v) :
    Exec (.Let [x] (.some (.Var id))) code (.Ok shared store)
      (.ok ((Yul.State.Ok shared store).insert x v)) := by
  have hval : (Yul.State.Ok shared store)[id]! = v := getElem!_ok_of_lookup hid
  simpa [hval] using (Exec.let_var (x := x) (id := id) (code := code)
    (shared := shared) (store := store))

/-- Executes `x := id` from `.Ok shared store` using a `store.get? id = some v` witness. -/
theorem Exec.assign_var_of_lookup {x : Identifier} {id : Identifier} {v : EvmYul.UInt256}
    {code : Option YulContract} {shared : EvmYul.SharedState .Yul} {store : VarStore}
    (hid : store.get? id = some v) :
    Exec (.Assign [x] (.Var id)) code (.Ok shared store)
      (.ok ((Yul.State.Ok shared store).insert x v)) :=
  Exec.assign_of_let (Exec.let_var_of_lookup hid)

/-- Executes `let x := id` from `.Ok shared store` when `store` has no entry for `id`. The
variable then has the value zero. -/
theorem Exec.let_var_of_lookup_none {x : Identifier} {id : Identifier}
    {code : Option YulContract} {shared : EvmYul.SharedState .Yul} {store : VarStore}
    (hid : store.get? id = none) :
    Exec (.Let [x] (.some (.Var id))) code (.Ok shared store)
      (.ok ((Yul.State.Ok shared store).insert x (EvmYul.UInt256.ofNat 0))) := by
  have hval : (Yul.State.Ok shared store)[id]! = EvmYul.UInt256.ofNat 0 :=
    getElem!_ok_of_lookup hid
  simpa [hval] using (Exec.let_var (x := x) (id := id) (code := code)
    (shared := shared) (store := store))

/-- Executes `x := id` from `.Ok shared store` when `store` has no entry for `id`. The variable
then has the value zero. -/
theorem Exec.assign_var_of_lookup_none {x : Identifier} {id : Identifier}
    {code : Option YulContract} {shared : EvmYul.SharedState .Yul} {store : VarStore}
    (hid : store.get? id = none) :
    Exec (.Assign [x] (.Var id)) code (.Ok shared store)
      (.ok ((Yul.State.Ok shared store).insert x (EvmYul.UInt256.ofNat 0))) :=
  Exec.assign_of_let (Exec.let_var_of_lookup_none hid)

/-- Executes `leave` from a normal state, producing a `Leave` checkpoint. -/
theorem Exec.leave {code : Option YulContract} {shared : EvmYul.SharedState .Yul}
    {store : VarStore} :
    Exec .Leave code (.Ok shared store) (.ok (.Checkpoint (.Leave shared store))) :=
  Exec.of_fuel 1 (Interpreter.exec_leave 0 code shared store)

/-- Executes `break` from a normal state, producing a `Break` checkpoint. -/
theorem Exec.break {code : Option YulContract} {shared : EvmYul.SharedState .Yul}
    {store : VarStore} :
    Exec .Break code (.Ok shared store) (.ok (.Checkpoint (.Break shared store))) :=
  Exec.of_fuel 1 (Interpreter.exec_break 0 code shared store)

/-- Executes `continue` from a normal state, producing a `Continue` checkpoint. -/
theorem Exec.continue {code : Option YulContract} {shared : EvmYul.SharedState .Yul}
    {store : VarStore} :
    Exec .Continue code (.Ok shared store) (.ok (.Checkpoint (.Continue shared store))) :=
  Exec.of_fuel 1 (Interpreter.exec_continue 0 code shared store)

/-- Evaluates a literal expression `.Lit v` without changing the state. -/
theorem Eval.lit {v : EvmYul.UInt256} {code : Option YulContract} {s : Yul.State} :
    Eval (.Lit v) code s (.ok (s, v)) :=
  Eval.of_fuel 1 (Interpreter.eval_lit 0 v code s)

/-- Evaluates a variable expression `.Var x` without changing the state. -/
theorem Eval.var {x : Identifier} {code : Option YulContract} {s : Yul.State} :
    Eval (.Var x) code s (.ok (s, s[x]!)) :=
  Eval.of_fuel 1 (Interpreter.eval_var 0 x code s)

/-- Evaluates `.Var x` from `.Ok shared store` using a `store.get? x = some v` witness. -/
theorem Eval.var_of_lookup {x : Identifier} {v : EvmYul.UInt256} {code : Option YulContract}
    {shared : EvmYul.SharedState .Yul} {store : VarStore}
    (hx : store.get? x = some v) :
    Eval (.Var x) code (.Ok shared store) (.ok (.Ok shared store, v)) := by
  have hval : (Yul.State.Ok shared store)[x]! = v := getElem!_ok_of_lookup hx
  simpa [hval] using (Eval.var (x := x) (code := code) (s := .Ok shared store))

/-- Evaluates `.Var x` from `.Ok shared store` when `store` has no entry for `x`. The variable
then has the value zero. -/
theorem Eval.var_of_lookup_none {x : Identifier} {code : Option YulContract}
    {shared : EvmYul.SharedState .Yul} {store : VarStore} (hx : store.get? x = none) :
    Eval (.Var x) code (.Ok shared store) (.ok (.Ok shared store, EvmYul.UInt256.ofNat 0)) := by
  have hval : (Yul.State.Ok shared store)[x]! = EvmYul.UInt256.ofNat 0 :=
    getElem!_ok_of_lookup hx
  simpa [hval] using (Eval.var (x := x) (code := code) (s := .Ok shared store))

/-- Evaluates an empty argument list without changing the state. -/
theorem EvalArgs.nil {code : Option YulContract} {s : Yul.State} :
    EvalArgs [] code s (.ok (s, [])) :=
  EvalArgs.of_fuel 1 (Interpreter.evalArgs_nil 0 code s)

/-- Evaluates a non-empty argument list `arg :: rest` sequentially. -/
theorem EvalArgs.cons {arg : Expr} {rest : List Expr} {code : Option YulContract}
    {s s₁ s₂ : Yul.State} {v : EvmYul.UInt256} {vs : List EvmYul.UInt256}
    (harg : Eval arg code s (.ok (s₁, v))) (hrest : EvalArgs rest code s₁ (.ok (s₂, vs))) :
    EvalArgs (arg :: rest) code s (.ok (s₂, v :: vs)) := by
  obtain ⟨fArg, harg, hrArg⟩ := harg
  obtain ⟨fRest, hrest, hrRest⟩ := hrest
  refine ⟨(max fArg fRest + 1).succ, ?_, by simp⟩
  rw [Interpreter.evalArgs_cons, Fuel.eval_fuel_mono (by omega) harg hrArg, Yul.evalTail.eq_def]
  dsimp only
  rw [Fuel.evalArgs_fuel_mono (Nat.le_max_right fArg fRest) hrest hrRest]
  rfl

/-- Propagates an error from evaluating the first argument of `arg :: rest`. -/
theorem EvalArgs.cons_head_error {arg : Expr} {rest : List Expr} {code : Option YulContract}
    {s : Yul.State} {e : Yul.Exception}
    (harg : Eval arg code s (.error e)) :
    EvalArgs (arg :: rest) code s (.error e) := by
  obtain ⟨fArg, harg, hr⟩ := harg
  refine ⟨fArg.succ, ?_, error_ne_outOfFuel hr⟩
  rw [Interpreter.evalArgs_cons, harg, Yul.evalTail.eq_def]

/-- Propagates an error from evaluating the tail of `arg :: rest`. -/
theorem EvalArgs.cons_tail_error {arg : Expr} {rest : List Expr} {code : Option YulContract}
    {s s₁ : Yul.State} {v : EvmYul.UInt256} {e : Yul.Exception}
    (harg : Eval arg code s (.ok (s₁, v))) (hrest : EvalArgs rest code s₁ (.error e)) :
    EvalArgs (arg :: rest) code s (.error e) := by
  obtain ⟨fArg, harg, hrArg⟩ := harg
  obtain ⟨fRest, hrest, hr⟩ := hrest
  refine ⟨(max fArg fRest + 1).succ, ?_, hr⟩
  rw [Interpreter.evalArgs_cons, Fuel.eval_fuel_mono (by omega) harg hrArg, Yul.evalTail.eq_def]
  dsimp only
  rw [Fuel.evalArgs_fuel_mono (Nat.le_max_right fArg fRest) hrest hr]
  rfl

/-! ## Functions -/

private theorem foldr_insert_ok (pairs : List (Identifier × EvmYul.UInt256))
    (shared : EvmYul.SharedState .Yul) (m : VarStore) :
    pairs.foldr (fun (k, v) (s : Yul.State) => s.insert k v) (Yul.State.Ok shared m) =
      Yul.State.Ok shared (pairs.foldr (fun p m => m.insert p.1 p.2) m) := by
  induction pairs with
  | nil => rfl
  | cons kv rest ih => simp only [List.foldr_cons, ih]; rfl

theorem foldr_zero_ok (vars : List Identifier)
    (shared : EvmYul.SharedState .Yul) (m : VarStore) :
    vars.foldr (fun k (s : Yul.State) => s.insert k (EvmYul.UInt256.ofNat 0))
      (Yul.State.Ok shared m) =
      Yul.State.Ok shared (vars.foldr (fun r m => m.insert r (EvmYul.UInt256.ofNat 0)) m) := by
  induction vars with
  | nil => rfl
  | cons k rest ih => simp only [List.foldr_cons, ih]; rfl

private theorem mkOk_initcall_ok (params rets : List Identifier) (args : List EvmYul.UInt256)
    (shared : EvmYul.SharedState .Yul) (store : VarStore) :
    Yul.State.mkOk ((Yul.State.Ok shared store).initcall params rets args) =
      Yul.State.Ok shared
        ((List.zip params args).foldr (fun p m => m.insert p.1 p.2)
          (rets.foldr (fun r m => m.insert r (EvmYul.UInt256.ofNat 0)) ∅)) := by
  change Yul.State.mkOk
    (Yul.State.multifill params args
      (rets.foldr (fun k (s : Yul.State) => s.insert k (EvmYul.UInt256.ofNat 0))
        (Yul.State.Ok shared ∅))) = _
  rw [foldr_zero_ok]
  change Yul.State.mkOk
    ((List.zip params args).foldr (fun (k, v) (s : Yul.State) => s.insert k v)
      (Yul.State.Ok shared
        (rets.foldr (fun r m => m.insert r (EvmYul.UInt256.ofNat 0)) ∅))) = _
  rw [foldr_insert_ok]
  rfl

/-- Lifts a failing `Exec` of `f.body` into a failing `Call` of `fnName`. -/
theorem Call.of_exec_body_error {contract : YulContract} {fnName : YulFunctionName}
    {f : FunctionDefinition} {args : List EvmYul.UInt256} {shared : EvmYul.SharedState .Yul}
    {store initStore : VarStore} {e : Yul.Exception}
    (hacct : Found shared)
    (hfn : contract.functions.get? fnName = some f)
    (hinit : (List.zip f.params args).foldr (fun p m => m.insert p.1 p.2)
      (f.rets.foldr (fun r m => m.insert r (EvmYul.UInt256.ofNat 0)) ∅) = initStore)
    (hbody : Exec (.Block f.body) (.some contract) (.Ok shared initStore) (.error e))
    (harity : f.params.length = args.length := by rfl) :
    Call args (.some fnName) (.some contract) (.Ok shared store) (.error e) := by
  obtain ⟨acct, hacc⟩ := hacct
  obtain ⟨fuel, hbody, hr⟩ := hbody
  refine ⟨fuel + 1, ?_, error_ne_outOfFuel hr⟩
  rw [Yul.call.eq_def]
  simp only [hfn, Std.TreeMap.get?_eq_getElem?, hacc, Option.getD_some, harity,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, mkOk_initcall_ok, hinit, hbody]

/-- Lifts a returning `Exec` of `f.body` into a returning `Call` of `fnName`. The equality
hypotheses `hinit`, `hsOut`, and `hrets` let callers supply simplified forms of the initial
variable store, restored caller state, and return words. -/
theorem Call.of_exec_body_ok {contract : YulContract} {fnName : YulFunctionName}
    {f : FunctionDefinition} {args : List EvmYul.UInt256} {shared : EvmYul.SharedState .Yul}
    {store initStore : VarStore} {s₂ sOut : Yul.State} {rets : List EvmYul.UInt256}
    (hacct : Found shared)
    (hfn : contract.functions.get? fnName = some f)
    (hinit : (List.zip f.params args).foldr (fun p m => m.insert p.1 p.2)
      (f.rets.foldr (fun r m => m.insert r (EvmYul.UInt256.ofNat 0)) ∅) = initStore)
    (hbody : Exec (.Block f.body) (.some contract) (.Ok shared initStore) (.ok s₂))
    (hsOut : s₂.reviveJump.setStore (.Ok shared store) = sOut)
    (hrets : f.rets.map s₂.lookup! = rets)
    (harity : f.params.length = args.length := by rfl) :
    Call args (.some fnName) (.some contract) (.Ok shared store) (.ok (sOut, rets)) := by
  obtain ⟨acct, hacc⟩ := hacct
  obtain ⟨fuel, hbody, -⟩ := hbody
  refine ⟨fuel + 1, ?_, by simp⟩
  rw [Yul.call.eq_def]
  simp only [hfn, Std.TreeMap.get?_eq_getElem?, hacc, Option.getD_some, harity,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, mkOk_initcall_ok, hinit, hbody,
    Yul.State.overwrite?, hsOut, hrets]

/-- States a computed result `r'` in the form `r` that a theorem names. -/
theorem Call.congr {args : List EvmYul.UInt256} {fn : Option YulFunctionName}
    {code : Option YulContract} {s : Yul.State}
    {r r' : Except Yul.Exception (Yul.State × List EvmYul.UInt256)}
    (h : Call args fn code s r') (hr : r' = r) : Call args fn code s r :=
  hr ▸ h

/-- A function starts with a fresh store holding only its parameters and zero-initialized return
variables, and the caller gets its own store back. So the result of a call that returns does not
depend on the store of the caller. A caller needs the `Call` fact of a callee for the store that it
has at the call, and the proof writer does not know that store before the statements in front of the
call have run. -/
theorem Call.change_store {args : List EvmYul.UInt256} {fn : Option YulFunctionName}
    {code : Option YulContract} {shared shared' : EvmYul.SharedState .Yul} {store : VarStore}
    {rets : List EvmYul.UInt256}
    (h : Call args fn code (.Ok shared store) (.ok (.Ok shared' store, rets)))
    (store' : VarStore) :
    Call args fn code (.Ok shared store') (.ok (.Ok shared' store', rets)) := by
  obtain ⟨fuel, hcall, -⟩ := h
  refine Call.of_fuel fuel ?_
  cases fuel with
  | zero => rw [Yul.call.eq_def] at hcall; cases hcall
  | succ fuel =>
    rw [Yul.call.eq_def] at hcall ⊢
    dsimp only at hcall ⊢
    -- Each `split` takes one `match` of `Yul.call` in `hcall`, and in the goal where the goal
    -- holds the same term: the account, the function, and the result of the body.
    split at hcall
    · cases hcall
    · split at hcall
      · cases hcall
      · rename_i f _
        by_cases hlen : (f.params.length != args.length) = true
        · rw [ite_eq_left hlen] at hcall; cases hcall
        · rw [ite_eq_right hlen] at hcall ⊢
          have hinit : Yul.State.initcall f.params f.rets args (.Ok shared store') =
              Yul.State.initcall f.params f.rets args (.Ok shared store) := rfl
          rw [hinit]
          split at hcall
          · cases hcall
          · rename_i s₂ _
            injection hcall with hcall
            injection hcall with hstate hrets
            rw [hrets]
            cases hrev : s₂.reviveJump with
            | Ok shared₂ store₂ =>
                rw [hrev] at hstate
                have hshared : shared₂ = shared' := by
                  simp only [Yul.State.overwrite?, Yul.State.setStore, Yul.State.Ok.injEq] at hstate
                  exact hstate.1
                subst hshared
                rfl
            | OutOfFuel => rw [hrev] at hstate; cases hstate
            | Checkpoint j => rw [hrev] at hstate; cases hstate

/-- A call that fails does not depend on the store of the caller either, because the callee starts
with a fresh store holding only its parameters and zero-initialized return variables. -/
theorem Call.change_store_error {args : List EvmYul.UInt256} {fn : Option YulFunctionName}
    {code : Option YulContract} {shared : EvmYul.SharedState .Yul} {store : VarStore}
    {e : Yul.Exception}
    (h : Call args fn code (.Ok shared store) (.error e))
    (store' : VarStore) :
    Call args fn code (.Ok shared store') (.error e) := by
  obtain ⟨fuel, hcall, hne⟩ := h
  refine ⟨fuel, ?_, hne⟩
  cases fuel with
  | zero => rw [Yul.call.eq_def] at hcall; dsimp only at hcall; exact absurd hcall.symm hne
  | succ fuel =>
    rw [Yul.call.eq_def] at hcall ⊢
    dsimp only at hcall ⊢
    split at hcall
    · exact hcall
    · split at hcall
      · exact hcall
      · rename_i f _
        by_cases hlen : (f.params.length != args.length) = true
        · rw [ite_eq_left hlen] at hcall ⊢; exact hcall
        · rw [ite_eq_right hlen] at hcall ⊢
          have hinit : Yul.State.initcall f.params f.rets args (.Ok shared store') =
              Yul.State.initcall f.params f.rets args (.Ok shared store) := rfl
          rw [hinit]
          split at hcall
          · exact hcall
          · cases hcall

/-! ## Compound statements and calls

Rules for named functions and built-in operations in bindings, statements, and expressions, and
for `if`, `switch`, and `for`. -/

private theorem multifill'_ne_outOfFuel {vars : List Identifier}
    {r : Except Yul.Exception (Yul.State × List EvmYul.UInt256)} (hr : r ≠ .error .OutOfFuel) :
    Yul.multifill' vars r ≠ .error .OutOfFuel := by
  rcases r with e | ⟨s, rets⟩
  · exact error_ne_outOfFuel hr
  · dsimp only [Yul.multifill']
    split <;> simp

theorem multifill'_nil_ok (s : Yul.State) :
    Yul.multifill' [] (.ok (s, [])) = .ok s := by
  cases s <;> rfl

private theorem head'_ne_outOfFuel
    {r : Except Yul.Exception (Yul.State × List EvmYul.UInt256)} (hr : r ≠ .error .OutOfFuel) :
    Yul.head' r ≠ .error .OutOfFuel := by
  rcases r with e | ⟨s, rets⟩
  · exact error_ne_outOfFuel hr
  · simp [Yul.head']

/-- The Yul interpreter evaluates call arguments right-to-left via `evalArgs _ args.reverse`,
returning values in right-to-left order (`argValsRev`). Parameterizing the public call rules by
`argsRev` (with `argsRev.reverse` in the conclusion) lets Lean infer concrete argument lists from
`hargs` without manual `(args := …)` annotations, because `[b, a].reverse` reduces definitionally
to `[a, b]`. -/
private theorem execCall_of_evalArgs {fn : YulFunctionName} {vars : List Identifier}
    {argsRev : List Expr} {code : Option YulContract} {s s₁ : Yul.State}
    {argValsRev : List EvmYul.UInt256}
    {r : Except Yul.Exception (Yul.State × List EvmYul.UInt256)} {fuel : Nat}
    (hargs : Yul.evalArgs (fuel + 1) argsRev code s = .ok (s₁, argValsRev))
    (hcall : Yul.call fuel argValsRev.reverse (.some fn) code s₁ = r) :
    Yul.execCall (fuel + 1) fn vars code
        (Yul.reverse' (Yul.evalArgs (fuel + 1) argsRev.reverse.reverse code s)) =
      Yul.multifill' vars r := by
  rw [List.reverse_reverse, hargs]
  simp only [Yul.reverse']
  rw [Yul.execCall.eq_def]
  dsimp only
  rw [hcall]

/-- Steps `let vars := fn(args)`, binding `vars` to the return words of `fn`. -/
theorem Exec.let_call {vars : List Identifier} {fn : YulFunctionName} {argsRev : List Expr}
    {code : Option YulContract} {shared : EvmYul.SharedState .Yul} {store : VarStore}
    {s₁ : Yul.State} {argValsRev : List EvmYul.UInt256}
    {r : Except Yul.Exception (Yul.State × List EvmYul.UInt256)}
    (hargs : EvalArgs argsRev code (.Ok shared store) (.ok (s₁, argValsRev)))
    (hcall : Call argValsRev.reverse (.some fn) code s₁ r) :
    Exec (.Let vars (.some (.Call (.inr fn) argsRev.reverse))) code (.Ok shared store)
      (Yul.multifill' vars r) := by
  obtain ⟨fArgs, hargs, hrArgs⟩ := hargs
  obtain ⟨fCall, hcall, hr⟩ := hcall
  refine ⟨(max fArgs fCall + 1).succ, ?_, multifill'_ne_outOfFuel hr⟩
  rw [Interpreter.exec_let_call]
  exact execCall_of_evalArgs (Fuel.evalArgs_fuel_mono (by omega) hargs hrArgs)
    (Fuel.call_fuel_mono (Nat.le_max_right fArgs fCall) hcall hr)

/-- Steps `vars := fn(args)`, binding `vars` to the return words of `fn`. -/
theorem Exec.assign_call {vars : List Identifier} {fn : YulFunctionName} {argsRev : List Expr}
    {code : Option YulContract} {shared : EvmYul.SharedState .Yul} {store : VarStore}
    {s₁ : Yul.State} {argValsRev : List EvmYul.UInt256}
    {r : Except Yul.Exception (Yul.State × List EvmYul.UInt256)}
    (hargs : EvalArgs argsRev code (.Ok shared store) (.ok (s₁, argValsRev)))
    (hcall : Call argValsRev.reverse (.some fn) code s₁ r) :
    Exec (.Assign vars (.Call (.inr fn) argsRev.reverse)) code (.Ok shared store)
      (Yul.multifill' vars r) :=
  Exec.assign_of_let (Exec.let_call hargs hcall)

/-- Propagates an argument-evaluation error out of `let vars := fn(args)`. -/
theorem Exec.let_call_args_error {vars : List Identifier} {fn : YulFunctionName}
    {argsRev : List Expr} {code : Option YulContract}
    {shared : EvmYul.SharedState .Yul} {store : VarStore} {e : Yul.Exception}
    (hargs : EvalArgs argsRev code (.Ok shared store) (.error e)) :
    Exec (.Let vars (.some (.Call (.inr fn) argsRev.reverse))) code (.Ok shared store)
      (.error e) := by
  obtain ⟨fArgs, hargs, hr⟩ := hargs
  refine ⟨fArgs.succ, ?_, error_ne_outOfFuel hr⟩
  rw [Interpreter.exec_let_call, List.reverse_reverse, hargs, Yul.reverse', Yul.execCall.eq_def]

/-- Propagates an argument-evaluation error out of `vars := fn(args)`. -/
theorem Exec.assign_call_args_error {vars : List Identifier} {fn : YulFunctionName}
    {argsRev : List Expr} {code : Option YulContract}
    {shared : EvmYul.SharedState .Yul} {store : VarStore} {e : Yul.Exception}
    (hargs : EvalArgs argsRev code (.Ok shared store) (.error e)) :
    Exec (.Assign vars (.Call (.inr fn) argsRev.reverse)) code (.Ok shared store)
      (.error e) :=
  Exec.assign_of_let (Exec.let_call_args_error hargs)

/-- Steps an expression statement `fn(args)`, expecting zero return values. -/
theorem Exec.exprstmt_call {fn : YulFunctionName} {argsRev : List Expr}
    {code : Option YulContract} {shared : EvmYul.SharedState .Yul} {store : VarStore}
    {s₁ : Yul.State} {argValsRev : List EvmYul.UInt256}
    {r : Except Yul.Exception (Yul.State × List EvmYul.UInt256)}
    (hargs : EvalArgs argsRev code (.Ok shared store) (.ok (s₁, argValsRev)))
    (hcall : Call argValsRev.reverse (.some fn) code s₁ r) :
    Exec (.ExprStmtCall (.Call (.inr fn) argsRev.reverse)) code (.Ok shared store)
      (Yul.multifill' [] r) := by
  obtain ⟨fArgs, hargs, hrArgs⟩ := hargs
  obtain ⟨fCall, hcall, hr⟩ := hcall
  refine ⟨(max fArgs fCall + 1).succ, ?_, multifill'_ne_outOfFuel hr⟩
  rw [Interpreter.exec_exprstmt_call]
  exact execCall_of_evalArgs (Fuel.evalArgs_fuel_mono (by omega) hargs hrArgs)
    (Fuel.call_fuel_mono (Nat.le_max_right fArgs fCall) hcall hr)

/-- Propagates an argument-evaluation error out of an expression statement `fn(args)`. -/
theorem Exec.exprstmt_call_args_error {fn : YulFunctionName} {argsRev : List Expr}
    {code : Option YulContract} {shared : EvmYul.SharedState .Yul} {store : VarStore}
    {e : Yul.Exception}
    (hargs : EvalArgs argsRev code (.Ok shared store) (.error e)) :
    Exec (.ExprStmtCall (.Call (.inr fn) argsRev.reverse)) code (.Ok shared store) (.error e) := by
  obtain ⟨fArgs, hargs, hr⟩ := hargs
  refine ⟨fArgs.succ, ?_, error_ne_outOfFuel hr⟩
  rw [Interpreter.exec_exprstmt_call, List.reverse_reverse, hargs, Yul.reverse',
    Yul.execCall.eq_def]

/-- Steps a nested call expression `fn(args)`, returning the first word of `r` via `Yul.head'`. -/
theorem Eval.call {fn : YulFunctionName} {argsRev : List Expr} {code : Option YulContract}
    {s s₁ : Yul.State} {argValsRev : List EvmYul.UInt256}
    {r : Except Yul.Exception (Yul.State × List EvmYul.UInt256)}
    (hargs : EvalArgs argsRev code s (.ok (s₁, argValsRev)))
    (hcall : Call argValsRev.reverse (.some fn) code s₁ r) :
    Eval (.Call (.inr fn) argsRev.reverse) code s (Yul.head' r) := by
  obtain ⟨fArgs, hargs, hrArgs⟩ := hargs
  obtain ⟨fCall, hcall, hr⟩ := hcall
  refine ⟨(max fArgs fCall + 1).succ, ?_, head'_ne_outOfFuel hr⟩
  rw [Interpreter.eval_call, List.reverse_reverse,
    Fuel.evalArgs_fuel_mono (by omega) hargs hrArgs]
  simp only [Yul.reverse']
  rw [Yul.evalCall.eq_def]
  dsimp only
  rw [Fuel.call_fuel_mono (Nat.le_max_right fArgs fCall) hcall hr]

/-- Propagates an argument-evaluation error out of a nested call expression `fn(args)`. -/
theorem Eval.call_args_error {fn : YulFunctionName} {argsRev : List Expr}
    {code : Option YulContract} {s : Yul.State} {e : Yul.Exception}
    (hargs : EvalArgs argsRev code s (.error e)) :
    Eval (.Call (.inr fn) argsRev.reverse) code s (.error e) := by
  obtain ⟨fArgs, hargs, hr⟩ := hargs
  refine ⟨fArgs.succ, ?_, error_ne_outOfFuel hr⟩
  rw [Interpreter.eval_call, List.reverse_reverse, hargs, Yul.reverse', Yul.evalCall.eq_def]

section Primitives

variable {operation : Operation .Yul} {argsRev : List Expr} {code : Option YulContract}
  {shared : EvmYul.SharedState .Yul} {store : VarStore} {s s₁ : Yul.State}
  {vars : List Identifier} {valuesRev : List EvmYul.UInt256} {e : Yul.Exception}
  {r : Except Yul.Exception (Yul.State × List EvmYul.UInt256)}

/-- Evaluating the arguments and running a built-in operation require a common recursion limit.
Evaluation starts with the rightmost argument. The operation takes the values in source order. -/
private theorem primCall_after_args
    (hargs : EvalArgs argsRev code s (.ok (s₁, valuesRev)))
    (hprim : PrimCall operation valuesRev.reverse s₁ r) :
    ∃ fuel, Yul.evalArgs fuel argsRev code s = .ok (s₁, valuesRev) ∧
      Yul.primCall fuel s₁ operation valuesRev.reverse = r ∧ r ≠ .error .OutOfFuel := by
  obtain ⟨argsFuel, hargs, hrArgs⟩ := hargs
  obtain ⟨primFuel, hprim, hr⟩ := hprim
  exact ⟨max argsFuel primFuel, Fuel.evalArgs_fuel_mono (Nat.le_max_left argsFuel primFuel) hargs hrArgs,
    Fuel.primCall_fuel_mono (Nat.le_max_right argsFuel primFuel) hprim hr, hr⟩

/-- Executes `let vars := op(args)` from a normal state by evaluating `args` right-to-left and
running the built-in operation `op`. -/
theorem Exec.let_prim
    (hargs : EvalArgs argsRev code (.Ok shared store) (.ok (s₁, valuesRev)))
    (hprim : PrimCall operation valuesRev.reverse s₁ r) :
    Exec (.Let vars (.some (.Call (.inl operation) argsRev.reverse))) code (.Ok shared store)
      (Yul.multifill' vars r) := by
  obtain ⟨fuel, hargs, hprim, hr⟩ := primCall_after_args hargs hprim
  refine Exec.of_fuel fuel.succ ?_ (multifill'_ne_outOfFuel hr)
  simp only [Interpreter.exec_let_prim, List.reverse_reverse, hargs, Yul.reverse',
    Yul.execPrimCall.eq_def, hprim]

/-- Executes `vars := op(args)` from a normal state by evaluating `args` right-to-left and running
the built-in operation `op`. -/
theorem Exec.assign_prim
    (hargs : EvalArgs argsRev code (.Ok shared store) (.ok (s₁, valuesRev)))
    (hprim : PrimCall operation valuesRev.reverse s₁ r) :
    Exec (.Assign vars (.Call (.inl operation) argsRev.reverse)) code (.Ok shared store)
      (Yul.multifill' vars r) :=
  Exec.assign_of_let (Exec.let_prim hargs hprim)

/-- Propagates an argument evaluation error out of `let vars := op(args)`. -/
theorem Exec.let_prim_args_error
    (hargs : EvalArgs argsRev code (.Ok shared store) (.error e)) :
    Exec (.Let vars (.some (.Call (.inl operation) argsRev.reverse))) code (.Ok shared store)
      (.error e) := by
  obtain ⟨fuel, hargs, hr⟩ := hargs
  refine Exec.of_fuel fuel.succ ?_ (error_ne_outOfFuel hr)
  simp only [Interpreter.exec_let_prim, List.reverse_reverse, hargs, Yul.reverse',
    Yul.execPrimCall.eq_def]

/-- Propagates an argument evaluation error out of `vars := op(args)`. -/
theorem Exec.assign_prim_args_error
    (hargs : EvalArgs argsRev code (.Ok shared store) (.error e)) :
    Exec (.Assign vars (.Call (.inl operation) argsRev.reverse)) code (.Ok shared store)
      (.error e) :=
  Exec.assign_of_let (Exec.let_prim_args_error hargs)

/-- Executes a standalone built-in operation statement `op(args)` from a normal state, expecting
zero return values. -/
theorem Exec.exprstmt_prim
    (hargs : EvalArgs argsRev code (.Ok shared store) (.ok (s₁, valuesRev)))
    (hprim : PrimCall operation valuesRev.reverse s₁ r) :
    Exec (.ExprStmtCall (.Call (.inl operation) argsRev.reverse)) code (.Ok shared store)
      (Yul.multifill' [] r) := by
  obtain ⟨fuel, hargs, hprim, hr⟩ := primCall_after_args hargs hprim
  refine Exec.of_fuel fuel.succ ?_ (multifill'_ne_outOfFuel hr)
  simp only [Interpreter.exec_exprstmt_prim, List.reverse_reverse, hargs, Yul.reverse',
    Yul.execPrimCall.eq_def, hprim]

/-- Propagates an argument evaluation error out of a standalone built-in operation `op(args)`. -/
theorem Exec.exprstmt_prim_args_error (hargs : EvalArgs argsRev code (.Ok shared store) (.error e)) :
    Exec (.ExprStmtCall (.Call (.inl operation) argsRev.reverse)) code (.Ok shared store) (.error e) := by
  obtain ⟨fuel, hargs, hr⟩ := hargs
  refine Exec.of_fuel fuel.succ ?_ (error_ne_outOfFuel hr)
  simp only [Interpreter.exec_exprstmt_prim, List.reverse_reverse, hargs, Yul.reverse',
    Yul.execPrimCall.eq_def]

/-- Evaluates a built-in operation expression `op(args)` by evaluating `args` right-to-left and
running `op`. -/
theorem Eval.prim (hargs : EvalArgs argsRev code s (.ok (s₁, valuesRev)))
    (hprim : PrimCall operation valuesRev.reverse s₁ r) :
    Eval (.Call (.inl operation) argsRev.reverse) code s (Yul.head' r) := by
  obtain ⟨fuel, hargs, hprim, hr⟩ := primCall_after_args hargs hprim
  refine Eval.of_fuel fuel.succ ?_ (head'_ne_outOfFuel hr)
  simp only [Interpreter.eval_prim, List.reverse_reverse, hargs, Yul.reverse',
    Yul.evalPrimCall.eq_def, hprim]

/-- Propagates an argument evaluation error out of a built-in operation expression `op(args)`. -/
theorem Eval.prim_args_error (hargs : EvalArgs argsRev code s (.error e)) :
    Eval (.Call (.inl operation) argsRev.reverse) code s (.error e) := by
  obtain ⟨fuel, hargs, hr⟩ := hargs
  refine Eval.of_fuel fuel.succ ?_ (error_ne_outOfFuel hr)
  simp only [Interpreter.eval_prim, List.reverse_reverse, hargs, Yul.reverse', Yul.evalPrimCall.eq_def]

/-! Fuel-free `PrimCall` introduction rules for built-in Yul opcodes. -/

theorem PrimCall.add {a b : EvmYul.UInt256} :
    PrimCall (Operation.ADD : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok shared store, [a + b])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_add 0 shared store a b)

theorem PrimCall.sub {a b : EvmYul.UInt256} :
    PrimCall (Operation.SUB : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok shared store, [a - b])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_sub 0 shared store a b)

theorem PrimCall.mul {a b : EvmYul.UInt256} :
    PrimCall (Operation.MUL : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok shared store, [a * b])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_mul 0 shared store a b)

theorem PrimCall.div {a b : EvmYul.UInt256} :
    PrimCall (Operation.DIV : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok shared store, [a / b])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_div 0 shared store a b)

theorem PrimCall.mod {a b : EvmYul.UInt256} :
    PrimCall (Operation.MOD : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok shared store, [EvmYul.UInt256.mod a b])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_mod 0 shared store a b)

theorem PrimCall.sdiv {a b : EvmYul.UInt256} :
    PrimCall (Operation.SDIV : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok shared store, [EvmYul.UInt256.sdiv a b])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_sdiv 0 shared store a b)

theorem PrimCall.lt {a b : EvmYul.UInt256} :
    PrimCall (Operation.LT : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok shared store, [EvmYul.UInt256.lt a b])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_lt 0 shared store a b)

theorem PrimCall.gt {a b : EvmYul.UInt256} :
    PrimCall (Operation.GT : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok shared store, [EvmYul.UInt256.gt a b])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_gt 0 shared store a b)

theorem PrimCall.slt {a b : EvmYul.UInt256} :
    PrimCall (Operation.SLT : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok shared store, [EvmYul.UInt256.slt a b])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_slt 0 shared store a b)

theorem PrimCall.sgt {a b : EvmYul.UInt256} :
    PrimCall (Operation.SGT : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok shared store, [EvmYul.UInt256.sgt a b])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_sgt 0 shared store a b)

theorem PrimCall.eq {a b : EvmYul.UInt256} :
    PrimCall (Operation.EQ : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok shared store, [EvmYul.UInt256.eq a b])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_eq 0 shared store a b)

theorem PrimCall.iszero {a : EvmYul.UInt256} :
    PrimCall (Operation.ISZERO : Operation .Yul) [a] (.Ok shared store)
      (.ok (.Ok shared store, [EvmYul.UInt256.isZero a])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_iszero 0 shared store a)

theorem PrimCall.and {a b : EvmYul.UInt256} :
    PrimCall (Operation.AND : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok shared store, [EvmYul.UInt256.land a b])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_and 0 shared store a b)

theorem PrimCall.shl {a b : EvmYul.UInt256} :
    PrimCall (Operation.SHL : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok shared store, [EvmYul.UInt256.shiftLeft b a])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_shl 0 shared store a b)

theorem PrimCall.shr {a b : EvmYul.UInt256} :
    PrimCall (Operation.SHR : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok shared store, [EvmYul.UInt256.shiftRight b a])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_shr 0 shared store a b)

theorem PrimCall.sar {a b : EvmYul.UInt256} :
    PrimCall (Operation.SAR : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok shared store, [EvmYul.UInt256.sar a b])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_sar 0 shared store a b)

theorem PrimCall.clz {a : EvmYul.UInt256} :
    PrimCall (Operation.CLZ : Operation .Yul) [a] (.Ok shared store)
      (.ok (.Ok shared store, [EvmYul.UInt256.clz a])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_clz 0 shared store a)

theorem PrimCall.or {a b : EvmYul.UInt256} :
    PrimCall (Operation.OR : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok shared store, [EvmYul.UInt256.lor a b])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_or 0 shared store a b)

theorem PrimCall.xor {a b : EvmYul.UInt256} :
    PrimCall (Operation.XOR : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok shared store, [EvmYul.UInt256.xor a b])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_xor 0 shared store a b)

theorem PrimCall.not {a : EvmYul.UInt256} :
    PrimCall (Operation.NOT : Operation .Yul) [a] (.Ok shared store)
      (.ok (.Ok shared store, [EvmYul.UInt256.lnot a])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_not 0 shared store a)

theorem PrimCall.byte {a b : EvmYul.UInt256} :
    PrimCall (Operation.BYTE : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok shared store, [EvmYul.UInt256.byteAt a b])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_byte 0 shared store a b)

theorem PrimCall.exp {a b : EvmYul.UInt256} :
    PrimCall (Operation.EXP : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok shared store, [EvmYul.UInt256.exp a b])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_exp 0 shared store a b)

theorem PrimCall.smod {a b : EvmYul.UInt256} :
    PrimCall (Operation.SMOD : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok shared store, [EvmYul.UInt256.smod a b])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_smod 0 shared store a b)

theorem PrimCall.addmod {a b c : EvmYul.UInt256} :
    PrimCall (Operation.ADDMOD : Operation .Yul) [a, b, c] (.Ok shared store)
      (.ok (.Ok shared store, [EvmYul.UInt256.addMod a b c])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_addmod 0 shared store a b c)

theorem PrimCall.mulmod {a b c : EvmYul.UInt256} :
    PrimCall (Operation.MULMOD : Operation .Yul) [a, b, c] (.Ok shared store)
      (.ok (.Ok shared store, [EvmYul.UInt256.mulMod a b c])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_mulmod 0 shared store a b c)

theorem PrimCall.signextend {a b : EvmYul.UInt256} :
    PrimCall (Operation.SIGNEXTEND : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok shared store, [EvmYul.UInt256.signextend a b])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_signextend 0 shared store a b)

theorem PrimCall.pop {a : EvmYul.UInt256} :
    PrimCall (Operation.POP : Operation .Yul) [a] (.Ok shared store)
      (.ok (.Ok shared store, [])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_pop 0 shared store a)

theorem PrimCall.mload {addr : EvmYul.UInt256} :
    PrimCall (Operation.MLOAD : Operation .Yul) [addr] (.Ok shared store)
      (.ok (.Ok { shared with
          activeWords := EvmYul.UInt256.ofNat
            (MachineState.M shared.activeWords.toNat addr.toNat 32) } store,
        [shared.toMachineState.lookupMemory addr])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_mload 0 shared store addr)

theorem PrimCall.mload_eq {addr val : EvmYul.UInt256}
    (h : shared.toMachineState.lookupMemory addr = val) :
    PrimCall (Operation.MLOAD : Operation .Yul) [addr] (.Ok shared store)
      (.ok (.Ok { shared with
          activeWords := EvmYul.UInt256.ofNat
            (MachineState.M shared.activeWords.toNat addr.toNat 32) } store,
        [val])) :=
  h ▸ PrimCall.mload

theorem PrimCall.mload_setMachineState {addr : EvmYul.UInt256} :
    PrimCall (Operation.MLOAD : Operation .Yul) [addr] (.Ok shared store)
      (.ok ((Yul.State.Ok shared store).setMachineState
          (shared.toMachineState.mload addr).2,
        [(shared.toMachineState.mload addr).1])) :=
  PrimCall.mload

theorem PrimCall.mstore {a b : EvmYul.UInt256} :
    PrimCall (Operation.MSTORE : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok { shared with toMachineState := shared.toMachineState.mstore a b } store, [])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_mstore 0 shared store a b)

theorem PrimCall.mstore8 {a b : EvmYul.UInt256} :
    PrimCall (Operation.MSTORE8 : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok { shared with toMachineState := shared.toMachineState.mstore8 a b } store, [])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_mstore8 0 shared store a b)

theorem PrimCall.mcopy {dst src len : EvmYul.UInt256} :
    PrimCall (Operation.MCOPY : Operation .Yul) [dst, src, len] (.Ok shared store)
      (.ok (.Ok { shared with
          toMachineState := shared.toMachineState.mcopy dst src len } store, [])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_mcopy 0 shared store dst src len)

theorem PrimCall.revert {a b : EvmYul.UInt256} :
    PrimCall (Operation.REVERT : Operation .Yul) [a, b]
      (.Ok shared store)
      (.error (.Revert (shared.toMachineState.memory.readWithPadding a.toNat b.toNat))) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_revert 0 shared store a b)

theorem PrimCall.sload {slot : EvmYul.UInt256} :
    PrimCall (Operation.SLOAD : Operation .Yul) [slot] (.Ok shared store)
      (.ok (.Ok { shared with toState := (shared.toState.sload slot).1 } store,
        [(shared.toState.sload slot).2])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_sload 0 shared store slot)

theorem PrimCall.sload_eq {slot val : EvmYul.UInt256}
    (h : (shared.toState.sload slot).2 = val) :
    PrimCall (Operation.SLOAD : Operation .Yul) [slot] (.Ok shared store)
      (.ok (.Ok { shared with toState := (shared.toState.sload slot).1 } store,
        [val])) :=
  h ▸ PrimCall.sload

theorem PrimCall.sstore {slot val : EvmYul.UInt256} (hperm : shared.executionEnv.perm = true) :
    PrimCall (Operation.SSTORE : Operation .Yul) [slot, val] (.Ok shared store)
      (.ok (.Ok { shared with toState := shared.toState.sstore slot val } store, [])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_sstore 0 shared store slot val hperm)

theorem PrimCall.tload {slot : EvmYul.UInt256} :
    PrimCall (Operation.TLOAD : Operation .Yul) [slot] (.Ok shared store)
      (.ok (.Ok shared store, [(shared.toState.tload slot).2])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_tload 0 shared store slot)

theorem PrimCall.tstore {slot val : EvmYul.UInt256} (hperm : shared.executionEnv.perm = true) :
    PrimCall (Operation.TSTORE : Operation .Yul) [slot, val] (.Ok shared store)
      (.ok (.Ok { shared with toState := shared.toState.tstore slot val } store, [])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_tstore 0 shared store slot val hperm)

theorem PrimCall.keccak256 {offset size : EvmYul.UInt256} :
    PrimCall (Operation.KECCAK256 : Operation .Yul) [offset, size] (.Ok shared store)
      (.ok (.Ok { shared with
          toMachineState := (shared.toMachineState.keccak256 offset size).2 } store,
        [(shared.toMachineState.keccak256 offset size).1])) :=
  PrimCall.of_fuel 1 (Interpreter.primCall_keccak256 0 shared store offset size)

end Primitives

/-- Steps `if cond { body }` when `cond` evaluates to a nonzero word. -/
theorem Exec.if_true {cond : Expr} {body : List Stmt} {code : Option YulContract}
    {shared : EvmYul.SharedState .Yul} {store : VarStore} {s₁ : Yul.State}
    {v : EvmYul.UInt256} {r : Except Yul.Exception Yul.State}
    (hcond : Eval cond code (.Ok shared store) (.ok (s₁, v)))
    (hv : v ≠ EvmYul.UInt256.ofNat 0) (hbody : Exec (.Block body) code s₁ r) :
    Exec (.If cond body) code (.Ok shared store) r := by
  obtain ⟨fCond, hcond, hrCond⟩ := hcond
  obtain ⟨fBody, hbody, hr⟩ := hbody
  refine ⟨(max fCond fBody).succ, ?_, hr⟩
  rw [Interpreter.exec_if, Fuel.eval_fuel_mono (Nat.le_max_left fCond fBody) hcond hrCond]
  simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte]
  exact Fuel.exec_fuel_mono (Nat.le_max_right fCond fBody) hbody hr

/-- Steps `if cond { body }` when `cond` evaluates to `0`, skipping `body`. -/
theorem Exec.if_false {cond : Expr} {body : List Stmt} {code : Option YulContract}
    {shared : EvmYul.SharedState .Yul} {store : VarStore} {s₁ : Yul.State}
    (hcond : Eval cond code (.Ok shared store) (.ok (s₁, EvmYul.UInt256.ofNat 0))) :
    Exec (.If cond body) code (.Ok shared store) (.ok s₁) := by
  obtain ⟨fCond, hcond, -⟩ := hcond
  refine ⟨fCond.succ, ?_, by simp⟩
  rw [Interpreter.exec_if, hcond]
  simp

/-- Propagates a condition-evaluation error out of `if cond { body }`. -/
theorem Exec.if_cond_error {cond : Expr} {body : List Stmt} {code : Option YulContract}
    {shared : EvmYul.SharedState .Yul} {store : VarStore} {e : Yul.Exception}
    (hcond : Eval cond code (.Ok shared store) (.error e)) :
    Exec (.If cond body) code (.Ok shared store) (.error e) := by
  obtain ⟨fCond, hcond, hr⟩ := hcond
  refine ⟨fCond.succ, ?_, error_ne_outOfFuel hr⟩
  rw [Interpreter.exec_if, hcond]

/-- `selectSwitchCase` returns `.none` on an empty list of cases. -/
theorem selectSwitchCase_nil {v : EvmYul.UInt256} :
    Yul.selectSwitchCase v [] = .none := rfl

/-- `selectSwitchCase` selects the head case when `v = k`. -/
theorem selectSwitchCase_cons_hit {v k : EvmYul.UInt256} {stmts : List Stmt}
    {cases' : List (EvmYul.UInt256 × List Stmt)} (hv : v = k) :
    Yul.selectSwitchCase v ((k, stmts) :: cases') = .some stmts := by
  subst hv
  simp [Yul.selectSwitchCase]

/-- `selectSwitchCase` skips the head case when `v ≠ k`. -/
theorem selectSwitchCase_cons_skip {v k : EvmYul.UInt256} {stmts : List Stmt}
    {cases' : List (EvmYul.UInt256 × List Stmt)} (hv : v ≠ k) :
    Yul.selectSwitchCase v ((k, stmts) :: cases') = Yul.selectSwitchCase v cases' := by
  simp [Yul.selectSwitchCase, hv.symm]

/-- `selectSwitchCase` skips the head case when `v ≠ k`, for a result `res` of the search through
the other cases. -/
theorem selectSwitchCase_cons_skip_eq {v k : EvmYul.UInt256} {stmts : List Stmt}
    {cases' : List (EvmYul.UInt256 × List Stmt)} {res : Option (List Stmt)}
    (hv : v ≠ k) (hrest : Yul.selectSwitchCase v cases' = res) :
    Yul.selectSwitchCase v ((k, stmts) :: cases') = res :=
  (selectSwitchCase_cons_skip hv).trans hrest

/-- Shared implementation for `Exec.switch_case` and `Exec.switch_default`. -/
private theorem Exec.switch_of_select {cond : Expr} {cases' : List (EvmYul.UInt256 × List Stmt)}
    {default' : List Stmt} {code : Option YulContract}
    {shared : EvmYul.SharedState .Yul} {store : VarStore} {s₁ : Yul.State}
    {v : EvmYul.UInt256} {r : Except Yul.Exception Yul.State}
    (hcond : Eval cond code (.Ok shared store) (.ok (s₁, v)))
    (hbody : Exec (.Block ((Yul.selectSwitchCase v cases').getD default')) code s₁ r) :
    Exec (.Switch cond cases' default') code (.Ok shared store) r := by
  obtain ⟨fCond, hcond, hrCond⟩ := hcond
  obtain ⟨fBody, hbody, hr⟩ := hbody
  refine ⟨(max fCond fBody).succ, ?_, hr⟩
  rw [Interpreter.exec_switch, Fuel.eval_fuel_mono (Nat.le_max_left fCond fBody) hcond hrCond]
  dsimp only
  have hbody' := Fuel.exec_fuel_mono (Nat.le_max_right fCond fBody) hbody hr
  cases hsel : Yul.selectSwitchCase v cases' <;> rw [hsel] at hbody' <;> exact hbody'

/-- Steps `switch cond` when `cond` matches case body `stmts`. -/
theorem Exec.switch_case {cond : Expr} {cases' : List (EvmYul.UInt256 × List Stmt)}
    {default' stmts : List Stmt} {code : Option YulContract}
    {shared : EvmYul.SharedState .Yul} {store : VarStore} {s₁ : Yul.State}
    {v : EvmYul.UInt256} {r : Except Yul.Exception Yul.State}
    (hcond : Eval cond code (.Ok shared store) (.ok (s₁, v)))
    (hsel : Yul.selectSwitchCase v cases' = .some stmts)
    (hbody : Exec (.Block stmts) code s₁ r) :
    Exec (.Switch cond cases' default') code (.Ok shared store) r :=
  Exec.switch_of_select hcond (by rw [hsel]; exact hbody)

/-- Steps `switch cond` when `cond` matches no case and runs `default'`. -/
theorem Exec.switch_default {cond : Expr} {cases' : List (EvmYul.UInt256 × List Stmt)}
    {default' : List Stmt} {code : Option YulContract}
    {shared : EvmYul.SharedState .Yul} {store : VarStore} {s₁ : Yul.State}
    {v : EvmYul.UInt256} {r : Except Yul.Exception Yul.State}
    (hcond : Eval cond code (.Ok shared store) (.ok (s₁, v)))
    (hsel : Yul.selectSwitchCase v cases' = .none)
    (hbody : Exec (.Block default') code s₁ r) :
    Exec (.Switch cond cases' default') code (.Ok shared store) r :=
  Exec.switch_of_select hcond (by rw [hsel]; exact hbody)

/-- Propagates a selector-evaluation error out of `switch cond`. -/
theorem Exec.switch_cond_error {cond : Expr} {cases' : List (EvmYul.UInt256 × List Stmt)}
    {default' : List Stmt} {code : Option YulContract}
    {shared : EvmYul.SharedState .Yul} {store : VarStore} {e : Yul.Exception}
    (hcond : Eval cond code (.Ok shared store) (.error e)) :
    Exec (.Switch cond cases' default') code (.Ok shared store) (.error e) := by
  obtain ⟨fCond, hcond, hr⟩ := hcond
  refine ⟨fCond.succ, ?_, error_ne_outOfFuel hr⟩
  rw [Interpreter.exec_switch, hcond]

/-- Desugars a `for` loop with a nonempty initializer `st :: sts` into a block executing
`st :: sts` followed by the initializer-free loop. -/
theorem Exec.for_init {st : Stmt} {sts : List Stmt} {cond : Expr} {post body : List Stmt}
    {code : Option YulContract} {shared : EvmYul.SharedState .Yul} {store : VarStore}
    {r : Except Yul.Exception Yul.State}
    (h : Exec (.Block (st :: sts ++ [.For [] cond post body])) code (.Ok shared store) r) :
    Exec (.For (st :: sts) cond post body) code (.Ok shared store) r := by
  obtain ⟨fuel, hrun, hr⟩ := h
  exact ⟨fuel + 1,
    (Interpreter.exec_for_init fuel st sts cond post body code shared store).trans hrun, hr⟩

/-- Unfolds one `for` iteration at `(fuel + 2).succ` after `cond` evaluates to a nonzero word. -/
private theorem exec_for_of_eval {cond : Expr} {post body : List Stmt}
    {code : Option YulContract} {shared : EvmYul.SharedState .Yul} {store : VarStore}
    {s₁ : Yul.State} {v : EvmYul.UInt256} {fuel : Nat}
    (hcond : Yul.eval fuel cond code (.Ok shared store) = .ok (s₁, v))
    (hv : v ≠ EvmYul.UInt256.ofNat 0) :
    Yul.exec (fuel + 2).succ (.For [] cond post body) code (.Ok shared store) =
      match Yul.exec fuel (.Block body) code s₁ with
      | .error e => .error e
      | .ok s₂ =>
        match s₂ with
        | .OutOfFuel => .ok (s₂.overwrite? (.Ok shared store))
        | .Checkpoint (.Break _ _) => .ok (s₂.reviveJump.overwrite? (.Ok shared store))
        | .Checkpoint (.Leave _ _) => .ok (s₂.overwrite? (.Ok shared store))
        | .Checkpoint (.Continue _ _)
        | _ =>
          match Yul.exec fuel (.Block post) code s₂.reviveJump with
          | .error e => .error e
          | .ok s₃ =>
            match Yul.exec fuel (.For [] cond post body) code
                (s₃.overwrite? (.Ok shared store)) with
            | .error e => .error e
            | .ok s₅ => .ok (s₅.overwrite? (.Ok shared store)) := by
  rw [Interpreter.exec_for, Interpreter.loop_step]
  dsimp only [Yul.State.mkOk]
  rw [hcond]
  simp only [hv, ↓reduceIte]
  rfl

/-- Propagates a condition-evaluation error out of a `for` loop. -/
theorem Exec.for_cond_error {cond : Expr} {post body : List Stmt} {code : Option YulContract}
    {shared : EvmYul.SharedState .Yul} {store : VarStore} {e : Yul.Exception}
    (hcond : Eval cond code (.Ok shared store) (.error e)) :
    Exec (.For [] cond post body) code (.Ok shared store) (.error e) := by
  obtain ⟨fCond, hcond, hr⟩ := hcond
  refine ⟨(fCond + 2).succ, ?_, error_ne_outOfFuel hr⟩
  rw [Interpreter.exec_for, Interpreter.loop_step]
  dsimp only [Yul.State.mkOk]
  rw [hcond]

/-- Exits a `for` loop immediately when `cond` evaluates to `0`. -/
theorem Exec.for_exit {cond : Expr} {post body : List Stmt} {code : Option YulContract}
    {shared : EvmYul.SharedState .Yul} {store : VarStore} {s₁ : Yul.State}
    (hcond : Eval cond code (.Ok shared store) (.ok (s₁, EvmYul.UInt256.ofNat 0))) :
    Exec (.For [] cond post body) code (.Ok shared store) (.ok s₁) := by
  obtain ⟨fCond, hcond, -⟩ := hcond
  refine ⟨(fCond + 2).succ, ?_, by simp⟩
  rw [Interpreter.exec_for, Interpreter.loop_step]
  dsimp only [Yul.State.mkOk]
  rw [hcond]
  simp [Yul.State.overwrite?]

/-- Propagates an error from the body of a `for` loop. -/
theorem Exec.for_body_error {cond : Expr} {post body : List Stmt} {code : Option YulContract}
    {shared : EvmYul.SharedState .Yul} {store : VarStore} {s₁ : Yul.State}
    {v : EvmYul.UInt256} {e : Yul.Exception}
    (hcond : Eval cond code (.Ok shared store) (.ok (s₁, v)))
    (hv : v ≠ EvmYul.UInt256.ofNat 0) (hbody : Exec (.Block body) code s₁ (.error e)) :
    Exec (.For [] cond post body) code (.Ok shared store) (.error e) := by
  obtain ⟨fCond, hcond, hrCond⟩ := hcond
  obtain ⟨fBody, hbody, hr⟩ := hbody
  refine ⟨(max fCond fBody + 2).succ, ?_, hr⟩
  rw [exec_for_of_eval (Fuel.eval_fuel_mono (Nat.le_max_left fCond fBody) hcond hrCond) hv,
    Fuel.exec_fuel_mono (Nat.le_max_right fCond fBody) hbody hr]

/-- Exits a `for` loop normally when its body executes `break`, reviving `.Ok shB stB`. -/
theorem Exec.for_break {cond : Expr} {post body : List Stmt} {code : Option YulContract}
    {shared : EvmYul.SharedState .Yul} {store : VarStore} {s₁ : Yul.State}
    {v : EvmYul.UInt256} {shB : EvmYul.SharedState .Yul} {stB : VarStore}
    (hcond : Eval cond code (.Ok shared store) (.ok (s₁, v)))
    (hv : v ≠ EvmYul.UInt256.ofNat 0)
    (hbody : Exec (.Block body) code s₁ (.ok (.Checkpoint (.Break shB stB)))) :
    Exec (.For [] cond post body) code (.Ok shared store) (.ok (.Ok shB stB)) := by
  obtain ⟨fCond, hcond, hrCond⟩ := hcond
  obtain ⟨fBody, hbody, hrBody⟩ := hbody
  refine ⟨(max fCond fBody + 2).succ, ?_, by simp⟩
  rw [exec_for_of_eval (Fuel.eval_fuel_mono (Nat.le_max_left fCond fBody) hcond hrCond) hv,
    Fuel.exec_fuel_mono (Nat.le_max_right fCond fBody) hbody hrBody]
  rfl

/-- Propagates a `leave` checkpoint out of a `for` loop so it returns from the enclosing
function. -/
theorem Exec.for_leave {cond : Expr} {post body : List Stmt} {code : Option YulContract}
    {shared : EvmYul.SharedState .Yul} {store : VarStore} {s₁ : Yul.State}
    {v : EvmYul.UInt256} {shL : EvmYul.SharedState .Yul} {stL : VarStore}
    (hcond : Eval cond code (.Ok shared store) (.ok (s₁, v)))
    (hv : v ≠ EvmYul.UInt256.ofNat 0)
    (hbody : Exec (.Block body) code s₁ (.ok (.Checkpoint (.Leave shL stL)))) :
    Exec (.For [] cond post body) code (.Ok shared store) (.ok (.Checkpoint (.Leave shL stL))) := by
  obtain ⟨fCond, hcond, hrCond⟩ := hcond
  obtain ⟨fBody, hbody, hrBody⟩ := hbody
  refine ⟨(max fCond fBody + 2).succ, ?_, by simp⟩
  rw [exec_for_of_eval (Fuel.eval_fuel_mono (Nat.le_max_left fCond fBody) hcond hrCond) hv,
    Fuel.exec_fuel_mono (Nat.le_max_right fCond fBody) hbody hrBody]
  rfl

private theorem Exec.for_post_error_aux {cond : Expr} {post body : List Stmt}
    {code : Option YulContract} {shared : EvmYul.SharedState .Yul} {store : VarStore}
    {s₁ s₂ : Yul.State} {v : EvmYul.UInt256} {e : Yul.Exception}
    (hcond : Eval cond code (.Ok shared store) (.ok (s₁, v)))
    (hv : v ≠ EvmYul.UInt256.ofNat 0) (hbody : Exec (.Block body) code s₁ (.ok s₂))
    (hs₂ : (∃ sh st, s₂ = .Ok sh st) ∨ (∃ sh st, s₂ = .Checkpoint (.Continue sh st)))
    (hpost : Exec (.Block post) code s₂.reviveJump (.error e)) :
    Exec (.For [] cond post body) code (.Ok shared store) (.error e) := by
  obtain ⟨fCond, hcond, hrCond⟩ := hcond
  obtain ⟨fBody, hbody, hrBody⟩ := hbody
  obtain ⟨fPost, hpost, hr⟩ := hpost
  refine ⟨(max (max fCond fBody) fPost + 2).succ, ?_, hr⟩
  let F := max (max fCond fBody) fPost
  have hpost' := Fuel.exec_fuel_mono (by omega : fPost ≤ F) hpost hr
  rw [exec_for_of_eval (Fuel.eval_fuel_mono (by omega : fCond ≤ F) hcond hrCond) hv,
    Fuel.exec_fuel_mono (by omega : fBody ≤ F) hbody hrBody]
  rcases hs₂ with ⟨sh, st, rfl⟩ | ⟨sh, st, rfl⟩ <;> simp only [hpost']

/-- Propagates an error from the `post` block of a `for` loop after the body completes normally. -/
theorem Exec.for_post_error_ok {cond : Expr} {post body : List Stmt} {code : Option YulContract}
    {shared : EvmYul.SharedState .Yul} {store : VarStore} {s₁ : Yul.State}
    {sh₂ : EvmYul.SharedState .Yul} {st₂ : VarStore} {v : EvmYul.UInt256} {e : Yul.Exception}
    (hcond : Eval cond code (.Ok shared store) (.ok (s₁, v)))
    (hv : v ≠ EvmYul.UInt256.ofNat 0)
    (hbody : Exec (.Block body) code s₁ (.ok (.Ok sh₂ st₂)))
    (hpost : Exec (.Block post) code (.Ok sh₂ st₂) (.error e)) :
    Exec (.For [] cond post body) code (.Ok shared store) (.error e) :=
  Exec.for_post_error_aux hcond hv hbody (.inl ⟨sh₂, st₂, rfl⟩) hpost

/-- Propagates an error from the `post` block of a `for` loop after the body ends with
`continue`. -/
theorem Exec.for_post_error_continue {cond : Expr} {post body : List Stmt}
    {code : Option YulContract} {shared : EvmYul.SharedState .Yul} {store : VarStore}
    {s₁ : Yul.State} {sh₂ : EvmYul.SharedState .Yul} {st₂ : VarStore}
    {v : EvmYul.UInt256} {e : Yul.Exception}
    (hcond : Eval cond code (.Ok shared store) (.ok (s₁, v)))
    (hv : v ≠ EvmYul.UInt256.ofNat 0)
    (hbody : Exec (.Block body) code s₁ (.ok (.Checkpoint (.Continue sh₂ st₂))))
    (hpost : Exec (.Block post) code (.Ok sh₂ st₂) (.error e)) :
    Exec (.For [] cond post body) code (.Ok shared store) (.error e) :=
  Exec.for_post_error_aux hcond hv hbody (.inr ⟨sh₂, st₂, rfl⟩) hpost

private theorem Exec.for_step_aux {cond : Expr} {post body : List Stmt}
    {code : Option YulContract} {shared : EvmYul.SharedState .Yul} {store : VarStore}
    {s₁ s₂ s₃ : Yul.State} {v : EvmYul.UInt256} {r : Except Yul.Exception Yul.State}
    (hcond : Eval cond code (.Ok shared store) (.ok (s₁, v)))
    (hv : v ≠ EvmYul.UInt256.ofNat 0) (hbody : Exec (.Block body) code s₁ (.ok s₂))
    (hs₂ : (∃ sh st, s₂ = .Ok sh st) ∨ (∃ sh st, s₂ = .Checkpoint (.Continue sh st)))
    (hpost : Exec (.Block post) code s₂.reviveJump (.ok s₃))
    (hnext : Exec (.For [] cond post body) code s₃ r) :
    Exec (.For [] cond post body) code (.Ok shared store) r := by
  obtain ⟨fCond, hcond, hrCond⟩ := hcond
  obtain ⟨fBody, hbody, hrBody⟩ := hbody
  obtain ⟨fPost, hpost, hrPost⟩ := hpost
  obtain ⟨fNext, hnext, hr⟩ := hnext
  refine ⟨(max (max (max fCond fBody) fPost) fNext + 2).succ, ?_, hr⟩
  let F := max (max (max fCond fBody) fPost) fNext
  have hpost' := Fuel.exec_fuel_mono (by omega : fPost ≤ F) hpost hrPost
  have hnext' := Fuel.exec_fuel_mono (by omega : fNext ≤ F) hnext hr
  rw [exec_for_of_eval (Fuel.eval_fuel_mono (by omega : fCond ≤ F) hcond hrCond) hv,
    Fuel.exec_fuel_mono (by omega : fBody ≤ F) hbody hrBody]
  rcases hs₂ with ⟨sh, st, rfl⟩ | ⟨sh, st, rfl⟩ <;>
    (simp only [hpost', Yul.State.overwrite?, hnext']; cases r <;> rfl)

/-- Composes one iteration of a `for` loop whose body completes normally, followed by `post`
yielding `s₃`, with the remaining iterations from `s₃`. -/
theorem Exec.for_step_ok {cond : Expr} {post body : List Stmt} {code : Option YulContract}
    {shared : EvmYul.SharedState .Yul} {store : VarStore} {s₁ s₃ : Yul.State}
    {sh₂ : EvmYul.SharedState .Yul} {st₂ : VarStore}
    {v : EvmYul.UInt256} {r : Except Yul.Exception Yul.State}
    (hcond : Eval cond code (.Ok shared store) (.ok (s₁, v)))
    (hv : v ≠ EvmYul.UInt256.ofNat 0)
    (hbody : Exec (.Block body) code s₁ (.ok (.Ok sh₂ st₂)))
    (hpost : Exec (.Block post) code (.Ok sh₂ st₂) (.ok s₃))
    (hnext : Exec (.For [] cond post body) code s₃ r) :
    Exec (.For [] cond post body) code (.Ok shared store) r :=
  Exec.for_step_aux hcond hv hbody (.inl ⟨sh₂, st₂, rfl⟩) hpost hnext

/-- Composes one iteration of a `for` loop whose body ends with `continue`, followed by `post`
yielding `s₃`, with the remaining iterations from `s₃`. -/
theorem Exec.for_step_continue {cond : Expr} {post body : List Stmt} {code : Option YulContract}
    {shared : EvmYul.SharedState .Yul} {store : VarStore} {s₁ s₃ : Yul.State}
    {sh₂ : EvmYul.SharedState .Yul} {st₂ : VarStore}
    {v : EvmYul.UInt256} {r : Except Yul.Exception Yul.State}
    (hcond : Eval cond code (.Ok shared store) (.ok (s₁, v)))
    (hv : v ≠ EvmYul.UInt256.ofNat 0)
    (hbody : Exec (.Block body) code s₁ (.ok (.Checkpoint (.Continue sh₂ st₂))))
    (hpost : Exec (.Block post) code (.Ok sh₂ st₂) (.ok s₃))
    (hnext : Exec (.For [] cond post body) code s₃ r) :
    Exec (.For [] cond post body) code (.Ok shared store) r :=
  Exec.for_step_aux hcond hv hbody (.inr ⟨sh₂, st₂, rfl⟩) hpost hnext

end Rules

end EvmYul.Yul.Proof
