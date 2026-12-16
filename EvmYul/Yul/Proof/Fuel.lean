import EvmYul.Yul.Interpreter

/-!
# Fuel monotonicity and the execution predicates without fuel

The Yul interpreter of EVMYulLean takes a number `fuel : Nat`, which bounds the depth of its
recursion. The fuel does not count the statements that run. At `fuel = 0`, evaluating a
statement, expression, argument list, or call returns `.error .OutOfFuel`; `call` and `primCall`
also return `.error .OutOfFuel` at any `fuel` when given the state `Yul.State.OutOfFuel`.

`EvmYul.Yul.Proof.Fuel.mono` proves fuel monotonicity: any result other than `.error .OutOfFuel`
at `fuel` is also the result at every `fuel' ≥ fuel`. The predicates `Exec`, `Eval`, `EvalArgs`,
`Call`, and `PrimCall` each say that an interpreter function gives such a result at some fuel, so
a fact that is stated with one of them names no fuel number. Rules for combining them are in
`EvmYul.Yul.Proof.Rules`.
-/

set_option autoImplicit false

namespace EvmYul.Yul.Proof.Fuel

open EvmYul EvmYul.Yul EvmYul.Yul.Ast

/-- Either `r` is `.error .OutOfFuel`, or `r = r'`. Every interpreter function that takes `fuel`
satisfies this relation between `fuel` and `fuel + 1`. -/
def OutOfFuelOrEq {α : Type} (r r' : Except Yul.Exception α) : Prop :=
  r = .error .OutOfFuel ∨ r = r'

namespace OutOfFuelOrEq

variable {α β : Type} {a b c : Except Yul.Exception α}

theorem trans (hab : OutOfFuelOrEq a b) (hbc : OutOfFuelOrEq b c) : OutOfFuelOrEq a c := by
  rcases hab with h | h
  · exact .inl h
  · rw [h]; exact hbc

/-- Any function `F` that propagates `.error .OutOfFuel` preserves `OutOfFuelOrEq`. -/
theorem map {F : Except Yul.Exception α → Except Yul.Exception β}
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
theorem eq_of_le {F : Nat → Except Yul.Exception α}
    (hstep : ∀ n, OutOfFuelOrEq (F n) (F (n + 1))) {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {r : Except Yul.Exception α} (h : F fuel = r) (hr : r ≠ .error .OutOfFuel) :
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
theorem unique {F : Nat → Except Yul.Exception α}
    (hstep : ∀ n, OutOfFuelOrEq (F n) (F (n + 1)))
    {f₁ f₂ : Nat} {r₁ r₂ : Except Yul.Exception α}
    (h₁ : F f₁ = r₁) (hr₁ : r₁ ≠ .error .OutOfFuel)
    (h₂ : F f₂ = r₂) (hr₂ : r₂ ≠ .error .OutOfFuel) :
    r₁ = r₂ :=
  (eq_of_le hstep (Nat.le_max_left f₁ f₂) h₁ hr₁).symm.trans
    (eq_of_le hstep (Nat.le_max_right f₁ f₂) h₂ hr₂)

end OutOfFuelOrEq

/-- For each interpreter function that takes `fuel`: the result at `fuel` is
`.error .OutOfFuel`, or it equals the result at `fuel + 1`. -/
structure Mono (fuel : Nat) : Prop where
  primCall : ∀ s prim args,
    OutOfFuelOrEq (Yul.primCall fuel s prim args) (Yul.primCall (fuel + 1) s prim args)
  evalTail : ∀ args code r,
    OutOfFuelOrEq (Yul.evalTail fuel args code r) (Yul.evalTail (fuel + 1) args code r)
  evalArgs : ∀ args code s,
    OutOfFuelOrEq (Yul.evalArgs fuel args code s) (Yul.evalArgs (fuel + 1) args code s)
  call : ∀ args fn code s,
    OutOfFuelOrEq (Yul.call fuel args fn code s) (Yul.call (fuel + 1) args fn code s)
  callDispatcher : ∀ code s,
    OutOfFuelOrEq (Yul.callDispatcher fuel code s) (Yul.callDispatcher (fuel + 1) code s)
  evalPrimCall : ∀ prim r,
    OutOfFuelOrEq (Yul.evalPrimCall fuel prim r) (Yul.evalPrimCall (fuel + 1) prim r)
  evalCall : ∀ f code r,
    OutOfFuelOrEq (Yul.evalCall fuel f code r) (Yul.evalCall (fuel + 1) f code r)
  execPrimCall : ∀ prim vars r,
    OutOfFuelOrEq (Yul.execPrimCall fuel prim vars r) (Yul.execPrimCall (fuel + 1) prim vars r)
  execCall : ∀ f vars code r,
    OutOfFuelOrEq (Yul.execCall fuel f vars code r) (Yul.execCall (fuel + 1) f vars code r)
  eval : ∀ e code s,
    OutOfFuelOrEq (Yul.eval fuel e code s) (Yul.eval (fuel + 1) e code s)
  exec : ∀ st code s,
    OutOfFuelOrEq (Yul.exec fuel st code s) (Yul.exec (fuel + 1) st code s)
  loop : ∀ c post body code s,
    OutOfFuelOrEq (Yul.loop fuel c post body code s) (Yul.loop (fuel + 1) c post body code s)

/-! ## Base case (`fuel = 0`)

At `fuel = 0`, every interpreter function returns `.error .OutOfFuel`, except the functions
that take a prior `Except` result (`evalTail`, `evalPrimCall`, `evalCall`, `execPrimCall`, and
`execCall`), which pass an existing `.error e` through without checking `fuel`. -/

private theorem mono_zero : Mono 0 where
  primCall s prim args := .inl (by rw [Yul.primCall.eq_def])
  evalTail args code r := by
    rcases r with e | ⟨s, a⟩
    · exact .inr (by rw [Yul.evalTail.eq_def, Yul.evalTail.eq_def])
    · exact .inl (by rw [Yul.evalTail.eq_def])
  evalArgs args code s := .inl (by rw [Yul.evalArgs.eq_def])
  call args fn code s := .inl (by rw [Yul.call.eq_def])
  callDispatcher code s := .inl (by rw [Yul.callDispatcher.eq_def])
  evalPrimCall prim r := by
    rcases r with e | ⟨s, a⟩
    · exact .inr (by rw [Yul.evalPrimCall.eq_def, Yul.evalPrimCall.eq_def])
    · refine .inl ?_
      rw [Yul.evalPrimCall.eq_def]
      show Yul.head' (Yul.primCall 0 s prim a) = _
      rw [Yul.primCall.eq_def]
      rfl
  evalCall f code r := by
    rcases r with e | ⟨s, a⟩
    · exact .inr (by rw [Yul.evalCall.eq_def, Yul.evalCall.eq_def])
    · exact .inl (by rw [Yul.evalCall.eq_def])
  execPrimCall prim vars r := by
    rcases r with e | ⟨s, a⟩
    · exact .inr (by rw [Yul.execPrimCall.eq_def, Yul.execPrimCall.eq_def])
    · refine .inl ?_
      rw [Yul.execPrimCall.eq_def]
      show Yul.multifill' vars (Yul.primCall 0 s prim a) = _
      rw [Yul.primCall.eq_def]
      rfl
  execCall f vars code r := by
    rcases r with e | ⟨s, a⟩
    · exact .inr (by rw [Yul.execCall.eq_def, Yul.execCall.eq_def])
    · exact .inl (by rw [Yul.execCall.eq_def])
  eval e code s := .inl (by rw [Yul.eval.eq_def])
  exec st code s := .inl (by rw [Yul.exec.eq_def])
  loop c post body code s := .inl (by rw [Yul.loop.eq_def])

/-! ## Inductive step

Each lemma except `loop_succ_succ` compares an interpreter function at `fuel + 1` with the same
function at `fuel + 2` using `Mono fuel`. At `fuel + 1`, each recursive call runs at `fuel`:
either the inner call returns `.error .OutOfFuel` (which the outer call propagates) or both sides
agree and continue identically. -/

section Step

variable {fuel : Nat}

/-- `primCall` passes `fuel` only to `callDispatcher` and propagates `.error .OutOfFuel` from the
child call. -/
private theorem primCall_succ (ih : Mono fuel) (s : Yul.State) (prim : Operation .Yul)
    (args : List EvmYul.Literal) :
    OutOfFuelOrEq (Yul.primCall (fuel + 1) s prim args) (Yul.primCall (fuel + 2) s prim args) := by
  rw [Yul.primCall.eq_def, Yul.primCall.eq_def (fuel := fuel + 2)]
  cases s with
  | OutOfFuel => exact .inr rfl
  | Checkpoint j => exact .inr rfl
  | Ok shared store =>
      dsimp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      repeat' split
      all_goals first
        | exact .inr rfl
        | exact (ih.callDispatcher _ _).map rfl

private theorem evalTail_succ (ih : Mono fuel) (args : List Expr) (code : Option YulContract)
    (r : Except Yul.Exception (Yul.State × EvmYul.Literal)) :
    OutOfFuelOrEq (Yul.evalTail (fuel + 1) args code r) (Yul.evalTail (fuel + 2) args code r) := by
  rw [Yul.evalTail.eq_def, Yul.evalTail.eq_def (fuel := fuel + 2)]
  rcases r with e | ⟨s, a⟩
  · exact .inr rfl
  · exact (ih.evalArgs args code s).map (F := Yul.cons' a) rfl

private theorem evalArgs_succ (ih : Mono fuel) (args : List Expr) (code : Option YulContract)
    (s : Yul.State) :
    OutOfFuelOrEq (Yul.evalArgs (fuel + 1) args code s) (Yul.evalArgs (fuel + 2) args code s) := by
  rw [Yul.evalArgs.eq_def, Yul.evalArgs.eq_def (fuel := fuel + 2)]
  cases args with
  | nil => exact .inr rfl
  | cons arg rest =>
      exact ((ih.eval arg code s).map (F := Yul.evalTail fuel rest code)
        (by rw [Yul.evalTail.eq_def])).trans (ih.evalTail rest code _)

private theorem call_succ (ih : Mono fuel) (args : List EvmYul.Literal)
    (fn : Option YulFunctionName) (code : Option YulContract) (s : Yul.State) :
    OutOfFuelOrEq (Yul.call (fuel + 1) args fn code s) (Yul.call (fuel + 2) args fn code s) := by
  rw [Yul.call.eq_def, Yul.call.eq_def (fuel := fuel + 2)]
  cases s with
  | OutOfFuel => exact .inr rfl
  | Checkpoint j => exact .inr rfl
  | Ok shared store =>
      dsimp only
      split
      · exact .inr rfl
      · split
        · exact .inr rfl
        · rename_i f _
          split
          · exact .inr rfl
          · rcases ih.exec (.Block f.body) code
              (Yul.State.mkOk ((Yul.State.Ok shared store).initcall f.params f.rets args))
              with h | h
            · exact .inl (by rw [h])
            · exact .inr (by rw [h])

private theorem callDispatcher_succ (ih : Mono fuel) (code : Option YulContract) (s : Yul.State) :
    OutOfFuelOrEq (Yul.callDispatcher (fuel + 1) code s)
      (Yul.callDispatcher (fuel + 2) code s) := by
  rw [Yul.callDispatcher.eq_def, Yul.callDispatcher.eq_def (fuel := fuel + 2)]
  dsimp only
  rcases ih.exec (.Block (FunctionDefinition.Def [] [] [s.executionEnv.code.dispatcher]).body) code
    (Yul.State.mkOk (s.initcall
      (FunctionDefinition.Def [] [] [s.executionEnv.code.dispatcher]).params
      (FunctionDefinition.Def [] [] [s.executionEnv.code.dispatcher]).rets [])) with h | h
  · exact .inl (by rw [h])
  · exact .inr (by rw [h])

/-- `evalPrimCall` and `execPrimCall` forward their fuel directly to `primCall` without
decrementing it, so their steps use `primCall_succ` instead of `ih.primCall`. -/
private theorem evalPrimCall_succ (ih : Mono fuel) (prim : Operation .Yul)
    (r : Except Yul.Exception (Yul.State × List EvmYul.Literal)) :
    OutOfFuelOrEq (Yul.evalPrimCall (fuel + 1) prim r) (Yul.evalPrimCall (fuel + 2) prim r) := by
  rw [Yul.evalPrimCall.eq_def, Yul.evalPrimCall.eq_def (fuel := fuel + 2)]
  rcases r with e | ⟨s, a⟩
  · exact .inr rfl
  · exact (primCall_succ ih s prim a).map (F := Yul.head') rfl

private theorem evalCall_succ (ih : Mono fuel) (f : YulFunctionName) (code : Option YulContract)
    (r : Except Yul.Exception (Yul.State × List EvmYul.Literal)) :
    OutOfFuelOrEq (Yul.evalCall (fuel + 1) f code r) (Yul.evalCall (fuel + 2) f code r) := by
  rw [Yul.evalCall.eq_def, Yul.evalCall.eq_def (fuel := fuel + 2)]
  rcases r with e | ⟨s, a⟩
  · exact .inr rfl
  · exact (ih.call a (.some f) code s).map (F := Yul.head') rfl

private theorem execPrimCall_succ (ih : Mono fuel) (prim : Operation .Yul) (vars : List Identifier)
    (r : Except Yul.Exception (Yul.State × List EvmYul.Literal)) :
    OutOfFuelOrEq (Yul.execPrimCall (fuel + 1) prim vars r)
      (Yul.execPrimCall (fuel + 2) prim vars r) := by
  rw [Yul.execPrimCall.eq_def, Yul.execPrimCall.eq_def (fuel := fuel + 2)]
  rcases r with e | ⟨s, a⟩
  · exact .inr rfl
  · exact (primCall_succ ih s prim a).map (F := Yul.multifill' vars) rfl

private theorem execCall_succ (ih : Mono fuel) (f : YulFunctionName) (vars : List Identifier)
    (code : Option YulContract) (r : Except Yul.Exception (Yul.State × List EvmYul.Literal)) :
    OutOfFuelOrEq (Yul.execCall (fuel + 1) f vars code r)
      (Yul.execCall (fuel + 2) f vars code r) := by
  rw [Yul.execCall.eq_def, Yul.execCall.eq_def (fuel := fuel + 2)]
  rcases r with e | ⟨s, a⟩
  · exact .inr rfl
  · exact (ih.call a (.some f) code s).map (F := Yul.multifill' vars) rfl

private theorem eval_succ (ih : Mono fuel) (e : Expr) (code : Option YulContract) (s : Yul.State) :
    OutOfFuelOrEq (Yul.eval (fuel + 1) e code s) (Yul.eval (fuel + 2) e code s) := by
  rw [Yul.eval.eq_def, Yul.eval.eq_def (fuel := fuel + 2)]
  cases e with
  | Call target args =>
      cases target with
      | inl prim =>
          exact ((ih.evalArgs args.reverse code s).map
            (F := fun r => Yul.evalPrimCall fuel prim (Yul.reverse' r))
            (by rw [Yul.evalPrimCall.eq_def]; rfl)).trans (ih.evalPrimCall prim _)
      | inr f =>
          exact ((ih.evalArgs args.reverse code s).map
            (F := fun r => Yul.evalCall fuel f code (Yul.reverse' r))
            (by rw [Yul.evalCall.eq_def]; rfl)).trans (ih.evalCall f code _)
  | Var x => exact .inr rfl
  | Lit v => exact .inr rfl

private theorem exec_succ (ih : Mono fuel) (st : Stmt) (code : Option YulContract) (s : Yul.State) :
    OutOfFuelOrEq (Yul.exec (fuel + 1) st code s) (Yul.exec (fuel + 2) st code s) := by
  rw [Yul.exec.eq_def, Yul.exec.eq_def (fuel := fuel + 2)]
  cases s with
  | OutOfFuel => exact .inr rfl
  | Checkpoint j => exact .inr rfl
  | Ok shared store =>
      have callStep (prim : Operation .Yul) (vars : List Identifier) (args : List Expr) :
          OutOfFuelOrEq
            (Yul.execPrimCall fuel prim vars
              (Yul.reverse' (Yul.evalArgs fuel args.reverse code (.Ok shared store))))
            (Yul.execPrimCall (fuel + 1) prim vars
              (Yul.reverse' (Yul.evalArgs (fuel + 1) args.reverse code (.Ok shared store)))) :=
        ((ih.evalArgs args.reverse code _).map
          (F := fun r => Yul.execPrimCall fuel prim vars (Yul.reverse' r))
          (by rw [Yul.execPrimCall.eq_def]; rfl)).trans (ih.execPrimCall prim vars _)
      have userCallStep (f : YulFunctionName) (vars : List Identifier) (args : List Expr) :
          OutOfFuelOrEq
            (Yul.execCall fuel f vars code
              (Yul.reverse' (Yul.evalArgs fuel args.reverse code (.Ok shared store))))
            (Yul.execCall (fuel + 1) f vars code
              (Yul.reverse' (Yul.evalArgs (fuel + 1) args.reverse code (.Ok shared store)))) :=
        ((ih.evalArgs args.reverse code _).map
          (F := fun r => Yul.execCall fuel f vars code (Yul.reverse' r))
          (by rw [Yul.execCall.eq_def]; rfl)).trans (ih.execCall f vars code _)
      cases st with
      | Block stmts =>
          cases stmts with
          | nil => exact .inr rfl
          | cons first rest =>
              dsimp only
              rcases ih.exec first code (.Ok shared store) with h | h
              · exact .inl (by rw [h])
              · rw [← h]
                split
                · exact .inr rfl
                · exact ih.exec (.Block rest) code _
                · exact .inr rfl
      | Let vars value =>
          cases value with
          | none => exact .inr rfl
          | some e =>
              cases e with
              | Call target args =>
                  cases target with
                  | inl prim => exact callStep prim vars args
                  | inr f => exact userCallStep f vars args
              | Var _ => exact .inr rfl
              | Lit _ => exact .inr rfl
      | Assign vars e =>
          cases e with
          | Call target args =>
              cases target with
              | inl prim => exact callStep prim vars args
              | inr f => exact userCallStep f vars args
          | Var _ => exact .inr rfl
          | Lit _ => exact .inr rfl
      | ExprStmtCall e =>
          cases e with
          | Call target args =>
              cases target with
              | inl prim => exact callStep prim [] args
              | inr f => exact userCallStep f [] args
          | Var x => exact .inr rfl
          | Lit v => exact .inr rfl
      | If condition body =>
          dsimp only
          rcases ih.eval condition code (.Ok shared store) with h | h
          · exact .inl (by rw [h])
          · rw [← h]
            split
            · exact .inr rfl
            · split
              · exact ih.exec (.Block body) code _
              · exact .inr rfl
      | Switch condition cases' default' =>
          dsimp only
          rcases ih.eval condition code (.Ok shared store) with h | h
          · exact .inl (by rw [h])
          · rw [← h]
            split
            · exact .inr rfl
            · split
              · exact ih.exec (.Block _) code _
              · exact ih.exec (.Block default') code _
      | For pre condition post body =>
          cases pre with
          | nil => exact ih.loop condition post body code _
          | cons st sts => exact ih.exec (.Block (st :: sts ++ [.For [] condition post body])) code _
      | Continue => exact .inr rfl
      | Break => exact .inr rfl
      | Leave => exact .inr rfl

/-- `Yul.loop (fuel + 2)` decrements fuel by 2 before evaluating the condition, body, post block,
and next iteration, so stepping from `fuel + 2` to `fuel + 3` requires `Mono fuel`. -/
private theorem loop_succ_succ (ih : Mono fuel) (condition : Expr) (post body : List Stmt)
    (code : Option YulContract) (s : Yul.State) :
    OutOfFuelOrEq (Yul.loop (fuel + 2) condition post body code s)
      (Yul.loop (fuel + 3) condition post body code s) := by
  rw [Yul.loop.eq_def, Yul.loop.eq_def (fuel := fuel + 3)]
  dsimp only
  rcases ih.eval condition code (Yul.State.mkOk s) with h | h
  · exact .inl (by rw [h])
  · rw [← h]
    split
    · exact .inr rfl
    · split
      · exact .inr rfl
      · rename_i afterCondition _ _ _
        rcases ih.exec (.Block body) code afterCondition with h | h
        · exact .inl (by rw [h])
        · rw [← h]
          split
          · exact .inr rfl
          · rename_i afterBody _
            -- Split on `ih.exec` for `post` before matching on `afterBody`, so `break`, `leave`,
            -- and `OutOfFuel` close directly without duplicating the `post` case split.
            rcases ih.exec (.Block post) code afterBody.reviveJump with h | h
            · rw [h]
              split <;> first | exact .inr rfl | exact .inl rfl
            · rw [← h]
              split
              · exact .inr rfl
              · exact .inr rfl
              · exact .inr rfl
              all_goals
                split
                · exact .inr rfl
                · rename_i afterPost _
                  rcases ih.exec (.For [] condition post body) code (afterPost.overwrite? s)
                    with h | h
                  · exact .inl (by rw [h])
                  · exact .inr (by rw [h])

end Step

/-- Inductive step from `Mono fuel` (and `Mono (fuel - 1)` for `loop`) to `Mono (fuel + 1)`. -/
private theorem mono_succ {fuel : Nat} (ih : Mono fuel) (ihBelow : ∀ n, fuel = n + 1 → Mono n) :
    Mono (fuel + 1) where
  primCall := primCall_succ ih
  evalTail := evalTail_succ ih
  evalArgs := evalArgs_succ ih
  call := call_succ ih
  callDispatcher := callDispatcher_succ ih
  evalPrimCall := evalPrimCall_succ ih
  evalCall := evalCall_succ ih
  execPrimCall := execPrimCall_succ ih
  execCall := execCall_succ ih
  eval := eval_succ ih
  exec := exec_succ ih
  loop condition post body code s := by
    cases fuel with
    | zero => exact .inl (by rw [Yul.loop.eq_def])
    | succ n => exact loop_succ_succ (ihBelow n rfl) condition post body code s

theorem mono (fuel : Nat) : Mono fuel := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
      cases fuel with
      | zero => exact mono_zero
      | succ n => exact mono_succ (ih n (Nat.lt_succ_self n)) fun m hm => ih m (by omega)

/-! ## Monotonicity for `fuel ≤ fuel'`

For `call`, `primCall`, `exec`, `eval`, and `evalArgs`, a result other than `.error .OutOfFuel`
at `fuel` holds at every `fuel' ≥ fuel`. -/

theorem call_fuel_mono {fuel fuel' : Nat} (hle : fuel ≤ fuel') {args : List EvmYul.UInt256}
    {fn : Option YulFunctionName} {code : Option YulContract} {s : Yul.State}
    {r : Except Yul.Exception (Yul.State × List EvmYul.UInt256)}
    (h : Yul.call fuel args fn code s = r) (hr : r ≠ .error .OutOfFuel) :
    Yul.call fuel' args fn code s = r :=
  OutOfFuelOrEq.eq_of_le (fun n => (mono n).call args fn code s) hle h hr

theorem primCall_fuel_mono {fuel fuel' : Nat} (hle : fuel ≤ fuel') {prim : Operation .Yul}
    {args : List EvmYul.UInt256} {s : Yul.State}
    {r : Except Yul.Exception (Yul.State × List EvmYul.UInt256)}
    (h : Yul.primCall fuel s prim args = r) (hr : r ≠ .error .OutOfFuel) :
    Yul.primCall fuel' s prim args = r :=
  OutOfFuelOrEq.eq_of_le (fun n => (mono n).primCall s prim args) hle h hr

theorem exec_fuel_mono {fuel fuel' : Nat} (hle : fuel ≤ fuel') {st : Stmt}
    {code : Option YulContract} {s : Yul.State} {r : Except Yul.Exception Yul.State}
    (h : Yul.exec fuel st code s = r) (hr : r ≠ .error .OutOfFuel) :
    Yul.exec fuel' st code s = r :=
  OutOfFuelOrEq.eq_of_le (fun n => (mono n).exec st code s) hle h hr

theorem eval_fuel_mono {fuel fuel' : Nat} (hle : fuel ≤ fuel') {e : Expr}
    {code : Option YulContract} {s : Yul.State}
    {r : Except Yul.Exception (Yul.State × EvmYul.UInt256)}
    (h : Yul.eval fuel e code s = r) (hr : r ≠ .error .OutOfFuel) :
    Yul.eval fuel' e code s = r :=
  OutOfFuelOrEq.eq_of_le (fun n => (mono n).eval e code s) hle h hr

theorem evalArgs_fuel_mono {fuel fuel' : Nat} (hle : fuel ≤ fuel') {args : List Expr}
    {code : Option YulContract} {s : Yul.State}
    {r : Except Yul.Exception (Yul.State × List EvmYul.UInt256)}
    (h : Yul.evalArgs fuel args code s = r) (hr : r ≠ .error .OutOfFuel) :
    Yul.evalArgs fuel' args code s = r :=
  OutOfFuelOrEq.eq_of_le (fun n => (mono n).evalArgs args code s) hle h hr

/-- `Yul.exec` returns `.error .OutOfFuel` at `fuel = 0`, so every other result has `0 < fuel`. -/
theorem exec_fuel_pos {fuel : Nat} {st : Stmt} {code : Option YulContract} {s : Yul.State}
    {r : Except Yul.Exception Yul.State} (h : Yul.exec fuel st code s = r)
    (hr : r ≠ .error .OutOfFuel) : 0 < fuel := by
  cases fuel with
  | zero => exact absurd (by rw [← h, Yul.exec.eq_def]) hr
  | succ n => exact Nat.succ_pos n

end EvmYul.Yul.Proof.Fuel

namespace EvmYul.Yul.Proof

open EvmYul EvmYul.Yul EvmYul.Yul.Ast

/-! ## The execution predicates without fuel

`Exec st code s r` holds when some `fuel` produces `Yul.exec fuel st code s = r` with
`r ≠ .error .OutOfFuel`. Without the second condition, `fuel = 0` would give every statement the
result `.error .OutOfFuel`. With it, fuel monotonicity gives a statement at most one result `r`
from a state `s`. `Eval`, `EvalArgs`, `Call`, and `PrimCall` say the same for an expression, an
argument list, a call of a function, and an EVM instruction. -/

/-- Executing statement `st` from state `s` terminates at some `fuel` with
`r ≠ .error .OutOfFuel`. -/
def Exec (st : Stmt) (code : Option YulContract) (s : Yul.State)
    (r : Except Yul.Exception Yul.State) : Prop :=
  ∃ fuel, Yul.exec fuel st code s = r ∧ r ≠ .error .OutOfFuel

/-- Evaluating expression `e` from state `s` terminates at some `fuel` with
`r ≠ .error .OutOfFuel`. -/
def Eval (e : Expr) (code : Option YulContract) (s : Yul.State)
    (r : Except Yul.Exception (Yul.State × EvmYul.UInt256)) : Prop :=
  ∃ fuel, Yul.eval fuel e code s = r ∧ r ≠ .error .OutOfFuel

/-- Evaluating argument list `args` from state `s` terminates at some `fuel` with
`r ≠ .error .OutOfFuel`. -/
def EvalArgs (args : List Expr) (code : Option YulContract) (s : Yul.State)
    (r : Except Yul.Exception (Yul.State × List EvmYul.UInt256)) : Prop :=
  ∃ fuel, Yul.evalArgs fuel args code s = r ∧ r ≠ .error .OutOfFuel

/-- Calling function `fn` with `args` from state `s` terminates at some `fuel` with
`r ≠ .error .OutOfFuel`. -/
def Call (args : List EvmYul.UInt256) (fn : Option YulFunctionName) (code : Option YulContract)
    (s : Yul.State) (r : Except Yul.Exception (Yul.State × List EvmYul.UInt256)) : Prop :=
  ∃ fuel, Yul.call fuel args fn code s = r ∧ r ≠ .error .OutOfFuel

/-- The EVM instruction `prim` receives its argument words in source order. -/
def PrimCall (prim : Operation .Yul) (args : List EvmYul.UInt256) (s : Yul.State)
    (r : Except Yul.Exception (Yul.State × List EvmYul.UInt256)) : Prop :=
  ∃ fuel, Yul.primCall fuel s prim args = r ∧ r ≠ .error .OutOfFuel

/-! Each `of_fuel` lemma gives a predicate without fuel from an equation of the interpreter at one
fuel number. The default `by simp` proves `r ≠ .error .OutOfFuel` whenever `r` is written with a
constructor such as `.ok …` or `.error (.Revert …)`. -/

theorem Exec.of_fuel {st : Stmt} {code : Option YulContract} {s : Yul.State}
    {r : Except Yul.Exception Yul.State} (fuel : Nat)
    (h : Yul.exec fuel st code s = r) (hr : r ≠ .error .OutOfFuel := by simp) :
    Exec st code s r :=
  ⟨fuel, h, hr⟩

theorem Eval.of_fuel {e : Expr} {code : Option YulContract} {s : Yul.State}
    {r : Except Yul.Exception (Yul.State × EvmYul.UInt256)} (fuel : Nat)
    (h : Yul.eval fuel e code s = r) (hr : r ≠ .error .OutOfFuel := by simp) :
    Eval e code s r :=
  ⟨fuel, h, hr⟩

theorem EvalArgs.of_fuel {args : List Expr} {code : Option YulContract} {s : Yul.State}
    {r : Except Yul.Exception (Yul.State × List EvmYul.UInt256)} (fuel : Nat)
    (h : Yul.evalArgs fuel args code s = r) (hr : r ≠ .error .OutOfFuel := by simp) :
    EvalArgs args code s r :=
  ⟨fuel, h, hr⟩

theorem Call.of_fuel {args : List EvmYul.UInt256} {fn : Option YulFunctionName}
    {code : Option YulContract} {s : Yul.State}
    {r : Except Yul.Exception (Yul.State × List EvmYul.UInt256)} (fuel : Nat)
    (h : Yul.call fuel args fn code s = r) (hr : r ≠ .error .OutOfFuel := by simp) :
    Call args fn code s r :=
  ⟨fuel, h, hr⟩

theorem PrimCall.of_fuel {prim : Operation .Yul} {args : List EvmYul.UInt256} {s : Yul.State}
    {r : Except Yul.Exception (Yul.State × List EvmYul.UInt256)} (fuel : Nat)
    (h : Yul.primCall fuel s prim args = r) (hr : r ≠ .error .OutOfFuel := by simp) :
    PrimCall prim args s r :=
  ⟨fuel, h, hr⟩

theorem Exec.unique {st : Stmt} {code : Option YulContract} {s : Yul.State}
    {r₁ r₂ : Except Yul.Exception Yul.State}
    (h₁ : Exec st code s r₁) (h₂ : Exec st code s r₂) : r₁ = r₂ :=
  let ⟨_, h₁, hr₁⟩ := h₁
  let ⟨_, h₂, hr₂⟩ := h₂
  Fuel.OutOfFuelOrEq.unique (fun n => (Fuel.mono n).exec st code s) h₁ hr₁ h₂ hr₂

theorem Eval.unique {e : Expr} {code : Option YulContract} {s : Yul.State}
    {r₁ r₂ : Except Yul.Exception (Yul.State × EvmYul.UInt256)}
    (h₁ : Eval e code s r₁) (h₂ : Eval e code s r₂) : r₁ = r₂ :=
  let ⟨_, h₁, hr₁⟩ := h₁
  let ⟨_, h₂, hr₂⟩ := h₂
  Fuel.OutOfFuelOrEq.unique (fun n => (Fuel.mono n).eval e code s) h₁ hr₁ h₂ hr₂

theorem EvalArgs.unique {args : List Expr} {code : Option YulContract} {s : Yul.State}
    {r₁ r₂ : Except Yul.Exception (Yul.State × List EvmYul.UInt256)}
    (h₁ : EvalArgs args code s r₁) (h₂ : EvalArgs args code s r₂) : r₁ = r₂ :=
  let ⟨_, h₁, hr₁⟩ := h₁
  let ⟨_, h₂, hr₂⟩ := h₂
  Fuel.OutOfFuelOrEq.unique (fun n => (Fuel.mono n).evalArgs args code s) h₁ hr₁ h₂ hr₂

theorem Call.unique {args : List EvmYul.UInt256} {fn : Option YulFunctionName}
    {code : Option YulContract} {s : Yul.State}
    {r₁ r₂ : Except Yul.Exception (Yul.State × List EvmYul.UInt256)}
    (h₁ : Call args fn code s r₁) (h₂ : Call args fn code s r₂) : r₁ = r₂ :=
  let ⟨_, hcall₁, hr₁⟩ := h₁
  let ⟨_, hcall₂, hr₂⟩ := h₂
  Fuel.OutOfFuelOrEq.unique (fun n => (Fuel.mono n).call args fn code s) hcall₁ hr₁ hcall₂ hr₂

theorem PrimCall.unique {prim : Operation .Yul} {args : List EvmYul.UInt256} {s : Yul.State}
    {r₁ r₂ : Except Yul.Exception (Yul.State × List EvmYul.UInt256)}
    (h₁ : PrimCall prim args s r₁) (h₂ : PrimCall prim args s r₂) : r₁ = r₂ :=
  let ⟨_, h₁, hr₁⟩ := h₁
  let ⟨_, h₂, hr₂⟩ := h₂
  Fuel.OutOfFuelOrEq.unique (fun n => (Fuel.mono n).primCall s prim args) h₁ hr₁ h₂ hr₂

end EvmYul.Yul.Proof
