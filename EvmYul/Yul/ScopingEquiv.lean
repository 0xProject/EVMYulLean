import EvmYul.Yul.Interpreter
import EvmYul.Yul.WellScoped

set_option maxHeartbeats 400000

namespace EvmYul

namespace Yul

open Ast

-- ============================================================================
--  STRICT BLOCK-SCOPED REFERENCE INTERPRETER
-- ============================================================================

/-- Erase a list of identifiers from a `VarStore`. -/
def eraseVarStore (vars : List Identifier) (store : VarStore) : VarStore :=
  vars.foldr (fun v m => m.erase v) store

/-- Erase block-local variables from a `Yul.State` on block exit (preserving checkpoints and
`SharedState`). -/
def eraseVars (vars : List Identifier) : State → State
  | .Ok shared store => .Ok shared (eraseVarStore vars store)
  | .Checkpoint (.Continue shared store) => .Checkpoint (.Continue shared (eraseVarStore vars store))
  | .Checkpoint (.Break shared store) => .Checkpoint (.Break shared (eraseVarStore vars store))
  | .Checkpoint (.Leave shared store) => .Checkpoint (.Leave shared (eraseVarStore vars store))
  | .OutOfFuel => .OutOfFuel

/-- Strict declaration guard: `vars` has no duplicates and none of its names are already bound. -/
def strictLetOk (vars : List Identifier) (store : VarStore) : Bool :=
  decide vars.Nodup && vars.all (fun v => decide (v ∉ store))

/-- Strict assignment guard: `vars` has no duplicates and every name is already bound. -/
def strictAssignOk (vars : List Identifier) (store : VarStore) : Bool :=
  decide vars.Nodup && vars.all (fun v => decide (v ∈ store))

mutual

def primCallStrict (fuel : Nat) (s₀ : State) (prim : Operation .Yul) (args : List Literal) :
    Except Yul.Exception (State × List Literal) :=
  match fuel, s₀ with
  | 0, _ => .error .OutOfFuel
  | _, .OutOfFuel => .error .OutOfFuel
  | _, .Checkpoint j => .ok (.Checkpoint j, [⟨0⟩])
  | .succ fuel₁, .Ok sharedState varstore =>
    if ¬s₀.executionEnv.perm ∧
        prim ∈ [.CREATE, .CREATE2, .SSTORE, .SELFDESTRUCT, .LOG0, .LOG1, .LOG2, .LOG3, .LOG4, .TSTORE] then
      .error .StaticModeViolation
    else
      match callMode? prim with
      | .some mode =>
        match prepareMessageCall mode sharedState varstore args with
        | .early res => res
        | .dispatch parent outOffset outSize codeOverride child =>
          finishChildCallOutcome parent varstore outOffset outSize
            (callDispatcherStrict fuel₁ codeOverride child)
      | .none =>
        match step prim .none s₀ args with
        | .ok (s, lit) => .ok (s, lit.toList)
        | .error e => .error e
termination_by 2 * fuel

def evalTailStrict (fuel : Nat) (args : List Expr) (codeOverride : Option YulContract)
    (res : Except Yul.Exception (State × Literal)) : Except Yul.Exception (State × List Literal) :=
  match res with
  | .ok (s, arg) =>
    match fuel with
    | 0 => .error .OutOfFuel
    | .succ fuel' => cons' arg (evalArgsStrict fuel' args codeOverride s)
  | .error e => .error e
termination_by 2 * fuel

def evalArgsStrict (fuel : Nat) (args : List Expr) (codeOverride : Option YulContract)
    (s : State) : Except Yul.Exception (State × List Literal) :=
  match fuel with
  | 0 => .error .OutOfFuel
  | .succ fuel' =>
    match args with
    | [] => .ok (s, [])
    | arg :: rest =>
      evalTailStrict fuel' rest codeOverride (evalStrict fuel' arg codeOverride s)
termination_by 2 * fuel

def callStrict (fuel : Nat) (args : List Literal) (yulFunctionNameOption : Option YulFunctionName)
    (codeOverride : Option YulContract) (s : State) : Except Yul.Exception (State × List Literal) :=
  match fuel with
  | 0 => .error .OutOfFuel
  | .succ fuel' =>
    match s with
    | .OutOfFuel => .error .OutOfFuel
    | .Checkpoint j => .ok (.Checkpoint j, [⟨0⟩])
    | .Ok sharedState _ =>
      match sharedState.accountMap.get? sharedState.executionEnv.codeOwner with
      | .none => .error (.MissingContract (s!"{sharedState.executionEnv.codeOwner}"))
      | .some yulContract =>
        let code : YulContract := codeOverride.getD yulContract.code
        let fOpt : Option FunctionDefinition :=
          match yulFunctionNameOption with
          | .none => .some (FunctionDefinition.Def [] [] [code.dispatcher])
          | .some yulFunctionName => code.functions.get? yulFunctionName
        match fOpt with
        | .none => .error (.MissingContractFunction (yulFunctionNameOption.getD ".none"))
        | .some f =>
          if f.params.length != args.length then
            .error .InvalidArguments
          else
            let s₁ := 👌 s.initcall f.params f.rets args
            match execStrict fuel' (.Block f.body) codeOverride s₁ with
            | .error e => .error e
            | .ok s₂ =>
              let s₃ := s₂.reviveJump.overwrite? s |>.setStore s
              .ok (s₃, List.map s₂.lookup! f.rets)
termination_by 2 * fuel

def callDispatcherStrict (fuel : Nat) (codeOverride : Option YulContract) (s : State) :
    Except Yul.Exception (State × List Literal) :=
  match fuel with
  | 0 => .error .OutOfFuel
  | .succ fuel' =>
    let f := FunctionDefinition.Def [] [] [s.executionEnv.code.dispatcher]
    let s₁ := 👌 s.initcall f.params f.rets []
    match execStrict fuel' (.Block f.body) codeOverride s₁ with
    | .error e => .error e
    | .ok s₂ =>
      let s₃ := s₂.reviveJump.overwrite? s |>.setStore s
      .ok (s₃, List.map s₂.lookup! f.rets)
termination_by 2 * fuel

def evalPrimCallStrict (fuel : Nat) (prim : PrimOp)
    (res : Except Yul.Exception (State × List Literal)) : Except Yul.Exception (State × Literal) :=
  match res with
  | .ok (s, args) => head' (primCallStrict fuel s prim args)
  | .error e => .error e
termination_by 2 * fuel + 1

def evalCallStrict (fuel : Nat) (f : YulFunctionName) (codeOverride : Option YulContract)
    (res : Except Yul.Exception (State × List Literal)) : Except Yul.Exception (State × Literal) :=
  match res with
  | .ok (s, args) =>
    match fuel with
    | 0 => .error .OutOfFuel
    | .succ fuel' => head' (callStrict fuel' args f codeOverride s)
  | .error e => .error e
termination_by 2 * fuel

def execPrimCallStrict (fuel : Nat) (prim : PrimOp) (vars : List Identifier)
    (res : Except Yul.Exception (State × List Literal)) : Except Yul.Exception State :=
  match res with
  | .ok (s, args) => multifill' vars (primCallStrict fuel s prim args)
  | .error e => .error e
termination_by 2 * fuel + 1

def execCallStrict (fuel : Nat) (yulFunctionName : YulFunctionName) (vars : List Identifier)
    (codeOverride : Option YulContract)
    (res : Except Yul.Exception (State × List Literal)) : Except Yul.Exception State :=
  match res with
  | .ok (s, args) =>
    match fuel with
    | 0 => .error .OutOfFuel
    | .succ fuel' => multifill' vars (callStrict fuel' args yulFunctionName codeOverride s)
  | .error e => .error e
termination_by 2 * fuel

def evalStrict (fuel : Nat) (expr : Expr) (codeOverride : Option YulContract) (s : State) :
    Except Yul.Exception (State × Literal) :=
  match fuel with
  | 0 => .error .OutOfFuel
  | .succ fuel' =>
    match expr with
    | .Call (Sum.inl prim) args =>
      evalPrimCallStrict fuel' prim (reverse' (evalArgsStrict fuel' args.reverse codeOverride s))
    | .Call (Sum.inr yulFunctionName) args =>
      evalCallStrict fuel' yulFunctionName codeOverride
        (reverse' (evalArgsStrict fuel' args.reverse codeOverride s))
    | .Var id =>
      match s.lookup? id with
      | .some val => .ok (s, val)
      | .none => .error .InvalidArguments
    | .Lit val => .ok (s, val)
termination_by 2 * fuel

def execBlockStrict (fuel : Nat) (stmts : List Stmt) (codeOverride : Option YulContract)
    (s : State) : Except Yul.Exception State :=
  match fuel, s with
  | 0, _ => .error .OutOfFuel
  | .succ _, .OutOfFuel => .ok .OutOfFuel
  | .succ _, .Checkpoint j => .ok (.Checkpoint j)
  | .succ fuel', .Ok _ _ =>
    match stmts with
    | [] => .ok s
    | st :: sts =>
      match execStrict fuel' st codeOverride s with
      | .error e => .error e
      | .ok s₁@(.Ok _ _) =>
        match execBlockStrict fuel' sts codeOverride s₁ with
        | .error e => .error e
        | .ok s₂ => .ok (eraseVars (stmtDeclaredVars st) s₂)
      | .ok s₁ => .ok (eraseVars (stmtDeclaredVars st) s₁)
termination_by 2 * fuel

def execStrict (fuel : Nat) (stmt : Stmt) (codeOverride : Option YulContract) (s : State) :
    Except Yul.Exception State :=
  match fuel, s with
  | 0, _ => .error .OutOfFuel
  | .succ _, .OutOfFuel => .ok .OutOfFuel
  | .succ _, .Checkpoint j => .ok (.Checkpoint j)
  | .succ fuel', s@(.Ok _ store) =>
    match stmt with
    | .Block [] => .ok s
    | .Block (st :: sts) =>
      match execStrict fuel' st codeOverride s with
      | .error e => .error e
      | .ok s₁@(.Ok _ _) =>
        match execBlockStrict fuel' sts codeOverride s₁ with
        | .error e => .error e
        | .ok s₂ => .ok (eraseVars (stmtDeclaredVars st) s₂)
      | .ok s₁ => .ok (eraseVars (stmtDeclaredVars st) s₁)
    | .Let vars .none =>
      if strictLetOk vars store then
        .ok (s.zeroFill vars)
      else
        .error .InvalidArguments
    | .Let vars (.some expr) =>
      if strictLetOk vars store then
        match expr with
        | .Call (Sum.inl prim) args =>
          execPrimCallStrict fuel' prim vars
            (reverse' (evalArgsStrict fuel' args.reverse codeOverride s))
        | .Call (Sum.inr yulFunctionName) args =>
          execCallStrict fuel' yulFunctionName vars codeOverride
            (reverse' (evalArgsStrict fuel' args.reverse codeOverride s))
        | .Var identifier =>
          match vars, s.lookup? identifier with
          | [v], .some val => .ok (s.insert v val)
          | _, _ => .error .InvalidArguments
        | .Lit literal =>
          match vars with
          | [v] => .ok (s.insert v literal)
          | _ => .error .InvalidArguments
      else
        .error .InvalidArguments
    | .Assign vars expr =>
      if strictAssignOk vars store then
        match expr with
        | .Call (Sum.inl prim) args =>
          execPrimCallStrict fuel' prim vars
            (reverse' (evalArgsStrict fuel' args.reverse codeOverride s))
        | .Call (Sum.inr yulFunctionName) args =>
          execCallStrict fuel' yulFunctionName vars codeOverride
            (reverse' (evalArgsStrict fuel' args.reverse codeOverride s))
        | .Var identifier =>
          match vars, s.lookup? identifier with
          | [v], .some val => .ok (s.insert v val)
          | _, _ => .error .InvalidArguments
        | .Lit literal =>
          match vars with
          | [v] => .ok (s.insert v literal)
          | _ => .error .InvalidArguments
      else
        .error .InvalidArguments
    | .If cond body =>
      match evalStrict fuel' cond codeOverride s with
      | .error e => .error e
      | .ok (s₁, condVal) =>
        if condVal ≠ ⟨0⟩ then execStrict fuel' (.Block body) codeOverride s₁ else .ok s₁
    | .ExprStmtCall expr =>
      match expr with
      | .Call (Sum.inl prim) args =>
        execPrimCallStrict fuel' prim []
          (reverse' (evalArgsStrict fuel' args.reverse codeOverride s))
      | .Call (Sum.inr f) args =>
        execCallStrict fuel' f [] codeOverride
          (reverse' (evalArgsStrict fuel' args.reverse codeOverride s))
      | _ => .error .InvalidExpression
    | .Switch cond cases' default' =>
      match evalStrict fuel' cond codeOverride s with
      | .error e => .error e
      | .ok (s₁, condVal) =>
        match selectSwitchCase condVal cases' with
        | .some stmts => execStrict fuel' (.Block stmts) codeOverride s₁
        | .none => execStrict fuel' (.Block default') codeOverride s₁
    | .For [] cond post body => loopStrict fuel' cond post body codeOverride s
    | .For (st :: sts) cond post body =>
      execStrict fuel' (.Block (st :: sts ++ [.For [] cond post body])) codeOverride s
    | .Continue => .ok (🔁 s)
    | .Break => .ok (💔 s)
    | .Leave => .ok (🚪 s)
termination_by 2 * fuel

def loopStrict (fuel : Nat) (cond : Expr) (post body : List Stmt)
    (codeOverride : Option YulContract) (s : State) : Except Yul.Exception State :=
  match fuel with
  | 0 => .error .OutOfFuel
  | 1 => .error .OutOfFuel
  | fuel' + 1 + 1 =>
    match evalStrict fuel' cond codeOverride (👌 s) with
    | .error e => .error e
    | .ok (s₁, x) =>
      if x = ⟨0⟩ then
        .ok (s₁ ✏️⟦s⟧?)
      else
        match execStrict fuel' (.Block body) codeOverride s₁ with
        | .error e => .error e
        | .ok s₂ =>
          match s₂ with
          | .OutOfFuel => .ok (s₂ ✏️⟦s⟧?)
          | .Checkpoint (.Break _ _) => .ok (🧟 s₂ ✏️⟦s⟧?)
          | .Checkpoint (.Leave _ _) => .ok (s₂ ✏️⟦s⟧?)
          | .Checkpoint (.Continue _ _)
          | _ =>
            match execStrict fuel' (.Block post) codeOverride (🧟 s₂) with
            | .error e => .error e
            | .ok s₃ =>
              let s₄ := s₃ ✏️⟦s⟧?
              match execStrict fuel' (.For [] cond post body) codeOverride s₄ with
              | .error e => .error e
              | .ok s₅ => .ok (s₅ ✏️⟦s⟧?)
termination_by 2 * fuel

end

def execTopLevelStrict (fuel : Nat) (stmt : Stmt) (s : State) : State :=
  match execStrict fuel stmt .none s with
  | .error .InvalidArguments => default
  | .error .NotEncodableRLP => default
  | .error .InvalidInstruction => default
  | .error .OutOfFuel => default
  | .error .StaticModeViolation => s
  | .error (.MissingContract _) => default
  | .error (.MissingContractFunction _) => default
  | .error .InvalidExpression => default
  | .error .YulEXTCODESIZENotImplemented => default
  | .error .InvalidMemoryAccess => default
  | .error (.Revert _) => s
  | .error (.YulHalt s _) => s
  | .ok s => s

theorem execStrict_block_eq (fuel : Nat) (sts : List Stmt)
    (codeOverride : Option YulContract) (s : State) :
    execStrict fuel (.Block sts) codeOverride s =
      execBlockStrict fuel sts codeOverride s := by
  cases fuel with
  | zero => rw [execStrict.eq_def, execBlockStrict.eq_def]
  | succ fuel' =>
    cases s with
    | OutOfFuel => rw [execStrict.eq_def, execBlockStrict.eq_def]
    | Checkpoint j => rw [execStrict.eq_def, execBlockStrict.eq_def]
    | Ok sh st =>
      cases sts <;> rw [execStrict.eq_def, execBlockStrict.eq_def]

-- ============================================================================
--  INVARIANT & AGREEMENT RELATIONS
-- ============================================================================

/-- Every contract stored in `σ` is well-scoped. -/
def AccountsWellScoped (σ : AccountMap .Yul) : Prop :=
  ∀ addr acc, σ.get? addr = some acc → acc.code.WellScoped

/-- An optional `codeOverride` contract is well-scoped when present. -/
def CodeOverrideWellScoped : Option YulContract → Prop
  | none => True
  | some c => c.WellScoped

/-- `s` is an `.Ok` state. -/
def IsOk : State → Prop
  | .Ok _ _ => True
  | _ => False

/-- `s` is not `.OutOfFuel`. -/
def NotOutOfFuel : State → Prop
  | .OutOfFuel => False
  | _ => True

/-- Every account in `s`'s `accountMap` holds a well-scoped contract. -/
def StateAccountsWellScoped : State → Prop
  | .Ok sh _ => AccountsWellScoped sh.accountMap
  | .Checkpoint (.Continue sh _) => AccountsWellScoped sh.accountMap
  | .Checkpoint (.Break sh _) => AccountsWellScoped sh.accountMap
  | .Checkpoint (.Leave sh _) => AccountsWellScoped sh.accountMap
  | .OutOfFuel => True

/-- The contract in `s.executionEnv.code` is well-scoped. -/
def StateCodeWellScoped : State → Prop
  | .Ok sh _ => sh.executionEnv.code.WellScoped
  | _ => True

/-- `st₁` and `st₂` agree on every variable in `sc`, and `st₂` has exact domain `sc`. -/
def VarStoreAgreesOn (sc : Scope) (st₁ st₂ : VarStore) : Prop :=
  (∀ x, x ∈ sc → st₁.get? x = st₂.get? x) ∧
  (∀ x, x ∈ st₂ ↔ x ∈ sc)

/-- `s₁` (fast interpreter) and `s₂` (strict interpreter) share constructor and `SharedState`,
agree on every variable in `sc`, and `s₂`'s varstore has exact domain `sc`. -/
def StoreAgreesOn (sc : Scope) : State → State → Prop
  | .Ok sh₁ st₁, .Ok sh₂ st₂ =>
      sh₁ = sh₂ ∧ VarStoreAgreesOn sc st₁ st₂
  | .Checkpoint (.Continue sh₁ st₁), .Checkpoint (.Continue sh₂ st₂) =>
      sh₁ = sh₂ ∧ VarStoreAgreesOn sc st₁ st₂
  | .Checkpoint (.Break sh₁ st₁), .Checkpoint (.Break sh₂ st₂) =>
      sh₁ = sh₂ ∧ VarStoreAgreesOn sc st₁ st₂
  | .Checkpoint (.Leave sh₁ st₁), .Checkpoint (.Leave sh₂ st₂) =>
      sh₁ = sh₂ ∧ VarStoreAgreesOn sc st₁ st₂
  | .OutOfFuel, .OutOfFuel => True
  | _, _ => False

/-- Two exceptions agree: identical except `.YulHalt` states may differ on dead varstore entries
while agreeing on `SharedState` (with well-scoped accounts) and halt value. -/
def ExcAgrees : Yul.Exception → Yul.Exception → Prop
  | .YulHalt (.Ok sh₁ _) v₁, .YulHalt (.Ok sh₂ _) v₂ =>
      sh₁ = sh₂ ∧ v₁ = v₂ ∧ AccountsWellScoped sh₁.accountMap
  | .YulHalt _ _, _ => False
  | _, .YulHalt _ _ => False
  | e₁, e₂ => e₁ = e₂

def ValResAgreesOn (sc : Scope) :
    Except Yul.Exception (State × List Literal) →
    Except Yul.Exception (State × List Literal) → Prop
  | .ok (s₁, vs₁), .ok (s₂, vs₂) =>
      StoreAgreesOn sc s₁ s₂ ∧ IsOk s₁ ∧ StateAccountsWellScoped s₁ ∧ vs₁ = vs₂
  | .error e₁, .error e₂ => ExcAgrees e₁ e₂
  | _, _ => False

def SingleResAgreesOn (sc : Scope) :
    Except Yul.Exception (State × Literal) →
    Except Yul.Exception (State × Literal) → Prop
  | .ok (s₁, v₁), .ok (s₂, v₂) =>
      StoreAgreesOn sc s₁ s₂ ∧ IsOk s₁ ∧ StateAccountsWellScoped s₁ ∧ v₁ = v₂
  | .error e₁, .error e₂ => ExcAgrees e₁ e₂
  | _, _ => False

def StmtResAgreesOn (sc : Scope) :
    Except Yul.Exception State → Except Yul.Exception State → Prop
  | .ok s₁, .ok s₂ =>
      StoreAgreesOn sc s₁ s₂ ∧ NotOutOfFuel s₁ ∧ StateAccountsWellScoped s₁
  | .error e₁, .error e₂ => ExcAgrees e₁ e₂
  | _, _ => False

-- ============================================================================
--  VARSTORE & STORE-AGREEMENT HELPER LEMMAS
-- ============================================================================

private def zeroFillStore (vars : List Identifier) (st : VarStore) : VarStore :=
  vars.foldr (fun v m => m.insert v ⟨0⟩) st

private def multifillStore (vars : List Identifier) (vals : List Literal)
    (st : VarStore) : VarStore :=
  (List.zip vars vals).foldr (fun (v, a) m => m.insert v a) st

private theorem zeroFill_eq_ok (vars : List Identifier)
    (sh : EvmYul.SharedState .Yul) (st : VarStore) :
    (State.Ok sh st).zeroFill vars = .Ok sh (zeroFillStore vars st) := by
  induction vars with
  | nil => rfl
  | cons v vs ih =>
    change ((State.Ok sh st).zeroFill vs).insert v ⟨0⟩ = _
    rw [ih]
    rfl

private theorem multifill_eq_ok (vars : List Identifier) (vals : List Literal)
    (sh : EvmYul.SharedState .Yul) (st : VarStore) :
    (State.Ok sh st).multifill vars vals = .Ok sh (multifillStore vars vals st) := by
  unfold State.multifill multifillStore
  dsimp only
  induction (List.zip vars vals) with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨v, a⟩
    simp only [List.foldr_cons]
    rw [ih]
    rfl

private theorem initcall_eq_ok (params rets : List Identifier) (args : List Literal)
    (sh : EvmYul.SharedState .Yul) (st : VarStore) :
    👌 ((State.Ok sh st).initcall params rets args) =
      .Ok sh (multifillStore params args (zeroFillStore rets ∅)) := by
  unfold State.initcall State.setStore
  change 👌 (((State.Ok sh (default : VarStore)).zeroFill rets).multifill params args) = _
  have hdef : (default : VarStore) = ∅ := rfl
  rw [hdef, zeroFill_eq_ok, multifill_eq_ok]
  rfl

private theorem varStore_mem_iff {st : VarStore} {x : Identifier} :
    x ∈ st ↔ ∃ v, st.get? x = some v := by
  rw [Std.TreeMap.mem_iff_isSome_getElem?, Option.isSome_iff_exists, Std.TreeMap.get?_eq_getElem?]

private theorem varStore_get?_insert_self (st : VarStore) (v : Identifier) (val : Literal) :
    (st.insert v val).get? v = some val :=
  Std.TreeMap.get?_eq_getElem?.trans Std.TreeMap.getElem?_insert_self

private theorem varStore_get?_insert_ne (st : VarStore) {v x : Identifier} {val : Literal}
    (hne : x ≠ v) :
    (st.insert v val).get? x = st.get? x := by
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
  have hc : compare v x ≠ .eq := fun heq => hne (Std.LawfulEqCmp.compare_eq_iff_eq.mp heq).symm
  simp [hc]

private theorem varStore_get?_erase_ne (st : VarStore) {v x : Identifier} (hne : x ≠ v) :
    (st.erase v).get? x = st.get? x := by
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase]
  have hc : compare v x ≠ .eq := fun heq => hne (Std.LawfulEqCmp.compare_eq_iff_eq.mp heq).symm
  simp [hc]

private theorem varStore_mem_insert (st : VarStore) (v x : Identifier) (val : Literal) :
    x ∈ st.insert v val ↔ x = v ∨ x ∈ st := by
  rw [Std.TreeMap.mem_insert, Std.LawfulEqCmp.compare_eq_iff_eq, eq_comm]

private theorem varStore_mem_erase (st : VarStore) (v x : Identifier) :
    x ∈ st.erase v ↔ x ≠ v ∧ x ∈ st := by
  simp only [Std.TreeMap.mem_erase, ne_eq, Std.LawfulEqCmp.compare_eq_iff_eq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨Ne.symm h1, h2⟩, fun ⟨h1, h2⟩ => ⟨Ne.symm h1, h2⟩⟩

theorem mem_eraseVarStore (vars : List Identifier) (store : VarStore) (x : Identifier) :
    x ∈ eraseVarStore vars store ↔ x ∉ vars ∧ x ∈ store := by
  induction vars with
  | nil => simp [eraseVarStore]
  | cons v vs ih =>
    simp only [eraseVarStore, List.foldr_cons, varStore_mem_erase, List.mem_cons, not_or] at ih ⊢
    rw [ih, ← and_assoc]

theorem lookup_eraseVarStore_of_not_mem (vars : List Identifier) (store : VarStore)
    {x : Identifier} (hx : x ∉ vars) :
    (eraseVarStore vars store).get? x = store.get? x := by
  induction vars with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.mem_cons, not_or] at hx
    simp only [eraseVarStore, List.foldr_cons]
    rw [varStore_get?_erase_ne _ hx.1]
    exact ih hx.2

theorem VarStoreAgreesOn.empty : VarStoreAgreesOn [] ∅ ∅ := by
  refine ⟨fun _ hx => False.elim (List.not_mem_nil hx), fun x => ?_⟩
  simp [Std.TreeMap.not_mem_emptyc]

theorem VarStoreAgreesOn.insert_cons {sc : Scope} {st₁ st₂ : VarStore}
    (h : VarStoreAgreesOn sc st₁ st₂) (v : Identifier) (val : Literal) :
    VarStoreAgreesOn (v :: sc) (st₁.insert v val) (st₂.insert v val) := by
  refine ⟨fun x hx => ?_, fun x => ?_⟩
  · by_cases hEq : x = v
    · subst hEq
      rw [varStore_get?_insert_self, varStore_get?_insert_self]
    · rw [varStore_get?_insert_ne st₁ hEq, varStore_get?_insert_ne st₂ hEq]
      have hx' : x ∈ sc := by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd rfl hEq
        · exact hx'
      exact h.1 x hx'
  · simp only [varStore_mem_insert, List.mem_cons, h.2]

theorem VarStoreAgreesOn.insert_mem {sc : Scope} {st₁ st₂ : VarStore}
    (h : VarStoreAgreesOn sc st₁ st₂) {v : Identifier} (hv : v ∈ sc) (val : Literal) :
    VarStoreAgreesOn sc (st₁.insert v val) (st₂.insert v val) := by
  refine ⟨fun x hx => ?_, fun x => ?_⟩
  · by_cases hEq : x = v
    · subst hEq
      rw [varStore_get?_insert_self, varStore_get?_insert_self]
    · rw [varStore_get?_insert_ne st₁ hEq, varStore_get?_insert_ne st₂ hEq]
      exact h.1 x hx
  · simp only [varStore_mem_insert, h.2]
    exact ⟨fun h' => h'.elim (fun heq => heq ▸ hv) id, Or.inr⟩

theorem VarStoreAgreesOn.zeroFill (vars : List Identifier) {sc : Scope} {st₁ st₂ : VarStore}
    (h : VarStoreAgreesOn sc st₁ st₂) :
    VarStoreAgreesOn (vars ++ sc) (zeroFillStore vars st₁) (zeroFillStore vars st₂) := by
  induction vars with
  | nil => exact h
  | cons v vs ih => exact ih.insert_cons v ⟨0⟩

theorem VarStoreAgreesOn.multifill_append (vars : List Identifier) (vals : List Literal)
    (hlen : vars.length = vals.length) {sc : Scope} {st₁ st₂ : VarStore}
    (h : VarStoreAgreesOn sc st₁ st₂) :
    VarStoreAgreesOn (vars ++ sc) (multifillStore vars vals st₁) (multifillStore vars vals st₂) := by
  induction vars generalizing vals with
  | nil =>
    cases vals with
    | nil => exact h
    | cons _ _ => simp at hlen
  | cons v vs ih =>
    cases vals with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      exact (ih as hlen).insert_cons v a

theorem VarStoreAgreesOn.multifill_mem (vars : List Identifier) (vals : List Literal)
    (hlen : vars.length = vals.length) {sc : Scope} (hmem : ∀ v ∈ vars, v ∈ sc)
    {st₁ st₂ : VarStore} (h : VarStoreAgreesOn sc st₁ st₂) :
    VarStoreAgreesOn sc (multifillStore vars vals st₁) (multifillStore vars vals st₂) := by
  induction vars generalizing vals with
  | nil =>
    cases vals with
    | nil => exact h
    | cons _ _ => simp at hlen
  | cons v vs ih =>
    cases vals with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hv : v ∈ sc := hmem v (List.Mem.head _)
      have hvs : ∀ w ∈ vs, w ∈ sc := fun w hw => hmem w (List.Mem.tail _ hw)
      exact (ih as hlen hvs).insert_mem hv a

theorem VarStoreAgreesOn.eraseVarStore {sc extra : Scope} {st₁ st₂ : VarStore}
    (h : VarStoreAgreesOn (extra ++ sc) st₁ st₂)
    (hdisj : ∀ v ∈ extra, v ∉ sc) :
    VarStoreAgreesOn sc st₁ (eraseVarStore extra st₂) := by
  refine ⟨fun x hx => ?_, fun x => ?_⟩
  · have hnot : x ∉ extra := fun hmem => hdisj x hmem hx
    rw [lookup_eraseVarStore_of_not_mem extra st₂ hnot]
    exact h.1 x (List.mem_append_right extra hx)
  · rw [mem_eraseVarStore, h.2, List.mem_append]
    constructor
    · rintro ⟨hnot, hmem | hmem⟩
      · exact absurd hmem hnot
      · exact hmem
    · intro hx
      exact ⟨fun hmem => hdisj x hmem hx, Or.inr hx⟩

theorem StoreAgreesOn.toSharedState_eq {sc : Scope} {s₁ s₂ : State}
    (h : StoreAgreesOn sc s₁ s₂) : s₁.toSharedState = s₂.toSharedState := by
  cases s₁ with
  | Ok sh₁ st₁ =>
    cases s₂ with
    | Ok sh₂ st₂ => exact h.1
    | _ => exact False.elim h
  | OutOfFuel =>
    cases s₂ with
    | OutOfFuel => rfl
    | _ => exact False.elim h
  | Checkpoint j₁ =>
    cases j₁ <;> cases s₂ with
    | Checkpoint j₂ =>
      cases j₂ <;> first | exact h.1 | exact False.elim h
    | _ => exact False.elim h

theorem StoreAgreesOn.lookup?_eq {sc : Scope} {s₁ s₂ : State}
    (h : StoreAgreesOn sc s₁ s₂) {x : Identifier} (hx : x ∈ sc) :
    s₁.lookup? x = s₂.lookup? x := by
  cases s₁ with
  | Ok sh₁ st₁ =>
    cases s₂ with
    | Ok sh₂ st₂ => exact h.2.1 x hx
    | _ => exact False.elim h
  | OutOfFuel =>
    cases s₂ with
    | OutOfFuel => rfl
    | _ => exact False.elim h
  | Checkpoint j₁ =>
    cases j₁ <;> cases s₂ with
    | Checkpoint j₂ =>
      cases j₂ <;> first | exact h.2.1 x hx | exact False.elim h
    | _ => exact False.elim h

theorem StoreAgreesOn.lookup!_eq {sc : Scope} {s₁ s₂ : State}
    (h : StoreAgreesOn sc s₁ s₂) {x : Identifier} (hx : x ∈ sc) :
    s₁.lookup! x = s₂.lookup! x := by
  unfold State.lookup!
  rw [h.lookup?_eq hx]

theorem StoreAgreesOn.eraseVars {sc extra : Scope} {s₁ s₂ : State}
    (h : StoreAgreesOn (extra ++ sc) s₁ s₂) (hdisj : ∀ v ∈ extra, v ∉ sc) :
    StoreAgreesOn sc s₁ (eraseVars extra s₂) := by
  cases s₁ with
  | Ok sh₁ st₁ =>
    cases s₂ with
    | Ok sh₂ st₂ => exact ⟨h.1, h.2.eraseVarStore hdisj⟩
    | _ => exact False.elim h
  | OutOfFuel =>
    cases s₂ with
    | OutOfFuel => trivial
    | _ => exact False.elim h
  | Checkpoint j₁ =>
    cases j₁ <;> cases s₂ with
    | Checkpoint j₂ =>
      cases j₂ <;> first | exact ⟨h.1, h.2.eraseVarStore hdisj⟩ | exact False.elim h
    | _ => exact False.elim h

private theorem storeAgreesOn_ok {sc : Scope} {sh : EvmYul.SharedState .Yul} {st₁ st₂ : VarStore}
    (h : VarStoreAgreesOn sc st₁ st₂) : StoreAgreesOn sc (.Ok sh st₁) (.Ok sh st₂) :=
  ⟨rfl, h⟩

private theorem getElem!_ok_of_lookup_some {sh : EvmYul.SharedState .Yul} {st : VarStore}
    {id : Identifier} {v : Literal} (h : st.get? id = some v) :
    (State.Ok sh st)[id]! = v := by
  have hmem : id ∈ st := varStore_mem_iff.mpr ⟨v, h⟩
  simp only [GetElem?.getElem!, decidableGetElem?, Yul.State.store, hmem, ↓reduceDIte]
  show (st.get? id).getD ⟨0⟩ = v
  rw [h]
  rfl

private theorem selectSwitchCase_mem {v : Literal} {cases' : List (Literal × List Stmt)}
    {branch : List Stmt} (h : selectSwitchCase v cases' = some branch) :
    (v, branch) ∈ cases' := by
  induction cases' with
  | nil => simp [selectSwitchCase] at h
  | cons hd rest ih =>
    rcases hd with ⟨val, stmts⟩
    simp only [selectSwitchCase] at h
    split at h
    · rename_i hEq
      cases hEq
      cases h
      exact List.Mem.head _
    · exact List.Mem.tail _ (ih h)

private theorem excAgrees_elim {e₁ e₂ : Yul.Exception} (h : ExcAgrees e₁ e₂) :
    (∃ sh st₁ st₂ v, e₁ = .YulHalt (.Ok sh st₁) v ∧ e₂ = .YulHalt (.Ok sh st₂) v ∧
      AccountsWellScoped sh.accountMap) ∨
    (e₁ = e₂ ∧ ∀ s v, e₁ ≠ .YulHalt s v) := by
  cases e₁ with
  | YulHalt s₁ v₁ =>
    cases e₂ with
    | YulHalt s₂ v₂ =>
      cases s₁ with
      | Ok sh₁ st₁ =>
        cases s₂ with
        | Ok sh₂ st₂ =>
          obtain ⟨rfl, rfl, hσ⟩ := h
          exact Or.inl ⟨sh₁, st₁, st₂, v₁, rfl, rfl, hσ⟩
        | OutOfFuel => exact False.elim h
        | Checkpoint _ => exact False.elim h
      | OutOfFuel => exact False.elim h
      | Checkpoint _ => exact False.elim h
    | _ => cases s₁ <;> exact False.elim h
  | _ =>
    cases e₂ with
    | YulHalt _ _ => exact False.elim h
    | _ => exact Or.inr ⟨h, fun _ _ hc => nomatch hc⟩

-- ============================================================================
--  ACCOUNT-MAP & PRIMITIVE-STEP INVARIANCE LEMMAS
-- ============================================================================

private theorem accountMap_insert_get?_of_ne (σ : AccountMap .Yul)
    {a b : AccountAddress} (acc : Account .Yul) (h : a ≠ b) :
    (σ.insert a acc).get? b = σ.get? b := by
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_insert, ite_eq_right]
  simpa using h

private theorem accountMap_insert_wellScoped {σ : AccountMap .Yul}
    (hσ : AccountsWellScoped σ) (addr : AccountAddress) (acc : Account .Yul)
    (hacc : acc.code.WellScoped) :
    AccountsWellScoped (σ.insert addr acc) := by
  intro a a' hget
  by_cases hEq : addr = a
  · subst hEq
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self] at hget
    cases hget
    exact hacc
  · rw [accountMap_insert_get?_of_ne σ acc hEq] at hget
    exact hσ a a' hget

private theorem increaseBalance_wellScoped {σ : AccountMap .Yul}
    (hσ : AccountsWellScoped σ) (addr : AccountAddress) (amount : UInt256) :
    AccountsWellScoped (σ.increaseBalance .Yul addr amount) := by
  unfold AccountMap.increaseBalance
  cases hget : σ.get? addr with
  | none =>
    exact accountMap_insert_wellScoped hσ addr _ default_yulContract_wellScoped
  | some acc =>
    exact accountMap_insert_wellScoped hσ addr _ (hσ addr acc hget)

private theorem decreaseBalance_wellScoped {σ σ' : AccountMap .Yul}
    (hσ : AccountsWellScoped σ) (addr : AccountAddress) (amount : UInt256)
    (hdec : σ.decreaseBalance .Yul addr amount = some σ') :
    AccountsWellScoped σ' := by
  unfold AccountMap.decreaseBalance at hdec
  cases hget : σ.get? addr with
  | none => rw [hget] at hdec; cases hdec
  | some acc =>
    simp only [hget] at hdec
    split at hdec
    · cases hdec
    · cases hdec
      exact accountMap_insert_wellScoped hσ addr _ (hσ addr acc hget)

private theorem transferBalance_wellScoped {σ σ' : AccountMap .Yul}
    (hσ : AccountsWellScoped σ) (from_addr to_addr : AccountAddress) (amount : UInt256)
    (ht : σ.transferBalance .Yul from_addr to_addr amount = some σ') :
    AccountsWellScoped σ' := by
  unfold AccountMap.transferBalance at ht
  split at ht
  · cases ht; exact hσ
  · cases hdec : σ.decreaseBalance .Yul from_addr amount with
    | none => simp [hdec] at ht
    | some σ₁ =>
      simp only [hdec] at ht
      cases ht
      exact increaseBalance_wellScoped (decreaseBalance_wellScoped hσ from_addr amount hdec)
        to_addr amount

private theorem updateStorage_code {acc : Account .Yul} (k v : UInt256) :
    (acc.updateStorage k v).code = acc.code := by
  unfold Account.updateStorage
  split <;> rfl

private theorem updateTransientStorage_code {acc : Account .Yul} (k v : UInt256) :
    (acc.updateTransientStorage k v).code = acc.code := by
  unfold Account.updateTransientStorage
  split <;> rfl

private theorem sstore_wellScoped {sh : EvmYul.SharedState .Yul}
    (hσ : AccountsWellScoped sh.accountMap) (k v : UInt256) :
    AccountsWellScoped (sh.toState.sstore k v).accountMap := by
  unfold EvmYul.State.sstore EvmYul.State.lookupAccount
    EvmYul.State.setAccount EvmYul.State.addAccessedStorageKey
  dsimp only
  rcases sh.accountMap.get! sh.executionEnv.codeOwner with ⟨⟨_, _, _, _⟩, _⟩
  dsimp only
  cases hget : sh.accountMap.get? sh.executionEnv.codeOwner with
  | none => exact hσ
  | some acc =>
    exact accountMap_insert_wellScoped hσ _ _
      (by rw [updateStorage_code]; exact hσ _ _ hget)

private theorem tstore_wellScoped {sh : EvmYul.SharedState .Yul}
    (hσ : AccountsWellScoped sh.accountMap) (k v : UInt256) :
    AccountsWellScoped (sh.toState.tstore k v).accountMap := by
  unfold EvmYul.State.tstore EvmYul.State.lookupAccount EvmYul.State.updateAccount
  dsimp only
  cases hget : sh.accountMap.get? sh.executionEnv.codeOwner with
  | none => exact hσ
  | some acc =>
    exact accountMap_insert_wellScoped hσ _ _
      (by rw [updateTransientStorage_code]; exact hσ _ _ hget)

private theorem selfDestruct_wellScoped {sh : EvmYul.SharedState .Yul}
    (hσ : AccountsWellScoped sh.accountMap) (r : AccountAddress) :
    AccountsWellScoped (sh.toState.selfDestruct r).accountMap := by
  unfold EvmYul.State.selfDestruct EvmYul.State.lookupAccount
  dsimp only
  cases hI : sh.accountMap.get? sh.executionEnv.codeOwner with
  | none => exact hσ
  | some σ_Iₐ =>
    dsimp only
    have hI_ws : σ_Iₐ.code.WellScoped := hσ _ _ hI
    by_cases hne : r ≠ sh.executionEnv.codeOwner
    · rw [ite_eq_left hne]
      cases hr : sh.accountMap.get? r with
      | none =>
        dsimp only
        by_cases hzero : (σ_Iₐ.balance == ⟨0⟩) = true
        · rw [ite_eq_left hzero]; exact hσ
        · rw [ite_eq_right hzero]
          exact accountMap_insert_wellScoped
            (accountMap_insert_wellScoped hσ r _ default_yulContract_wellScoped)
            _ _ hI_ws
      | some σ_r =>
        dsimp only
        exact accountMap_insert_wellScoped
          (accountMap_insert_wellScoped hσ r { σ_r with balance := σ_r.balance + σ_Iₐ.balance }
            (hσ r σ_r hr))
          sh.executionEnv.codeOwner { σ_Iₐ with balance := ⟨0⟩ } hI_ws
    · rw [ite_eq_right hne]
      by_cases hcr : sh.createdAccounts.contains sh.executionEnv.codeOwner = true
      · rw [ite_eq_left hcr]
        exact accountMap_insert_wellScoped hσ _ _ hI_ws
      · rw [ite_eq_right hcr]
        exact hσ

private def StepRel (st₁ st₂ : VarStore) :
    Except Yul.Exception (State × Option Literal) →
    Except Yul.Exception (State × Option Literal) → Prop
  | .ok (.Ok sh₁ m₁, lit₁), .ok (.Ok sh₂ m₂, lit₂) =>
      sh₁ = sh₂ ∧ m₁ = st₁ ∧ m₂ = st₂ ∧ lit₁ = lit₂ ∧ AccountsWellScoped sh₁.accountMap
  | .error e₁, .error e₂ => ExcAgrees e₁ e₂
  | _, _ => False

private theorem stepRel_ok {st₁ st₂ : VarStore} {sh : EvmYul.SharedState .Yul}
    {lit : Option Literal} (hσ : AccountsWellScoped sh.accountMap) :
    StepRel st₁ st₂ (.ok (.Ok sh st₁, lit)) (.ok (.Ok sh st₂, lit)) :=
  ⟨rfl, rfl, rfl, rfl, hσ⟩

private theorem stepRel_yulHalt {st₁ st₂ : VarStore} {sh : EvmYul.SharedState .Yul}
    (hσ : AccountsWellScoped sh.accountMap) (v : UInt256) :
    StepRel st₁ st₂ (.error (.YulHalt (.Ok sh st₁) v)) (.error (.YulHalt (.Ok sh st₂) v)) :=
  ⟨rfl, rfl, hσ⟩

private theorem stepRel_err_invalidArgs {st₁ st₂ : VarStore} :
    StepRel st₁ st₂ (.error .InvalidArguments) (.error .InvalidArguments) := rfl

private theorem stepRel_err_invalidInstr {st₁ st₂ : VarStore} :
    StepRel st₁ st₂ (.error .InvalidInstruction) (.error .InvalidInstruction) := rfl

private theorem stepRel_err_invalidMem {st₁ st₂ : VarStore} :
    StepRel st₁ st₂ (.error .InvalidMemoryAccess) (.error .InvalidMemoryAccess) := rfl

private theorem stepRel_err_extCodeSize {st₁ st₂ : VarStore} :
    StepRel st₁ st₂ (.error .YulEXTCODESIZENotImplemented)
      (.error .YulEXTCODESIZENotImplemented) := rfl

private theorem stepRel_err_revert {st₁ st₂ : VarStore} (d : ByteArray) :
    StepRel st₁ st₂ (.error (.Revert d)) (.error (.Revert d)) := rfl

private theorem execUnOp_stepRel (f : Primop.Unary) {sh : EvmYul.SharedState .Yul}
    (hσ : AccountsWellScoped sh.accountMap) (st₁ st₂ : VarStore) (args : List Literal) :
    StepRel st₁ st₂ (execUnOp f (.Ok sh st₁) args) (execUnOp f (.Ok sh st₂) args) := by
  rcases args with _ | ⟨a, _ | _⟩
  · exact stepRel_err_invalidArgs
  · exact stepRel_ok hσ
  · exact stepRel_err_invalidArgs

private theorem execBinOp_stepRel (f : Primop.Binary) {sh : EvmYul.SharedState .Yul}
    (hσ : AccountsWellScoped sh.accountMap) (st₁ st₂ : VarStore) (args : List Literal) :
    StepRel st₁ st₂ (execBinOp f (.Ok sh st₁) args) (execBinOp f (.Ok sh st₂) args) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · exact stepRel_err_invalidArgs
  · exact stepRel_err_invalidArgs
  · exact stepRel_ok hσ
  · exact stepRel_err_invalidArgs

private theorem execTriOp_stepRel (f : Primop.Ternary) {sh : EvmYul.SharedState .Yul}
    (hσ : AccountsWellScoped sh.accountMap) (st₁ st₂ : VarStore) (args : List Literal) :
    StepRel st₁ st₂ (execTriOp f (.Ok sh st₁) args) (execTriOp f (.Ok sh st₂) args) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · exact stepRel_err_invalidArgs
  · exact stepRel_err_invalidArgs
  · exact stepRel_err_invalidArgs
  · exact stepRel_ok hσ
  · exact stepRel_err_invalidArgs

private theorem executionEnvOp_stepRel (op : ExecutionEnv .Yul → UInt256)
    {sh : EvmYul.SharedState .Yul} (hσ : AccountsWellScoped sh.accountMap)
    (st₁ st₂ : VarStore) (args : List Literal) :
    StepRel st₁ st₂ (executionEnvOp op (.Ok sh st₁) args)
      (executionEnvOp op (.Ok sh st₂) args) := by
  rcases args with _ | _
  · exact stepRel_ok hσ
  · exact stepRel_err_invalidArgs

private theorem unaryExecutionEnvOp_stepRel (op : ExecutionEnv .Yul → UInt256 → UInt256)
    {sh : EvmYul.SharedState .Yul} (hσ : AccountsWellScoped sh.accountMap)
    (st₁ st₂ : VarStore) (args : List Literal) :
    StepRel st₁ st₂ (unaryExecutionEnvOp op (.Ok sh st₁) args)
      (unaryExecutionEnvOp op (.Ok sh st₂) args) := by
  rcases args with _ | ⟨a, _ | _⟩
  · exact stepRel_err_invalidArgs
  · exact stepRel_ok hσ
  · exact stepRel_err_invalidArgs

private theorem machineStateOp_stepRel (op : MachineState → UInt256)
    {sh : EvmYul.SharedState .Yul} (hσ : AccountsWellScoped sh.accountMap)
    (st₁ st₂ : VarStore) (args : List Literal) :
    StepRel st₁ st₂ (machineStateOp op (.Ok sh st₁) args)
      (machineStateOp op (.Ok sh st₂) args) :=
  stepRel_ok hσ

private theorem binaryMachineStateOp_stepRel
    (op : MachineState → UInt256 → UInt256 → MachineState)
    {sh : EvmYul.SharedState .Yul} (hσ : AccountsWellScoped sh.accountMap)
    (st₁ st₂ : VarStore) (args : List Literal) :
    StepRel st₁ st₂ (binaryMachineStateOp op (.Ok sh st₁) args)
      (binaryMachineStateOp op (.Ok sh st₂) args) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · exact stepRel_err_invalidArgs
  · exact stepRel_err_invalidArgs
  · exact stepRel_ok hσ
  · exact stepRel_err_invalidArgs

private theorem binaryMachineStateOp'_stepRel
    (op : MachineState → UInt256 → UInt256 → UInt256 × MachineState)
    {sh : EvmYul.SharedState .Yul} (hσ : AccountsWellScoped sh.accountMap)
    (st₁ st₂ : VarStore) (args : List Literal) :
    StepRel st₁ st₂ (binaryMachineStateOp' op (.Ok sh st₁) args)
      (binaryMachineStateOp' op (.Ok sh st₂) args) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · exact stepRel_err_invalidArgs
  · exact stepRel_err_invalidArgs
  · unfold binaryMachineStateOp'
    dsimp only [State.toMachineState, State.setMachineState]
    cases op sh.toMachineState a b
    exact stepRel_ok hσ
  · exact stepRel_err_invalidArgs

private theorem ternaryMachineStateOp_stepRel
    (op : MachineState → UInt256 → UInt256 → UInt256 → MachineState)
    {sh : EvmYul.SharedState .Yul} (hσ : AccountsWellScoped sh.accountMap)
    (st₁ st₂ : VarStore) (args : List Literal) :
    StepRel st₁ st₂ (ternaryMachineStateOp op (.Ok sh st₁) args)
      (ternaryMachineStateOp op (.Ok sh st₂) args) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · exact stepRel_err_invalidArgs
  · exact stepRel_err_invalidArgs
  · exact stepRel_err_invalidArgs
  · exact stepRel_ok hσ
  · exact stepRel_err_invalidArgs

private theorem stateOp_stepRel (op : EvmYul.State .Yul → UInt256)
    {sh : EvmYul.SharedState .Yul} (hσ : AccountsWellScoped sh.accountMap)
    (st₁ st₂ : VarStore) (args : List Literal) :
    StepRel st₁ st₂ (stateOp op (.Ok sh st₁) args) (stateOp op (.Ok sh st₂) args) :=
  stepRel_ok hσ

private theorem unaryStateOp_stepRel
    (op : EvmYul.State .Yul → UInt256 → EvmYul.State .Yul × UInt256)
    {sh : EvmYul.SharedState .Yul}
    (hPres : ∀ a, AccountsWellScoped (op sh.toState a).1.accountMap)
    (st₁ st₂ : VarStore) (args : List Literal) :
    StepRel st₁ st₂ (unaryStateOp op (.Ok sh st₁) args)
      (unaryStateOp op (.Ok sh st₂) args) := by
  rcases args with _ | ⟨a, _ | _⟩
  · exact stepRel_err_invalidArgs
  · unfold unaryStateOp
    dsimp only [State.toState, State.toSharedState, State.setSharedState]
    have hPa := hPres a
    cases hop : op sh.toState a with
    | mk s' b =>
      rw [hop] at hPa
      exact stepRel_ok hPa
  · exact stepRel_err_invalidArgs

private theorem binaryStateOp_stepRel
    (op : EvmYul.State .Yul → UInt256 → UInt256 → EvmYul.State .Yul)
    {sh : EvmYul.SharedState .Yul}
    (hPres : ∀ a b, AccountsWellScoped (op sh.toState a b).accountMap)
    (st₁ st₂ : VarStore) (args : List Literal) :
    StepRel st₁ st₂ (binaryStateOp op (.Ok sh st₁) args)
      (binaryStateOp op (.Ok sh st₂) args) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · exact stepRel_err_invalidArgs
  · exact stepRel_err_invalidArgs
  · exact stepRel_ok (hPres a b)
  · exact stepRel_err_invalidArgs

private theorem ternaryCopyOp_stepRel
    (op : SharedState .Yul → UInt256 → UInt256 → UInt256 → SharedState .Yul)
    {sh : EvmYul.SharedState .Yul}
    (hPres : ∀ a b c, AccountsWellScoped (op sh a b c).accountMap)
    (st₁ st₂ : VarStore) (args : List Literal) :
    StepRel st₁ st₂ (ternaryCopyOp op (.Ok sh st₁) args)
      (ternaryCopyOp op (.Ok sh st₂) args) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · exact stepRel_err_invalidArgs
  · exact stepRel_err_invalidArgs
  · exact stepRel_err_invalidArgs
  · exact stepRel_ok (hPres a b c)
  · exact stepRel_err_invalidArgs

private theorem log0Op_stepRel {sh : EvmYul.SharedState .Yul}
    (hσ : AccountsWellScoped sh.accountMap) (st₁ st₂ : VarStore) (args : List Literal) :
    StepRel st₁ st₂ (log0Op (.Ok sh st₁) args) (log0Op (.Ok sh st₂) args) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · exact stepRel_err_invalidArgs
  · exact stepRel_err_invalidArgs
  · exact stepRel_ok hσ
  · exact stepRel_err_invalidArgs

private theorem log1Op_stepRel {sh : EvmYul.SharedState .Yul}
    (hσ : AccountsWellScoped sh.accountMap) (st₁ st₂ : VarStore) (args : List Literal) :
    StepRel st₁ st₂ (log1Op (.Ok sh st₁) args) (log1Op (.Ok sh st₂) args) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> exact stepRel_ok hσ

private theorem log2Op_stepRel {sh : EvmYul.SharedState .Yul}
    (hσ : AccountsWellScoped sh.accountMap) (st₁ st₂ : VarStore) (args : List Literal) :
    StepRel st₁ st₂ (log2Op (.Ok sh st₁) args) (log2Op (.Ok sh st₂) args) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> exact stepRel_ok hσ

private theorem log3Op_stepRel {sh : EvmYul.SharedState .Yul}
    (hσ : AccountsWellScoped sh.accountMap) (st₁ st₂ : VarStore) (args : List Literal) :
    StepRel st₁ st₂ (log3Op (.Ok sh st₁) args) (log3Op (.Ok sh st₂) args) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩⟩ <;> exact stepRel_ok hσ

private theorem log4Op_stepRel {sh : EvmYul.SharedState .Yul}
    (hσ : AccountsWellScoped sh.accountMap) (st₁ st₂ : VarStore) (args : List Literal) :
    StepRel st₁ st₂ (log4Op (.Ok sh st₁) args) (log4Op (.Ok sh st₂) args) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | _⟩⟩⟩⟩⟩⟩ <;> exact stepRel_ok hσ

/-- Every Yul primitive `step` is independent of `varstore` and preserves `AccountsWellScoped`. -/
private theorem step_store_indep (prim : Operation .Yul) {sh : EvmYul.SharedState .Yul}
    (hσ : AccountsWellScoped sh.accountMap) (st₁ st₂ : VarStore) (args : List Literal) :
    StepRel st₁ st₂ (step prim .none (.Ok sh st₁) args) (step prim .none (.Ok sh st₂) args) := by
  cases prim with
  | StopArith op =>
    cases op with
    | STOP =>
      rcases args with _ | _
      · exact stepRel_yulHalt
          (sh := { sh with toMachineState := (sh.toMachineState.setReturnData .empty).setHReturn .empty })
          hσ ⟨0⟩
      · exact stepRel_err_invalidArgs
    | ADD | MUL | SUB | DIV | SDIV | MOD | SMOD | EXP | SIGNEXTEND =>
      exact execBinOp_stepRel _ hσ st₁ st₂ args
    | ADDMOD | MULMOD =>
      exact execTriOp_stepRel _ hσ st₁ st₂ args
  | CompBit op =>
    cases op with
    | ISZERO | NOT | CLZ => exact execUnOp_stepRel _ hσ st₁ st₂ args
    | LT | GT | SLT | SGT | EQ | AND | OR | XOR | BYTE | SHL | SHR | SAR =>
      exact execBinOp_stepRel _ hσ st₁ st₂ args
  | Keccak op =>
    cases op with
    | KECCAK256 => exact binaryMachineStateOp'_stepRel MachineState.keccak256 hσ st₁ st₂ args
  | Env op =>
    cases op with
    | ADDRESS | ORIGIN | CALLER | CALLVALUE | CALLDATASIZE | GASPRICE =>
      exact executionEnvOp_stepRel _ hσ st₁ st₂ args
    | BALANCE =>
      exact unaryStateOp_stepRel EvmYul.State.balance (fun _ => hσ) st₁ st₂ args
    | CALLDATALOAD =>
      exact unaryStateOp_stepRel (fun s v => (s, EvmYul.State.calldataload s v))
        (fun _ => hσ) st₁ st₂ args
    | CALLDATACOPY =>
      exact ternaryCopyOp_stepRel SharedState.calldatacopy (fun _ _ _ => hσ) st₁ st₂ args
    | RETURNDATASIZE =>
      exact machineStateOp_stepRel _ hσ st₁ st₂ args
    | RETURNDATACOPY =>
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
      · exact stepRel_err_invalidArgs
      · exact stepRel_err_invalidArgs
      · exact stepRel_err_invalidArgs
      · dsimp only [step]
        split <;> split
        · exact stepRel_err_invalidMem
        · rename_i h₁ h₂; exact absurd h₁ h₂
        · rename_i h₁ h₂; exact absurd h₂ h₁
        · dsimp only [State.toSharedState, State.setMachineState]
          exact stepRel_ok hσ
      · exact stepRel_err_invalidArgs
    | EXTCODESIZE => exact stepRel_err_extCodeSize
    | CODESIZE | CODECOPY | EXTCODECOPY | EXTCODEHASH => exact stepRel_err_invalidInstr
  | Block op =>
    cases op with
    | BLOCKHASH =>
      exact unaryStateOp_stepRel (fun s v => (s, EvmYul.State.blockHash s v))
        (fun _ => hσ) st₁ st₂ args
    | COINBASE | TIMESTAMP | NUMBER | GASLIMIT | CHAINID | SELFBALANCE =>
      exact stateOp_stepRel _ hσ st₁ st₂ args
    | PREVRANDAO | BASEFEE | BLOBBASEFEE =>
      exact executionEnvOp_stepRel _ hσ st₁ st₂ args
    | BLOBHASH =>
      exact unaryExecutionEnvOp_stepRel _ hσ st₁ st₂ args
  | StackMemFlow op =>
    cases op with
    | POP => exact stepRel_ok hσ
    | MLOAD =>
      rcases args with _ | ⟨a, _ | _⟩
      · exact stepRel_err_invalidArgs
      · dsimp only [step, State.toSharedState, State.setMachineState]
        cases sh.toMachineState.mload a
        exact stepRel_ok hσ
      · exact stepRel_err_invalidArgs
    | MSTORE | MSTORE8 => exact binaryMachineStateOp_stepRel _ hσ st₁ st₂ args
    | SLOAD => exact unaryStateOp_stepRel EvmYul.State.sload (fun _ => hσ) st₁ st₂ args
    | TLOAD => exact unaryStateOp_stepRel EvmYul.State.tload (fun _ => hσ) st₁ st₂ args
    | SSTORE => exact binaryStateOp_stepRel EvmYul.State.sstore (sstore_wellScoped hσ) st₁ st₂ args
    | TSTORE => exact binaryStateOp_stepRel EvmYul.State.tstore (tstore_wellScoped hσ) st₁ st₂ args
    | MSIZE | GAS => exact machineStateOp_stepRel _ hσ st₁ st₂ args
    | MCOPY => exact ternaryMachineStateOp_stepRel _ hσ st₁ st₂ args
  | Log op =>
    cases op with
    | LOG0 => exact log0Op_stepRel hσ st₁ st₂ args
    | LOG1 => exact log1Op_stepRel hσ st₁ st₂ args
    | LOG2 => exact log2Op_stepRel hσ st₁ st₂ args
    | LOG3 => exact log3Op_stepRel hσ st₁ st₂ args
    | LOG4 => exact log4Op_stepRel hσ st₁ st₂ args
  | System op =>
    cases op with
    | CREATE | CALL | CALLCODE | DELEGATECALL | CREATE2 | STATICCALL =>
      exact stepRel_err_invalidInstr
    | INVALID =>
      rcases args with _ | _
      · exact stepRel_err_invalidInstr
      · exact stepRel_err_invalidArgs
    | RETURN =>
      rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · exact stepRel_err_invalidArgs
      · exact stepRel_err_invalidArgs
      · exact stepRel_yulHalt
          (sh := { sh with toMachineState := sh.toMachineState.evmReturn a b })
          hσ ⟨1⟩
      · exact stepRel_err_invalidArgs
    | REVERT =>
      rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · exact stepRel_err_invalidArgs
      · exact stepRel_err_invalidArgs
      · exact stepRel_err_revert _
      · exact stepRel_err_invalidArgs
    | SELFDESTRUCT =>
      rcases args with _ | ⟨a, _ | _⟩
      · exact stepRel_err_invalidArgs
      · exact stepRel_yulHalt (selfDestruct_wellScoped hσ (AccountAddress.ofUInt256 a)) ⟨0⟩
      · exact stepRel_err_invalidArgs

-- ============================================================================
--  MESSAGE-CALL PREPARATION & OUTCOME LEMMAS
-- ============================================================================

private def PreparedRel (sc : Scope) : PreparedCall → PreparedCall → Prop
  | .early r₁, .early r₂ => ValResAgreesOn sc r₁ r₂
  | .dispatch (.Ok pSh₁ pSt₁) o₁ s₁ c₁ (.Ok cSh₁ cSt₁),
    .dispatch (.Ok pSh₂ pSt₂) o₂ s₂ c₂ (.Ok cSh₂ cSt₂) =>
      pSh₁ = pSh₂ ∧ VarStoreAgreesOn sc pSt₁ pSt₂ ∧
      o₁ = o₂ ∧ s₁ = s₂ ∧ c₁ = c₂ ∧
      cSh₁ = cSh₂ ∧ cSt₁ = ∅ ∧ cSt₂ = ∅ ∧
      AccountsWellScoped pSh₁.accountMap ∧
      AccountsWellScoped cSh₁.accountMap ∧
      CodeOverrideWellScoped c₁ ∧
      cSh₁.executionEnv.code.WellScoped
  | _, _ => False

private theorem computeCallAccountMap_wellScoped (mode : YulCallMode)
    {parentShared : SharedState .Yul} (hσ : AccountsWellScoped parentShared.accountMap)
    (callParams : YulCallParams) {am : AccountMap .Yul}
    (ham : computeCallAccountMap mode parentShared callParams = some am) :
    AccountsWellScoped am := by
  unfold computeCallAccountMap at ham
  cases mode with
  | Call => exact transferBalance_wellScoped hσ _ _ _ ham
  | CallCode =>
    dsimp only at ham
    split at ham
    · cases ham
    · cases ham; exact hσ
  | DelegateCall => cases ham; exact hσ
  | StaticCall => cases ham; exact hσ

private theorem prepareMessageCall_rel (mode : YulCallMode)
    {sc : Scope} {sh : EvmYul.SharedState .Yul} {st₁ st₂ : VarStore}
    (hAg : VarStoreAgreesOn sc st₁ st₂) (hσ : AccountsWellScoped sh.accountMap)
    (args : List Literal) :
    PreparedRel sc (prepareMessageCall mode sh st₁ args) (prepareMessageCall mode sh st₂ args) := by
  unfold prepareMessageCall
  cases hparse : parseCallArgs mode args with
  | none => rfl
  | some callParams =>
    dsimp only
    by_cases hStat : mode = .Call ∧ ¬sh.executionEnv.perm ∧ callParams.value ≠ ⟨0⟩
    · rw [ite_eq_left hStat, ite_eq_left hStat]
      rfl
    · rw [ite_eq_right hStat, ite_eq_right hStat]
      let parentShared : SharedState .Yul :=
        { sh with
          toMachineState := expandCallMemory sh.toMachineState
            callParams.inOffset callParams.inSize callParams.outOffset callParams.outSize
          substate := sh.substate.addAccessedAccount callParams.target }
      have hσp : AccountsWellScoped parentShared.accountMap := hσ
      cases hAcc : computeCallAccountMap mode parentShared callParams with
      | none =>
        exact ⟨⟨rfl, hAg⟩, trivial, hσp, rfl⟩
      | some accountMap₁ =>
        have hσ₁ : AccountsWellScoped accountMap₁ :=
          computeCallAccountMap_wellScoped mode hσp callParams hAcc
        have hσCond : AccountsWellScoped
            (if mode = .Call then accountMap₁ else sh.accountMap) := by
          by_cases hM : mode = .Call
          · rw [ite_eq_left hM]; exact hσ₁
          · rw [ite_eq_right hM]; exact hσ
        dsimp only
        by_cases hDep : sh.executionEnv.depth ≥ 1024
        · rw [ite_eq_left hDep, ite_eq_left hDep]
          exact ⟨⟨rfl, hAg⟩, trivial, hσp, rfl⟩
        · rw [ite_eq_right hDep, ite_eq_right hDep]
          cases hPre : PrecompiledContract.ofAddress? callParams.target with
          | some p =>
            cases p with
            | identity =>
              exact ⟨⟨rfl, hAg⟩, trivial, hσCond, rfl⟩
            | expmod =>
              dsimp only
              cases PurePrecompiles.runYulExpMod
                  ((expandCallMemory sh.toMachineState callParams.inOffset callParams.inSize
                      callParams.outOffset callParams.outSize).memory.readWithPadding
                    callParams.inOffset.toNat callParams.inSize.toNat) with
              | some out => exact ⟨⟨rfl, hAg⟩, trivial, hσCond, rfl⟩
              | none => exact ⟨⟨rfl, hAg⟩, trivial, hσp, rfl⟩
            | ecrec | sha256 | rip160 | bnAdd | bnMul | snarkv | blake2F | pointEval =>
              rfl
          | none =>
            dsimp only
            cases hTgt : sh.accountMap.get? callParams.target with
            | none =>
              have hσOpt : AccountsWellScoped
                  ((if mode = .Call then some accountMap₁ else none).getD sh.accountMap) := by
                by_cases hM : mode = .Call
                · rw [ite_eq_left hM]; exact hσ₁
                · rw [ite_eq_right hM]; exact hσ
              exact ⟨⟨rfl, hAg⟩, trivial, hσOpt, rfl⟩
            | some yulContract =>
              have hYul : yulContract.code.WellScoped := hσ _ _ hTgt
              refine ⟨rfl, hAg, rfl, rfl, rfl, rfl, rfl, rfl, hσp, hσ₁, ?_, hYul⟩
              cases mode <;> trivial

private theorem finishChildCallOutcome_rel {sc : Scope}
    {pSh : EvmYul.SharedState .Yul} {pSt₁ pSt₂ vSt₁ vSt₂ : VarStore}
    (hpAg : VarStoreAgreesOn sc pSt₁ pSt₂) (hvAg : VarStoreAgreesOn sc vSt₁ vSt₂)
    (hσp : AccountsWellScoped pSh.accountMap)
    (outOff outSz : UInt256)
    {res₁ res₂ : Except Yul.Exception (State × List Literal)}
    (hRes : ValResAgreesOn [] res₁ res₂) :
    ValResAgreesOn sc
      (finishChildCallOutcome (.Ok pSh pSt₁) vSt₁ outOff outSz res₁)
      (finishChildCallOutcome (.Ok pSh pSt₂) vSt₂ outOff outSz res₂) := by
  cases res₁ with
  | ok r₁ =>
    cases res₂ with
    | ok r₂ =>
      rcases r₁ with ⟨s₁, vs₁⟩
      rcases r₂ with ⟨s₂, vs₂⟩
      obtain ⟨hsAg, hsOk, hsAcc, _⟩ := hRes
      cases s₁ with
      | Ok sh₁ st₁ =>
        cases s₂ with
        | Ok sh₂ st₂ =>
          obtain ⟨rfl, _⟩ := hsAg
          exact ⟨⟨rfl, hvAg⟩, trivial, hsAcc, rfl⟩
        | _ => exact False.elim hsAg
      | OutOfFuel => exact False.elim hsOk
      | Checkpoint _ => exact False.elim hsOk
    | error _ => exact False.elim hRes
  | error e₁ =>
    cases res₂ with
    | ok _ => exact False.elim hRes
    | error e₂ =>
      rcases excAgrees_elim hRes with ⟨sh, st₁, st₂, v, rfl, rfl, hσ⟩ | ⟨rfl, hne⟩
      · exact ⟨⟨rfl, hvAg⟩, trivial, hσ, rfl⟩
      · cases e₁ with
        | YulHalt s v => exact False.elim (hne s v rfl)
        | Revert d => exact ⟨⟨rfl, hpAg⟩, trivial, hσp, rfl⟩
        | StaticModeViolation => exact ⟨⟨rfl, hpAg⟩, trivial, hσp, rfl⟩
        | InvalidInstruction => exact ⟨⟨rfl, hpAg⟩, trivial, hσp, rfl⟩
        | InvalidMemoryAccess => exact ⟨⟨rfl, hpAg⟩, trivial, hσp, rfl⟩
        | InvalidArguments => rfl
        | NotEncodableRLP => rfl
        | OutOfFuel => rfl
        | MissingContract _ => rfl
        | MissingContractFunction _ => rfl
        | InvalidExpression => rfl
        | YulEXTCODESIZENotImplemented => rfl

-- ============================================================================
--  COMBINATOR PRESERVATION LEMMAS
-- ============================================================================

private theorem head'_rel {sc : Scope} {r₁ r₂ : Except Yul.Exception (State × List Literal)}
    (h : ValResAgreesOn sc r₁ r₂) : SingleResAgreesOn sc (head' r₁) (head' r₂) := by
  cases r₁ with
  | ok p₁ =>
    cases r₂ with
    | ok p₂ =>
      rcases p₁ with ⟨s₁, vs₁⟩
      rcases p₂ with ⟨s₂, vs₂⟩
      obtain ⟨hAg, hOk, hAcc, rfl⟩ := h
      exact ⟨hAg, hOk, hAcc, rfl⟩
    | error _ => exact False.elim h
  | error _ =>
    cases r₂ with
    | ok _ => exact False.elim h
    | error _ => exact h

private theorem cons'_rel {sc : Scope} (v : Literal)
    {r₁ r₂ : Except Yul.Exception (State × List Literal)}
    (h : ValResAgreesOn sc r₁ r₂) : ValResAgreesOn sc (cons' v r₁) (cons' v r₂) := by
  cases r₁ with
  | ok p₁ =>
    cases r₂ with
    | ok p₂ =>
      rcases p₁ with ⟨s₁, vs₁⟩
      rcases p₂ with ⟨s₂, vs₂⟩
      obtain ⟨hAg, hOk, hAcc, rfl⟩ := h
      exact ⟨hAg, hOk, hAcc, rfl⟩
    | error _ => exact False.elim h
  | error _ =>
    cases r₂ with
    | ok _ => exact False.elim h
    | error _ => exact h

private theorem reverse'_rel {sc : Scope} {r₁ r₂ : Except Yul.Exception (State × List Literal)}
    (h : ValResAgreesOn sc r₁ r₂) : ValResAgreesOn sc (reverse' r₁) (reverse' r₂) := by
  cases r₁ with
  | ok p₁ =>
    cases r₂ with
    | ok p₂ =>
      rcases p₁ with ⟨s₁, vs₁⟩
      rcases p₂ with ⟨s₂, vs₂⟩
      obtain ⟨hAg, hOk, hAcc, rfl⟩ := h
      exact ⟨hAg, hOk, hAcc, rfl⟩
    | error _ => exact False.elim h
  | error _ =>
    cases r₂ with
    | ok _ => exact False.elim h
    | error _ => exact h

private theorem multifill'_append_rel {sc : Scope} (vars : List Identifier)
    {r₁ r₂ : Except Yul.Exception (State × List Literal)}
    (h : ValResAgreesOn sc r₁ r₂) :
    StmtResAgreesOn (vars ++ sc) (multifill' vars r₁) (multifill' vars r₂) := by
  cases r₁ with
  | ok p₁ =>
    cases r₂ with
    | ok p₂ =>
      rcases p₁ with ⟨s₁, vs₁⟩
      rcases p₂ with ⟨s₂, vs₂⟩
      obtain ⟨hAg, hOk, hAcc, rfl⟩ := h
      unfold multifill'
      by_cases hlen : vars.length = vs₁.length
      · simp only [hlen, beq_self_eq_true, ↓reduceIte]
        cases s₁ with
        | Ok sh₁ st₁ =>
          cases s₂ with
          | Ok sh₂ st₂ =>
            obtain ⟨rfl, hvAg⟩ := hAg
            rw [multifill_eq_ok, multifill_eq_ok]
            exact ⟨⟨rfl, hvAg.multifill_append vars vs₁ hlen⟩, trivial, hAcc⟩
          | _ => exact False.elim hAg
        | OutOfFuel => exact False.elim hOk
        | Checkpoint _ => exact False.elim hOk
      · have hne : (vars.length == vs₁.length) = false := beq_false_of_ne hlen
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rfl
    | error _ => exact False.elim h
  | error _ =>
    cases r₂ with
    | ok _ => exact False.elim h
    | error _ => exact h

private theorem multifill'_mem_rel {sc : Scope} (vars : List Identifier)
    (hmem : ∀ v ∈ vars, v ∈ sc)
    {r₁ r₂ : Except Yul.Exception (State × List Literal)}
    (h : ValResAgreesOn sc r₁ r₂) :
    StmtResAgreesOn sc (multifill' vars r₁) (multifill' vars r₂) := by
  cases r₁ with
  | ok p₁ =>
    cases r₂ with
    | ok p₂ =>
      rcases p₁ with ⟨s₁, vs₁⟩
      rcases p₂ with ⟨s₂, vs₂⟩
      obtain ⟨hAg, hOk, hAcc, rfl⟩ := h
      unfold multifill'
      by_cases hlen : vars.length = vs₁.length
      · simp only [hlen, beq_self_eq_true, ↓reduceIte]
        cases s₁ with
        | Ok sh₁ st₁ =>
          cases s₂ with
          | Ok sh₂ st₂ =>
            obtain ⟨rfl, hvAg⟩ := hAg
            rw [multifill_eq_ok, multifill_eq_ok]
            exact ⟨⟨rfl, hvAg.multifill_mem vars vs₁ hlen hmem⟩, trivial, hAcc⟩
          | _ => exact False.elim hAg
        | OutOfFuel => exact False.elim hOk
        | Checkpoint _ => exact False.elim hOk
      · have hne : (vars.length == vs₁.length) = false := beq_false_of_ne hlen
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rfl
    | error _ => exact False.elim h
  | error _ =>
    cases r₂ with
    | ok _ => exact False.elim h
    | error _ => exact h

private theorem strictLetOk_of_varStoreAgrees {sc : Scope} {vars : List Identifier}
    {st₁ st₂ : VarStore} (hAg : VarStoreAgreesOn sc st₁ st₂)
    (hnd : vars.Nodup) (hfresh : ∀ v ∈ vars, v ∉ sc) :
    strictLetOk vars st₂ = true := by
  unfold strictLetOk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hnd, fun v hv hmem => hfresh v hv ((hAg.2 v).mp hmem)⟩

private theorem strictAssignOk_of_varStoreAgrees {sc : Scope} {vars : List Identifier}
    {st₁ st₂ : VarStore} (hAg : VarStoreAgreesOn sc st₁ st₂)
    (hnd : vars.Nodup) (hmem : ∀ v ∈ vars, v ∈ sc) :
    strictAssignOk vars st₂ = true := by
  unfold strictAssignOk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hnd, fun v hv => (hAg.2 v).mpr (hmem v hv)⟩

-- ============================================================================
--  MAIN STRONG-INDUCTION EQUIVALENCE PROOF
-- ============================================================================

private structure FuelEquiv (fuel : Nat) : Prop where
  primCall : ∀ {sc : Scope} {s₁ s₂ : State} {prim : Operation .Yul} {args : List Literal},
    StoreAgreesOn sc s₁ s₂ → IsOk s₁ → StateAccountsWellScoped s₁ →
    ValResAgreesOn sc (Yul.primCall fuel s₁ prim args) (primCallStrict fuel s₂ prim args)
  eval : ∀ {sc : Scope} {e : Expr} {codeOverride : Option YulContract} {s₁ s₂ : State},
    exprScoped sc e = true → CodeOverrideWellScoped codeOverride →
    StoreAgreesOn sc s₁ s₂ → IsOk s₁ → StateAccountsWellScoped s₁ →
    SingleResAgreesOn sc (Yul.eval fuel e codeOverride s₁) (evalStrict fuel e codeOverride s₂)
  evalArgs : ∀ {sc : Scope} {args : List Expr} {codeOverride : Option YulContract} {s₁ s₂ : State},
    argsScoped sc args = true → CodeOverrideWellScoped codeOverride →
    StoreAgreesOn sc s₁ s₂ → IsOk s₁ → StateAccountsWellScoped s₁ →
    ValResAgreesOn sc (Yul.evalArgs fuel args codeOverride s₁) (evalArgsStrict fuel args codeOverride s₂)
  call : ∀ {sc : Scope} {args : List Literal} {fn : Option YulFunctionName}
      {codeOverride : Option YulContract} {s₁ s₂ : State},
    CodeOverrideWellScoped codeOverride →
    StoreAgreesOn sc s₁ s₂ → IsOk s₁ → StateAccountsWellScoped s₁ →
    ValResAgreesOn sc (Yul.call fuel args fn codeOverride s₁) (callStrict fuel args fn codeOverride s₂)
  callDispatcher : ∀ {sc : Scope} {codeOverride : Option YulContract} {s₁ s₂ : State},
    CodeOverrideWellScoped codeOverride →
    StoreAgreesOn sc s₁ s₂ → IsOk s₁ → StateAccountsWellScoped s₁ →
    StateCodeWellScoped s₁ →
    ValResAgreesOn sc (Yul.callDispatcher fuel codeOverride s₁) (callDispatcherStrict fuel codeOverride s₂)
  exec : ∀ {sc sc' : Scope} {ctx : ScopeCtx} {st : Stmt}
      {codeOverride : Option YulContract} {s₁ s₂ : State},
    checkStmt sc ctx st = some sc' → CodeOverrideWellScoped codeOverride →
    StoreAgreesOn sc s₁ s₂ → NotOutOfFuel s₁ → (IsOk s₁ ∨ sc' = sc) →
    StateAccountsWellScoped s₁ →
    StmtResAgreesOn sc' (Yul.exec fuel st codeOverride s₁) (execStrict fuel st codeOverride s₂)
  loop : ∀ {sc : Scope} {ctx : ScopeCtx} {cond : Expr} {post body : List Stmt}
      {codeOverride : Option YulContract} {s₁ s₂ : State},
    checkStmt sc ctx (.For [] cond post body) = some sc → CodeOverrideWellScoped codeOverride →
    StoreAgreesOn sc s₁ s₂ → IsOk s₁ → StateAccountsWellScoped s₁ →
    StmtResAgreesOn sc (Yul.loop fuel cond post body codeOverride s₁)
      (loopStrict fuel cond post body codeOverride s₂)

private theorem primCall_step {fuel : Nat} (ih : ∀ m < fuel, FuelEquiv m)
    {sc : Scope} {s₁ s₂ : State} {prim : Operation .Yul} {args : List Literal}
    (hAg : StoreAgreesOn sc s₁ s₂) (hOk : IsOk s₁) (hAcc : StateAccountsWellScoped s₁) :
    ValResAgreesOn sc (Yul.primCall fuel s₁ prim args) (primCallStrict fuel s₂ prim args) := by
  rw [Yul.primCall.eq_def, primCallStrict.eq_def]
  cases fuel with
  | zero => rfl
  | succ fuel₁ =>
    cases s₁ with
    | OutOfFuel => exact False.elim hOk
    | Checkpoint _ => exact False.elim hOk
    | Ok sh st₁ =>
      cases s₂ with
      | OutOfFuel => exact False.elim hAg
      | Checkpoint _ => exact False.elim hAg
      | Ok sh₂ st₂ =>
        obtain ⟨rfl, hvAg⟩ := hAg
        dsimp only
        by_cases hStat : ¬sh.executionEnv.perm ∧
            prim ∈ [.CREATE, .CREATE2, .SSTORE, .SELFDESTRUCT, .LOG0, .LOG1, .LOG2, .LOG3, .LOG4, .TSTORE]
        · have hStat₁ : ¬(State.Ok sh st₁).executionEnv.perm ∧
              prim ∈ [.CREATE, .CREATE2, .SSTORE, .SELFDESTRUCT, .LOG0, .LOG1, .LOG2, .LOG3, .LOG4, .TSTORE] := hStat
          have hStat₂ : ¬(State.Ok sh st₂).executionEnv.perm ∧
              prim ∈ [.CREATE, .CREATE2, .SSTORE, .SELFDESTRUCT, .LOG0, .LOG1, .LOG2, .LOG3, .LOG4, .TSTORE] := hStat
          rw [ite_eq_left hStat₁, ite_eq_left hStat₂]
          rfl
        · have hStat₁ : ¬(¬(State.Ok sh st₁).executionEnv.perm ∧
              prim ∈ [.CREATE, .CREATE2, .SSTORE, .SELFDESTRUCT, .LOG0, .LOG1, .LOG2, .LOG3, .LOG4, .TSTORE]) := hStat
          have hStat₂ : ¬(¬(State.Ok sh st₂).executionEnv.perm ∧
              prim ∈ [.CREATE, .CREATE2, .SSTORE, .SELFDESTRUCT, .LOG0, .LOG1, .LOG2, .LOG3, .LOG4, .TSTORE]) := hStat
          rw [ite_eq_right hStat₁, ite_eq_right hStat₂]
          cases hMode : callMode? prim with
          | some mode =>
            dsimp only
            have hPrep := prepareMessageCall_rel mode hvAg hAcc args
            cases hp₁ : prepareMessageCall mode sh st₁ args with
            | early r₁ =>
              rw [hp₁] at hPrep
              cases hp₂ : prepareMessageCall mode sh st₂ args with
              | early r₂ =>
                rw [hp₂] at hPrep
                exact hPrep
              | dispatch _ _ _ _ _ =>
                rw [hp₂] at hPrep
                exact False.elim hPrep
            | dispatch p₁ o₁ sz₁ c₁ ch₁ =>
              rw [hp₁] at hPrep
              cases hp₂ : prepareMessageCall mode sh st₂ args with
              | early _ =>
                rw [hp₂] at hPrep
                cases p₁ <;> cases ch₁ <;> exact False.elim hPrep
              | dispatch p₂ o₂ sz₂ c₂ ch₂ =>
                rw [hp₂] at hPrep
                cases p₁ with
                | OutOfFuel => exact False.elim hPrep
                | Checkpoint _ => exact False.elim hPrep
                | Ok pSh₁ pSt₁ =>
                  cases ch₁ with
                  | OutOfFuel => exact False.elim hPrep
                  | Checkpoint _ => exact False.elim hPrep
                  | Ok cSh₁ cSt₁ =>
                    cases p₂ with
                    | OutOfFuel => exact False.elim hPrep
                    | Checkpoint _ => exact False.elim hPrep
                    | Ok pSh₂ pSt₂ =>
                      cases ch₂ with
                      | OutOfFuel => exact False.elim hPrep
                      | Checkpoint _ => exact False.elim hPrep
                      | Ok cSh₂ cSt₂ =>
                        obtain ⟨rfl, hpAg, rfl, rfl, rfl, rfl, rfl, rfl, hσp, hσc, hOv, hCode⟩ := hPrep
                        have hDisp := (ih fuel₁ (Nat.lt_succ_self fuel₁)).callDispatcher
                          hOv (storeAgreesOn_ok (sh := cSh₁) VarStoreAgreesOn.empty) trivial hσc hCode
                        exact finishChildCallOutcome_rel hpAg hvAg hσp o₁ sz₁ hDisp
          | none =>
            dsimp only
            have hStep := step_store_indep prim hAcc st₁ st₂ args
            cases hs₁ : step prim .none (.Ok sh st₁) args with
            | error e₁ =>
              rw [hs₁] at hStep
              cases hs₂ : step prim .none (.Ok sh st₂) args with
              | error e₂ =>
                rw [hs₂] at hStep
                exact hStep
              | ok _ =>
                rw [hs₂] at hStep
                exact False.elim hStep
            | ok p₁ =>
              rw [hs₁] at hStep
              rcases p₁ with ⟨s₁', l₁⟩
              cases hs₂ : step prim .none (.Ok sh st₂) args with
              | error _ =>
                rw [hs₂] at hStep
                cases s₁' <;> exact False.elim hStep
              | ok p₂ =>
                rw [hs₂] at hStep
                rcases p₂ with ⟨s₂', l₂⟩
                cases s₁' <;> cases s₂' <;> try exact False.elim hStep
                obtain ⟨rfl, rfl, rfl, rfl, hσ'⟩ := hStep
                exact ⟨⟨rfl, hvAg⟩, trivial, hσ', rfl⟩

private theorem eval_step {fuel : Nat} (ih : ∀ m < fuel, FuelEquiv m)
    {sc : Scope} {e : Expr} {codeOverride : Option YulContract} {s₁ s₂ : State}
    (he : exprScoped sc e = true) (hOv : CodeOverrideWellScoped codeOverride)
    (hAg : StoreAgreesOn sc s₁ s₂) (hOk : IsOk s₁) (hAcc : StateAccountsWellScoped s₁) :
    SingleResAgreesOn sc (Yul.eval fuel e codeOverride s₁) (evalStrict fuel e codeOverride s₂) := by
  rw [Yul.eval.eq_def, evalStrict.eq_def]
  cases fuel with
  | zero => rfl
  | succ fuel' =>
    cases e with
    | Lit val =>
      exact ⟨hAg, hOk, hAcc, rfl⟩
    | Var id =>
      simp only [exprScoped, decide_eq_true_eq] at he
      cases s₁ with
      | OutOfFuel => exact False.elim hOk
      | Checkpoint _ => exact False.elim hOk
      | Ok sh st₁ =>
        cases s₂ with
        | OutOfFuel => exact False.elim hAg
        | Checkpoint _ => exact False.elim hAg
        | Ok sh₂ st₂ =>
          obtain ⟨rfl, hvAg⟩ := hAg
          have hmem₂ : id ∈ st₂ := (hvAg.2 id).mpr he
          obtain ⟨v, hv₂⟩ := varStore_mem_iff.mp hmem₂
          have hv₁ : st₁.get? id = some v := (hvAg.1 id he).trans hv₂
          have hge : (State.Ok sh st₁)[id]! = v := getElem!_ok_of_lookup_some hv₁
          simp only [State.lookup?, hv₂, hge]
          exact ⟨⟨rfl, hvAg⟩, trivial, hAcc, rfl⟩
    | Call fn args =>
      simp only [exprScoped] at he
      have hArgs := reverse'_rel ((ih fuel' (Nat.lt_succ_self fuel')).evalArgs
        (argsScoped_reverse he) hOv hAg hOk hAcc)
      cases fn with
      | inl prim =>
        dsimp only
        rw [Yul.evalPrimCall.eq_def, evalPrimCallStrict.eq_def]
        cases hr₁ : reverse' (Yul.evalArgs fuel' args.reverse codeOverride s₁) with
        | error e₁ =>
          rw [hr₁] at hArgs
          cases hr₂ : reverse' (evalArgsStrict fuel' args.reverse codeOverride s₂) with
          | error e₂ => rw [hr₂] at hArgs; exact hArgs
          | ok _ => rw [hr₂] at hArgs; exact False.elim hArgs
        | ok p₁ =>
          rw [hr₁] at hArgs
          cases hr₂ : reverse' (evalArgsStrict fuel' args.reverse codeOverride s₂) with
          | error _ => rw [hr₂] at hArgs; exact False.elim hArgs
          | ok p₂ =>
            rw [hr₂] at hArgs
            rcases p₁ with ⟨s₁', vs₁⟩
            rcases p₂ with ⟨s₂', vs₂⟩
            obtain ⟨hAg', hOk', hAcc', rfl⟩ := hArgs
            exact head'_rel ((ih fuel' (Nat.lt_succ_self fuel')).primCall hAg' hOk' hAcc')
      | inr fnName =>
        dsimp only
        rw [Yul.evalCall.eq_def, evalCallStrict.eq_def]
        cases hr₁ : reverse' (Yul.evalArgs fuel' args.reverse codeOverride s₁) with
        | error e₁ =>
          rw [hr₁] at hArgs
          cases hr₂ : reverse' (evalArgsStrict fuel' args.reverse codeOverride s₂) with
          | error e₂ => rw [hr₂] at hArgs; exact hArgs
          | ok _ => rw [hr₂] at hArgs; exact False.elim hArgs
        | ok p₁ =>
          rw [hr₁] at hArgs
          cases hr₂ : reverse' (evalArgsStrict fuel' args.reverse codeOverride s₂) with
          | error _ => rw [hr₂] at hArgs; exact False.elim hArgs
          | ok p₂ =>
            rw [hr₂] at hArgs
            rcases p₁ with ⟨s₁', vs₁⟩
            rcases p₂ with ⟨s₂', vs₂⟩
            obtain ⟨hAg', hOk', hAcc', rfl⟩ := hArgs
            cases fuel' with
            | zero => rfl
            | succ fuel'' =>
              exact head'_rel ((ih fuel'' (by omega)).call hOv hAg' hOk' hAcc')

private theorem evalArgs_step {fuel : Nat} (ih : ∀ m < fuel, FuelEquiv m)
    {sc : Scope} {args : List Expr} {codeOverride : Option YulContract} {s₁ s₂ : State}
    (hargs : argsScoped sc args = true) (hOv : CodeOverrideWellScoped codeOverride)
    (hAg : StoreAgreesOn sc s₁ s₂) (hOk : IsOk s₁) (hAcc : StateAccountsWellScoped s₁) :
    ValResAgreesOn sc (Yul.evalArgs fuel args codeOverride s₁)
      (evalArgsStrict fuel args codeOverride s₂) := by
  rw [Yul.evalArgs.eq_def, evalArgsStrict.eq_def]
  cases fuel with
  | zero => rfl
  | succ fuel' =>
    cases args with
    | nil => exact ⟨hAg, hOk, hAcc, rfl⟩
    | cons arg rest =>
      simp only [argsScoped, Bool.and_eq_true] at hargs
      have hHead := (ih fuel' (Nat.lt_succ_self fuel')).eval hargs.1 hOv hAg hOk hAcc
      dsimp only
      rw [Yul.evalTail.eq_def, evalTailStrict.eq_def]
      cases hr₁ : Yul.eval fuel' arg codeOverride s₁ with
      | error e₁ =>
        rw [hr₁] at hHead
        cases hr₂ : evalStrict fuel' arg codeOverride s₂ with
        | error e₂ => rw [hr₂] at hHead; exact hHead
        | ok _ => rw [hr₂] at hHead; exact False.elim hHead
      | ok p₁ =>
        rw [hr₁] at hHead
        cases hr₂ : evalStrict fuel' arg codeOverride s₂ with
        | error _ => rw [hr₂] at hHead; exact False.elim hHead
        | ok p₂ =>
          rw [hr₂] at hHead
          rcases p₁ with ⟨s₁', v₁⟩
          rcases p₂ with ⟨s₂', v₂⟩
          obtain ⟨hAg', hOk', hAcc', rfl⟩ := hHead
          cases fuel' with
          | zero => rfl
          | succ fuel'' =>
            exact cons'_rel v₁
              ((ih fuel'' (by omega)).evalArgs hargs.2 hOv hAg' hOk' hAcc')

private theorem finishCallReturn {sc scBody : Scope} {sh : EvmYul.SharedState .Yul}
    {st₁ st₂ : VarStore} {rets : List Identifier} {s₂f s₂s : State}
    (hvAg : VarStoreAgreesOn sc st₁ st₂)
    (hBody : StoreAgreesOn scBody s₂f s₂s)
    (hNof : NotOutOfFuel s₂f) (hAcc₂ : StateAccountsWellScoped s₂f)
    (hRets : ∀ r ∈ rets, r ∈ scBody) :
    ValResAgreesOn sc
      (.ok ((s₂f.reviveJump.overwrite? (.Ok sh st₁)).setStore (.Ok sh st₁),
        List.map s₂f.lookup! rets))
      (.ok ((s₂s.reviveJump.overwrite? (.Ok sh st₂)).setStore (.Ok sh st₂),
        List.map s₂s.lookup! rets)) := by
  have hMap : List.map s₂f.lookup! rets = List.map s₂s.lookup! rets :=
    List.map_congr_left fun r hr => hBody.lookup!_eq (hRets r hr)
  cases s₂f with
  | OutOfFuel => exact False.elim hNof
  | Ok sh₂ st₂f =>
    cases s₂s with
    | Ok sh₂' st₂s =>
      obtain ⟨rfl, _⟩ := hBody
      exact ⟨⟨rfl, hvAg⟩, trivial, hAcc₂, hMap⟩
    | _ => exact False.elim hBody
  | Checkpoint j₁ =>
    cases j₁ <;> cases s₂s with
    | Checkpoint j₂ =>
      cases j₂ <;>
        first
        | (obtain ⟨rfl, _⟩ := hBody; exact ⟨⟨rfl, hvAg⟩, trivial, hAcc₂, hMap⟩)
        | exact False.elim hBody
    | _ => exact False.elim hBody

private theorem call_step {fuel : Nat} (ih : ∀ m < fuel, FuelEquiv m)
    {sc : Scope} {args : List Literal} {fn : Option YulFunctionName}
    {codeOverride : Option YulContract} {s₁ s₂ : State}
    (hOv : CodeOverrideWellScoped codeOverride)
    (hAg : StoreAgreesOn sc s₁ s₂) (hOk : IsOk s₁) (hAcc : StateAccountsWellScoped s₁) :
    ValResAgreesOn sc (Yul.call fuel args fn codeOverride s₁)
      (callStrict fuel args fn codeOverride s₂) := by
  rw [Yul.call.eq_def, callStrict.eq_def]
  cases fuel with
  | zero => rfl
  | succ fuel' =>
    cases s₁ with
    | OutOfFuel => exact False.elim hOk
    | Checkpoint _ => exact False.elim hOk
    | Ok sh st₁ =>
      cases s₂ with
      | OutOfFuel => exact False.elim hAg
      | Checkpoint _ => exact False.elim hAg
      | Ok sh₂ st₂ =>
        obtain ⟨rfl, hvAg⟩ := hAg
        dsimp only
        cases hOwner : sh.accountMap.get? sh.executionEnv.codeOwner with
        | none => rfl
        | some yulContract =>
          dsimp only
          have hCode : (codeOverride.getD yulContract.code).WellScoped := by
            cases codeOverride with
            | none => exact hAcc _ _ hOwner
            | some c => exact hOv
          cases fn with
          | none =>
            dsimp only [FunctionDefinition.params, FunctionDefinition.rets, FunctionDefinition.body]
            cases args with
            | nil =>
              have hInit₁ : 👌 ((State.Ok sh st₁).initcall [] [] []) = .Ok sh ∅ := rfl
              have hInit₂ : 👌 ((State.Ok sh st₂).initcall [] [] []) = .Ok sh ∅ := rfl
              simp only [List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              rw [hInit₁, hInit₂]
              obtain ⟨scd, hDisp⟩ := hCode.dispatcher
              have hBlk : checkStmt [] {}
                  (.Block [(codeOverride.getD yulContract.code).dispatcher]) = some [] := by
                simp only [checkStmt, checkBlock, hDisp, Option.map]
              have hExec := (ih fuel' (Nat.lt_succ_self fuel')).exec
                hBlk hOv (storeAgreesOn_ok (sh := sh) VarStoreAgreesOn.empty) trivial (Or.inl trivial) hAcc
              cases hr₁ : Yul.exec fuel'
                  (.Block [(codeOverride.getD yulContract.code).dispatcher])
                  codeOverride (.Ok sh ∅) with
              | error e₁ =>
                rw [hr₁] at hExec
                cases hr₂ : execStrict fuel'
                    (.Block [(codeOverride.getD yulContract.code).dispatcher])
                    codeOverride (.Ok sh ∅) with
                | error e₂ => rw [hr₂] at hExec; exact hExec
                | ok _ => rw [hr₂] at hExec; exact False.elim hExec
              | ok s₂f =>
                rw [hr₁] at hExec
                cases hr₂ : execStrict fuel'
                    (.Block [(codeOverride.getD yulContract.code).dispatcher])
                    codeOverride (.Ok sh ∅) with
                | error _ => rw [hr₂] at hExec; exact False.elim hExec
                | ok s₂s =>
                  rw [hr₂] at hExec
                  obtain ⟨hBodyAg, hNof, hAcc₂⟩ := hExec
                  exact finishCallReturn hvAg hBodyAg hNof hAcc₂
                    (fun _ hm => False.elim (List.not_mem_nil hm))
            | cons a rest =>
              have hNe : (0 != (a :: rest).length) = true := by
                exact bne_iff_ne.mpr (by simp)
              simp only [List.length_nil, hNe, ↓reduceIte]
              rfl
          | some fnName =>
            dsimp only
            cases hFn : (codeOverride.getD yulContract.code).functions.get? fnName with
            | none => rfl
            | some f =>
              dsimp only
              by_cases hArity : f.params.length = args.length
              · have hNe : (f.params.length != args.length) = false := by
                  rw [hArity]; exact bne_self_eq_false _
                simp only [hNe, Bool.false_eq_true, ↓reduceIte, initcall_eq_ok]
                have hfWS : f.WellScoped := hCode.lookup hFn
                obtain ⟨_, scb, hBodyChk⟩ := hfWS.body
                have hBlk : checkStmt (f.params ++ f.rets) { inFun := true } (.Block f.body) =
                    some (f.params ++ f.rets) := by
                  simp only [checkStmt, hBodyChk, Option.map]
                have hInitStore : VarStoreAgreesOn (f.params ++ f.rets)
                    (multifillStore f.params args (zeroFillStore f.rets ∅))
                    (multifillStore f.params args (zeroFillStore f.rets ∅)) := by
                  have hZero : VarStoreAgreesOn f.rets (zeroFillStore f.rets ∅) (zeroFillStore f.rets ∅) := by
                    simpa only [List.append_nil] using VarStoreAgreesOn.empty.zeroFill f.rets
                  exact hZero.multifill_append f.params args hArity
                have hExec := (ih fuel' (Nat.lt_succ_self fuel')).exec
                  hBlk hOv (storeAgreesOn_ok (sh := sh) hInitStore) trivial (Or.inl trivial) hAcc
                cases hr₁ : Yul.exec fuel' (.Block f.body) codeOverride
                    (.Ok sh (multifillStore f.params args (zeroFillStore f.rets ∅))) with
                | error e₁ =>
                  rw [hr₁] at hExec
                  cases hr₂ : execStrict fuel' (.Block f.body) codeOverride
                      (.Ok sh (multifillStore f.params args (zeroFillStore f.rets ∅))) with
                  | error e₂ => rw [hr₂] at hExec; exact hExec
                  | ok _ => rw [hr₂] at hExec; exact False.elim hExec
                | ok s₂f =>
                  rw [hr₁] at hExec
                  cases hr₂ : execStrict fuel' (.Block f.body) codeOverride
                      (.Ok sh (multifillStore f.params args (zeroFillStore f.rets ∅))) with
                  | error _ => rw [hr₂] at hExec; exact False.elim hExec
                  | ok s₂s =>
                    rw [hr₂] at hExec
                    obtain ⟨hBodyAg, hNof, hAcc₂⟩ := hExec
                    exact finishCallReturn hvAg hBodyAg hNof hAcc₂
                      (fun r hr => List.mem_append_right f.params hr)
              · have hNe : (f.params.length != args.length) = true := bne_iff_ne.mpr hArity
                simp only [hNe, ↓reduceIte]
                rfl

private theorem callDispatcher_step {fuel : Nat} (ih : ∀ m < fuel, FuelEquiv m)
    {sc : Scope} {codeOverride : Option YulContract} {s₁ s₂ : State}
    (hOv : CodeOverrideWellScoped codeOverride)
    (hAg : StoreAgreesOn sc s₁ s₂) (hOk : IsOk s₁)
    (hAcc : StateAccountsWellScoped s₁) (hCode : StateCodeWellScoped s₁) :
    ValResAgreesOn sc (Yul.callDispatcher fuel codeOverride s₁)
      (callDispatcherStrict fuel codeOverride s₂) := by
  rw [Yul.callDispatcher.eq_def, callDispatcherStrict.eq_def]
  cases fuel with
  | zero => rfl
  | succ fuel' =>
    cases s₁ with
    | OutOfFuel => exact False.elim hOk
    | Checkpoint _ => exact False.elim hOk
    | Ok sh st₁ =>
      cases s₂ with
      | OutOfFuel => exact False.elim hAg
      | Checkpoint _ => exact False.elim hAg
      | Ok sh₂ st₂ =>
        obtain ⟨rfl, hvAg⟩ := hAg
        dsimp only [State.executionEnv, FunctionDefinition.params, FunctionDefinition.rets,
          FunctionDefinition.body]
        have hInit₁ : 👌 ((State.Ok sh st₁).initcall [] [] []) = .Ok sh ∅ := rfl
        have hInit₂ : 👌 ((State.Ok sh st₂).initcall [] [] []) = .Ok sh ∅ := rfl
        rw [hInit₁, hInit₂]
        obtain ⟨scd, hDisp⟩ := hCode.dispatcher
        have hBlk : checkStmt [] {} (.Block [sh.executionEnv.code.dispatcher]) = some [] := by
          simp only [checkStmt, checkBlock, hDisp, Option.map]
        have hExec := (ih fuel' (Nat.lt_succ_self fuel')).exec
          hBlk hOv (storeAgreesOn_ok (sh := sh) VarStoreAgreesOn.empty) trivial (Or.inl trivial) hAcc
        cases hr₁ : Yul.exec fuel' (.Block [sh.executionEnv.code.dispatcher]) codeOverride (.Ok sh ∅) with
        | error e₁ =>
          rw [hr₁] at hExec
          cases hr₂ : execStrict fuel' (.Block [sh.executionEnv.code.dispatcher]) codeOverride (.Ok sh ∅) with
          | error e₂ => rw [hr₂] at hExec; exact hExec
          | ok _ => rw [hr₂] at hExec; exact False.elim hExec
        | ok s₂f =>
          rw [hr₁] at hExec
          cases hr₂ : execStrict fuel' (.Block [sh.executionEnv.code.dispatcher]) codeOverride (.Ok sh ∅) with
          | error _ => rw [hr₂] at hExec; exact False.elim hExec
          | ok s₂s =>
            rw [hr₂] at hExec
            obtain ⟨hBodyAg, hNof, hAcc₂⟩ := hExec
            exact finishCallReturn hvAg hBodyAg hNof hAcc₂
              (fun _ hm => False.elim (List.not_mem_nil hm))

private theorem exec_step {fuel : Nat} (ih : ∀ m < fuel, FuelEquiv m)
    {sc sc' : Scope} {ctx : ScopeCtx} {st : Stmt}
    {codeOverride : Option YulContract} {s₁ s₂ : State}
    (hChk : checkStmt sc ctx st = some sc') (hOv : CodeOverrideWellScoped codeOverride)
    (hAg : StoreAgreesOn sc s₁ s₂) (hNof : NotOutOfFuel s₁)
    (hOkOrEq : IsOk s₁ ∨ sc' = sc) (hAcc : StateAccountsWellScoped s₁) :
    StmtResAgreesOn sc' (Yul.exec fuel st codeOverride s₁)
      (execStrict fuel st codeOverride s₂) := by
  rw [Yul.exec.eq_def, execStrict.eq_def]
  cases fuel with
  | zero => rfl
  | succ fuel' =>
    cases s₁ with
    | OutOfFuel => exact False.elim hNof
    | Checkpoint j₁ =>
      have hScEq : sc' = sc := hOkOrEq.elim False.elim id
      subst hScEq
      cases s₂ with
      | Checkpoint j₂ => exact ⟨hAg, trivial, hAcc⟩
      | _ => cases j₁ <;> exact False.elim hAg
    | Ok sh st₁ =>
      cases s₂ with
      | OutOfFuel => exact False.elim hAg
      | Checkpoint _ => exact False.elim hAg
      | Ok sh₂ st₂ =>
        obtain ⟨rfl, hvAg⟩ := hAg
        dsimp only
        cases st with
        | Block sts =>
          simp only [checkStmt] at hChk
          cases hBlkChk : checkBlock sc ctx sts with
          | none => simp [hBlkChk] at hChk
          | some scEnd =>
            simp only [hBlkChk, Option.map, Option.some.injEq] at hChk
            subst hChk
            cases sts with
            | nil => exact ⟨⟨rfl, hvAg⟩, trivial, hAcc⟩
            | cons st₀ rest =>
              simp only [checkBlock] at hBlkChk
              cases hSt₀ : checkStmt sc ctx st₀ with
              | none => simp [hSt₀] at hBlkChk
              | some sc₁ =>
                simp only [hSt₀] at hBlkChk
                obtain ⟨hSc₁Eq, hDisj, _⟩ := checkStmt_eq_append hSt₀
                have hFirst := (ih fuel' (Nat.lt_succ_self fuel')).exec
                  hSt₀ hOv (storeAgreesOn_ok (sh := sh) hvAg) trivial (Or.inl trivial) hAcc
                dsimp only
                cases hr₁ : Yul.exec fuel' st₀ codeOverride (.Ok sh st₁) with
                | error e₁ =>
                  rw [hr₁] at hFirst
                  cases hr₂ : execStrict fuel' st₀ codeOverride (.Ok sh st₂) with
                  | error e₂ => rw [hr₂] at hFirst; exact hFirst
                  | ok _ => rw [hr₂] at hFirst; exact False.elim hFirst
                | ok s₁' =>
                  rw [hr₁] at hFirst
                  cases hr₂ : execStrict fuel' st₀ codeOverride (.Ok sh st₂) with
                  | error _ => rw [hr₂] at hFirst; exact False.elim hFirst
                  | ok s₂' =>
                    rw [hr₂] at hFirst
                    obtain ⟨hAg₁, hNof₁, hAcc₁⟩ := hFirst
                    cases s₁' with
                    | OutOfFuel => exact False.elim hNof₁
                    | Checkpoint j₁ =>
                      cases s₂' with
                      | Checkpoint j₂ =>
                        rw [hSc₁Eq] at hAg₁
                        exact ⟨hAg₁.eraseVars hDisj, trivial, hAcc₁⟩
                      | _ => cases j₁ <;> exact False.elim hAg₁
                    | Ok sh' st₁' =>
                      cases s₂' with
                      | Ok sh'' st₂' =>
                        dsimp only
                        rw [← execStrict_block_eq]
                        have hRestBlk : checkStmt sc₁ ctx (.Block rest) = some sc₁ := by
                          simp only [checkStmt, hBlkChk, Option.map]
                        have hRest := (ih fuel' (Nat.lt_succ_self fuel')).exec
                          hRestBlk hOv hAg₁ trivial (Or.inl trivial) hAcc₁
                        cases hrr₁ : Yul.exec fuel' (.Block rest) codeOverride (.Ok sh' st₁') with
                        | error e₁ =>
                          rw [hrr₁] at hRest
                          cases hrr₂ : execStrict fuel' (.Block rest) codeOverride (.Ok sh'' st₂') with
                          | error e₂ => rw [hrr₂] at hRest; exact hRest
                          | ok _ => rw [hrr₂] at hRest; exact False.elim hRest
                        | ok s₁'' =>
                          rw [hrr₁] at hRest
                          cases hrr₂ : execStrict fuel' (.Block rest) codeOverride (.Ok sh'' st₂') with
                          | error _ => rw [hrr₂] at hRest; exact False.elim hRest
                          | ok s₂'' =>
                            rw [hrr₂] at hRest
                            obtain ⟨hAg₂, hNof₂, hAcc₂⟩ := hRest
                            rw [hSc₁Eq] at hAg₂
                            exact ⟨hAg₂.eraseVars hDisj, hNof₂, hAcc₂⟩
                      | _ => exact False.elim hAg₁
        | Let vars exprOpt =>
          cases exprOpt with
          | none =>
            simp only [checkStmt] at hChk
            split at hChk
            · rename_i hcond
              cases hChk
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
              have hStrict := strictLetOk_of_varStoreAgrees hvAg hcond.1 hcond.2
              simp only [hStrict, ↓reduceIte, zeroFill_eq_ok]
              exact ⟨⟨rfl, hvAg.zeroFill vars⟩, trivial, hAcc⟩
            · cases hChk
          | some e =>
            simp only [checkStmt] at hChk
            split at hChk
            · rename_i hcond
              cases hChk
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
              rcases hcond with ⟨⟨he, hnd⟩, hfresh⟩
              have hStrict := strictLetOk_of_varStoreAgrees hvAg hnd hfresh
              simp only [hStrict, ↓reduceIte]
              cases e with
              | Call fn args =>
                simp only [exprScoped] at he
                have hArgs := reverse'_rel ((ih fuel' (Nat.lt_succ_self fuel')).evalArgs
                  (argsScoped_reverse he) hOv (storeAgreesOn_ok (sh := sh) hvAg) trivial hAcc)
                cases fn with
                | inl prim =>
                  dsimp only
                  rw [Yul.execPrimCall.eq_def, execPrimCallStrict.eq_def]
                  cases hr₁ : reverse' (Yul.evalArgs fuel' args.reverse codeOverride (.Ok sh st₁)) with
                  | error e₁ =>
                    rw [hr₁] at hArgs
                    cases hr₂ : reverse' (evalArgsStrict fuel' args.reverse codeOverride (.Ok sh st₂)) with
                    | error e₂ => rw [hr₂] at hArgs; exact hArgs
                    | ok _ => rw [hr₂] at hArgs; exact False.elim hArgs
                  | ok p₁ =>
                    rw [hr₁] at hArgs
                    cases hr₂ : reverse' (evalArgsStrict fuel' args.reverse codeOverride (.Ok sh st₂)) with
                    | error _ => rw [hr₂] at hArgs; exact False.elim hArgs
                    | ok p₂ =>
                      rw [hr₂] at hArgs
                      rcases p₁ with ⟨s₁', vs₁⟩
                      rcases p₂ with ⟨s₂', vs₂⟩
                      obtain ⟨hAg', hOk', hAcc', rfl⟩ := hArgs
                      exact multifill'_append_rel vars
                        ((ih fuel' (Nat.lt_succ_self fuel')).primCall hAg' hOk' hAcc')
                | inr fnName =>
                  dsimp only
                  rw [Yul.execCall.eq_def, execCallStrict.eq_def]
                  cases hr₁ : reverse' (Yul.evalArgs fuel' args.reverse codeOverride (.Ok sh st₁)) with
                  | error e₁ =>
                    rw [hr₁] at hArgs
                    cases hr₂ : reverse' (evalArgsStrict fuel' args.reverse codeOverride (.Ok sh st₂)) with
                    | error e₂ => rw [hr₂] at hArgs; exact hArgs
                    | ok _ => rw [hr₂] at hArgs; exact False.elim hArgs
                  | ok p₁ =>
                    rw [hr₁] at hArgs
                    cases hr₂ : reverse' (evalArgsStrict fuel' args.reverse codeOverride (.Ok sh st₂)) with
                    | error _ => rw [hr₂] at hArgs; exact False.elim hArgs
                    | ok p₂ =>
                      rw [hr₂] at hArgs
                      rcases p₁ with ⟨s₁', vs₁⟩
                      rcases p₂ with ⟨s₂', vs₂⟩
                      obtain ⟨hAg', hOk', hAcc', rfl⟩ := hArgs
                      cases fuel' with
                      | zero => rfl
                      | succ fuel'' =>
                        exact multifill'_append_rel vars
                          ((ih fuel'' (by omega)).call hOv hAg' hOk' hAcc')
              | Var id =>
                simp only [exprScoped, decide_eq_true_eq] at he
                have hmem₂ : id ∈ st₂ := (hvAg.2 id).mpr he
                obtain ⟨v, hv₂⟩ := varStore_mem_iff.mp hmem₂
                have hv₁ : st₁.get? id = some v := (hvAg.1 id he).trans hv₂
                have hge : (State.Ok sh st₁)[id]! = v := getElem!_ok_of_lookup_some hv₁
                simp only [State.lookup?, hv₂, hge]
                rcases vars with _ | ⟨x, _ | _⟩
                · rfl
                · exact ⟨⟨rfl, hvAg.insert_cons x v⟩, trivial, hAcc⟩
                · rfl
              | Lit lit =>
                rcases vars with _ | ⟨x, _ | _⟩
                · rfl
                · exact ⟨⟨rfl, hvAg.insert_cons x lit⟩, trivial, hAcc⟩
                · rfl
            · cases hChk
        | Assign vars e =>
          simp only [checkStmt] at hChk
          split at hChk
          · rename_i hcond
            cases hChk
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
            rcases hcond with ⟨⟨he, hnd⟩, hmem⟩
            have hStrict := strictAssignOk_of_varStoreAgrees hvAg hnd hmem
            simp only [hStrict, ↓reduceIte]
            cases e with
            | Call fn args =>
              simp only [exprScoped] at he
              have hArgs := reverse'_rel ((ih fuel' (Nat.lt_succ_self fuel')).evalArgs
                (argsScoped_reverse he) hOv (storeAgreesOn_ok (sh := sh) hvAg) trivial hAcc)
              cases fn with
              | inl prim =>
                dsimp only
                rw [Yul.execPrimCall.eq_def, execPrimCallStrict.eq_def]
                cases hr₁ : reverse' (Yul.evalArgs fuel' args.reverse codeOverride (.Ok sh st₁)) with
                | error e₁ =>
                  rw [hr₁] at hArgs
                  cases hr₂ : reverse' (evalArgsStrict fuel' args.reverse codeOverride (.Ok sh st₂)) with
                  | error e₂ => rw [hr₂] at hArgs; exact hArgs
                  | ok _ => rw [hr₂] at hArgs; exact False.elim hArgs
                | ok p₁ =>
                  rw [hr₁] at hArgs
                  cases hr₂ : reverse' (evalArgsStrict fuel' args.reverse codeOverride (.Ok sh st₂)) with
                  | error _ => rw [hr₂] at hArgs; exact False.elim hArgs
                  | ok p₂ =>
                    rw [hr₂] at hArgs
                    rcases p₁ with ⟨s₁', vs₁⟩
                    rcases p₂ with ⟨s₂', vs₂⟩
                    obtain ⟨hAg', hOk', hAcc', rfl⟩ := hArgs
                    exact multifill'_mem_rel vars hmem
                      ((ih fuel' (Nat.lt_succ_self fuel')).primCall hAg' hOk' hAcc')
              | inr fnName =>
                dsimp only
                rw [Yul.execCall.eq_def, execCallStrict.eq_def]
                cases hr₁ : reverse' (Yul.evalArgs fuel' args.reverse codeOverride (.Ok sh st₁)) with
                | error e₁ =>
                  rw [hr₁] at hArgs
                  cases hr₂ : reverse' (evalArgsStrict fuel' args.reverse codeOverride (.Ok sh st₂)) with
                  | error e₂ => rw [hr₂] at hArgs; exact hArgs
                  | ok _ => rw [hr₂] at hArgs; exact False.elim hArgs
                | ok p₁ =>
                  rw [hr₁] at hArgs
                  cases hr₂ : reverse' (evalArgsStrict fuel' args.reverse codeOverride (.Ok sh st₂)) with
                  | error _ => rw [hr₂] at hArgs; exact False.elim hArgs
                  | ok p₂ =>
                    rw [hr₂] at hArgs
                    rcases p₁ with ⟨s₁', vs₁⟩
                    rcases p₂ with ⟨s₂', vs₂⟩
                    obtain ⟨hAg', hOk', hAcc', rfl⟩ := hArgs
                    cases fuel' with
                    | zero => rfl
                    | succ fuel'' =>
                      exact multifill'_mem_rel vars hmem
                        ((ih fuel'' (by omega)).call hOv hAg' hOk' hAcc')
            | Var id =>
              simp only [exprScoped, decide_eq_true_eq] at he
              have hmem₂ : id ∈ st₂ := (hvAg.2 id).mpr he
              obtain ⟨v, hv₂⟩ := varStore_mem_iff.mp hmem₂
              have hv₁ : st₁.get? id = some v := (hvAg.1 id he).trans hv₂
              have hge : (State.Ok sh st₁)[id]! = v := getElem!_ok_of_lookup_some hv₁
              simp only [State.lookup?, hv₂, hge]
              rcases vars with _ | ⟨x, _ | _⟩
              · rfl
              · exact ⟨⟨rfl, hvAg.insert_mem (hmem x (List.Mem.head _)) v⟩, trivial, hAcc⟩
              · rfl
            | Lit lit =>
              rcases vars with _ | ⟨x, _ | _⟩
              · rfl
              · exact ⟨⟨rfl, hvAg.insert_mem (hmem x (List.Mem.head _)) lit⟩, trivial, hAcc⟩
              · rfl
          · cases hChk
        | If cond body =>
          simp only [checkStmt] at hChk
          split at hChk
          · rename_i he
            cases hb : checkBlock sc ctx body with
            | none => simp [hb] at hChk
            | some scb =>
              simp only [hb, Option.map, Option.some.injEq] at hChk
              subst hChk
              have hCond := (ih fuel' (Nat.lt_succ_self fuel')).eval
                he hOv (storeAgreesOn_ok (sh := sh) hvAg) trivial hAcc
              dsimp only
              cases hr₁ : Yul.eval fuel' cond codeOverride (.Ok sh st₁) with
              | error e₁ =>
                rw [hr₁] at hCond
                cases hr₂ : evalStrict fuel' cond codeOverride (.Ok sh st₂) with
                | error e₂ => rw [hr₂] at hCond; exact hCond
                | ok _ => rw [hr₂] at hCond; exact False.elim hCond
              | ok p₁ =>
                rw [hr₁] at hCond
                cases hr₂ : evalStrict fuel' cond codeOverride (.Ok sh st₂) with
                | error _ => rw [hr₂] at hCond; exact False.elim hCond
                | ok p₂ =>
                  rw [hr₂] at hCond
                  rcases p₁ with ⟨s₁', v₁⟩
                  rcases p₂ with ⟨s₂', v₂⟩
                  obtain ⟨hAg', hOk', hAcc', rfl⟩ := hCond
                  dsimp only
                  by_cases hNz : v₁ ≠ ⟨0⟩
                  · rw [ite_eq_left hNz, ite_eq_left hNz]
                    have hBlk : checkStmt sc ctx (.Block body) = some sc := by
                      simp only [checkStmt, hb, Option.map]
                    have hNof' : NotOutOfFuel s₁' := by
                      cases s₁' <;> trivial
                    exact (ih fuel' (Nat.lt_succ_self fuel')).exec
                      hBlk hOv hAg' hNof' (Or.inl hOk') hAcc'
                  · rw [ite_eq_right hNz, ite_eq_right hNz]
                    have hNof' : NotOutOfFuel s₁' := by
                      cases s₁' <;> trivial
                    exact ⟨hAg', hNof', hAcc'⟩
          · cases hChk
        | ExprStmtCall expr =>
          simp only [checkStmt] at hChk
          split at hChk
          · rename_i he
            cases hChk
            cases expr with
            | Call fn args =>
              simp only [exprScoped] at he
              have hArgs := reverse'_rel ((ih fuel' (Nat.lt_succ_self fuel')).evalArgs
                (argsScoped_reverse he) hOv (storeAgreesOn_ok (sh := sh) hvAg) trivial hAcc)
              cases fn with
              | inl prim =>
                dsimp only
                rw [Yul.execPrimCall.eq_def, execPrimCallStrict.eq_def]
                cases hr₁ : reverse' (Yul.evalArgs fuel' args.reverse codeOverride (.Ok sh st₁)) with
                | error e₁ =>
                  rw [hr₁] at hArgs
                  cases hr₂ : reverse' (evalArgsStrict fuel' args.reverse codeOverride (.Ok sh st₂)) with
                  | error e₂ => rw [hr₂] at hArgs; exact hArgs
                  | ok _ => rw [hr₂] at hArgs; exact False.elim hArgs
                | ok p₁ =>
                  rw [hr₁] at hArgs
                  cases hr₂ : reverse' (evalArgsStrict fuel' args.reverse codeOverride (.Ok sh st₂)) with
                  | error _ => rw [hr₂] at hArgs; exact False.elim hArgs
                  | ok p₂ =>
                    rw [hr₂] at hArgs
                    rcases p₁ with ⟨s₁', vs₁⟩
                    rcases p₂ with ⟨s₂', vs₂⟩
                    obtain ⟨hAg', hOk', hAcc', rfl⟩ := hArgs
                    exact multifill'_mem_rel [] (fun _ hm => False.elim (List.not_mem_nil hm))
                      ((ih fuel' (Nat.lt_succ_self fuel')).primCall hAg' hOk' hAcc')
              | inr fnName =>
                dsimp only
                rw [Yul.execCall.eq_def, execCallStrict.eq_def]
                cases hr₁ : reverse' (Yul.evalArgs fuel' args.reverse codeOverride (.Ok sh st₁)) with
                | error e₁ =>
                  rw [hr₁] at hArgs
                  cases hr₂ : reverse' (evalArgsStrict fuel' args.reverse codeOverride (.Ok sh st₂)) with
                  | error e₂ => rw [hr₂] at hArgs; exact hArgs
                  | ok _ => rw [hr₂] at hArgs; exact False.elim hArgs
                | ok p₁ =>
                  rw [hr₁] at hArgs
                  cases hr₂ : reverse' (evalArgsStrict fuel' args.reverse codeOverride (.Ok sh st₂)) with
                  | error _ => rw [hr₂] at hArgs; exact False.elim hArgs
                  | ok p₂ =>
                    rw [hr₂] at hArgs
                    rcases p₁ with ⟨s₁', vs₁⟩
                    rcases p₂ with ⟨s₂', vs₂⟩
                    obtain ⟨hAg', hOk', hAcc', rfl⟩ := hArgs
                    cases fuel' with
                    | zero => rfl
                    | succ fuel'' =>
                      exact multifill'_mem_rel [] (fun _ hm => False.elim (List.not_mem_nil hm))
                        ((ih fuel'' (by omega)).call hOv hAg' hOk' hAcc')
            | Var _ => rfl
            | Lit _ => rfl
          · cases hChk
        | Switch cond cases' dflt =>
          simp only [checkStmt] at hChk
          split at hChk
          · rename_i he
            rcases hc : checkCases sc ctx cases' with _ | ⟨⟩
            · simp [hc] at hChk
            · cases hd : checkBlock sc ctx dflt with
              | none => simp [hc, hd] at hChk
              | some scd =>
                simp only [hc, hd, Option.some.injEq] at hChk
                subst hChk
                have hCond := (ih fuel' (Nat.lt_succ_self fuel')).eval
                  he hOv (storeAgreesOn_ok (sh := sh) hvAg) trivial hAcc
                dsimp only
                cases hr₁ : Yul.eval fuel' cond codeOverride (.Ok sh st₁) with
                | error e₁ =>
                  rw [hr₁] at hCond
                  cases hr₂ : evalStrict fuel' cond codeOverride (.Ok sh st₂) with
                  | error e₂ => rw [hr₂] at hCond; exact hCond
                  | ok _ => rw [hr₂] at hCond; exact False.elim hCond
                | ok p₁ =>
                  rw [hr₁] at hCond
                  cases hr₂ : evalStrict fuel' cond codeOverride (.Ok sh st₂) with
                  | error _ => rw [hr₂] at hCond; exact False.elim hCond
                  | ok p₂ =>
                    rw [hr₂] at hCond
                    rcases p₁ with ⟨s₁', v₁⟩
                    rcases p₂ with ⟨s₂', v₂⟩
                    obtain ⟨hAg', hOk', hAcc', rfl⟩ := hCond
                    dsimp only
                    have hNof' : NotOutOfFuel s₁' := by
                      cases s₁' <;> trivial
                    cases hSel : selectSwitchCase v₁ cases' with
                    | some branch =>
                      obtain ⟨scb, hBranch⟩ := checkCases_mem hc (selectSwitchCase_mem hSel)
                      have hBlk : checkStmt sc ctx (.Block branch) = some sc := by
                        simp only [checkStmt, hBranch, Option.map]
                      exact (ih fuel' (Nat.lt_succ_self fuel')).exec
                        hBlk hOv hAg' hNof' (Or.inl hOk') hAcc'
                    | none =>
                      have hBlk : checkStmt sc ctx (.Block dflt) = some sc := by
                        simp only [checkStmt, hd, Option.map]
                      exact (ih fuel' (Nat.lt_succ_self fuel')).exec
                        hBlk hOv hAg' hNof' (Or.inl hOk') hAcc'
          · cases hChk
        | For pre cond post body =>
          have hScEq : sc' = sc := (checkStmt_eq_append hChk).1
          subst sc'
          cases pre with
          | nil =>
            exact (ih fuel' (Nat.lt_succ_self fuel')).loop hChk hOv ⟨rfl, hvAg⟩ trivial hAcc
          | cons st sts =>
            have hChkParts := hChk
            simp only [checkStmt] at hChkParts
            cases hPre : checkBlock sc { ctx with inLoop := false } (st :: sts) with
            | none => simp [hPre] at hChkParts
            | some sc₁ =>
              simp only [hPre] at hChkParts
              split at hChkParts
              · rename_i hCond
                cases hPost : checkBlock sc₁ { ctx with inLoop := false } post <;>
                  cases hBody : checkBlock sc₁ { ctx with inLoop := true } body <;>
                  simp [hPost, hBody] at hChkParts
                have hFor :
                    checkStmt sc₁ { ctx with inLoop := false } (.For [] cond post body) =
                      some sc₁ := by
                  simp only [checkStmt, checkBlock, hCond, ↓reduceIte, hPost, hBody]
                have hTail :
                    checkBlock sc₁ { ctx with inLoop := false } [.For [] cond post body] =
                      some sc₁ := by
                  simp only [checkBlock, hFor]
                have hBlk :
                    checkStmt sc { ctx with inLoop := false }
                      (.Block (st :: sts ++ [.For [] cond post body])) = some sc := by
                  simp only [checkStmt, checkBlock_append hPre hTail, Option.map]
                exact (ih fuel' (Nat.lt_succ_self fuel')).exec
                  hBlk hOv ⟨rfl, hvAg⟩ trivial (Or.inl trivial) hAcc
              · cases hChkParts
        | Continue =>
          have hScEq : sc' = sc := (checkStmt_eq_append hChk).1
          subst hScEq
          exact ⟨⟨rfl, hvAg⟩, trivial, hAcc⟩
        | Break =>
          have hScEq : sc' = sc := (checkStmt_eq_append hChk).1
          subst hScEq
          exact ⟨⟨rfl, hvAg⟩, trivial, hAcc⟩
        | Leave =>
          have hScEq : sc' = sc := (checkStmt_eq_append hChk).1
          subst hScEq
          exact ⟨⟨rfl, hvAg⟩, trivial, hAcc⟩

private theorem loop_step {fuel : Nat} (ih : ∀ m < fuel, FuelEquiv m)
    {sc : Scope} {ctx : ScopeCtx} {cond : Expr} {post body : List Stmt}
    {codeOverride : Option YulContract} {s₁ s₂ : State}
    (hChk : checkStmt sc ctx (.For [] cond post body) = some sc)
    (hOv : CodeOverrideWellScoped codeOverride)
    (hAg : StoreAgreesOn sc s₁ s₂) (hOk : IsOk s₁) (hAcc : StateAccountsWellScoped s₁) :
    StmtResAgreesOn sc (Yul.loop fuel cond post body codeOverride s₁)
      (loopStrict fuel cond post body codeOverride s₂) := by
  rw [Yul.loop.eq_def, loopStrict.eq_def]
  cases fuel with
  | zero => rfl
  | succ fuel₀ =>
    cases fuel₀ with
    | zero => rfl
    | succ fuel' =>
      cases s₁ with
      | OutOfFuel => exact False.elim hOk
      | Checkpoint _ => exact False.elim hOk
      | Ok sh st₁ =>
        cases s₂ with
        | OutOfFuel => exact False.elim hAg
        | Checkpoint _ => exact False.elim hAg
        | Ok sh₂ st₂ =>
          obtain ⟨rfl, hvAg⟩ := hAg
          have hChkParts := hChk
          simp only [checkStmt, checkBlock] at hChkParts
          split at hChkParts
          · rename_i he
            cases hPost : checkBlock sc { ctx with inLoop := false } post with
            | none => simp [hPost] at hChkParts
            | some scp =>
              cases hBody : checkBlock sc { ctx with inLoop := true } body with
              | none => simp [hPost, hBody] at hChkParts
              | some scb =>
                dsimp only [State.mkOk]
                have hCond := (ih fuel' (by omega)).eval he hOv
                  (storeAgreesOn_ok (sh := sh) hvAg) trivial hAcc
                cases hr₁ : Yul.eval fuel' cond codeOverride (.Ok sh st₁) with
                | error e₁ =>
                  rw [hr₁] at hCond
                  cases hr₂ : evalStrict fuel' cond codeOverride (.Ok sh st₂) with
                  | error e₂ => rw [hr₂] at hCond; exact hCond
                  | ok _ => rw [hr₂] at hCond; exact False.elim hCond
                | ok p₁ =>
                  rw [hr₁] at hCond
                  cases hr₂ : evalStrict fuel' cond codeOverride (.Ok sh st₂) with
                  | error _ => rw [hr₂] at hCond; exact False.elim hCond
                  | ok p₂ =>
                    rw [hr₂] at hCond
                    rcases p₁ with ⟨s₁', x₁⟩
                    rcases p₂ with ⟨s₂', x₂⟩
                    obtain ⟨hAg₁, hOk₁, hAcc₁, rfl⟩ := hCond
                    dsimp only
                    by_cases hx : x₁ = ⟨0⟩
                    · rw [ite_eq_left hx, ite_eq_left hx]
                      dsimp only [State.overwrite?]
                      have hNof₁ : NotOutOfFuel s₁' := by
                        cases s₁' <;> trivial
                      exact ⟨hAg₁, hNof₁, hAcc₁⟩
                    · rw [ite_eq_right hx, ite_eq_right hx]
                      have hBodyBlk : checkStmt sc { ctx with inLoop := true } (.Block body) = some sc := by
                        simp only [checkStmt, hBody, Option.map]
                      have hNof₁ : NotOutOfFuel s₁' := by
                        cases s₁' <;> trivial
                      have hBodyRes := (ih fuel' (by omega)).exec
                        hBodyBlk hOv hAg₁ hNof₁ (Or.inl hOk₁) hAcc₁
                      cases hb₁ : Yul.exec fuel' (.Block body) codeOverride s₁' with
                      | error e₁ =>
                        rw [hb₁] at hBodyRes
                        cases hb₂ : execStrict fuel' (.Block body) codeOverride s₂' with
                        | error e₂ => rw [hb₂] at hBodyRes; exact hBodyRes
                        | ok _ => rw [hb₂] at hBodyRes; exact False.elim hBodyRes
                      | ok s₂f =>
                        rw [hb₁] at hBodyRes
                        cases hb₂ : execStrict fuel' (.Block body) codeOverride s₂' with
                        | error _ => rw [hb₂] at hBodyRes; exact False.elim hBodyRes
                        | ok s₂s =>
                          rw [hb₂] at hBodyRes
                          obtain ⟨hAg₂, hNof₂, hAcc₂⟩ := hBodyRes
                          have runPostAndIter :
                              ∀ {sh₂ : EvmYul.SharedState .Yul} {m₁ m₂ : VarStore},
                              VarStoreAgreesOn sc m₁ m₂ → AccountsWellScoped sh₂.accountMap →
                              StmtResAgreesOn sc
                                (match Yul.exec fuel' (.Block post) codeOverride (.Ok sh₂ m₁) with
                                 | .error e => .error e
                                 | .ok s₃ =>
                                   match Yul.exec fuel' (.For [] cond post body) codeOverride
                                       (s₃ ✏️⟦.Ok sh st₁⟧?) with
                                   | .error e => .error e
                                   | .ok s₅ => .ok (s₅ ✏️⟦.Ok sh st₁⟧?))
                                (match execStrict fuel' (.Block post) codeOverride (.Ok sh₂ m₂) with
                                 | .error e => .error e
                                 | .ok s₃ =>
                                   match execStrict fuel' (.For [] cond post body) codeOverride
                                       (s₃ ✏️⟦.Ok sh st₂⟧?) with
                                   | .error e => .error e
                                   | .ok s₅ => .ok (s₅ ✏️⟦.Ok sh st₂⟧?)) := by
                            intro sh₂ m₁ m₂ hmAg hσ₂
                            have hPostBlk : checkStmt sc { ctx with inLoop := false } (.Block post) = some sc := by
                              simp only [checkStmt, hPost, Option.map]
                            have hPostRes := (ih fuel' (by omega)).exec
                              hPostBlk hOv (storeAgreesOn_ok (sh := sh₂) hmAg) trivial (Or.inl trivial) hσ₂
                            cases hp₁ : Yul.exec fuel' (.Block post) codeOverride (.Ok sh₂ m₁) with
                            | error e₁ =>
                              rw [hp₁] at hPostRes
                              cases hp₂ : execStrict fuel' (.Block post) codeOverride (.Ok sh₂ m₂) with
                              | error e₂ => rw [hp₂] at hPostRes; exact hPostRes
                              | ok _ => rw [hp₂] at hPostRes; exact False.elim hPostRes
                            | ok s₃f =>
                              rw [hp₁] at hPostRes
                              cases hp₂ : execStrict fuel' (.Block post) codeOverride (.Ok sh₂ m₂) with
                              | error _ => rw [hp₂] at hPostRes; exact False.elim hPostRes
                              | ok s₃s =>
                                rw [hp₂] at hPostRes
                                obtain ⟨hAg₃, hNof₃, hAcc₃⟩ := hPostRes
                                dsimp only [State.overwrite?]
                                have hIterRes := (ih fuel' (by omega)).exec
                                  hChk hOv hAg₃ hNof₃ (Or.inr rfl) hAcc₃
                                cases hi₁ : Yul.exec fuel' (.For [] cond post body) codeOverride s₃f with
                                | error e₁ =>
                                  rw [hi₁] at hIterRes
                                  cases hi₂ : execStrict fuel' (.For [] cond post body) codeOverride s₃s with
                                  | error e₂ => rw [hi₂] at hIterRes; exact hIterRes
                                  | ok _ => rw [hi₂] at hIterRes; exact False.elim hIterRes
                                | ok s₅f =>
                                  rw [hi₁] at hIterRes
                                  cases hi₂ : execStrict fuel' (.For [] cond post body) codeOverride s₃s with
                                  | error _ => rw [hi₂] at hIterRes; exact False.elim hIterRes
                                  | ok s₅s =>
                                    rw [hi₂] at hIterRes
                                    exact hIterRes
                          cases s₂f with
                          | OutOfFuel => exact False.elim hNof₂
                          | Ok sh₂ m₁ =>
                            cases s₂s with
                            | Ok sh₂' m₂ =>
                              obtain ⟨rfl, hmAg⟩ := hAg₂
                              exact runPostAndIter hmAg hAcc₂
                            | _ => exact False.elim hAg₂
                          | Checkpoint j₁ =>
                            cases j₁ with
                            | Break sh₂ m₁ =>
                              cases s₂s with
                              | Checkpoint j₂ =>
                                cases j₂ with
                                | Break sh₂' m₂ =>
                                  obtain ⟨rfl, hmAg⟩ := hAg₂
                                  exact ⟨⟨rfl, hmAg⟩, trivial, hAcc₂⟩
                                | _ => exact False.elim hAg₂
                              | _ => exact False.elim hAg₂
                            | Leave sh₂ m₁ =>
                              cases s₂s with
                              | Checkpoint j₂ =>
                                cases j₂ with
                                | Leave sh₂' m₂ =>
                                  obtain ⟨rfl, hmAg⟩ := hAg₂
                                  exact ⟨⟨rfl, hmAg⟩, trivial, hAcc₂⟩
                                | _ => exact False.elim hAg₂
                              | _ => exact False.elim hAg₂
                            | Continue sh₂ m₁ =>
                              cases s₂s with
                              | Checkpoint j₂ =>
                                cases j₂ with
                                | Continue sh₂' m₂ =>
                                  obtain ⟨rfl, hmAg⟩ := hAg₂
                                  exact runPostAndIter hmAg hAcc₂
                                | _ => exact False.elim hAg₂
                              | _ => exact False.elim hAg₂
          · cases hChkParts

private theorem fuelEquiv_all (fuel : Nat) : FuelEquiv fuel := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    exact
      { primCall := primCall_step ih
        eval := eval_step ih
        evalArgs := evalArgs_step ih
        call := call_step ih
        callDispatcher := callDispatcher_step ih
        exec := exec_step ih
        loop := loop_step ih }

-- ============================================================================
--  PUBLIC EQUIVALENCE THEOREMS
-- ============================================================================

/-- For any well-scoped statement `st` and well-scoped contracts, `Yul.exec` and `execStrict`
produce agreeing outcomes (matching errors or `.ok` states satisfying `StoreAgreesOn sc'`). -/
theorem exec_equiv_execStrict {fuel : Nat} {sc sc' : Scope} {ctx : ScopeCtx} {st : Stmt}
    {codeOverride : Option YulContract} {s₁ s₂ : State}
    (hChk : checkStmt sc ctx st = some sc')
    (hOv : CodeOverrideWellScoped codeOverride)
    (hAg : StoreAgreesOn sc s₁ s₂)
    (hNof : NotOutOfFuel s₁)
    (hOkOrEq : IsOk s₁ ∨ sc' = sc)
    (hAcc : StateAccountsWellScoped s₁) :
    StmtResAgreesOn sc' (Yul.exec fuel st codeOverride s₁)
      (execStrict fuel st codeOverride s₂) :=
  (fuelEquiv_all fuel).exec hChk hOv hAg hNof hOkOrEq hAcc

/-- Specialized form of `exec_equiv_execStrict` for `.Ok` entry states. -/
theorem exec_equiv_execStrict_ok {fuel : Nat} {sc sc' : Scope} {ctx : ScopeCtx} {st : Stmt}
    {codeOverride : Option YulContract} {sh : EvmYul.SharedState .Yul} {st₁ st₂ : VarStore}
    (hChk : checkStmt sc ctx st = some sc')
    (hOv : CodeOverrideWellScoped codeOverride)
    (hAg : VarStoreAgreesOn sc st₁ st₂)
    (hAcc : AccountsWellScoped sh.accountMap) :
    StmtResAgreesOn sc' (Yul.exec fuel st codeOverride (.Ok sh st₁))
      (execStrict fuel st codeOverride (.Ok sh st₂)) :=
  exec_equiv_execStrict hChk hOv ⟨rfl, hAg⟩ trivial (Or.inl trivial) hAcc

/-- Function calls in well-scoped contracts produce identical return values, identical
`SharedState`, and agreeing caller stores under `Yul.call` and `callStrict`. -/
theorem call_equiv_callStrict {fuel : Nat} {sc : Scope} {args : List Literal}
    {fn : Option YulFunctionName} {codeOverride : Option YulContract}
    {sh : EvmYul.SharedState .Yul} {st₁ st₂ : VarStore}
    (hOv : CodeOverrideWellScoped codeOverride)
    (hAg : VarStoreAgreesOn sc st₁ st₂)
    (hAcc : AccountsWellScoped sh.accountMap) :
    ValResAgreesOn sc (Yul.call fuel args fn codeOverride (.Ok sh st₁))
      (callStrict fuel args fn codeOverride (.Ok sh st₂)) :=
  (fuelEquiv_all fuel).call hOv ⟨rfl, hAg⟩ trivial hAcc

/-- `execTopLevel` and `execTopLevelStrict` produce identical `SharedState` on any well-scoped
statement over well-scoped contracts. -/
theorem execTopLevel_sharedState_eq {fuel : Nat} {sc sc' : Scope} {ctx : ScopeCtx} {st : Stmt}
    {sh : EvmYul.SharedState .Yul} {st₁ st₂ : VarStore}
    (hChk : checkStmt sc ctx st = some sc')
    (hAg : VarStoreAgreesOn sc st₁ st₂)
    (hAcc : AccountsWellScoped sh.accountMap) :
    (execTopLevel fuel st (.Ok sh st₁)).toSharedState =
      (execTopLevelStrict fuel st (.Ok sh st₂)).toSharedState := by
  have hRes := exec_equiv_execStrict_ok (fuel := fuel) (codeOverride := .none)
    hChk trivial hAg hAcc
  unfold execTopLevel execTopLevelStrict
  cases hr₁ : Yul.exec fuel st .none (.Ok sh st₁) with
  | ok s₁' =>
    rw [hr₁] at hRes
    cases hr₂ : execStrict fuel st .none (.Ok sh st₂) with
    | ok s₂' =>
      rw [hr₂] at hRes
      exact hRes.1.toSharedState_eq
    | error _ =>
      rw [hr₂] at hRes
      exact False.elim hRes
  | error e₁ =>
    rw [hr₁] at hRes
    cases hr₂ : execStrict fuel st .none (.Ok sh st₂) with
    | ok _ =>
      rw [hr₂] at hRes
      exact False.elim hRes
    | error e₂ =>
      rw [hr₂] at hRes
      rcases excAgrees_elim hRes with ⟨sh', st₁', st₂', v, rfl, rfl, _⟩ | ⟨rfl, hne⟩
      · rfl
      · cases e₁ with
        | YulHalt s v => exact False.elim (hne s v rfl)
        | _ => rfl

end Yul

end EvmYul
