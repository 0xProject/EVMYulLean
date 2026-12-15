import EvmYul.Yul.Ast

namespace EvmYul

namespace Yul

open Ast

/-- List of variable identifiers currently in scope. -/
abbrev Scope := List Identifier

/-- Control-flow context tracked during static scope checking. -/
structure ScopeCtx where
  inLoop : Bool := false
  inFun : Bool := false
  deriving DecidableEq, BEq, Repr, Inhabited

mutual
/-- Returns `true` iff every variable referenced in `e` is in `sc`. -/
def exprScoped (sc : Scope) (e : Expr) : Bool :=
  match e with
  | .Var x => decide (x ∈ sc)
  | .Lit _ => true
  | .Call _ args => argsScoped sc args
termination_by sizeOf e

/-- Returns `true` iff every expression in `es` is scoped in `sc`. -/
def argsScoped (sc : Scope) (es : List Expr) : Bool :=
  match es with
  | [] => true
  | e :: rest => exprScoped sc e && argsScoped sc rest
termination_by sizeOf es
end

mutual
/-- Static Yul scope checker returning the updated scope after `st`, or `none` on any scope or
control-flow violation. -/
def checkStmt (sc : Scope) (ctx : ScopeCtx) (st : Stmt) : Option Scope :=
  match st with
  | .Block sts =>
    (checkBlock sc ctx sts).map fun _ => sc
  | .Let vars .none =>
    if decide vars.Nodup && vars.all (fun v => decide (v ∉ sc)) then
      some (vars ++ sc)
    else
      none
  | .Let vars (.some e) =>
    if exprScoped sc e && decide vars.Nodup && vars.all (fun v => decide (v ∉ sc)) then
      some (vars ++ sc)
    else
      none
  | .Assign vars e =>
    if exprScoped sc e && decide vars.Nodup && vars.all (fun v => decide (v ∈ sc)) then
      some sc
    else
      none
  | .ExprStmtCall e =>
    if exprScoped sc e then some sc else none
  | .Switch cond cases dflt =>
    if exprScoped sc cond then
      match checkCases sc ctx cases, checkBlock sc ctx dflt with
      | some (), some _ => some sc
      | _, _ => none
    else
      none
  | .For pre cond post body =>
    match checkBlock sc { ctx with inLoop := false } pre with
    | none => none
    | some sc₁ =>
      if exprScoped sc₁ cond then
        match checkBlock sc₁ { ctx with inLoop := false } post,
              checkBlock sc₁ { ctx with inLoop := true } body with
        | some _, some _ => some sc
        | _, _ => none
      else
        none
  | .If cond body =>
    if exprScoped sc cond then
      (checkBlock sc ctx body).map fun _ => sc
    else
      none
  | .Continue =>
    if ctx.inLoop then some sc else none
  | .Break =>
    if ctx.inLoop then some sc else none
  | .Leave =>
    if ctx.inFun then some sc else none
termination_by sizeOf st

/-- Checks a block's statement sequence left-to-right, threading newly declared variables. -/
def checkBlock (sc : Scope) (ctx : ScopeCtx) (sts : List Stmt) : Option Scope :=
  match sts with
  | [] => some sc
  | st :: rest =>
    match checkStmt sc ctx st with
    | some sc' => checkBlock sc' ctx rest
    | none => none
termination_by sizeOf sts

/-- Checks every case body of a `switch` statement against the enclosing scope `sc`. -/
def checkCases (sc : Scope) (ctx : ScopeCtx) (cases : List (Literal × List Stmt)) : Option Unit :=
  match cases with
  | [] => some ()
  | (_, body) :: rest =>
    match checkBlock sc ctx body with
    | some _ => checkCases sc ctx rest
    | none => none
termination_by sizeOf cases
end

/-- Variables declared directly by `st` in its immediately enclosing block. -/
def stmtDeclaredVars : Stmt → List Identifier
  | .Let vars _ => vars
  | _ => []

/-- Decidable well-scopedness predicate for a Yul statement in scope `sc` and context `ctx`. -/
def WellScoped (st : Stmt) (sc : Scope := []) (ctx : ScopeCtx := {}) : Prop :=
  (checkStmt sc ctx st).isSome = true

instance (st : Stmt) (sc : Scope) (ctx : ScopeCtx) : Decidable (WellScoped st sc ctx) :=
  inferInstanceAs (Decidable ((checkStmt sc ctx st).isSome = true))

/-- Boolean well-scopedness check for a Yul function definition. -/
def Ast.FunctionDefinition.isWellScoped (f : FunctionDefinition) : Bool :=
  decide (f.params ++ f.rets).Nodup &&
    (checkBlock (f.params ++ f.rets) { inFun := true } f.body).isSome

/-- A function definition is well-scoped when its parameters and return variables are pairwise
distinct and its body passes `checkBlock` in function context. -/
def Ast.FunctionDefinition.WellScoped (f : FunctionDefinition) : Prop :=
  f.isWellScoped = true

instance (f : FunctionDefinition) : Decidable f.WellScoped :=
  inferInstanceAs (Decidable (f.isWellScoped = true))

/-- Boolean well-scopedness check for a Yul contract (dispatcher and every function). -/
def Ast.YulContract.isWellScoped (c : YulContract) : Bool :=
  (checkStmt [] {} c.dispatcher).isSome &&
    c.functions.foldl (fun acc _ f => acc && f.isWellScoped) true

/-- A Yul contract is well-scoped when its dispatcher and all of its functions are well-scoped. -/
def Ast.YulContract.WellScoped (c : YulContract) : Prop :=
  c.isWellScoped = true

instance (c : YulContract) : Decidable c.WellScoped :=
  inferInstanceAs (Decidable (c.isWellScoped = true))

theorem argsScoped_iff {sc : Scope} {args : List Expr} :
    argsScoped sc args = true ↔ ∀ e ∈ args, exprScoped sc e = true := by
  induction args with
  | nil => simp [argsScoped]
  | cons e es ih =>
    simp only [argsScoped, Bool.and_eq_true, ih, List.mem_cons]
    constructor
    · rintro ⟨he, hes⟩ x (rfl | hx)
      · exact he
      · exact hes x hx
    · intro hall
      exact ⟨hall e (Or.inl rfl), fun x hx => hall x (Or.inr hx)⟩

theorem argsScoped_reverse {sc : Scope} {args : List Expr}
    (h : argsScoped sc args = true) : argsScoped sc args.reverse = true := by
  rw [argsScoped_iff] at h ⊢
  intro e he
  exact h e (List.mem_reverse.mp he)

theorem checkStmt_eq_append {sc sc' : Scope} {ctx : ScopeCtx} {st : Stmt}
    (h : checkStmt sc ctx st = some sc') :
    sc' = stmtDeclaredVars st ++ sc ∧
    (∀ v ∈ stmtDeclaredVars st, v ∉ sc) ∧
    (stmtDeclaredVars st).Nodup := by
  cases st with
  | Block sts =>
    simp only [checkStmt] at h
    cases hb : checkBlock sc ctx sts <;> simp [hb] at h
    subst h
    exact ⟨rfl, fun _ hm => False.elim (List.not_mem_nil hm), List.nodup_nil⟩
  | Let vars exprOpt =>
    cases exprOpt with
    | none =>
      simp only [checkStmt] at h
      split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
        exact ⟨rfl, hcond.2, hcond.1⟩
      · cases h
    | some e =>
      simp only [checkStmt] at h
      split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
        rcases hcond with ⟨⟨_, hnd⟩, hfresh⟩
        exact ⟨rfl, hfresh, hnd⟩
      · cases h
  | Assign vars e =>
    simp only [checkStmt] at h
    split at h
    · cases h
      exact ⟨rfl, fun _ hm => False.elim (List.not_mem_nil hm), List.nodup_nil⟩
    · cases h
  | ExprStmtCall e =>
    simp only [checkStmt] at h
    split at h
    · cases h
      exact ⟨rfl, fun _ hm => False.elim (List.not_mem_nil hm), List.nodup_nil⟩
    · cases h
  | Switch cond cases' dflt =>
    simp only [checkStmt] at h
    split at h
    · rcases hc : checkCases sc ctx cases' with _ | ⟨⟩ <;>
        cases hd : checkBlock sc ctx dflt <;>
        simp [hc, hd] at h
      subst h
      exact ⟨rfl, fun _ hm => False.elim (List.not_mem_nil hm), List.nodup_nil⟩
    · cases h
  | For pre cond post body =>
    simp only [checkStmt] at h
    cases hpre : checkBlock sc { ctx with inLoop := false } pre with
    | none => simp [hpre] at h
    | some sc₁ =>
      simp only [hpre] at h
      split at h
      · cases hp : checkBlock sc₁ { ctx with inLoop := false } post <;>
          cases hb : checkBlock sc₁ { ctx with inLoop := true } body <;>
          simp [hp, hb] at h
        subst h
        exact ⟨rfl, fun _ hm => False.elim (List.not_mem_nil hm), List.nodup_nil⟩
      · cases h
  | If cond body =>
    simp only [checkStmt] at h
    split at h
    · cases hb : checkBlock sc ctx body <;> simp [hb] at h
      subst h
      exact ⟨rfl, fun _ hm => False.elim (List.not_mem_nil hm), List.nodup_nil⟩
    · cases h
  | Continue =>
    simp only [checkStmt] at h
    split at h
    · cases h
      exact ⟨rfl, fun _ hm => False.elim (List.not_mem_nil hm), List.nodup_nil⟩
    · cases h
  | Break =>
    simp only [checkStmt] at h
    split at h
    · cases h
      exact ⟨rfl, fun _ hm => False.elim (List.not_mem_nil hm), List.nodup_nil⟩
    · cases h
  | Leave =>
    simp only [checkStmt] at h
    split at h
    · cases h
      exact ⟨rfl, fun _ hm => False.elim (List.not_mem_nil hm), List.nodup_nil⟩
    · cases h

theorem checkStmt_extends {sc sc' : Scope} {ctx : ScopeCtx} {st : Stmt}
    (h : checkStmt sc ctx st = some sc') :
    ∀ x, x ∈ sc → x ∈ sc' := by
  obtain ⟨rfl, _, _⟩ := checkStmt_eq_append h
  intro x hx
  exact List.mem_append_right _ hx

theorem checkBlock_extends {sc sc' : Scope} {ctx : ScopeCtx} {sts : List Stmt}
    (h : checkBlock sc ctx sts = some sc') :
    ∀ x, x ∈ sc → x ∈ sc' := by
  induction sts generalizing sc with
  | nil =>
    simp only [checkBlock, Option.some.injEq] at h
    subst h
    exact fun _ hx => hx
  | cons st rest ih =>
    simp only [checkBlock] at h
    cases hst : checkStmt sc ctx st with
    | none => simp [hst] at h
    | some sc₁ =>
      simp only [hst] at h
      intro x hx
      exact ih h x (checkStmt_extends hst x hx)

theorem checkCases_mem {sc : Scope} {ctx : ScopeCtx}
    {cases' : List (Literal × List Stmt)} {v : Literal} {body : List Stmt}
    (hCases : checkCases sc ctx cases' = some ())
    (hMem : (v, body) ∈ cases') :
    ∃ sc', checkBlock sc ctx body = some sc' := by
  induction cases' with
  | nil => exact False.elim (List.not_mem_nil hMem)
  | cons hd rest ih =>
    rcases hd with ⟨v₀, body₀⟩
    simp only [checkCases] at hCases
    cases hb : checkBlock sc ctx body₀ with
    | none => simp [hb] at hCases
    | some sc₀ =>
      simp only [hb] at hCases
      cases hMem with
      | head => exact ⟨sc₀, hb⟩
      | tail _ hMem' => exact ih hCases hMem'

mutual
theorem checkStmt_mono_inLoop {sc sc' : Scope} {ctx : ScopeCtx} {st : Stmt}
    (h : checkStmt sc { ctx with inLoop := false } st = some sc') :
    checkStmt sc ctx st = some sc' := by
  cases st with
  | Block sts =>
    simp only [checkStmt] at h ⊢
    cases hb : checkBlock sc { ctx with inLoop := false } sts with
    | none => simp [hb] at h
    | some scb =>
      simp only [hb, Option.map, Option.some.injEq] at h
      rw [checkBlock_mono_inLoop hb]
      exact congrArg some h
  | Let vars exprOpt =>
    cases exprOpt <;> simpa only [checkStmt] using h
  | Assign vars e => simpa only [checkStmt] using h
  | ExprStmtCall e => simpa only [checkStmt] using h
  | Switch cond cases' dflt =>
    simp only [checkStmt] at h ⊢
    by_cases hc : exprScoped sc cond = true
    · simp only [hc, ↓reduceIte] at h ⊢
      rcases hcs : checkCases sc { ctx with inLoop := false } cases' with _ | ⟨⟩ <;>
        cases hd : checkBlock sc { ctx with inLoop := false } dflt <;>
        simp [hcs, hd] at h
      rw [checkCases_mono_inLoop hcs, checkBlock_mono_inLoop hd]
      exact congrArg some h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases h
  | For pre cond post body =>
    simpa only [checkStmt] using h
  | If cond body =>
    simp only [checkStmt] at h ⊢
    by_cases hc : exprScoped sc cond = true
    · simp only [hc, ↓reduceIte] at h ⊢
      cases hb : checkBlock sc { ctx with inLoop := false } body with
      | none => simp [hb] at h
      | some scb =>
        simp only [hb, Option.map, Option.some.injEq] at h
        rw [checkBlock_mono_inLoop hb]
        exact congrArg some h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases h
  | Continue => simp [checkStmt] at h
  | Break => simp [checkStmt] at h
  | Leave => simpa only [checkStmt] using h
termination_by sizeOf st

theorem checkBlock_mono_inLoop {sc sc' : Scope} {ctx : ScopeCtx} {sts : List Stmt}
    (h : checkBlock sc { ctx with inLoop := false } sts = some sc') :
    checkBlock sc ctx sts = some sc' := by
  cases sts with
  | nil => simpa only [checkBlock] using h
  | cons st rest =>
    simp only [checkBlock] at h ⊢
    cases hst : checkStmt sc { ctx with inLoop := false } st with
    | none => simp [hst] at h
    | some sc₁ =>
      simp only [hst] at h
      rw [checkStmt_mono_inLoop hst]
      exact checkBlock_mono_inLoop h
termination_by sizeOf sts

theorem checkCases_mono_inLoop {sc : Scope} {ctx : ScopeCtx}
    {cases' : List (Literal × List Stmt)}
    (h : checkCases sc { ctx with inLoop := false } cases' = some ()) :
    checkCases sc ctx cases' = some () := by
  cases cases' with
  | nil => simp only [checkCases]
  | cons p rest =>
    cases p with
    | mk v body =>
      simp only [checkCases] at h ⊢
      cases hb : checkBlock sc { ctx with inLoop := false } body with
      | none => simp [hb] at h
      | some scb =>
        simp only [hb] at h
        rw [checkBlock_mono_inLoop hb]
        exact checkCases_mono_inLoop h
termination_by sizeOf cases'
end

theorem checkBlock_append {sc sc₁ sc₂ : Scope} {ctx : ScopeCtx} {sts₁ sts₂ : List Stmt}
    (h₁ : checkBlock sc ctx sts₁ = some sc₁)
    (h₂ : checkBlock sc₁ ctx sts₂ = some sc₂) :
    checkBlock sc ctx (sts₁ ++ sts₂) = some sc₂ := by
  induction sts₁ generalizing sc with
  | nil =>
    simp only [checkBlock, Option.some.injEq] at h₁
    subst h₁
    exact h₂
  | cons st rest ih =>
    simp only [checkBlock, List.cons_append] at h₁ ⊢
    cases hst : checkStmt sc ctx st with
    | none => simp [hst] at h₁
    | some sc' =>
      simp only [hst] at h₁
      exact ih h₁

theorem treeMap_foldl_and_get? {α β : Type} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    {f : α → β → Bool} {m : Std.TreeMap α β cmp}
    (hall : m.foldl (fun acc k v => acc && f k v) true = true) {k : α} {v : β}
    (hl : m.get? k = some v) :
    f k v = true := by
  rw [Std.TreeMap.foldl_eq_foldl_toList] at hall
  have hmem : (k, v) ∈ m.toList :=
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.TreeMap.get?_eq_getElem?])
  have hgo : ∀ (b : Bool) (xs : List (α × β)),
      List.foldl (fun acc p => acc && f p.1 p.2) b xs = true →
      b = true ∧ ∀ p ∈ xs, f p.1 p.2 = true := by
    intro b xs
    induction xs generalizing b with
    | nil =>
      intro h
      exact ⟨h, fun _ hm => False.elim (List.not_mem_nil hm)⟩
    | cons x xs ih =>
      intro h
      obtain ⟨hb, hrest⟩ := ih (b && f x.1 x.2) h
      have ⟨hb', hx⟩ : b = true ∧ f x.1 x.2 = true := by
        cases b <;> cases hfx : f x.1 x.2 <;> simp_all
      refine ⟨hb', fun p hp => ?_⟩
      cases hp with
      | head => exact hx
      | tail _ hp' => exact hrest p hp'
  exact (hgo true m.toList hall).2 (k, v) hmem

theorem default_yulContract_wellScoped : (default : YulContract).WellScoped := by
  unfold Ast.YulContract.WellScoped Ast.YulContract.isWellScoped
  have hdisp : (checkStmt [] {} (default : YulContract).dispatcher).isSome = true := by
    change (checkStmt [] {} (.Block [])).isSome = true
    simp [checkStmt, checkBlock]
  have hfuns :
      (default : YulContract).functions.foldl (fun acc _ f => acc && f.isWellScoped) true = true :=
    rfl
  rw [hdisp, hfuns]
  rfl

theorem Ast.YulContract.WellScoped.dispatcher {c : YulContract} (h : c.WellScoped) :
    ∃ sc, checkStmt [] {} c.dispatcher = some sc := by
  unfold Ast.YulContract.WellScoped Ast.YulContract.isWellScoped at h
  simp only [Bool.and_eq_true] at h
  cases hd : checkStmt [] {} c.dispatcher with
  | none => simp [hd] at h
  | some sc => exact ⟨sc, rfl⟩

theorem Ast.YulContract.WellScoped.lookup {c : YulContract} (h : c.WellScoped)
    {name : YulFunctionName} {f : FunctionDefinition}
    (hl : c.functions.get? name = some f) :
    f.WellScoped := by
  unfold Ast.YulContract.WellScoped Ast.YulContract.isWellScoped at h
  simp only [Bool.and_eq_true] at h
  exact treeMap_foldl_and_get? h.2 hl

theorem Ast.FunctionDefinition.WellScoped.body {f : FunctionDefinition} (h : f.WellScoped) :
    (f.params ++ f.rets).Nodup ∧
    ∃ sc, checkBlock (f.params ++ f.rets) { inFun := true } f.body = some sc := by
  unfold Ast.FunctionDefinition.WellScoped Ast.FunctionDefinition.isWellScoped at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  cases hb : checkBlock (f.params ++ f.rets) { inFun := true } f.body with
  | none => simp [hb] at h
  | some sc => exact ⟨sc, rfl⟩

end Yul

end EvmYul
