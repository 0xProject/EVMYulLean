import EvmYul.Yul.Interpreter

/-!
# The Yul interpreter with fuel: one equation for each statement and each instruction

The Yul interpreter of EVMYulLean takes a number `fuel` that bounds the depth of its recursion.
Each lemma of this module is an equation for one call of an interpreter function at a fuel of the
form `fuel + 1` (`fuel + 2` for `loop_step`):

- `exec_*`, `loop_step`, `eval_*`, and `evalArgs_*`: one form of statement, of loop step, of
  expression, or of argument list.
- `primCall_*`: one EVM instruction, with `pop`, `mload`, `mstore`, `mstore8`, `mcopy`, `sload`,
  `sstore`, `tload`, `tstore`, `keccak256`, and `revert` among them.
- `Found`, at the end: the running code has an account in a state. `Yul.call` looks up that
  account before it runs a function, so every lemma about a call takes `Found shared`.
- `contractOwner`, `accountFor`, `envFor`, `accountMapFor`, and `sharedFor`, after it: one EVM
  state in which the running code has an account.

`EvmYul.Yul.Proof.Fuel` shows that more fuel preserves a result, and `EvmYul.Yul.Proof.Rules`
states these equations again without a fuel number.
-/

set_option autoImplicit false

namespace EvmYul.Yul.Proof

namespace Interpreter

open EvmYul
open EvmYul.Yul
open EvmYul.Yul.Ast

/-! ## Yul statement, expression, and primitive-operation stepping lemmas -/

theorem exec_checkpoint
    (fuel : Nat) (stmt : EvmYul.Yul.Ast.Stmt)
    (code : Option EvmYul.Yul.Ast.YulContract) (j : EvmYul.Yul.Jump) :
    EvmYul.Yul.exec (fuel + 1) stmt code (.Checkpoint j) = .ok (.Checkpoint j) :=
  EvmYul.Yul.exec_checkpoint fuel stmt code j

theorem exec_block_nil
    (fuel : Nat) (code : Option EvmYul.Yul.Ast.YulContract)
    (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore) :
    EvmYul.Yul.exec (fuel + 1) (EvmYul.Yul.Ast.Stmt.Block []) code (.Ok shared store) =
      .ok (.Ok shared store) := by
  rw [EvmYul.Yul.exec.eq_def]

theorem exec_block_cons
    (fuel : Nat) (stmt : EvmYul.Yul.Ast.Stmt) (stmts : List EvmYul.Yul.Ast.Stmt)
    (code : Option EvmYul.Yul.Ast.YulContract)
    (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore) :
    EvmYul.Yul.exec (fuel + 1) (EvmYul.Yul.Ast.Stmt.Block (stmt :: stmts)) code (.Ok shared store) =
      match EvmYul.Yul.exec fuel stmt code (.Ok shared store) with
      | .error e => .error e
      | .ok s1@(.Ok _ _) => EvmYul.Yul.exec fuel (EvmYul.Yul.Ast.Stmt.Block stmts) code s1
      | .ok s1 => .ok s1 := by
  rw [EvmYul.Yul.exec.eq_def]
  simp only
  rfl

theorem exec_let_lit
    (fuel : Nat) (v : EvmYul.Identifier) (lit : EvmYul.Literal)
    (code : Option EvmYul.Yul.Ast.YulContract)
    (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore) :
    EvmYul.Yul.exec (fuel + 1)
        (EvmYul.Yul.Ast.Stmt.Let [v] (.some (EvmYul.Yul.Ast.Expr.Lit lit))) code
        (.Ok shared store) =
      .ok ((EvmYul.Yul.State.Ok shared store).insert v lit) :=
  (EvmYul.Yul.exec.eq_def (fuel + 1) _ code (.Ok shared store)).trans rfl

theorem exec_let_var
    (fuel : Nat) (v : EvmYul.Identifier) (id : EvmYul.Identifier)
    (code : Option EvmYul.Yul.Ast.YulContract)
    (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore) :
    EvmYul.Yul.exec (fuel + 1)
        (EvmYul.Yul.Ast.Stmt.Let [v] (.some (EvmYul.Yul.Ast.Expr.Var id))) code
        (.Ok shared store) =
      .ok ((EvmYul.Yul.State.Ok shared store).insert v
        (EvmYul.Yul.State.Ok shared store)[id]!) :=
  (EvmYul.Yul.exec.eq_def (fuel + 1) _ code (.Ok shared store)).trans rfl

theorem exec_let_none
    (fuel : Nat) (vars : List EvmYul.Identifier)
    (code : Option EvmYul.Yul.Ast.YulContract)
    (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore) :
    EvmYul.Yul.exec (fuel + 1) (EvmYul.Yul.Ast.Stmt.Let vars none) code (.Ok shared store) =
      .ok (List.foldr (fun var s => s.insert var (EvmYul.UInt256.ofNat 0))
        (.Ok shared store) vars) :=
  (EvmYul.Yul.exec.eq_def (fuel + 1) _ code (.Ok shared store)).trans rfl

theorem exec_let_prim
    (fuel : Nat) (vars : List EvmYul.Identifier) (prim : EvmYul.Operation .Yul)
    (args : List EvmYul.Yul.Ast.Expr) (code : Option EvmYul.Yul.Ast.YulContract)
    (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore) :
    EvmYul.Yul.exec (fuel + 1)
        (EvmYul.Yul.Ast.Stmt.Let vars (.some (EvmYul.Yul.Ast.Expr.Call (.inl prim) args)))
        code (.Ok shared store) =
      EvmYul.Yul.execPrimCall fuel prim vars
        (EvmYul.Yul.reverse' (EvmYul.Yul.evalArgs fuel args.reverse code (.Ok shared store))) :=
  (EvmYul.Yul.exec.eq_def (fuel + 1) _ code (.Ok shared store)).trans rfl

theorem exec_let_call
    (fuel : Nat) (vars : List EvmYul.Identifier) (fn : EvmYul.Yul.Ast.YulFunctionName)
    (args : List EvmYul.Yul.Ast.Expr) (code : Option EvmYul.Yul.Ast.YulContract)
    (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore) :
    EvmYul.Yul.exec (fuel + 1)
        (EvmYul.Yul.Ast.Stmt.Let vars (.some (EvmYul.Yul.Ast.Expr.Call (.inr fn) args)))
        code (.Ok shared store) =
      EvmYul.Yul.execCall fuel fn vars code
        (EvmYul.Yul.reverse' (EvmYul.Yul.evalArgs fuel args.reverse code (.Ok shared store))) :=
  (EvmYul.Yul.exec.eq_def (fuel + 1) _ code (.Ok shared store)).trans rfl

theorem exec_assign_lit
    (fuel : Nat) (v : EvmYul.Identifier) (lit : EvmYul.Literal)
    (code : Option EvmYul.Yul.Ast.YulContract)
    (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore) :
    EvmYul.Yul.exec (fuel + 1)
        (EvmYul.Yul.Ast.Stmt.Assign [v] (EvmYul.Yul.Ast.Expr.Lit lit)) code
        (.Ok shared store) =
      .ok ((EvmYul.Yul.State.Ok shared store).insert v lit) :=
  (EvmYul.Yul.exec.eq_def (fuel + 1) _ code (.Ok shared store)).trans rfl

theorem exec_assign_var
    (fuel : Nat) (v : EvmYul.Identifier) (id : EvmYul.Identifier)
    (code : Option EvmYul.Yul.Ast.YulContract)
    (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore) :
    EvmYul.Yul.exec (fuel + 1)
        (EvmYul.Yul.Ast.Stmt.Assign [v] (EvmYul.Yul.Ast.Expr.Var id)) code
        (.Ok shared store) =
      .ok ((EvmYul.Yul.State.Ok shared store).insert v
        (EvmYul.Yul.State.Ok shared store)[id]!) :=
  (EvmYul.Yul.exec.eq_def (fuel + 1) _ code (.Ok shared store)).trans rfl

theorem exec_assign_prim
    (fuel : Nat) (vars : List EvmYul.Identifier) (prim : EvmYul.Operation .Yul)
    (args : List EvmYul.Yul.Ast.Expr) (code : Option EvmYul.Yul.Ast.YulContract)
    (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore) :
    EvmYul.Yul.exec (fuel + 1)
        (EvmYul.Yul.Ast.Stmt.Assign vars (EvmYul.Yul.Ast.Expr.Call (.inl prim) args))
        code (.Ok shared store) =
      EvmYul.Yul.execPrimCall fuel prim vars
        (EvmYul.Yul.reverse' (EvmYul.Yul.evalArgs fuel args.reverse code (.Ok shared store))) :=
  (EvmYul.Yul.exec.eq_def (fuel + 1) _ code (.Ok shared store)).trans rfl

theorem exec_assign_call
    (fuel : Nat) (vars : List EvmYul.Identifier) (fn : EvmYul.Yul.Ast.YulFunctionName)
    (args : List EvmYul.Yul.Ast.Expr) (code : Option EvmYul.Yul.Ast.YulContract)
    (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore) :
    EvmYul.Yul.exec (fuel + 1)
        (EvmYul.Yul.Ast.Stmt.Assign vars (EvmYul.Yul.Ast.Expr.Call (.inr fn) args))
        code (.Ok shared store) =
      EvmYul.Yul.execCall fuel fn vars code
        (EvmYul.Yul.reverse' (EvmYul.Yul.evalArgs fuel args.reverse code (.Ok shared store))) :=
  (EvmYul.Yul.exec.eq_def (fuel + 1) _ code (.Ok shared store)).trans rfl

theorem exec_if
    (fuel : Nat) (cond : EvmYul.Yul.Ast.Expr) (body : List EvmYul.Yul.Ast.Stmt)
    (code : Option EvmYul.Yul.Ast.YulContract)
    (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore) :
    EvmYul.Yul.exec (fuel + 1) (EvmYul.Yul.Ast.Stmt.If cond body) code (.Ok shared store) =
      match EvmYul.Yul.eval fuel cond code (.Ok shared store) with
      | .error e => .error e
      | .ok (s, cond) =>
          if cond ≠ EvmYul.UInt256.ofNat 0 then
            EvmYul.Yul.exec fuel (EvmYul.Yul.Ast.Stmt.Block body) code s
          else
            .ok s := by
  rw [EvmYul.Yul.exec.eq_def]
  simp only
  rfl

theorem exec_leave
    (fuel : Nat) (code : Option EvmYul.Yul.Ast.YulContract)
    (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore) :
    EvmYul.Yul.exec (fuel + 1) EvmYul.Yul.Ast.Stmt.Leave code (.Ok shared store) =
      .ok (EvmYul.Yul.State.setLeave (.Ok shared store)) := by
  rw [EvmYul.Yul.exec.eq_def]

theorem exec_break
    (fuel : Nat) (code : Option EvmYul.Yul.Ast.YulContract)
    (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore) :
    EvmYul.Yul.exec (fuel + 1) EvmYul.Yul.Ast.Stmt.Break code (.Ok shared store) =
      .ok (EvmYul.Yul.State.setBreak (.Ok shared store)) := by
  rw [EvmYul.Yul.exec.eq_def]

theorem exec_continue
    (fuel : Nat) (code : Option EvmYul.Yul.Ast.YulContract)
    (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore) :
    EvmYul.Yul.exec (fuel + 1) EvmYul.Yul.Ast.Stmt.Continue code (.Ok shared store) =
      .ok (EvmYul.Yul.State.setContinue (.Ok shared store)) := by
  rw [EvmYul.Yul.exec.eq_def]

theorem exec_switch
    (fuel : Nat) (cond : EvmYul.Yul.Ast.Expr)
    (cases' : List (EvmYul.Literal × List EvmYul.Yul.Ast.Stmt))
    (default' : List EvmYul.Yul.Ast.Stmt) (code : Option EvmYul.Yul.Ast.YulContract)
    (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore) :
    EvmYul.Yul.exec (fuel + 1) (EvmYul.Yul.Ast.Stmt.Switch cond cases' default') code
        (.Ok shared store) =
      match EvmYul.Yul.eval fuel cond code (.Ok shared store) with
      | .error e => .error e
      | .ok (s₁, v) =>
          match EvmYul.Yul.selectSwitchCase v cases' with
          | .some stmts => EvmYul.Yul.exec fuel (EvmYul.Yul.Ast.Stmt.Block stmts) code s₁
          | .none => EvmYul.Yul.exec fuel (EvmYul.Yul.Ast.Stmt.Block default') code s₁ := by
  rw [EvmYul.Yul.exec.eq_def]
  simp only
  rfl

theorem exec_for
    (fuel : Nat) (cond : EvmYul.Yul.Ast.Expr) (post body : List EvmYul.Yul.Ast.Stmt)
    (code : Option EvmYul.Yul.Ast.YulContract)
    (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore) :
    EvmYul.Yul.exec (fuel + 1) (EvmYul.Yul.Ast.Stmt.For cond post body) code (.Ok shared store) =
      EvmYul.Yul.loop fuel cond post body code (.Ok shared store) := by
  rw [EvmYul.Yul.exec.eq_def]

theorem loop_step
    (fuel : Nat) (cond : EvmYul.Yul.Ast.Expr) (post body : List EvmYul.Yul.Ast.Stmt)
    (code : Option EvmYul.Yul.Ast.YulContract) (s : EvmYul.Yul.State) :
    EvmYul.Yul.loop (fuel + 2) cond post body code s =
      match EvmYul.Yul.eval fuel cond code (EvmYul.Yul.State.mkOk s) with
      | .error e => .error e
      | .ok (s₁, x) =>
        if x = EvmYul.UInt256.ofNat 0 then
          .ok (s₁.overwrite? s)
        else
          match EvmYul.Yul.exec fuel (EvmYul.Yul.Ast.Stmt.Block body) code s₁ with
          | .error e => .error e
          | .ok s₂ =>
            match s₂ with
            | .OutOfFuel => .ok (s₂.overwrite? s)
            | .Checkpoint (.Break _ _) => .ok (s₂.reviveJump.overwrite? s)
            | .Checkpoint (.Leave _ _) => .ok (s₂.overwrite? s)
            | .Checkpoint (.Continue _ _)
            | _ =>
              match EvmYul.Yul.exec fuel (EvmYul.Yul.Ast.Stmt.Block post) code s₂.reviveJump with
              | .error e => .error e
              | .ok s₃ =>
                match EvmYul.Yul.exec fuel (EvmYul.Yul.Ast.Stmt.For cond post body) code
                    (s₃.overwrite? s) with
                | .error e => .error e
                | .ok s₅ => .ok (s₅.overwrite? s) := by
  rw [EvmYul.Yul.loop.eq_def]
  simp only
  rfl

theorem exec_exprstmt_prim
    (fuel : Nat) (prim : EvmYul.Operation .Yul) (args : List EvmYul.Yul.Ast.Expr)
    (code : Option EvmYul.Yul.Ast.YulContract)
    (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore) :
    EvmYul.Yul.exec (fuel + 1)
        (EvmYul.Yul.Ast.Stmt.ExprStmtCall
          (EvmYul.Yul.Ast.Expr.Call (.inl prim) args)) code (.Ok shared store) =
      EvmYul.Yul.execPrimCall fuel prim []
        (EvmYul.Yul.reverse' (EvmYul.Yul.evalArgs fuel args.reverse code (.Ok shared store))) := by
  rw [EvmYul.Yul.exec.eq_def]

theorem exec_exprstmt_call
    (fuel : Nat) (fn : EvmYul.Yul.Ast.YulFunctionName)
    (args : List EvmYul.Yul.Ast.Expr) (code : Option EvmYul.Yul.Ast.YulContract)
    (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore) :
    EvmYul.Yul.exec (fuel + 1)
        (EvmYul.Yul.Ast.Stmt.ExprStmtCall
          (EvmYul.Yul.Ast.Expr.Call (.inr fn) args)) code (.Ok shared store) =
      EvmYul.Yul.execCall fuel fn [] code
        (EvmYul.Yul.reverse' (EvmYul.Yul.evalArgs fuel args.reverse code (.Ok shared store))) := by
  rw [EvmYul.Yul.exec.eq_def]

theorem eval_lit
    (fuel : Nat) (lit : EvmYul.Literal) (code : Option EvmYul.Yul.Ast.YulContract)
    (s : EvmYul.Yul.State) :
    EvmYul.Yul.eval (fuel + 1) (EvmYul.Yul.Ast.Expr.Lit lit) code s = .ok (s, lit) := by
  rw [EvmYul.Yul.eval.eq_def]

theorem eval_var
    (fuel : Nat) (id : EvmYul.Identifier) (code : Option EvmYul.Yul.Ast.YulContract)
    (s : EvmYul.Yul.State) :
    EvmYul.Yul.eval (fuel + 1) (EvmYul.Yul.Ast.Expr.Var id) code s = .ok (s, s[id]!) := by
  rw [EvmYul.Yul.eval.eq_def]

theorem eval_prim
    (fuel : Nat) (prim : EvmYul.Operation .Yul) (args : List EvmYul.Yul.Ast.Expr)
    (code : Option EvmYul.Yul.Ast.YulContract) (s : EvmYul.Yul.State) :
    EvmYul.Yul.eval (fuel + 1) (EvmYul.Yul.Ast.Expr.Call (.inl prim) args) code s =
      EvmYul.Yul.evalPrimCall fuel prim
        (EvmYul.Yul.reverse' (EvmYul.Yul.evalArgs fuel args.reverse code s)) := by
  rw [EvmYul.Yul.eval.eq_def]

theorem eval_call
    (fuel : Nat) (fn : EvmYul.Yul.Ast.YulFunctionName) (args : List EvmYul.Yul.Ast.Expr)
    (code : Option EvmYul.Yul.Ast.YulContract) (s : EvmYul.Yul.State) :
    EvmYul.Yul.eval (fuel + 1) (EvmYul.Yul.Ast.Expr.Call (.inr fn) args) code s =
      EvmYul.Yul.evalCall fuel fn code
        (EvmYul.Yul.reverse' (EvmYul.Yul.evalArgs fuel args.reverse code s)) := by
  rw [EvmYul.Yul.eval.eq_def]

theorem evalArgs_nil
    (fuel : Nat) (code : Option EvmYul.Yul.Ast.YulContract) (s : EvmYul.Yul.State) :
    EvmYul.Yul.evalArgs (fuel + 1) [] code s = .ok (s, []) := by
  rw [EvmYul.Yul.evalArgs.eq_def]

theorem evalArgs_cons
    (fuel : Nat) (arg : EvmYul.Yul.Ast.Expr) (args : List EvmYul.Yul.Ast.Expr)
    (code : Option EvmYul.Yul.Ast.YulContract) (s : EvmYul.Yul.State) :
    EvmYul.Yul.evalArgs (fuel + 1) (arg :: args) code s =
      EvmYul.Yul.evalTail fuel args code (EvmYul.Yul.eval fuel arg code s) := by
  rw [EvmYul.Yul.evalArgs.eq_def]

local macro "primCall_step" : tactic => `(tactic| (
  rw [EvmYul.Yul.primCall.eq_def]
  simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, false_or, and_false, ite_false]
  rfl))

theorem primCall_add (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.ADD : Operation .Yul) [a, b] =
      .ok (.Ok shared store, [a + b]) := by
  primCall_step

theorem primCall_sub (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.SUB : Operation .Yul) [a, b] =
      .ok (.Ok shared store, [a - b]) := by
  primCall_step

theorem primCall_mul (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.MUL : Operation .Yul) [a, b] =
      .ok (.Ok shared store, [a * b]) := by
  primCall_step

theorem primCall_div (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.DIV : Operation .Yul) [a, b] =
      .ok (.Ok shared store, [a / b]) := by
  primCall_step

theorem primCall_mod (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.MOD : Operation .Yul) [a, b] =
      .ok (.Ok shared store, [UInt256.mod a b]) := by
  primCall_step

theorem primCall_sdiv (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.SDIV : Operation .Yul) [a, b] =
      .ok (.Ok shared store, [UInt256.sdiv a b]) := by
  primCall_step

theorem primCall_lt (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.LT : Operation .Yul) [a, b] =
      .ok (.Ok shared store, [UInt256.lt a b]) := by
  primCall_step

theorem primCall_gt (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.GT : Operation .Yul) [a, b] =
      .ok (.Ok shared store, [UInt256.gt a b]) := by
  primCall_step

theorem primCall_slt (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.SLT : Operation .Yul) [a, b] =
      .ok (.Ok shared store, [UInt256.slt a b]) := by
  primCall_step

theorem primCall_sgt (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.SGT : Operation .Yul) [a, b] =
      .ok (.Ok shared store, [UInt256.sgt a b]) := by
  primCall_step

theorem primCall_eq (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.EQ : Operation .Yul) [a, b] =
      .ok (.Ok shared store, [UInt256.eq a b]) := by
  primCall_step

theorem primCall_iszero (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.ISZERO : Operation .Yul) [a] =
      .ok (.Ok shared store, [UInt256.isZero a]) := by
  primCall_step

theorem primCall_and (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.AND : Operation .Yul) [a, b] =
      .ok (.Ok shared store, [UInt256.land a b]) := by
  primCall_step

theorem primCall_shl (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.SHL : Operation .Yul) [a, b] =
      .ok (.Ok shared store, [UInt256.shiftLeft b a]) := by
  primCall_step

theorem primCall_shr (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.SHR : Operation .Yul) [a, b] =
      .ok (.Ok shared store, [UInt256.shiftRight b a]) := by
  primCall_step

theorem primCall_sar (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.SAR : Operation .Yul) [a, b] =
      .ok (.Ok shared store, [UInt256.sar a b]) := by
  primCall_step

theorem primCall_clz (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.CLZ : Operation .Yul) [a] =
      .ok (.Ok shared store, [UInt256.clz a]) := by
  primCall_step

theorem primCall_or (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.OR : Operation .Yul) [a, b] =
      .ok (.Ok shared store, [UInt256.lor a b]) := by
  primCall_step

theorem primCall_xor (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.XOR : Operation .Yul) [a, b] =
      .ok (.Ok shared store, [UInt256.xor a b]) := by
  primCall_step

theorem primCall_not (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.NOT : Operation .Yul) [a] =
      .ok (.Ok shared store, [UInt256.lnot a]) := by
  primCall_step

theorem primCall_byte (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.BYTE : Operation .Yul) [a, b] =
      .ok (.Ok shared store, [UInt256.byteAt a b]) := by
  primCall_step

theorem primCall_exp (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.EXP : Operation .Yul) [a, b] =
      .ok (.Ok shared store, [UInt256.exp a b]) := by
  primCall_step

theorem primCall_smod (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.SMOD : Operation .Yul) [a, b] =
      .ok (.Ok shared store, [UInt256.smod a b]) := by
  primCall_step

theorem primCall_addmod
    (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b c : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.ADDMOD : Operation .Yul)
        [a, b, c] =
      .ok (.Ok shared store, [UInt256.addMod a b c]) := by
  primCall_step

theorem primCall_mulmod
    (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b c : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.MULMOD : Operation .Yul)
        [a, b, c] =
      .ok (.Ok shared store, [UInt256.mulMod a b c]) := by
  primCall_step

theorem primCall_signextend
    (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.SIGNEXTEND : Operation .Yul)
        [a, b] =
      .ok (.Ok shared store, [UInt256.signextend a b]) := by
  primCall_step

theorem primCall_pop
    (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.POP : Operation .Yul) [a] =
      .ok (.Ok shared store, []) := by
  rw [EvmYul.Yul.primCall.eq_def]
  simp only [List.mem_cons, List.not_mem_nil, Operation.StackMemFlow.injEq,
    reduceCtorEq, or_self, and_false, ite_false]
  rfl

theorem primCall_mload
    (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (addr : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.MLOAD : Operation .Yul) [addr] =
      .ok (.Ok { shared with toMachineState := (shared.toMachineState.mload addr).2 } store,
        [(shared.toMachineState.mload addr).1]) := by
  rw [EvmYul.Yul.primCall.eq_def]
  simp only [List.mem_cons, List.not_mem_nil, Operation.StackMemFlow.injEq,
    reduceCtorEq, or_self, and_false, ite_false]
  rfl

theorem primCall_mstore
    (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.MSTORE : Operation .Yul) [a, b] =
      .ok (.Ok { shared with toMachineState := shared.toMachineState.mstore a b } store, []) := by
  rw [EvmYul.Yul.primCall.eq_def]
  simp only [List.mem_cons, List.not_mem_nil, Operation.StackMemFlow.injEq,
    reduceCtorEq, or_self, and_false, ite_false]
  rfl

theorem primCall_mstore8
    (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.MSTORE8 : Operation .Yul) [a, b] =
      .ok (.Ok { shared with toMachineState := shared.toMachineState.mstore8 a b } store, []) := by
  rw [EvmYul.Yul.primCall.eq_def]
  simp only [List.mem_cons, List.not_mem_nil, Operation.StackMemFlow.injEq,
    reduceCtorEq, or_self, and_false, ite_false]
  rfl

theorem primCall_mcopy
    (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (dst src len : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.MCOPY : Operation .Yul)
        [dst, src, len] =
      .ok (.Ok { shared with
          toMachineState := shared.toMachineState.mcopy dst src len } store, []) := by
  rw [EvmYul.Yul.primCall.eq_def]
  simp only [List.mem_cons, List.not_mem_nil, Operation.StackMemFlow.injEq,
    reduceCtorEq, or_self, and_false, ite_false]
  rfl

theorem primCall_revert
    (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (a b : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.REVERT : Operation .Yul) [a, b] =
      .error (.Revert (shared.toMachineState.memory.readWithPadding a.toNat b.toNat)) := by
  rw [EvmYul.Yul.primCall.eq_def]
  simp only [List.mem_cons, List.not_mem_nil, Operation.System.injEq,
    reduceCtorEq, or_self, and_false, ite_false]
  rfl

theorem primCall_sload
    (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (slot : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.SLOAD : Operation .Yul) [slot] =
      .ok (.Ok { shared with toState := (shared.toState.sload slot).1 } store,
        [(shared.toState.sload slot).2]) := by
  rw [EvmYul.Yul.primCall.eq_def]
  simp only [List.mem_cons, List.not_mem_nil, Operation.StackMemFlow.injEq,
    reduceCtorEq, or_self, and_false, ite_false]
  rfl

theorem primCall_sstore
    (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (slot val : EvmYul.UInt256) (hperm : shared.executionEnv.perm = true) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.SSTORE : Operation .Yul)
        [slot, val] =
      .ok (.Ok { shared with toState := shared.toState.sstore slot val } store, []) := by
  rw [EvmYul.Yul.primCall.eq_def]
  simp only [EvmYul.Yul.State.executionEnv, hperm, not_true_eq_false, false_and, ite_false]
  rfl

theorem primCall_tload
    (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (slot : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.TLOAD : Operation .Yul) [slot] =
      .ok (.Ok shared store, [(shared.toState.tload slot).2]) := by
  rw [EvmYul.Yul.primCall.eq_def]
  simp only [List.mem_cons, List.not_mem_nil, Operation.StackMemFlow.injEq,
    reduceCtorEq, or_self, and_false, ite_false]
  rfl

theorem primCall_tstore
    (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (slot val : EvmYul.UInt256) (hperm : shared.executionEnv.perm = true) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.TSTORE : Operation .Yul)
        [slot, val] =
      .ok (.Ok { shared with toState := shared.toState.tstore slot val } store, []) := by
  rw [EvmYul.Yul.primCall.eq_def]
  simp only [EvmYul.Yul.State.executionEnv, hperm, not_true_eq_false, false_and, ite_false]
  rfl

theorem primCall_keccak256
    (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : EvmYul.Yul.VarStore)
    (offset size : EvmYul.UInt256) :
    EvmYul.Yul.primCall (fuel + 1) (.Ok shared store) (Operation.KECCAK256 : Operation .Yul)
        [offset, size] =
      .ok (.Ok { shared with
          toMachineState := (shared.toMachineState.keccak256 offset size).2 } store,
        [(shared.toMachineState.keccak256 offset size).1]) := by
  rw [EvmYul.Yul.primCall.eq_def]
  simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, or_self, and_false, ite_false]
  rfl

end Interpreter

/-! ## The account of the running code -/

/-- The running code has an account in `shared`. -/
abbrev Found (shared : EvmYul.SharedState .Yul) : Prop :=
  ∃ acct, shared.accountMap[shared.executionEnv.codeOwner]? = some acct

def contractOwner : EvmYul.AccountAddress :=
  Inhabited.default

def accountFor (contract : EvmYul.Yul.Ast.YulContract) : EvmYul.Account .Yul :=
  { (Inhabited.default : EvmYul.Account .Yul) with code := contract }

def envFor (contract : EvmYul.Yul.Ast.YulContract) : EvmYul.ExecutionEnv .Yul :=
  { (Inhabited.default : EvmYul.ExecutionEnv .Yul) with
      code := contract
      codeOwner := contractOwner }

def accountMapFor (contract : EvmYul.Yul.Ast.YulContract) : EvmYul.AccountMap .Yul :=
  (∅ : EvmYul.AccountMap .Yul).insert contractOwner (accountFor contract)

/-- Concrete EVM state with `codeOwner` installed, witnessing valid starting states for `contract`. -/
def sharedFor (contract : EvmYul.Yul.Ast.YulContract) : EvmYul.SharedState .Yul :=
  { (Inhabited.default : EvmYul.SharedState .Yul) with
      accountMap := accountMapFor contract
      executionEnv := envFor contract }

namespace Interpreter

@[simp]
theorem accountMapFor_get_contractOwner (contract : EvmYul.Yul.Ast.YulContract) :
    (accountMapFor contract)[contractOwner]? = some (accountFor contract) := by
  unfold accountMapFor
  exact Std.TreeMap.getElem?_insert_self

@[simp]
theorem sharedFor_account_lookup (contract : EvmYul.Yul.Ast.YulContract) :
    (sharedFor contract).accountMap[(sharedFor contract).executionEnv.codeOwner]? =
      some (accountFor contract) := by
  simp only [sharedFor, envFor]
  exact accountMapFor_get_contractOwner contract

end Interpreter

end EvmYul.Yul.Proof
