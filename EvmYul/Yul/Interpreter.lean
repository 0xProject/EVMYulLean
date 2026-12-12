import Mathlib.Data.Finmap

import EvmYul.Yul.Ast
import EvmYul.Yul.State
import EvmYul.Yul.PrimOps
import EvmYul.Yul.StateOps
import EvmYul.Yul.SizeLemmas
import EvmYul.Yul.Exception
import EvmYul.Yul.MessageCallCombinator
import EvmYul.Yul.GasInterpreter

import EvmYul.Semantics

set_option maxHeartbeats 400000 -- Needs more than 200000

namespace EvmYul

namespace Yul

open Ast SizeLemmas

-- ============================================================================
--  INTERPRETER
-- ============================================================================

def head' : Except Yul.Exception (State × List Literal) → Except Yul.Exception (State × Literal)
  | .ok (s, rets) => .ok (s, List.head! rets)
  | .error e => .error e

def cons' (arg : Literal) : Except Yul.Exception (State × List Literal) → Except Yul.Exception (State × List Literal)
  | .ok (s, args) => .ok (s, arg :: args)
  | .error e => .error e

def reverse' : Except Yul.Exception (State × List Literal) → Except Yul.Exception (State × List Literal)
  | .ok (s, args) => .ok (s, args.reverse)
  | .error e => .error e

def multifill' (vars : List Identifier) : Except Yul.Exception (State × List Literal) → Except Yul.Exception State
  | .ok (s, rets) => .ok (s.multifill vars rets)
  | .error e => .error e

def setStatic (s : State) (p : Bool) : State :=
  match s with
  | .OutOfFuel => .OutOfFuel
  | .Checkpoint j => .Checkpoint j
  | .Ok sharedState varstore =>
    let executionEnvStatic := { sharedState.executionEnv with
                                perm := p
                              }
    let sharedState' := { sharedState with
                          executionEnv := executionEnvStatic
                        }
    .Ok sharedState' varstore

/-- Both memory ranges count toward the caller's `MSIZE`, even if no bytes are copied back. -/
private def expandCallMemory (s : State) (inOffset inSize outOffset outSize : UInt256) : State :=
  let m := s.toMachineState
  let words := MachineState.M m.activeWords.toNat inOffset.toNat inSize.toNat
  s.setMachineState { m with activeWords := .ofNat (MachineState.M words outOffset.toNat outSize.toNat) }

/-- Each child starts with empty memory and, per EIP-211, empty returndata. -/
private def childMachineState (parent : MachineState) : MachineState :=
  { (default : MachineState) with gasAvailable := parent.gasAvailable }

private def callOutput (parent : MachineState) (outOffset outSize : UInt256)
    (data : ByteArray) : MachineState :=
  let m := writeBytes data 0 parent outOffset.toNat (min outSize.toNat data.size)
  { m with returnData := data, H_return := .empty }

def buildContractCallEmptyReturnState (s₀ : State) (accountMap₁ : Option (AccountMap .Yul)) (v : Literal) : Except Yul.Exception (State × List Literal) :=
    match s₀ with
    | .OutOfFuel => .error .OutOfFuel
    | .Checkpoint j => .ok (.Checkpoint j, [⟨0⟩])
    | .Ok sharedState₀ varstore =>
      let sharedState₁ := {sharedState₀ with H_return := ByteArray.empty,
                                             returnData := ByteArray.empty,
                                             accountMap := accountMap₁.getD s₀.toSharedState.accountMap }
      .ok (.Ok sharedState₁ varstore, [v])

/-- Restore the parent frame's execution environment and copy the bounded return-data slice
    after a child message call completes with `s₂`. -/
def finishChildCallSuccess
    (s₀ s₂ : State) (varstore : VarStore) (outOffset outSize : UInt256) :
    Except Yul.Exception (State × List Literal) :=
  match s₂ with
  | .OutOfFuel => .error .OutOfFuel
  | .Checkpoint j => .ok (.Checkpoint j, [⟨0⟩])
  | .Ok sharedState₂ _ =>
    let executionEnv₃ := restoreParentCallEnv s₀.executionEnv sharedState₂.executionEnv
    let sharedState₃ := { sharedState₂ with
                            toMachineState := callOutput s₀.toMachineState outOffset outSize sharedState₂.H_return,
                            executionEnv := executionEnv₃ }
    .ok (.Ok sharedState₃ varstore, [⟨1⟩])

/-- A child message call that reverted with `data`: the world state rolls back to `s₀`, and,
    as for any call output (EIP-140, EIP-211), `data` is copied to the parent's
    `memory[outOffset, outOffset + min(outSize, ‖data‖))` and becomes its returndata. Returns `0`. -/
def finishChildCallRevert (s₀ : State) (outOffset outSize : UInt256) (data : ByteArray) :
    Except Yul.Exception (State × List Literal) :=
  match s₀ with
  | .OutOfFuel => .error .OutOfFuel
  | .Checkpoint j => .ok (.Checkpoint j, [⟨0⟩])
  | .Ok sharedState₀ varstore =>
    .ok (.Ok { sharedState₀ with toMachineState := callOutput sharedState₀.toMachineState outOffset outSize data }
      varstore, [⟨0⟩])

/-- Unified child message-call outcome handler across `.CALL`, `.STATICCALL`, `.CALLCODE`, and `.DELEGATECALL`:
    - normal completion or `.YulHalt` restores parent environment via `finishChildCallSuccess` and returns `1`,
    - child `.Revert data` rolls back world state to `s₀`, exposes `data` via `finishChildCallRevert`, and returns `0`,
    - child `.StaticModeViolation` or `.InvalidInstruction` rolls back world state to `s₀`, with empty returndata, and returns `0`. -/
def finishChildCallOutcome {α : Type}
    (s₀ : State) (varstore : VarStore) (outOffset outSize : UInt256)
    (res : Except Yul.Exception (State × α)) :
    Except Yul.Exception (State × List Literal) :=
  match res with
  | .error (.YulHalt s₂ _) | .ok (s₂, _) =>
    finishChildCallSuccess s₀ s₂ varstore outOffset outSize
  | .error (.Revert data) =>
    finishChildCallRevert s₀ outOffset outSize data
  | .error .StaticModeViolation | .error .InvalidInstruction =>
    buildContractCallEmptyReturnState s₀ .none ⟨0⟩
  | .error e => .error e

mutual

def primCall (fuel : ℕ) (s₀ : State) (prim : Operation .Yul) (args : List Literal) : Except Yul.Exception (State × List Literal) :=
  do
    match fuel, s₀ with
    | 0, _ => .error .OutOfFuel
    | _, .OutOfFuel => .error .OutOfFuel
    | _, .Checkpoint j => .ok (.Checkpoint j, [⟨0⟩])
    | .succ fuel₁, .Ok _ _ =>
      if ¬s₀.executionEnv.perm ∧ prim ∈ [.CREATE, .CREATE2, .SSTORE, .SELFDESTRUCT, .LOG0, .LOG1, .LOG2, .LOG3, .LOG4, .TSTORE] then throw .StaticModeViolation
      match prim with
      | .CALL =>
        match args with
          | gas_arg :: address_arg :: value :: inOffset :: inSize :: outOffset :: outSize :: _ =>
            if ¬s₀.executionEnv.perm ∧ value ≠ ⟨0⟩ then throw .StaticModeViolation
            let parent := expandCallMemory s₀ inOffset inSize outOffset outSize
            let address := AccountAddress.ofUInt256 address_arg
            let accountMap₁Opt := (s₀.sharedState.accountMap.transferBalance .Yul s₀.executionEnv.codeOwner address value)
            match accountMap₁Opt with
              | .none =>
                buildContractCallEmptyReturnState parent .none ⟨0⟩
              | .some accountMap₁ =>
                if s₀.executionEnv.depth ≥ 1024 then
                  buildContractCallEmptyReturnState parent .none ⟨0⟩
                else
                  match s₀ with
                  | .OutOfFuel => .error .OutOfFuel
                  | .Checkpoint j => .ok (.Checkpoint j, [⟨0⟩])
                  | .Ok sharedState varstore =>
                      match s₀.sharedState.accountMap.get? address with
                        | .none =>
                          buildContractCallEmptyReturnState parent accountMap₁ ⟨1⟩
                        | .some yulContract =>
                          let calldata₁ := sharedState.memory.readWithPadding inOffset.toNat inSize.toNat
                          let callParams : YulCallParams := {
                            gas := gas_arg, target := address, value := value,
                            inOffset := inOffset, inSize := inSize, outOffset := outOffset, outSize := outSize
                          }
                          let executionEnv₁ := { prepareChildCallEnv .Call sharedState.executionEnv callParams calldata₁ with
                                                    code := yulContract.code }
                          let sharedState₁ := { sharedState with
                                                  executionEnv := executionEnv₁,
                                                  toMachineState := childMachineState sharedState.toMachineState,
                                                  accountMap := accountMap₁ }
                          let s₁ : State := .Ok sharedState₁ default
                          finishChildCallOutcome parent varstore outOffset outSize (callDispatcher fuel₁ .none s₁)
          | _ => .error .InvalidArguments
      | .STATICCALL =>
        match args with
          | gas_arg :: address_arg :: inOffset :: inSize :: outOffset :: outSize :: _ =>
            let s₀Static : State := setStatic s₀ false
            let parent := expandCallMemory s₀ inOffset inSize outOffset outSize
            let address := AccountAddress.ofUInt256 address_arg
            if s₀Static.toSharedState.executionEnv.depth ≥ 1024 then
              buildContractCallEmptyReturnState parent .none ⟨0⟩
            else
              match s₀Static with
              | .OutOfFuel => .error .OutOfFuel
              | .Checkpoint j => .ok (.Checkpoint j, [⟨0⟩])
              | .Ok sharedState varstore =>
                  match s₀Static.sharedState.accountMap.get? address with
                    | .none =>
                        buildContractCallEmptyReturnState parent .none ⟨1⟩
                    | .some yulContract =>
                      let calldata₁ := sharedState.memory.readWithPadding inOffset.toNat inSize.toNat
                      let callParams : YulCallParams := {
                        gas := gas_arg, target := address, value := ⟨0⟩,
                        inOffset := inOffset, inSize := inSize, outOffset := outOffset, outSize := outSize
                      }
                      let executionEnv₁ := { prepareChildCallEnv .StaticCall s₀.executionEnv callParams calldata₁ with
                                                code := yulContract.code }
                      let sharedState₁ := { sharedState with
                                              executionEnv := executionEnv₁,
                                              toMachineState := childMachineState sharedState.toMachineState }
                      let s₁ : State := .Ok sharedState₁ default
                      finishChildCallOutcome parent varstore outOffset outSize (callDispatcher fuel₁ .none s₁)
          | _ => .error .InvalidArguments
      | .CALLCODE =>
        match args with
          | gas_arg :: address_arg :: value :: inOffset :: inSize :: outOffset :: outSize :: _ =>
            if ¬s₀.executionEnv.perm ∧ value ≠ ⟨0⟩ then throw .StaticModeViolation
            let parent := expandCallMemory s₀ inOffset inSize outOffset outSize
            let address := AccountAddress.ofUInt256 address_arg
            let accountMap₁Opt := (s₀.sharedState.accountMap.transferBalance .Yul s₀.executionEnv.codeOwner s₀.executionEnv.codeOwner value)
            match accountMap₁Opt with
              | .none =>
                  buildContractCallEmptyReturnState parent .none ⟨0⟩
              | .some accountMap₁ =>
                if s₀.executionEnv.depth ≥ 1024 then
                  buildContractCallEmptyReturnState parent accountMap₁ ⟨0⟩
                else
                  match s₀ with
                  | .OutOfFuel => .error .OutOfFuel
                  | .Checkpoint j => .ok (.Checkpoint j, [⟨0⟩])
                  | .Ok sharedState varstore =>
                      match s₀.sharedState.accountMap.get? address with
                        | .none =>
                            buildContractCallEmptyReturnState parent accountMap₁ ⟨1⟩
                        | .some yulContract =>
                          let calldata₁ := sharedState.memory.readWithPadding inOffset.toNat inSize.toNat
                          let callParams : YulCallParams := {
                            gas := gas_arg, target := address, value := value,
                            inOffset := inOffset, inSize := inSize, outOffset := outOffset, outSize := outSize
                          }
                          let executionEnv₁ := { prepareChildCallEnv .CallCode sharedState.executionEnv callParams calldata₁ with
                                                    code := yulContract.code }
                          let sharedState₁ := { sharedState with
                                                  executionEnv := executionEnv₁,
                                                  toMachineState := childMachineState sharedState.toMachineState,
                                                  accountMap := accountMap₁ }
                          let s₁ : State := .Ok sharedState₁ default
                          finishChildCallOutcome parent varstore outOffset outSize (callDispatcher fuel₁ yulContract.code s₁)
          | _ => .error .InvalidArguments
      | .DELEGATECALL =>
        match args with
          | gas_arg :: address_arg :: inOffset :: inSize :: outOffset :: outSize :: _ =>
            let parent := expandCallMemory s₀ inOffset inSize outOffset outSize
            let address := AccountAddress.ofUInt256 address_arg
            if s₀.executionEnv.depth ≥ 1024 then
              buildContractCallEmptyReturnState parent .none ⟨0⟩
            else
              match s₀ with
              | .OutOfFuel => .error .OutOfFuel
              | .Checkpoint j => .ok (.Checkpoint j, [⟨0⟩])
              | .Ok sharedState varstore =>
                  match s₀.sharedState.accountMap.get? address with
                    | .none =>
                      buildContractCallEmptyReturnState parent .none ⟨1⟩
                    | .some yulContract =>
                      let calldata₁ := sharedState.memory.readWithPadding inOffset.toNat inSize.toNat
                      let callParams : YulCallParams := {
                        gas := gas_arg, target := address, value := s₀.executionEnv.weiValue,
                        inOffset := inOffset, inSize := inSize, outOffset := outOffset, outSize := outSize
                      }
                      let executionEnv₁ := { prepareChildCallEnv .DelegateCall sharedState.executionEnv callParams calldata₁ with
                                                code := yulContract.code }
                      let sharedState₁ := { sharedState with
                                              executionEnv := executionEnv₁,
                                              toMachineState := childMachineState sharedState.toMachineState }
                      let s₁ : State := .Ok sharedState₁ default
                      finishChildCallOutcome parent varstore outOffset outSize (callDispatcher fuel₁ yulContract.code s₁)
          | _ => .error .InvalidArguments
      | _ => match step prim .none s₀ args with
              | .ok (s, lit) => .ok (s, lit.toList)
              | .error e => .error e

  def evalTail (fuel : Nat) (args : List Expr) (codeOverride : Option YulContract) : Except Yul.Exception (State × Literal) → Except Yul.Exception (State × List Literal)
    | .ok (s, arg) => 
      match fuel with
      | 0 => .error .OutOfFuel
      | .succ fuel' => cons' arg (evalArgs fuel' args codeOverride s)
    | .error e => .error e

  /--
    `evalArgs` evaluates a list of arguments.
  -/
  def evalArgs (fuel : Nat) (args : List Expr) (codeOverride : Option YulContract) (s : State) : Except Yul.Exception (State × List Literal) :=
    match fuel with
    | 0 => .error .OutOfFuel
    | .succ fuel' =>
      match args with
        | [] => .ok (s, [])
        | arg :: args =>
          evalTail fuel' args codeOverride (eval fuel' arg codeOverride s)

  /--
    `call` executes a call of a user-defined function.
    
    Intended for use when a contract is calling one of its own functions, rather than an external contract.
  -/
  def call (fuel : Nat) (args : List Literal) (yulFunctionNameOption : Option YulFunctionName) (codeOverride : Option YulContract) (s : State) : Except Yul.Exception (State × List Literal) :=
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
                | .some yulFunctionName =>
                    code.functions.lookup yulFunctionName
            match fOpt with
            | .none => .error (.MissingContractFunction (yulFunctionNameOption.getD ".none"))
            | .some f =>
              let s₁ := 👌 s.initcall f.params args
              match exec fuel' (.Block f.body) codeOverride s₁ with
                | .error e => .error e
                | .ok s₂ =>
                  let s₃ := s₂.reviveJump.overwrite? s |>.setStore s
                  .ok (s₃, List.map s₂.lookup! f.rets)

  /--
    `callDispatcher` calls the dispatcher of an external contract.
    
    It expects the `calldata` and `code` to be appropriately set.
  -/
  def callDispatcher (fuel : Nat) (codeOverride : Option YulContract) (s : State) : Except Yul.Exception (State × List Literal) :=
    match fuel with
      | 0 => .error .OutOfFuel
      | .succ fuel' =>
          let f := FunctionDefinition.Def [] [] [s.executionEnv.code.dispatcher]
          let s₁ := 👌 s.initcall f.params []
          match exec fuel' (.Block f.body) codeOverride s₁ with
          | .error e => .error e
          | .ok s₂ =>
            let s₃ := s₂.reviveJump.overwrite? s |>.setStore s
            .ok (s₃, List.map s₂.lookup! f.rets)

  -- Safe to call `List.head!` on return values, because the compiler throws an
  -- error when coarity is > 0 in (1) and when coarity is > 1 in all other
  -- cases.

  def evalPrimCall (fuel : ℕ) (prim : PrimOp) : Except Yul.Exception (State × List Literal) → Except Yul.Exception (State × Literal)
    | .ok (s, args) => head' (primCall fuel s prim args)
    | .error e => .error e

  def evalCall (fuel : Nat) (f : YulFunctionName) (codeOverride : Option YulContract) : Except Yul.Exception (State × List Literal) → Except Yul.Exception (State × Literal)
    | .ok (s, args) =>
      match fuel with
      | 0 => .error .OutOfFuel
      | .succ fuel' => head' (call fuel' args f codeOverride s)
    | .error e => .error e

  def execPrimCall (fuel : ℕ) (prim : PrimOp) (vars : List Identifier) : Except Yul.Exception (State × List Literal) → Except Yul.Exception State
    | .ok (s, args) => multifill' vars (primCall fuel s prim args)
    | .error e => .error e

  def execCall (fuel : Nat) (yulFunctionName : YulFunctionName) (vars : List Identifier) (codeOverride : Option YulContract) : Except Yul.Exception (State × List Literal) → Except Yul.Exception State
    | .ok (s, args) =>
      match fuel with
      | 0 => .error .OutOfFuel
      | .succ fuel' => multifill' vars (call fuel' args yulFunctionName codeOverride s)
    | .error e => .error e

  /-- Returns the body of the first case whose literal equals `cond`, or `none`. -/
  def selectSwitchCase (cond : Literal) : List (Literal × List Stmt) → Option (List Stmt)
    | [] => .none
    | (val, stmts) :: cases' =>
      if val = cond then .some stmts else selectSwitchCase cond cases'

  /--
    `eval` evaluates an expression.

    - calls evaluated here are assumed to have coarity 1
  -/
  def eval (fuel : Nat) (expr : Expr) (codeOverride : Option YulContract) (s : State) : Except Yul.Exception (State × Literal) :=
    match fuel with
    | 0 => .error .OutOfFuel
    | .succ fuel' =>
        match expr with

        -- We hit these two cases (`PrimCall` and `Call`) when evaluating:
        --
        --  1. f()                 (expression statements)
        --  2. g(f())              (calls in function arguments)
        --  3. if f() {...}        (if conditions)
        --  4. for {...} f() ...   (for conditions)
        --  5. switch f() ...      (switch conditions)

        | .Call (Sum.inl prim) args => evalPrimCall fuel' prim (reverse' (evalArgs fuel' args.reverse codeOverride s))
        | .Call (Sum.inr yulFunctionName) args        =>
          evalCall fuel' yulFunctionName codeOverride (reverse' (evalArgs fuel' args.reverse codeOverride s))
        | .Var id             => .ok (s, s[id]!)
        | .Lit val            => .ok (s, val)

  /--
    `exec` executs a single statement.
  -/
  def exec (fuel : Nat) (stmt : Stmt) (codeOverride : Option YulContract) (s : State) : Except Yul.Exception State :=
    match fuel, s with
    | 0, _ => .error .OutOfFuel
    | .succ _, .OutOfFuel => .ok .OutOfFuel
    | .succ _, .Checkpoint j => .ok (.Checkpoint j)
    | .succ fuel', .Ok _ _ =>
      match stmt with
        | .Block [] => .ok s
        | .Block (stmt :: stmts) =>
          match exec fuel' stmt codeOverride s with
            | .error e => .error e
            | .ok s₁@(.Ok _ _) => exec fuel' (.Block stmts) codeOverride s₁
            | .ok s₁ => .ok s₁

        | .Let vars exprOption =>
            match exprOption with
              | .none => .ok (List.foldr (λ var s ↦ s.insert var ⟨0⟩) s vars)
              | .some expr =>
                match expr with
                  | .Call (Sum.inl prim) args =>
                    execPrimCall fuel' prim vars (reverse' (evalArgs fuel' args.reverse codeOverride s))
                  | .Call (Sum.inr yulFunctionName) args =>
                    execCall fuel' yulFunctionName vars codeOverride (reverse' (evalArgs fuel' args.reverse codeOverride s))
                  | .Var identifier => .ok (s.insert vars.head! s[identifier]!) -- It should be safe to call head! here if the Yul code is parsed correctly.
                  | .Lit literal => .ok (s.insert vars.head! literal) -- It should be safe to call head! here if the Yul code is parsed correctly.

        | .If cond body =>
          match eval fuel' cond codeOverride s with
            | .error e => .error e
            | .ok (s, cond) =>
              if cond ≠ ⟨0⟩ then exec fuel' (.Block body) codeOverride s else .ok s

        -- "Expressions that are also statements (i.e. at the block level) have
        -- to evaluate to zero values."
        --
        -- (https://docs.soliditylang.org/en/latest/yul.html#restrictions-on-the-grammar)
        --
        -- Thus, we cannot have literals or variables on the RHS.
        | .ExprStmtCall expr =>
             match expr with
               | .Call (Sum.inl prim) args => execPrimCall fuel' prim [] (reverse' (evalArgs fuel' args.reverse codeOverride s))
               | .Call (Sum.inr f) args => execCall fuel' f [] codeOverride (reverse' (evalArgs fuel' args.reverse codeOverride s))
               | _ => .error .InvalidExpression -- This case should never occur because we cannot have literals or variables on the RHS, as noted above.

        | .Switch cond cases' default' =>
          match eval fuel' cond codeOverride s with
            | .error e => .error e
            | .ok (s₁, cond) =>
              match selectSwitchCase cond cases' with
              | .some stmts => exec fuel' (.Block stmts) codeOverride s₁
              | .none => exec fuel' (.Block default') codeOverride s₁

        -- A `Break` or `Continue` in the pre or post is a compiler error,
        -- so we assume it can't happen and don't modify the state in these
        -- cases. (https://docs.soliditylang.org/en/v0.8.23/yul.html#loops)
        | .For cond post body => (loop fuel' cond post body codeOverride s)
        | .Continue => .ok (🔁 s)
        | .Break => .ok (💔 s)
        | .Leave => .ok (🚪 s)

  /--
    `loop` executes a for-loop.
  -/
  def loop (fuel : Nat) (cond : Expr) (post body : List Stmt) (codeOverride : Option YulContract) (s : State) : Except Yul.Exception State :=
    match fuel with
      | 0 => .error .OutOfFuel
      | 1 => .error .OutOfFuel
      | fuel' + 1 + 1 =>
        match eval fuel' cond codeOverride (👌s) with
        | .error e => .error e
        | .ok (s₁, x) =>
          if x = ⟨0⟩
            then .ok (s₁✏️⟦s⟧?)
            else
              match exec fuel' (.Block body) codeOverride s₁ with
              | .error e => .error e
              | .ok s₂ =>
                match s₂ with
                  | .OutOfFuel                      => .ok (s₂✏️⟦s⟧?)
                  | .Checkpoint (.Break _ _)      => .ok (🧟s₂✏️⟦s⟧?)
                  | .Checkpoint (.Leave _ _)      => .ok (s₂✏️⟦s⟧?)
                  | .Checkpoint (.Continue _ _)
                  | _ =>
                    match exec fuel' (.Block post) codeOverride (🧟 s₂) with
                    | .error e => .error e
                    | .ok s₃ =>
                      let s₄ := s₃✏️⟦s⟧?
                      match exec fuel' (.For cond post body) codeOverride s₄ with
                      | .error e => .error e
                      | .ok s₅ =>
                        let s₆ := s₅✏️⟦s⟧?
                        .ok s₆
end

def execTopLevel (fuel : Nat) (stmt : Stmt) (s : State) : State :=
  match exec fuel stmt .none s with
    | .error .InvalidArguments => default
    | .error .NotEncodableRLP => default
    | .error .InvalidInstruction => default
    | .error .OutOfFuel => default
    | .error .StaticModeViolation => s -- Revert, note that we do not model charging gas in the Yul semantics
    | .error (.MissingContract _) => default
    | .error (.MissingContractFunction _) => default -- We do not model fallback functions
    | .error .InvalidExpression => default
    | .error .YulEXTCODESIZENotImplemented => default
    | .error .InvalidMemoryAccess => default
    | .error (.Revert _) => s
    | .error (.YulHalt s _) => s
    | .ok s => s

notation "🍄" => exec
notation "🌸" => eval

-- ============================================================================
--  GAS-ACCOUNTING YUL PRIMITIVE CALL BRIDGE (Layer 3)
-- ============================================================================

/-- Total dynamic + memory-expansion gas cost of a Yul primitive operation under `fork`. -/
def yulOpTotalGas (fork : EVM.Fork) (s : State) (prim : Operation .Yul) (args : List Literal) : ℕ :=
  yulPrimOpDynamicGas fork s prim args + yulMemoryExpansionGas s prim args

/-- Gas-accounting wrapper around `primCall`: short-circuits `.OutOfFuel` and `.Checkpoint` states
    like `primCall`, and otherwise deducts `yulOpTotalGas fork s₀ prim args` via `consumeYulGas`
    before executing `primCall fuel s₁ prim args`. -/
def primCallWithGas (fork : EVM.Fork) (fuel : ℕ) (s₀ : State)
    (prim : Operation .Yul) (args : List Literal) :
    Except Yul.Exception (State × List Literal) :=
  match fuel, s₀ with
  | 0, _ => .error .OutOfFuel
  | _, .OutOfFuel => .error .OutOfFuel
  | _, .Checkpoint j => .ok (.Checkpoint j, [⟨0⟩])
  | .succ _, .Ok _ _ => do
    let s₁ ← consumeYulGas s₀ (yulOpTotalGas fork s₀ prim args)
    primCall fuel s₁ prim args

/-- A `.Checkpoint` state short-circuits `primCallWithGas` without charging gas. -/
theorem primCallWithGas_checkpoint (fork : EVM.Fork) (fuel : ℕ) (j : Jump)
    (prim : Operation .Yul) (args : List Literal) :
    primCallWithGas fork (fuel + 1) (.Checkpoint j) prim args = .ok (.Checkpoint j, [⟨0⟩]) := rfl

/-- When an active `.Ok` state has `gasAvailable.toNat < yulOpTotalGas fork s₀ prim args`,
    `primCallWithGas` fails with `.error .OutOfFuel`. -/
theorem primCallWithGas_outOfFuel_of_lt (fork : EVM.Fork) (fuel : ℕ)
    (shared : EvmYul.SharedState .Yul) (store : VarStore)
    (prim : Operation .Yul) (args : List Literal)
    (hLt : shared.toMachineState.gasAvailable.toNat < yulOpTotalGas fork (.Ok shared store) prim args) :
    primCallWithGas fork (fuel + 1) (.Ok shared store) prim args = .error .OutOfFuel := by
  unfold primCallWithGas
  have hErr :
      consumeYulGas (.Ok shared store) (yulOpTotalGas fork (.Ok shared store) prim args) =
        .error .OutOfFuel :=
    (consumeYulGas_outOfFuel_iff (.Ok shared store)
      (yulOpTotalGas fork (.Ok shared store) prim args)).mpr hLt
  rw [hErr]
  rfl

/-- When an active `.Ok` state has sufficient gas (`yulOpTotalGas ≤ gasAvailable`),
    `primCallWithGas` deducts the exact operation gas and delegates to `primCall`. -/
theorem primCallWithGas_eq_primCall_of_le (fork : EVM.Fork) (fuel : ℕ)
    (shared : EvmYul.SharedState .Yul) (store : VarStore)
    (prim : Operation .Yul) (args : List Literal)
    (hLe : yulOpTotalGas fork (.Ok shared store) prim args ≤ shared.toMachineState.gasAvailable.toNat) :
    primCallWithGas fork (fuel + 1) (.Ok shared store) prim args =
      primCall (fuel + 1)
        ((State.Ok shared store).setMachineState
          { shared.toMachineState with
            gasAvailable := UInt256.ofNat
              (shared.toMachineState.gasAvailable.toNat -
                yulOpTotalGas fork (.Ok shared store) prim args) })
        prim args := by
  unfold primCallWithGas consumeYulGas
  simp [State.toMachineState, hLe, Bind.bind, Except.bind]

/-- Child `.Revert data` in `finishChildCallOutcome` rolls back world state to `s₀`, copies
    `data` to the output area, makes it the returndata, and pushes `0`. -/
theorem finishChildCallOutcome_revert_rolls_back {α : Type}
    (shared₀ : EvmYul.SharedState .Yul) (varstore : VarStore) (outOffset outSize : UInt256)
    (data : ByteArray) :
    finishChildCallOutcome (.Ok shared₀ varstore) varstore outOffset outSize
      (.error (.Revert data) : Except Yul.Exception (State × α)) =
    .ok (.Ok { shared₀ with
                memory := data.write 0 shared₀.memory outOffset.toNat (min outSize.toNat data.size)
                H_return := ByteArray.empty
                returnData := data } varstore, [⟨0⟩]) := by
  rfl

/-- Child `.StaticModeViolation` in `finishChildCallOutcome` rolls back world state to `s₀` and pushes `0`. -/
theorem finishChildCallOutcome_staticViolation_rolls_back {α : Type}
    (shared₀ : EvmYul.SharedState .Yul) (varstore : VarStore) (outOffset outSize : UInt256) :
    finishChildCallOutcome (.Ok shared₀ varstore) varstore outOffset outSize
      (.error .StaticModeViolation : Except Yul.Exception (State × α)) =
    .ok (.Ok { shared₀ with H_return := ByteArray.empty, returnData := ByteArray.empty } varstore, [⟨0⟩]) := by
  rfl

/-- Child `.InvalidInstruction` in `finishChildCallOutcome` rolls back world state to `s₀` and pushes `0`. -/
theorem finishChildCallOutcome_invalidInstruction_rolls_back {α : Type}
    (shared₀ : EvmYul.SharedState .Yul) (varstore : VarStore) (outOffset outSize : UInt256) :
    finishChildCallOutcome (.Ok shared₀ varstore) varstore outOffset outSize
      (.error .InvalidInstruction : Except Yul.Exception (State × α)) =
    .ok (.Ok { shared₀ with H_return := ByteArray.empty, returnData := ByteArray.empty } varstore, [⟨0⟩]) := by
  rfl

end Yul

end EvmYul
