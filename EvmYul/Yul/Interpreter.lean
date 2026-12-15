import EvmYul.Yul.Ast
import EvmYul.Yul.State
import EvmYul.Yul.PrimOps
import EvmYul.Yul.StateOps
import EvmYul.Yul.SizeLemmas
import EvmYul.Yul.Exception
import EvmYul.Yul.MessageCallCombinator
import EvmYul.Yul.GasInterpreter
import EvmYul.PurePrecompiles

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
  | .ok (s, rets) =>
    if vars.length == rets.length then .ok (s.multifill vars rets)
    else .error .InvalidArguments
  | .error e => .error e

/-- Both memory ranges count toward the caller's `MSIZE`, even when no bytes are copied back. -/
def expandCallMemory
    (m : MachineState) (inOffset inSize outOffset outSize : UInt256) : MachineState :=
  let words := MachineState.M m.activeWords.toNat inOffset.toNat inSize.toNat
  { m with activeWords := .ofNat (MachineState.M words outOffset.toNat outSize.toNat) }

/-- Each child starts with empty memory and, per EIP-211, empty return data. -/
def childMachineState (parent : MachineState) : MachineState :=
  { (default : MachineState) with gasAvailable := parent.gasAvailable }

def callOutput (parent : MachineState) (outOffset outSize : UInt256)
    (data : ByteArray) : MachineState :=
  let m := writeBytes data 0 parent outOffset.toNat (min outSize.toNat data.size)
  { m with returnData := data, H_return := .empty }

def buildContractCallEmptyReturnState
    (s₀ : State) (accountMap₁ : Option (AccountMap .Yul)) (v : Literal) :
    Except Yul.Exception (State × List Literal) :=
  match s₀ with
  | .OutOfFuel => .error .OutOfFuel
  | .Checkpoint j => .ok (.Checkpoint j, [⟨0⟩])
  | .Ok sharedState₀ varstore =>
    let sharedState₁ := { sharedState₀ with
                            H_return := ByteArray.empty,
                            returnData := ByteArray.empty,
                            accountMap := accountMap₁.getD sharedState₀.accountMap }
    .ok (.Ok sharedState₁ varstore, [v])

/-- Restore `executionEnv` and replace `toMachineState` from `s₀` (whose `activeWords` already
includes both call memory ranges), and copy the bounded output slice from `s₂`. -/
def finishChildCallSuccess
    (s₀ s₂ : State) (varstore : VarStore) (outOffset outSize : UInt256) :
    Except Yul.Exception (State × List Literal) :=
  match s₀, s₂ with
  | .OutOfFuel, _ | _, .OutOfFuel => .error .OutOfFuel
  | .Checkpoint j, _ | _, .Checkpoint j => .ok (.Checkpoint j, [⟨0⟩])
  | .Ok sharedState₀ _, .Ok sharedState₂ _ =>
    let executionEnv₃ := restoreParentCallEnv sharedState₀.executionEnv sharedState₂.executionEnv
    let sharedState₃ := { sharedState₂ with
                            toMachineState := callOutput sharedState₀.toMachineState outOffset outSize sharedState₂.H_return,
                            executionEnv := executionEnv₃ }
    .ok (.Ok sharedState₃ varstore, [⟨1⟩])

/-- Roll back world state to `s₀` when a child message call reverts with `data`. Copy
`min(outSize, data.size)` bytes of `data` to parent memory at `outOffset`, set `returnData` to
`data` (EIP-140, EIP-211), and return `0`. -/
def finishChildCallRevert (s₀ : State) (outOffset outSize : UInt256) (data : ByteArray) :
    Except Yul.Exception (State × List Literal) :=
  match s₀ with
  | .OutOfFuel => .error .OutOfFuel
  | .Checkpoint j => .ok (.Checkpoint j, [⟨0⟩])
  | .Ok sharedState₀ varstore =>
    .ok (.Ok { sharedState₀ with toMachineState := callOutput sharedState₀.toMachineState outOffset outSize data }
      varstore, [⟨0⟩])

/-- Handle the outcome of a child message call across `.CALL`, `.STATICCALL`, `.CALLCODE`, and
`.DELEGATECALL`:
- Normal completion or `.YulHalt` restores the parent frame via `finishChildCallSuccess` and
  returns `1`.
- `.Revert data` rolls back world state to `s₀`, exposes `data` via `finishChildCallRevert`, and
  returns `0`.
- `.StaticModeViolation`, `.InvalidInstruction`, and `.InvalidMemoryAccess` (EIP-211
  `RETURNDATACOPY` past the end of return data) roll back world state to `s₀` with empty return
  data and return `0`.
Matches `res` first so `.error .OutOfFuel` reduces definitionally without inspecting `s₀`. -/
def finishChildCallOutcome {α : Type}
    (s₀ : State) (varstore : VarStore) (outOffset outSize : UInt256)
    (res : Except Yul.Exception (State × α)) :
    Except Yul.Exception (State × List Literal) :=
  match res with
  | .error (.YulHalt s₂ _) | .ok (s₂, _) =>
    finishChildCallSuccess s₀ s₂ varstore outOffset outSize
  | .error (.Revert data) =>
    finishChildCallRevert s₀ outOffset outSize data
  | .error .StaticModeViolation | .error .InvalidInstruction | .error .InvalidMemoryAccess =>
    buildContractCallEmptyReturnState s₀ .none ⟨0⟩
  | .error e => .error e

abbrev callMode? : Operation .Yul → Option YulCallMode
  | .CALL => .some .Call
  | .STATICCALL => .some .StaticCall
  | .CALLCODE => .some .CallCode
  | .DELEGATECALL => .some .DelegateCall
  | _ => .none

inductive PreparedCall where
  | early (res : Except Yul.Exception (State × List Literal))
  | dispatch (parent : State) (outOffset outSize : UInt256)
      (codeOverride : Option YulContract) (child : State)

def parseCallArgs (mode : YulCallMode) (args : List Literal) : Option YulCallParams :=
  match mode with
  | .Call | .CallCode =>
    match args with
    | [gas, addr, value, inOffset, inSize, outOffset, outSize] =>
      .some { gas, target := AccountAddress.ofUInt256 addr, value,
              inOffset, inSize, outOffset, outSize }
    | _ => .none
  | .DelegateCall | .StaticCall =>
    match args with
    | [gas, addr, inOffset, inSize, outOffset, outSize] =>
      .some { gas, target := AccountAddress.ofUInt256 addr, value := ⟨0⟩,
              inOffset, inSize, outOffset, outSize }
    | _ => .none

def computeCallAccountMap (mode : YulCallMode) (parentShared : SharedState .Yul)
    (callParams : YulCallParams) : Option (AccountMap .Yul) :=
  match mode with
  | .Call =>
    parentShared.accountMap.transferBalance .Yul
      parentShared.executionEnv.codeOwner callParams.target callParams.value
  | .CallCode =>
    let callerBalance :=
      (parentShared.accountMap.get? parentShared.executionEnv.codeOwner).option
        ⟨0⟩ (·.balance)
    if callerBalance < callParams.value then .none else .some parentShared.accountMap
  | .DelegateCall | .StaticCall => .some parentShared.accountMap

def prepareMessageCall
    (mode : YulCallMode) (sharedState : SharedState .Yul) (varstore : VarStore)
    (args : List Literal) : PreparedCall :=
  match parseCallArgs mode args with
  | .none => .early (.error .InvalidArguments)
  | .some callParams =>
    -- Per EIP-214 and Yellow Paper equation 159, only `CALL` with nonzero value violates static
    -- mode; `CALLCODE` transfers no value across accounts.
    if mode = .Call ∧ ¬sharedState.executionEnv.perm ∧ callParams.value ≠ ⟨0⟩ then
      .early (.error .StaticModeViolation)
    else
      let address := callParams.target
      let parentShared : SharedState .Yul :=
        { sharedState with
          toMachineState := expandCallMemory sharedState.toMachineState
            callParams.inOffset callParams.inSize callParams.outOffset callParams.outSize
          substate := sharedState.substate.addAccessedAccount address }
      let parent : State := .Ok parentShared varstore
      match computeCallAccountMap mode parentShared callParams with
      | .none => .early (buildContractCallEmptyReturnState parent .none ⟨0⟩)
      | .some accountMap₁ =>
        if parentShared.executionEnv.depth ≥ 1024 then
          .early (buildContractCallEmptyReturnState parent .none ⟨0⟩)
        else
          match PrecompiledContract.ofAddress? address with
          | .some .identity =>
            let calldata₁ :=
              parentShared.memory.readWithPadding callParams.inOffset.toNat callParams.inSize.toNat
            let out := PurePrecompiles.identityOutput calldata₁
            .early (.ok (.Ok { parentShared with
                toMachineState := callOutput parentShared.toMachineState
                  callParams.outOffset callParams.outSize out
                accountMap := if mode = .Call then accountMap₁ else parentShared.accountMap }
              varstore, [⟨1⟩]))
          | .some .expmod =>
            let calldata₁ :=
              parentShared.memory.readWithPadding callParams.inOffset.toNat callParams.inSize.toNat
            match PurePrecompiles.runYulExpMod calldata₁ with
            | .some out =>
              .early (.ok (.Ok { parentShared with
                  toMachineState := callOutput parentShared.toMachineState
                    callParams.outOffset callParams.outSize out
                  accountMap := if mode = .Call then accountMap₁ else parentShared.accountMap }
                varstore, [⟨1⟩]))
            | .none =>
              .early (buildContractCallEmptyReturnState parent .none ⟨0⟩)
          | .some _ =>
            .early (.error .InvalidInstruction)
          | .none =>
            match parentShared.accountMap.get? address with
            | .none =>
              .early (buildContractCallEmptyReturnState parent
                (if mode = .Call then .some accountMap₁ else .none) ⟨1⟩)
            | .some yulContract =>
              let calldata₁ :=
                parentShared.memory.readWithPadding callParams.inOffset.toNat callParams.inSize.toNat
              let executionEnv₁ :=
                { prepareChildCallEnv mode parentShared.executionEnv callParams calldata₁ with
                  code := yulContract.code }
              let sharedState₁ : SharedState .Yul :=
                { parentShared with
                  executionEnv := executionEnv₁
                  toMachineState := childMachineState parentShared.toMachineState
                  accountMap := accountMap₁ }
              let codeOverride : Option YulContract :=
                match mode with
                | .Call | .StaticCall => .none
                | .CallCode | .DelegateCall => .some yulContract.code
              .dispatch parent callParams.outOffset callParams.outSize codeOverride
                (.Ok sharedState₁ default)

/-- Returns the body of the first case whose literal equals `cond`, or `none`. -/
def selectSwitchCase (cond : Literal) : List (Literal × List Stmt) → Option (List Stmt)
  | [] => .none
  | (val, stmts) :: cases' =>
    if val = cond then .some stmts else selectSwitchCase cond cases'

mutual

def primCall (fuel : Nat) (s₀ : State) (prim : Operation .Yul) (args : List Literal) : Except Yul.Exception (State × List Literal) :=
  do
    match fuel, s₀ with
    | 0, _ => .error .OutOfFuel
    | _, .OutOfFuel => .error .OutOfFuel
    | _, .Checkpoint j => .ok (.Checkpoint j, [⟨0⟩])
    | .succ fuel₁, .Ok sharedState varstore =>
      if ¬s₀.executionEnv.perm ∧ prim ∈ [.CREATE, .CREATE2, .SSTORE, .SELFDESTRUCT, .LOG0, .LOG1, .LOG2, .LOG3, .LOG4, .TSTORE] then throw .StaticModeViolation
      match callMode? prim with
      | .some mode =>
        match prepareMessageCall mode sharedState varstore args with
        | .early res => res
        | .dispatch parent outOffset outSize codeOverride child =>
          finishChildCallOutcome parent varstore outOffset outSize
            (callDispatcher fuel₁ codeOverride child)
      | .none =>
        match step prim .none s₀ args with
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
                    code.functions.get? yulFunctionName
            match fOpt with
            | .none => .error (.MissingContractFunction (yulFunctionNameOption.getD ".none"))
            | .some f =>
              if f.params.length != args.length then
                .error .InvalidArguments
              else
                let s₁ := 👌 s.initcall f.params f.rets args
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
          let s₁ := 👌 s.initcall f.params f.rets []
          match exec fuel' (.Block f.body) codeOverride s₁ with
          | .error e => .error e
          | .ok s₂ =>
            let s₃ := s₂.reviveJump.overwrite? s |>.setStore s
            .ok (s₃, List.map s₂.lookup! f.rets)

  -- Safe to call `List.head!` on return values, because the compiler throws an
  -- error when coarity is > 0 in (1) and when coarity is > 1 in all other
  -- cases.

  def evalPrimCall (fuel : Nat) (prim : PrimOp) : Except Yul.Exception (State × List Literal) → Except Yul.Exception (State × Literal)
    | .ok (s, args) => head' (primCall fuel s prim args)
    | .error e => .error e

  def evalCall (fuel : Nat) (f : YulFunctionName) (codeOverride : Option YulContract) : Except Yul.Exception (State × List Literal) → Except Yul.Exception (State × Literal)
    | .ok (s, args) =>
      match fuel with
      | 0 => .error .OutOfFuel
      | .succ fuel' => head' (call fuel' args f codeOverride s)
    | .error e => .error e

  def execPrimCall (fuel : Nat) (prim : PrimOp) (vars : List Identifier) : Except Yul.Exception (State × List Literal) → Except Yul.Exception State
    | .ok (s, args) => multifill' vars (primCall fuel s prim args)
    | .error e => .error e

  def execCall (fuel : Nat) (yulFunctionName : YulFunctionName) (vars : List Identifier) (codeOverride : Option YulContract) : Except Yul.Exception (State × List Literal) → Except Yul.Exception State
    | .ok (s, args) =>
      match fuel with
      | 0 => .error .OutOfFuel
      | .succ fuel' => multifill' vars (call fuel' args yulFunctionName codeOverride s)
    | .error e => .error e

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

        | .Let vars .none =>
          .ok (s.zeroFill vars)
        | .Let vars (.some expr) | .Assign vars expr =>
          match expr with
            | .Call (Sum.inl prim) args =>
              execPrimCall fuel' prim vars (reverse' (evalArgs fuel' args.reverse codeOverride s))
            | .Call (Sum.inr yulFunctionName) args =>
              execCall fuel' yulFunctionName vars codeOverride (reverse' (evalArgs fuel' args.reverse codeOverride s))
            | .Var identifier =>
              match vars with
              | [v] => .ok (s.insert v s[identifier]!)
              | _ => .error .InvalidArguments
            | .Lit literal =>
              match vars with
              | [v] => .ok (s.insert v literal)
              | _ => .error .InvalidArguments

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

        -- solc and `checkStmt` reject `break` and `continue` in the initializer and in the post
        -- block. For such code this interpreter does not follow Yul: the jump passes out of this
        -- loop and acts on the enclosing loop, or ends the call when no loop encloses it.
        | .For [] cond post body => loop fuel' cond post body codeOverride s
        -- The Yul specification gives a loop with an initializer the meaning of this block
        -- ("Scoping Rules", https://docs.soliditylang.org/en/latest/yul.html#scoping-rules).
        | .For (st :: sts) cond post body =>
          exec fuel' (.Block (st :: sts ++ [.For [] cond post body])) codeOverride s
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
                      match exec fuel' (.For [] cond post body) codeOverride s₄ with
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
def yulOpTotalGas (fork : EVM.Fork) (s : State) (prim : Operation .Yul) (args : List Literal) : Nat :=
  yulPrimOpDynamicGas fork s prim args + yulMemoryExpansionGas s prim args

/-- Gas-accounting wrapper around `primCall`: short-circuits `.OutOfFuel` and `.Checkpoint` states
    like `primCall`, and otherwise deducts `yulOpTotalGas fork s₀ prim args` via `consumeYulGas`
    before executing `primCall fuel s₁ prim args`. -/
def primCallWithGas (fork : EVM.Fork) (fuel : Nat) (s₀ : State)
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
theorem primCallWithGas_checkpoint (fork : EVM.Fork) (fuel : Nat) (j : Jump)
    (prim : Operation .Yul) (args : List Literal) :
    primCallWithGas fork (fuel + 1) (.Checkpoint j) prim args = .ok (.Checkpoint j, [⟨0⟩]) := rfl

/-- When an active `.Ok` state has `gasAvailable.toNat < yulOpTotalGas fork s₀ prim args`,
    `primCallWithGas` fails with `.error .OutOfFuel`. -/
theorem primCallWithGas_outOfFuel_of_lt (fork : EVM.Fork) (fuel : Nat)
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
theorem primCallWithGas_eq_primCall_of_le (fork : EVM.Fork) (fuel : Nat)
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

private theorem callDispatcher_ok (fuel : Nat) (codeOverride : Option YulContract)
    (shared : EvmYul.SharedState .Yul) (store : VarStore) :
    callDispatcher (fuel + 1) codeOverride (.Ok shared store) =
      match exec fuel (.Block [shared.executionEnv.code.dispatcher]) codeOverride (.Ok shared default) with
      | .error e => .error e
      | .ok s₂ => .ok (s₂.reviveJump.overwrite? (.Ok shared store) |>.setStore (.Ok shared store), []) := by
  rw [callDispatcher.eq_def]
  rfl

private theorem exec_block_cons (fuel : Nat) (st : Stmt) (sts : List Stmt)
    (codeOverride : Option YulContract) (shared : EvmYul.SharedState .Yul) (store : VarStore) :
    exec (fuel + 1) (.Block (st :: sts)) codeOverride (.Ok shared store) =
      match exec fuel st codeOverride (.Ok shared store) with
      | .error e => .error e
      | .ok s₁@(.Ok _ _) => exec fuel (.Block sts) codeOverride s₁
      | .ok s₁ => .ok s₁ := by
  rw [exec.eq_def]

private theorem evalArgs_nil (fuel : Nat) (codeOverride : Option YulContract) (s : State) :
    evalArgs (fuel + 1) [] codeOverride s = .ok (s, []) := by
  rw [evalArgs.eq_def]

private theorem evalArgs_lit_cons (fuel : Nat) (v : Literal) (rest : List Expr)
    (codeOverride : Option YulContract) (s : State) :
    evalArgs (fuel + 2) (.Lit v :: rest) codeOverride s =
      cons' v (evalArgs fuel rest codeOverride s) := by
  rw [evalArgs.eq_def]
  dsimp only
  rw [eval.eq_def, evalTail.eq_def]

private theorem exec_sstore_ok (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : VarStore)
    (codeOverride : Option YulContract) (slot val : UInt256)
    (hPerm : shared.executionEnv.perm = true) :
    exec (fuel + 6) (.ExprStmtCall (.Call (.inl .SSTORE) [.Lit slot, .Lit val]))
      codeOverride (.Ok shared store) =
    .ok (.Ok { shared with toState := shared.toState.sstore slot val } store) := by
  rw [exec.eq_def]
  dsimp only [List.reverse, List.reverseAux]
  rw [evalArgs_lit_cons, evalArgs_lit_cons, evalArgs_nil]
  dsimp only [cons', reverse', List.reverse, List.reverseAux]
  rw [execPrimCall.eq_def]; dsimp only
  rw [primCall.eq_def]
  simp only [State.executionEnv, hPerm, not_true_eq_false, false_and, ↓reduceIte]
  rfl

private theorem exec_sstore_staticViolation (fuel : Nat) (shared : EvmYul.SharedState .Yul)
    (store : VarStore) (codeOverride : Option YulContract) (slot val : UInt256)
    (hPerm : shared.executionEnv.perm = false) :
    exec (fuel + 6) (.ExprStmtCall (.Call (.inl .SSTORE) [.Lit slot, .Lit val]))
      codeOverride (.Ok shared store) =
    .error .StaticModeViolation := by
  rw [exec.eq_def]
  dsimp only [List.reverse, List.reverseAux]
  rw [evalArgs_lit_cons, evalArgs_lit_cons, evalArgs_nil]
  dsimp only [cons', reverse', List.reverse, List.reverseAux]
  rw [execPrimCall.eq_def]; dsimp only
  rw [primCall.eq_def]
  simp only [State.executionEnv, hPerm, Bool.false_eq_true, not_false_eq_true,
    List.mem_cons, true_or, or_true, and_self, ↓reduceIte]
  rfl

private theorem exec_mstore8_ok (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : VarStore)
    (codeOverride : Option YulContract) (pos val : UInt256) :
    exec (fuel + 6) (.ExprStmtCall (.Call (.inl .MSTORE8) [.Lit pos, .Lit val]))
      codeOverride (.Ok shared store) =
    .ok (.Ok { shared with toMachineState := shared.toMachineState.mstore8 pos val } store) := by
  rw [exec.eq_def]
  dsimp only [List.reverse, List.reverseAux]
  rw [evalArgs_lit_cons, evalArgs_lit_cons, evalArgs_nil]
  dsimp only [cons', reverse', List.reverse, List.reverseAux]
  rw [execPrimCall.eq_def]; dsimp only
  rw [primCall.eq_def]
  simp only [List.mem_cons, List.not_mem_nil, Operation.StackMemFlow.injEq, reduceCtorEq,
    or_self, and_false, ↓reduceIte]
  rfl

private theorem exec_revert (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : VarStore)
    (codeOverride : Option YulContract) (off len : UInt256) :
    exec (fuel + 6) (.ExprStmtCall (.Call (.inl .REVERT) [.Lit off, .Lit len]))
      codeOverride (.Ok shared store) =
    .error (.Revert (shared.toMachineState.memory.readWithPadding off.toNat len.toNat)) := by
  rw [exec.eq_def]
  dsimp only [List.reverse, List.reverseAux]
  rw [evalArgs_lit_cons, evalArgs_lit_cons, evalArgs_nil]
  dsimp only [cons', reverse', List.reverse, List.reverseAux]
  rw [execPrimCall.eq_def]; dsimp only
  rw [primCall.eq_def]
  simp only [List.mem_cons, List.not_mem_nil, Operation.System.injEq, reduceCtorEq,
    or_self, and_false, ↓reduceIte]
  rfl

private theorem exec_invalid (fuel : Nat) (shared : EvmYul.SharedState .Yul) (store : VarStore)
    (codeOverride : Option YulContract) :
    exec (fuel + 2) (.ExprStmtCall (.Call (.inl .INVALID) []))
      codeOverride (.Ok shared store) =
    .error .InvalidInstruction := by
  rw [exec.eq_def]
  dsimp only [List.reverse, List.reverseAux]
  rw [evalArgs_nil]
  dsimp only [reverse', List.reverse, List.reverseAux]
  rw [execPrimCall.eq_def]; dsimp only
  rw [primCall.eq_def]
  simp only [List.mem_cons, List.not_mem_nil, Operation.System.injEq, reduceCtorEq,
    or_self, and_false, ↓reduceIte]
  rfl

private theorem exec_returndatacopy_oob (fuel : Nat) (shared : EvmYul.SharedState .Yul)
    (store : VarStore) (codeOverride : Option YulContract) (mstart rstart len : UInt256)
    (hOob : rstart.toNat + len.toNat > shared.toMachineState.returnData.size) :
    exec (fuel + 8) (.ExprStmtCall (.Call (.inl .RETURNDATACOPY) [.Lit mstart, .Lit rstart, .Lit len]))
      codeOverride (.Ok shared store) =
    .error .InvalidMemoryAccess := by
  rw [exec.eq_def]
  dsimp only [List.reverse, List.reverseAux]
  rw [evalArgs_lit_cons, evalArgs_lit_cons, evalArgs_lit_cons, evalArgs_nil]
  dsimp only [cons', reverse', List.reverse, List.reverseAux]
  rw [execPrimCall.eq_def]; dsimp only
  rw [primCall.eq_def]
  simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, or_self, and_false, ↓reduceIte]
  change multifill' [] (match (if rstart.toNat + len.toNat > shared.toMachineState.returnData.size then
      Except.error Exception.InvalidMemoryAccess
    else
      Except.ok ((State.Ok shared store).setMachineState
        (shared.toMachineState.returndatacopy mstart rstart len), none)) with
    | .ok (s, lit) => .ok (s, lit.toList)
    | .error e => .error e) = _
  simp only [hOob, ↓reduceIte]
  rfl

/-- A `.CALL` with zero value into a contract whose dispatcher writes storage (`sstore(0, 1)`),
writes one byte (`mstore8(0, 7)`), and executes `revert(0, 1)` rolls back `accountMap` and
`substate` while keeping `AccountAddress.ofUInt256 addrArg` in `accessedAccounts` and expanded
`activeWords`, copies `min outSize.toNat 1` bytes of `#[7]` at `outOffset`, sets
`returnData := ⟨#[7]⟩` and `H_return := .empty`, and returns `[⟨0⟩]`. -/
theorem primCall_call_child_revert_rolls_back
    (fuel : Nat) (shared₀ : EvmYul.SharedState .Yul) (varstore : VarStore)
    (gasArg addrArg inOffset inSize outOffset outSize : UInt256)
    (yulContract : Account .Yul)
    (hPerm : shared₀.executionEnv.perm = true)
    (hDepth : shared₀.executionEnv.depth < 1024)
    (hNotPrecompile : PrecompiledContract.ofAddress? (AccountAddress.ofUInt256 addrArg) = none)
    (hTarget : shared₀.accountMap.get? (AccountAddress.ofUInt256 addrArg) = some yulContract)
    (hCode : yulContract.code.dispatcher = .Block [
      .ExprStmtCall (.Call (.inl .SSTORE) [.Lit ⟨0⟩, .Lit ⟨1⟩]),
      .ExprStmtCall (.Call (.inl .MSTORE8) [.Lit ⟨0⟩, .Lit ⟨7⟩]),
      .ExprStmtCall (.Call (.inl .REVERT) [.Lit ⟨0⟩, .Lit ⟨1⟩])
    ]) :
    primCall (fuel + 12) (.Ok shared₀ varstore) .CALL
      [gasArg, addrArg, ⟨0⟩, inOffset, inSize, outOffset, outSize] =
    .ok (.Ok { shared₀ with
                substate := shared₀.substate.addAccessedAccount (AccountAddress.ofUInt256 addrArg)
                activeWords := .ofNat (MachineState.M
                  (MachineState.M shared₀.activeWords.toNat inOffset.toNat inSize.toNat)
                  outOffset.toNat outSize.toNat)
                memory := (⟨#[7]⟩ : ByteArray).write 0 shared₀.memory outOffset.toNat
                  (min outSize.toNat 1)
                H_return := ByteArray.empty
                returnData := ⟨#[7]⟩ } varstore, [⟨0⟩]) := by
  have hDepth' : ¬ shared₀.executionEnv.depth ≥ 1024 := Nat.not_le_of_lt hDepth
  have hData :
      ((⟨#[UInt8.ofNat (⟨7⟩ : UInt256).toNat]⟩ : ByteArray).write 0
        (default : MachineState).memory (⟨0⟩ : UInt256).toNat 1).readWithPadding
        (⟨0⟩ : UInt256).toNat (⟨1⟩ : UInt256).toNat = ⟨#[7]⟩ := by
    decide
  rw [primCall.eq_def]
  simp only [prepareMessageCall, computeCallAccountMap, parseCallArgs, AccountMap.transferBalance,
    hDepth', hNotPrecompile, hTarget, Operation.System.injEq, List.mem_cons, List.not_mem_nil,
    reduceCtorEq, or_self, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
  rw [callDispatcher_ok, hCode, exec_block_cons, exec_block_cons]
  rw [show fuel + 8 = (fuel + 2) + 6 from by omega, exec_sstore_ok _ _ _ _ _ _ (by exact hPerm)]
  dsimp only
  rw [exec_block_cons]
  rw [show fuel + 7 = (fuel + 1) + 6 from by omega, exec_mstore8_ok]
  dsimp only
  rw [exec_block_cons, exec_revert]
  simp only [MachineState.mstore8, writeBytes, childMachineState, hData,
    finishChildCallOutcome, finishChildCallRevert, callOutput, expandCallMemory]
  rfl

/-- A `.STATICCALL` into a contract whose dispatcher executes `sstore(0, 1)` rolls back to the
caller's state with expanded `activeWords`, warmed `accessedAccounts`, empty `returnData` and
`H_return`, and returns `[⟨0⟩]`. -/
theorem primCall_staticCall_child_staticViolation_rolls_back
    (fuel : Nat) (shared₀ : EvmYul.SharedState .Yul) (varstore : VarStore)
    (gasArg addrArg inOffset inSize outOffset outSize : UInt256)
    (yulContract : Account .Yul)
    (hDepth : shared₀.executionEnv.depth < 1024)
    (hNotPrecompile : PrecompiledContract.ofAddress? (AccountAddress.ofUInt256 addrArg) = none)
    (hTarget : shared₀.accountMap.get? (AccountAddress.ofUInt256 addrArg) = some yulContract)
    (hCode : yulContract.code.dispatcher =
      .ExprStmtCall (.Call (.inl .SSTORE) [.Lit ⟨0⟩, .Lit ⟨1⟩])) :
    primCall (fuel + 9) (.Ok shared₀ varstore) .STATICCALL
      [gasArg, addrArg, inOffset, inSize, outOffset, outSize] =
    .ok (.Ok { shared₀ with
                substate := shared₀.substate.addAccessedAccount (AccountAddress.ofUInt256 addrArg)
                activeWords := .ofNat (MachineState.M
                  (MachineState.M shared₀.activeWords.toNat inOffset.toNat inSize.toNat)
                  outOffset.toNat outSize.toNat)
                H_return := ByteArray.empty
                returnData := ByteArray.empty } varstore, [⟨0⟩]) := by
  have hDepth' : ¬ shared₀.executionEnv.depth ≥ 1024 := Nat.not_le_of_lt hDepth
  rw [primCall.eq_def]
  simp only [prepareMessageCall, computeCallAccountMap, parseCallArgs, hDepth', hNotPrecompile, hTarget,
    Operation.System.injEq, List.mem_cons, List.not_mem_nil, reduceCtorEq, or_self,
    false_and, and_false, ↓reduceIte]
  rw [callDispatcher_ok, hCode, exec_block_cons]
  rw [exec_sstore_staticViolation _ _ _ _ _ _ rfl]
  rfl

/-- A `.CALL` with zero value into a contract whose dispatcher executes `sstore(0, 1)` then
`invalid()` rolls back to the caller's state with expanded `activeWords`, warmed
`accessedAccounts`, empty `returnData` and `H_return`, and returns `[⟨0⟩]`. -/
theorem primCall_call_child_invalidInstruction_rolls_back
    (fuel : Nat) (shared₀ : EvmYul.SharedState .Yul) (varstore : VarStore)
    (gasArg addrArg inOffset inSize outOffset outSize : UInt256)
    (yulContract : Account .Yul)
    (hDepth : shared₀.executionEnv.depth < 1024)
    (hNotPrecompile : PrecompiledContract.ofAddress? (AccountAddress.ofUInt256 addrArg) = none)
    (hTarget : shared₀.accountMap.get? (AccountAddress.ofUInt256 addrArg) = some yulContract)
    (hCode : yulContract.code.dispatcher = .Block [
      .ExprStmtCall (.Call (.inl .SSTORE) [.Lit ⟨0⟩, .Lit ⟨1⟩]),
      .ExprStmtCall (.Call (.inl .INVALID) [])
    ]) :
    primCall (fuel + 10) (.Ok shared₀ varstore) .CALL
      [gasArg, addrArg, ⟨0⟩, inOffset, inSize, outOffset, outSize] =
    .ok (.Ok { shared₀ with
                substate := shared₀.substate.addAccessedAccount (AccountAddress.ofUInt256 addrArg)
                activeWords := .ofNat (MachineState.M
                  (MachineState.M shared₀.activeWords.toNat inOffset.toNat inSize.toNat)
                  outOffset.toNat outSize.toNat)
                H_return := ByteArray.empty
                returnData := ByteArray.empty } varstore, [⟨0⟩]) := by
  have hDepth' : ¬ shared₀.executionEnv.depth ≥ 1024 := Nat.not_le_of_lt hDepth
  rw [primCall.eq_def]
  simp only [prepareMessageCall, computeCallAccountMap, parseCallArgs, AccountMap.transferBalance,
    hDepth', hNotPrecompile, hTarget, Operation.System.injEq, List.mem_cons, List.not_mem_nil,
    reduceCtorEq, or_self, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
  rw [callDispatcher_ok, hCode, exec_block_cons, exec_block_cons]
  cases hPerm : shared₀.executionEnv.perm
  · rw [exec_sstore_staticViolation _ _ _ _ _ _ (by exact hPerm)]
    rfl
  · rw [exec_sstore_ok _ _ _ _ _ _ (by exact hPerm)]
    dsimp only
    rw [exec_block_cons]
    rw [show fuel + 5 = (fuel + 3) + 2 from by omega, exec_invalid]
    rfl

/-- A `.CALL` with zero value into a contract whose dispatcher executes `sstore(0, 1)` then
`returndatacopy(0, 0, 1)` (EIP-211 read past the empty child return data buffer) rolls back to the
caller's state with expanded `activeWords`, warmed `accessedAccounts`, empty `returnData` and
`H_return`, and returns `[⟨0⟩]`. -/
theorem primCall_call_child_invalidMemoryAccess_rolls_back
    (fuel : Nat) (shared₀ : EvmYul.SharedState .Yul) (varstore : VarStore)
    (gasArg addrArg inOffset inSize outOffset outSize : UInt256)
    (yulContract : Account .Yul)
    (hDepth : shared₀.executionEnv.depth < 1024)
    (hNotPrecompile : PrecompiledContract.ofAddress? (AccountAddress.ofUInt256 addrArg) = none)
    (hTarget : shared₀.accountMap.get? (AccountAddress.ofUInt256 addrArg) = some yulContract)
    (hCode : yulContract.code.dispatcher = .Block [
      .ExprStmtCall (.Call (.inl .SSTORE) [.Lit ⟨0⟩, .Lit ⟨1⟩]),
      .ExprStmtCall (.Call (.inl .RETURNDATACOPY) [.Lit ⟨0⟩, .Lit ⟨0⟩, .Lit ⟨1⟩])
    ]) :
    primCall (fuel + 13) (.Ok shared₀ varstore) .CALL
      [gasArg, addrArg, ⟨0⟩, inOffset, inSize, outOffset, outSize] =
    .ok (.Ok { shared₀ with
                substate := shared₀.substate.addAccessedAccount (AccountAddress.ofUInt256 addrArg)
                activeWords := .ofNat (MachineState.M
                  (MachineState.M shared₀.activeWords.toNat inOffset.toNat inSize.toNat)
                  outOffset.toNat outSize.toNat)
                H_return := ByteArray.empty
                returnData := ByteArray.empty } varstore, [⟨0⟩]) := by
  have hDepth' : ¬ shared₀.executionEnv.depth ≥ 1024 := Nat.not_le_of_lt hDepth
  rw [primCall.eq_def]
  simp only [prepareMessageCall, computeCallAccountMap, parseCallArgs, AccountMap.transferBalance,
    hDepth', hNotPrecompile, hTarget, Operation.System.injEq, List.mem_cons, List.not_mem_nil,
    reduceCtorEq, or_self, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
  rw [callDispatcher_ok, hCode, exec_block_cons, exec_block_cons]
  cases hPerm : shared₀.executionEnv.perm
  · rw [show fuel + 9 = (fuel + 3) + 6 from by omega,
      exec_sstore_staticViolation _ _ _ _ _ _ (by exact hPerm)]
    rfl
  · rw [show fuel + 9 = (fuel + 3) + 6 from by omega, exec_sstore_ok _ _ _ _ _ _ (by exact hPerm)]
    dsimp only
    rw [exec_block_cons]
    rw [exec_returndatacopy_oob]
    · rfl
    · exact Nat.zero_lt_one

-- ============================================================================
--  SYMBOLIC CONTROL-FLOW TRANSITION LEMMAS
-- ============================================================================

/-- Any statement executed from a `.Checkpoint` state short-circuits immediately. -/
theorem exec_checkpoint (fuel : Nat) (stmt : Stmt) (codeOverride : Option YulContract) (j : Jump) :
    exec (fuel + 1) stmt codeOverride (.Checkpoint j) = .ok (.Checkpoint j) := by
  rw [exec.eq_def]

/-- A block whose leading statement produces a `.Checkpoint` skips all remaining statements. -/
theorem exec_block_short_circuit_checkpoint (fuel : Nat) (st : Stmt) (sts : List Stmt)
    (codeOverride : Option YulContract) (shared : EvmYul.SharedState .Yul) (store : VarStore)
    (j : Jump) (h : exec fuel st codeOverride (.Ok shared store) = .ok (.Checkpoint j)) :
    exec (fuel + 1) (.Block (st :: sts)) codeOverride (.Ok shared store) = .ok (.Checkpoint j) := by
  rw [exec_block_cons, h]

/-- A `switch` whose condition matches a case branch runs that branch as a block. -/
theorem switch_selected (fuel : Nat) (cond : Expr) (cases' : List (Literal × List Stmt))
    (default' : List Stmt) (codeOverride : Option YulContract)
    (shared : EvmYul.SharedState .Yul) (store : VarStore)
    (s₁ : State) (v : Literal) (branch : List Stmt)
    (hEval : eval fuel cond codeOverride (.Ok shared store) = .ok (s₁, v))
    (hSelect : selectSwitchCase v cases' = .some branch) :
    exec (fuel + 1) (.Switch cond cases' default') codeOverride (.Ok shared store) =
      exec fuel (.Block branch) codeOverride s₁ := by
  rw [exec.eq_def]
  dsimp only
  rw [hEval]
  dsimp only
  rw [hSelect]

/-- A `leave` inside a `for`-loop body exits the loop while preserving the `.Leave` checkpoint. -/
theorem loop_leave (fuel : Nat) (cond : Expr) (post body : List Stmt)
    (codeOverride : Option YulContract)
    (shared shared₂ : EvmYul.SharedState .Yul) (store store₂ : VarStore)
    (s₁ : State) (x : Literal)
    (hCond : eval fuel cond codeOverride (.Ok shared store) = .ok (s₁, x))
    (hNe : x ≠ ⟨0⟩)
    (hBody : exec fuel (.Block body) codeOverride s₁ = .ok (.Checkpoint (.Leave shared₂ store₂))) :
    loop (fuel + 2) cond post body codeOverride (.Ok shared store) =
      .ok (.Checkpoint (.Leave shared₂ store₂)) := by
  rw [loop.eq_def]
  dsimp only [State.mkOk]
  rw [hCond]
  dsimp only
  rw [ite_eq_right hNe, hBody]
  rfl

/-- A function body ending in a `.Leave` checkpoint restores the caller's varstore and returns
the callee's return-variable values from the checkpoint store. -/
theorem call_leave (fuel : Nat) (args : List Literal) (fn : YulFunctionName)
    (codeOverride : Option YulContract)
    (shared shared₂ : EvmYul.SharedState .Yul) (store store₂ : VarStore)
    (yulContract : Account .Yul) (f : FunctionDefinition)
    (hOwner : shared.accountMap.get? shared.executionEnv.codeOwner = .some yulContract)
    (hFn : (codeOverride.getD yulContract.code).functions.get? fn = .some f)
    (hArity : f.params.length = args.length)
    (hBody : exec fuel (.Block f.body) codeOverride
      (👌 ((State.Ok shared store).initcall f.params f.rets args)) =
        .ok (.Checkpoint (.Leave shared₂ store₂))) :
    call (fuel + 1) args (.some fn) codeOverride (.Ok shared store) =
      .ok (.Ok shared₂ store, List.map (State.Ok shared₂ store₂).lookup! f.rets) := by
  rw [call.eq_def]
  dsimp only
  rw [hOwner]
  dsimp only
  rw [hFn]
  dsimp only
  have hArity' : ¬ ((f.params.length != args.length) = true) := by
    rw [hArity]
    simp
  rw [ite_eq_right hArity', hBody]
  rfl

end Yul

end EvmYul
