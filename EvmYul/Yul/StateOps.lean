import EvmYul.Yul.State

namespace EvmYul

namespace Yul

namespace State

-- | Insert an (identifier, literal) pair into the varstore.
def insert (var : Identifier) (val : Literal) : Yul.State → Yul.State
  | (Ok sharedState store) => Ok sharedState (store.insert var val)
  | s => s

-- | Zip a list of variables with a list of literals and insert right-to-left.
def multifill (vars : List Identifier) (vals : List Literal) : Yul.State → Yul.State
  | s@(Ok _ _) => (List.zip vars vals).foldr (λ (var, val) s ↦ s.insert var val) s
  | s => s

/-- Initialize a list of variables to `0` in the varstore. -/
def zeroFill (vars : List Identifier) : Yul.State → Yul.State
  | s@(Ok _ _) => vars.foldr (λ var s ↦ s.insert var ⟨0⟩) s
  | s => s

-- | Overwrite the EvmYul.Yul.State state of some state.
def setSharedState (sharedState : EvmYul.SharedState .Yul) : Yul.State → Yul.State
  | Ok _ store => Ok sharedState store
  | s => s

def setMachineState (mstate : EvmYul.MachineState) : Yul.State → Yul.State
  | Ok sstate store => Ok {sstate with toMachineState := mstate} store
  | s => s

def setState (state : EvmYul.State .Yul) : Yul.State → Yul.State
  | Ok sstate store => Ok {sstate with toState := state} store
  | s => s

-- | Overwrite the varstore of some state.
def setStore (s s' : Yul.State) : Yul.State :=
  match s, s' with
    | (Ok sharedState _), (Ok _ store) => Ok sharedState store
    | s, _ => s

def setContinue : Yul.State → Yul.State
  | Ok sharedState store => Checkpoint (.Continue sharedState store)
  | s => s

def setBreak : Yul.State → Yul.State
  | Ok sharedState store => Checkpoint (.Break sharedState store)
  | s => s

def setLeave : Yul.State → Yul.State
  | Ok sharedState store => Checkpoint (.Leave sharedState store)
  | s => s

-- | Indicate that we've hit an infinite loop/ran out of fuel.
def diverge : Yul.State → Yul.State
  | Ok _ _ => .OutOfFuel
  | s => s

-- | Initialize return variables to `0` first, then bind function parameters in a fresh varstore.
def initcall (params rets : List Identifier) (args : List Literal) : Yul.State → Yul.State
  | s@(Ok _ _) =>
    let s₁ := (s.setStore default).zeroFill rets
    s₁.multifill params args
  | s => s

-- | Since it literally does not matter what happens if the state is non-Ok, we just use the default.
def mkOk : Yul.State → Yul.State
  | Checkpoint _ => default
  | s => s

-- | Helper function for `reviveJump`.
def revive : Jump → Yul.State
  | .Continue sharedState store => Ok sharedState store
  | .Break sharedState store => Ok sharedState store
  | .Leave sharedState store => Ok sharedState store

-- | Revive a saved state (sharedState, varstore), discarding top-level (sharedState, varstore).
--
-- Called after we've finished executing:
--    * A loop
--    * A function call
--
-- The compiler disallows top-level `Continue`s or `Break`s in function bodies,
-- thus it is safe to assume the state we're reviving is a checkpoint from the
-- expected flavor of `Jump`.
def reviveJump : Yul.State → Yul.State
  | Checkpoint c => revive c
  | s => s

-- | If s' is non-Ok, overwrite s with s'.
def overwrite? (s s' : Yul.State) : Yul.State :=
  match s' with
    | Ok _ _ => s
    | _ => s'

-- ============================================================================
--  STATE QUERIES
-- ============================================================================

/-- Look up the literal bound to `var` in the varstore, returning `none` if absent or `OutOfFuel`. -/
def lookup? (var : Identifier) : Yul.State → Option Literal
  | Ok _ store => store.lookup var
  | Checkpoint (.Continue _ store) => store.lookup var
  | Checkpoint (.Break _ store) => store.lookup var
  | Checkpoint (.Leave _ store) => store.lookup var
  | OutOfFuel => none

/-- Look up the literal bound to `var` in the varstore, defaulting to `0` if absent. -/
def lookup! (var : Identifier) (s : Yul.State) : Literal :=
  (s.lookup? var).getD ⟨0⟩

-- ============================================================================
--  STATE NOTATION
-- ============================================================================

def toSharedState : State → EvmYul.SharedState .Yul
  | Ok s _ => s
  | Checkpoint (.Continue s _) => s
  | Checkpoint (.Break s _) => s
  | Checkpoint (.Leave s _) => s
  | OutOfFuel => default

def executionEnv : State → EvmYul.ExecutionEnv .Yul
  | Ok s _ => s.executionEnv
  | Checkpoint (.Continue s _) => s.executionEnv
  | Checkpoint (.Break s _) => s.executionEnv
  | Checkpoint (.Leave s _) => s.executionEnv
  | OutOfFuel => default

def toMachineState : State → EvmYul.MachineState
  | Ok s _ => s.toMachineState
  | Checkpoint (.Continue s _) => s.toMachineState
  | Checkpoint (.Break s _) => s.toMachineState
  | Checkpoint (.Leave s _) => s.toMachineState
  | OutOfFuel => default

def toState : State → EvmYul.State .Yul
  | Ok s _ => s.toState
  | Checkpoint (.Continue s _) => s.toState
  | Checkpoint (.Break s _) => s.toState
  | Checkpoint (.Leave s _) => s.toState
  | OutOfFuel => default

def store : State → VarStore
  | Ok _ store => store
  | Checkpoint (.Continue _ store) => store
  | Checkpoint (.Break _ store) => store
  | Checkpoint (.Leave _ store) => store
  | OutOfFuel => default

-- | All state-related functions should be prefix operators so they can be read right-to-left.

-- Yul.State queries
-- notation:65 s:64"[" var "]!" => Yul.State.lookup! var s

/--
TODO - The notation is a bit of a remnant from EvmYul and it is unnecessarily overzaelous.
This should have been an instance of GetElem in the first place.

N.B. We also ignore the validity condition altogether for the time being.
-/
instance : GetElem Yul.State Identifier Literal (λ s idx ↦ idx ∈ s.store) where
  getElem s ident _ := s.lookup! ident

notation "❓" => Yul.State.isOutOfFuel

-- Yul.State transformers
notation:65 s:64 "⟦" var "↦" lit "⟧" => Yul.State.insert var lit s
notation:65 "🔁" s:64 => Yul.State.setContinue s
notation:65 "💔" s:64 => Yul.State.setBreak s
notation:65 "🚪" s:64 => Yul.State.setLeave s
notation:65 s:64 "🏪⟦" s' "⟧" => Yul.State.setStore s s'
notation:65 s:64 "🇪⟦" sharedState "⟧" => Yul.State.setSharedState sharedState s
notation:65 "🪫" s:64 => Yul.State.diverge s
notation:65 "👌" s:64 => Yul.State.mkOk s
notation:65 s:64 "☎️⟦" params "," rets "," args "⟧" => Yul.State.initcall params rets args s
notation:65 s:64 "✏️⟦" s' "⟧?"  => Yul.State.overwrite? s s'
notation:64 (priority := high) "🧟" s:max => Yul.State.reviveJump s

end State

end Yul

end EvmYul
