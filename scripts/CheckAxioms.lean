import Lean.Environment
import Lean.Util.FoldConsts

/-!
# Axiom and safety gate for `EVMYulLean`

Loads compiled `.olean` files for `EvmYul` and `Conform.MultiFork` with empty options (so no
`initialize` hooks execute) and runs Tarjan's SCC traversal over `ConstantInfo.getUsedConstantsAsSet`.

- Every public theorem in any `EvmYul*` or `Conform.MultiFork*` module in the import closure must
  depend only on `propext`, `Classical.choice`, and `Quot.sound`, and must have zero `unsafe` or
  `.partial` transitive dependencies.
- Every declaration (including private lemmas and definitions) in proof, spec, and metaspec modules
  must depend only on those three allowed axioms.
- Every critical soundness theorem listed in `requiredTheorems` must exist and pass both checks.
-/

set_option autoImplicit false

open Lean

namespace CheckAxioms

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def requiredTheorems : Array Name := #[
  `EvmYul.SpongeHash.Keccak256.keccak256_eq_fast,
  `EvmYul.fromBytes'_eq_fast,
  `EvmYul.toBytes'_eq_fast,
  `EvmYul.SpongeHash.Keccak256.keccak256_eq_fips202,
  `EvmYul.SpongeHash.Fips202.keccakP_eq_alg7,
  `EvmYul.Specs.keccak256MemorySlice_eq_machineState,
  `EvmYul.Specs.machine_keccak256_result,
  `EvmYul.Yul.exec_equiv_execStrict,
  `EvmYul.Yul.call_equiv_callStrict,
  `EvmYul.EVM.Proof.Υ_total_iff_UpsilonExec
]

def isTargetModule (mod : Name) : Bool :=
  (`EvmYul).isPrefixOf mod || (`Conform.MultiFork).isPrefixOf mod

def isProofOrSpecModule (mod : Name) : Bool :=
  (`EvmYul.Proof).isPrefixOf mod ||
  (`EvmYul.Yul.Proof).isPrefixOf mod ||
  (`EvmYul.EVM.Proof).isPrefixOf mod ||
  (`EvmYul.Specs).isPrefixOf mod ||
  (`EvmYul.MetaSpecs).isPrefixOf mod ||
  mod == `EvmYul.SpongeHash.Keccak256Proof ||
  (`EvmYul.SpongeHash.Fips202).isPrefixOf mod ||
  mod == `EvmYul.Yul.ScopingEquiv ||
  mod == `EvmYul.Yul.WellScoped ||
  mod == `EvmYul.EVM.PragueOsakaSpecs ||
  (`Conform.MultiFork).isPrefixOf mod

def moduleData (env : Environment) (name : Name) : Except String ModuleData := do
  let some idx := env.getModuleIdx? name | throw s!"module {name} was not imported"
  return env.header.moduleData[idx.toNat]!

def importClosure (env : Environment) (roots : Array Name) : Except String NameSet := do
  let mut visited : NameSet := {}
  let mut pending := roots.toList
  while let name :: rest := pending do
    pending := rest
    if visited.contains name then continue
    let data ← moduleData env name
    visited := visited.insert name
    for dep in data.imports do
      pending := dep.module :: pending
  return visited

structure Dependencies where
  axioms : NameSet := {}
  unsafes : NameSet := {}
  deriving Inhabited

structure AxiomSearch where
  found : NameMap Dependencies := {}
  stack : Array Name := #[]
  position : NameMap Nat := {}

private def isUnsafeOrPartial : ConstantInfo → Bool
  | .defnInfo d => d.safety != .safe
  | c => c.isUnsafe

partial def searchAxioms (env : Environment) (name : Name) :
    StateM AxiomSearch (Dependencies × Nat) := do
  let own := (← get).stack.size
  modify fun s => { s with stack := s.stack.push name, position := s.position.insert name own }
  let info? := env.find? name
  let mut axioms : NameSet := if info? matches some (.axiomInfo _) | none then {name} else {}
  let mut unsafes : NameSet := if info?.any isUnsafeOrPartial then {name} else {}
  let mut least := own
  for dep in (info?.map (·.getUsedConstantsAsSet)).getD {} do
    let s ← get
    if let some known := s.found.find? dep then
      axioms := axioms ++ known.axioms
      unsafes := unsafes ++ known.unsafes
    else if let some index := s.position.find? dep then
      least := min least index
    else
      let (reached, index) ← searchAxioms env dep
      axioms := axioms ++ reached.axioms
      unsafes := unsafes ++ reached.unsafes
      least := min least index
  let result : Dependencies := { axioms, unsafes }
  if least == own then
    modify fun s =>
      let circle := s.stack.extract own
      { found := circle.foldl (·.insert · result) s.found
        stack := s.stack.shrink own
        position := circle.foldl (·.erase ·) s.position }
  return (result, least)

def axiomProblem? (env : Environment) (name : Name) (checkSafety : Bool := true) :
    StateM AxiomSearch (Option String) := do
  let deps ← match (← get).found.find? name with
    | some known => pure known
    | none => (·.1) <$> searchAxioms env name
  let badAxioms := (deps.axioms.toList.filter (!allowedAxioms.contains ·) |>.mergeSort Name.lt).map
    fun ax => if ax == ``sorryAx then "`sorry`" else s!"the axiom `{ax}`"
  let badUnsafes :=
    if checkSafety then
      (deps.unsafes.toList.mergeSort Name.lt).map fun u => s!"unsafe declaration `{u}`"
    else
      []
  let bad := badAxioms ++ badUnsafes
  return if bad.isEmpty then none else some s!"`{name}` depends on {", ".intercalate bad}"

def runCheck : IO UInt32 := do
  let env ← importModules #[{ module := `EvmYul }, { module := `Conform.MultiFork }] {}
  let closure ← IO.ofExcept <| importClosure env #[`EvmYul, `Conform.MultiFork]
  let targetModules := (closure.toArray.filter isTargetModule).qsort Name.lt
  let mut publicTheorems : NameSet := {}
  let mut checkTargets : Array (Name × Bool) := #[]
  for mod in targetModules do
    let data ← IO.ofExcept <| moduleData env mod
    let isProofMod := isProofOrSpecModule mod
    for c in data.constants do
      let isPublicThm := (c matches .thmInfo _) && !isPrivateName c.name
      if isPublicThm then
        publicTheorems := publicTheorems.insert c.name
        checkTargets := checkTargets.push (c.name, true)
      else if isProofMod then
        checkTargets := checkTargets.push (c.name, false)
  let search : StateM AxiomSearch (Array String) :=
    checkTargets.filterMapM fun (decl, checkSafety) =>
      axiomProblem? env decl (checkSafety := checkSafety)
  let mut problems : Array String := (search.run' {}).run
  for req in requiredTheorems do
    match env.find? req with
    | none =>
      problems := problems.push s!"missing required soundness theorem `{req}`"
    | some c =>
      unless (c matches .thmInfo _) && !isPrivateName c.name do
        problems := problems.push s!"required declaration `{req}` is not a public theorem"
      unless publicTheorems.contains req do
        problems := problems.push s!"required theorem `{req}` was not in the checked module closure"
  unless problems.isEmpty do
    for problem in problems do
      IO.eprintln s!"CheckAxioms error: {problem}"
    return 1
  IO.println s!"CheckAxioms passed: {publicTheorems.size} public theorems across {targetModules.size} modules ({requiredTheorems.size} required soundness theorems verified)"
  return 0

end CheckAxioms

def main : IO UInt32 := CheckAxioms.runCheck
