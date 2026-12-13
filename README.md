This repository contains a formal model of the EVM and Yul in Lean 4.
Where applicable, the underlying EVM primops are shared with the Yul model via `EvmYul/Semantics.lean`.

# Requirements

- Lean 4 toolchain pinned in `lean-toolchain` (`leanprover/lean4:v4.35.0`), with no external Lean package dependencies (core `Init`/`Std` only)
- Python packages (required only for EVM conformance tests calling Python-backed precompiles such as `ecrecover`, BN254, and KZG point evaluation, not for `EvmYulYul` or `yulSemanticsTests`):
  `coincurve==21.0.0`, `typing-extensions==4.15.0`, `pycryptodome==3.23.0`, `eth-typing==5.2.1`, `py-ecc==8.0.0`

# Project structure

## Lake targets

- `EvmYulYul`: core EVM/Yul state, shared semantics, gas schedules, Yul interpreter (`EvmYul/Yul/Interpreter.lean`, `EvmYul/Yul/GasInterpreter.lean`), and pure Keccak-256 (`EvmYul/SpongeHash/Keccak256.lean`, `EvmYul/SpongeHash/Keccak256Fast.lean`), with no FFI or Python dependencies.
- `EvmYulEVM`: FFI SHA-256 and BLAKE2f (`EvmYul/FFI/ffi.lean`), Python-backed precompiles, RLP/trie roots, EVM precompiled contracts, and full EVM execution semantics (`EvmYul/EVM/Semantics.lean`).
- `EvmYulProofs`: shared proof libraries (`EvmYul/Proof/{UInt256,Memory,Storage}.lean`), Yul proof framework (`EvmYul/Yul/Proof/{Fuel,Interpreter,Rules}.lean`, `EvmYul/Yul/ScopingEquiv.lean`), EVM proof framework (`EvmYul/EVM/Proof/{Execution,Block,Interpreter,MemoryStep,Observation,Fuel,GasTermination}.lean`), Keccak-256 FIPS 202 proof (`EvmYul/SpongeHash/Keccak256Proof.lean`), specs (`EvmYul/Specs/`), and metaspecs (`EvmYul/MetaSpecs/`).
- `EvmYul` (default target): imports `EvmYulYul`, `EvmYulEVM`, and `EvmYulProofs`.
- `Conform`: EVM conformance harness (`Conform/`), including multi-fork dispatch (`Conform/MultiFork.lean`) and native Osaka `CREATE2` checks (`Conform/Create2OsakaChecks.lean`).

## Primops

- `Operation` describing the primitive operations: `EvmYul/Operations.lean`
- Shared `step` dispatch across `.EVM` and `.Yul`: `EvmYul/Semantics.lean`
- Yul primop `Transformer` combinators: `EvmYul/Yul/PrimOps.lean`
- Yul `primCall` and `primCallWithGas`: `EvmYul/Yul/Interpreter.lean`

## EVM

- Model of `EVM.State`: `EvmYul/EVM/State.lean`
- Instruction `step` and execution functions `X`, `Ξ`, `Lambda`, `Θ`, `Υ`, `D_J`: `EvmYul/EVM/Semantics.lean`

## Yul

- Mutual AST types `Stmt`, `Expr`, and `FunctionDefinition`: `EvmYul/Yul/Ast.lean`
- Model of `Yul.State`: `EvmYul/Yul/State.lean`
- Mutual interpreter functions `primCall`, `eval`, `exec`, `call`, and gas-charging `primCallWithGas`: `EvmYul/Yul/Interpreter.lean`
- Pure dynamic and memory-expansion gas schedules (`yulPrimOpDynamicGas`, `yulMemoryExpansionGas`, `consumeYulGas`): `EvmYul/Yul/GasInterpreter.lean`

## Shared proof libraries and axiom gate

- `EvmYul/Proof/UInt256.lean`, `EvmYul/Proof/Memory.lean`, `EvmYul/Proof/Storage.lean`: shared lemmas for 256-bit arithmetic/bitvectors, memory read/write/padding, and dialect-polymorphic storage/transient-storage updates.
- `EvmYul/Yul/Proof/Fuel.lean`, `EvmYul/Yul/Proof/Interpreter.lean`, `EvmYul/Yul/Proof/Rules.lean`: fuel monotonicity (`OutOfFuelOrEq`, `Exec`, `Eval`, `EvalArgs`, `Call`, `PrimCall`), fuel-indexed stepping equations, and fuel-free operational rules for Yul proofs.
- `scripts/CheckAxioms.lean`: standalone axiom and safety verification gate (`lake env lean --run scripts/CheckAxioms.lean`). Verifies that all public theorems in `EvmYul*` and `Conform.MultiFork*` depend only on `propext`, `Classical.choice`, and `Quot.sound` with zero `unsafe` or `.partial` transitive dependencies, checks declarations in proof/spec/metaspec modules, and confirms required soundness theorems exist.

## Conformance testing

- EVM conformance test vectors git submodule: `EthereumTests/`
- Conformance test runner infrastructure: `Conform/`

Make sure the `EthereumTests` submodule is initialized and run:
```sh
lake test -- <NUM_THREADS> 2> out_discard.txt
```
where `<NUM_THREADS>` is the number of threads running conformance tests in parallel. When omitted, `Conform/Main.lean` defaults to `max (← nproc) 1` (reading `NUMBER_OF_PROCESSORS` or `nproc`, falling back to `1`). Redirecting `stderr` into a file keeps diagnostic traces separate from the summary output.

For native Osaka `CREATE2` regression checks, see `docs/CREATE2_OSAKA.md`.

# Yul semantics tests

To execute the Yul semantics tests, run:
```sh
lake exe yulSemanticsTests
```
These tests live in `EvmYul/Yul/YulSemanticsTests/Main.lean`. The runner prints one `Success`/`Failure` line per check and exits with status 1 if any check fails. `yulSemanticsTests` requires no Python precompiles or FFI: Yul message calls evaluate pure Lean precompiles `0x04` (`identity`) and `0x05` (`expmod` with EIP-7823 length bounds via `EvmYul/PurePrecompiles.lean`) and fail closed with `.error .InvalidInstruction` on other precompile addresses.

# Limitations of the Yul semantics

## Fallback function from receiving ether

- Receiving ether via a message call or `SELFDESTRUCT` does not execute Yul dispatcher code when the recipient is only credited via balance transfer; normal calls to Yul contracts run the target contract's `dispatcher`.

## Gas

- The core interpreter functions `primCall` and `exec` do not deduct gas. Yul gas accounting is modeled separately in `EvmYul/Yul/GasInterpreter.lean` (`yulPrimOpDynamicGas`, `yulMemoryExpansionGas`, `consumeYulGas`, throwing `.error .OutOfFuel` on insufficient gas) and `primCallWithGas` in `EvmYul/Yul/Interpreter.lean`.

## Create

- `CREATE` and `CREATE2` are not modeled in the Yul interpreter because Yul contracts are represented as ASTs (`YulContract`) rather than EVM bytecode. Both opcodes fail closed in `EvmYul.step` (`EvmYul/Semantics.lean`) with `.error .InvalidInstruction`.
- Pre-existing contracts should be populated in `accountMap`. See `EvmYul/Yul/YulSemanticsTests/README.md`.

## EXTCODESIZE

- `EXTCODESIZE` is not modeled for Yul ASTs and fails closed in `EvmYul.step` (`EvmYul/Semantics.lean`) with `.error .YulEXTCODESIZENotImplemented`.
- In `EvmYul/Yul/YulSemanticsTests/Main.lean`, `fun_testStoreAndRetrieveExternal` in `callerCode` replaces `let _1 := extcodesize(102)` with `let _1 := 1` (while `caller2Code` retains `extcodesize`).

## Other contract code related opcodes not modeled

- `CODESIZE`, `CODECOPY`, `EXTCODECOPY`, and `EXTCODEHASH` are not modeled for `.Yul` in `EvmYul.step` (`EvmYul/Semantics.lean`) and fail closed with `.error .InvalidInstruction`.

## SELFDESTRUCT

- `SELFDESTRUCT` in Yul (`EvmYul/Semantics.lean`) implements EIP-6780 same-transaction creation semantics (`State.selfDestruct`, transferring balance and recording `selfDestructSet` only when the executing account is in `createdAccounts`) and halts Yul execution with `.error (Yul.Exception.YulHalt yulState' ⟨0⟩)`. It does not run fallback code on the recipient.
