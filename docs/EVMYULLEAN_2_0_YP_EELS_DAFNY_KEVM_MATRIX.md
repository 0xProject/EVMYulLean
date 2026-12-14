# EVMYulLean 2.0 — Yellow Paper, EELS, `evm-dafny`, KEVM & Isabelle/HOL4 Traceability Matrix

## 1. Scope & Purpose

This document provides the cross-specification traceability matrix for `EVMYulLean 2.0`, mapping core Ethereum Yellow Paper equations and EIP rules across:
1. **Ethereum Yellow Paper (YP)** — Formal equations `(43)`, `(63..68)`, `(120..160)`, `(326)`, `(328)`, `(331..339)`, Appendix G (Fee Schedule), and Appendix H (`C'`, `C_mem`, `Csstore`, `Csload`, `Ccall`, `Cselfdestruct`, `L`).
2. **Ethereum Execution Layer Specifications (EELS)** — Python reference modules (`ethereum.cancun.vm`, `ethereum.prague.vm`, `ethereum.osaka.vm`).
3. **Consensys `evm-dafny`** — Functional Dafny specification (`src/dafny/evm.dfy`, `src/dafny/gas.dfy`, `src/dafny/bytecode.dfy`).
4. **Runtime Verification `KEVM` (`evm-semantics`)** — K framework semantics (`evm.md`, `gas.md`, `serialization.md`).
5. **Isabelle/HOL4 (`lem` EVM)** — Lem/Isabelle formalization (`lem/evm.lem`).
6. **`EVMYulLean 2.0` Lean 4 Symbols** — Total, `Fork`-parameterized definitions and machine-checked theorems in `EvmYul/` and `Conform/`.

---

## 2. Equation-by-Equation Cross-Specification Matrix

| YP Eq. / Appendix | Semantic Concept | EELS (`ethereum.<fork>.vm`) | `evm-dafny` | `KEVM` (`evm.md` / `gas.md`) | Isabelle / HOL4 (`evm.lem`) | `EVMYulLean 2.0` Symbol & Spec Theorem |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **Eq. (43)** | Valid `JUMPDEST` set $D(c) = D_J(c, 0)$ skipping `PUSH1..PUSH32` immediate bytes | `runtime.get_valid_jump_destinations` | `Bytecode.ValidJumpDests` | `#computeValidJumpDests` | `compute_valid_jumpdests` | `EvmYul.EVM.D_J_aux`, `EvmYul.EVM.D_J` (`EvmYul/EVM/Semantics.lean`), `yellowPaperEquationRegistry` (`EvmYul/Specs/YellowPaperTraceability.lean`) |
| **Eq. (63–65)** | Intrinsic gas $g_0(T)$ & EIP-3860 initcode word cost $R(x) = G_{\text{initcodeword}} \cdot \lceil x / 32 \rceil$ | `fork.calculate_intrinsic_cost` | `Gas.IntrinsicGas` | `#intrinsicGas` | `tx_intrinsic_gas` | `EvmYul.EVM.R`, `EvmYul.EVM.intrinsicGas` (`EvmYul/EVM/Gas.lean`), `yp_eq_65_initcode_word_bound`, `yp_eq_65_initcode_word_bound_tight` (`EvmYul/Specs/YellowPaperTraceability.lean`), `intrinsicGas_prague_ge_cancun` (`EvmYul/Specs/GasSpec.lean`) |
| **Eq. (66–68)** | Transaction validation ($T_g \ge g_0$, nonce, up-front cost $v_0$) & execution $\Upsilon$ | `fork.validate_transaction` | `Tx.Validate` | `#validateTx` | `validate_tx` | `EvmYul.Conform.validateTransaction` (`Conform/TestRunner.lean`), `EvmYul.EVM.Υ` (`EvmYul/EVM/Semantics.lean`), `EvmYul.EVM.Proof.Υ_total_iff_UpsilonExec` (`EvmYul/EVM/Proof/GasTermination.lean`) |
| **Eq. (120–160)** | Execution cycle $\Upsilon$, $\Xi$, $\Lambda$, $\Theta$, $X$, exceptional halting $Z$, normal halting $H$ | `interpreter.process_message_call`, `evm_step` | `EVM.Execute`, `EVM.Step` | `<k> #execute ... </k>` | `program_sem`, `next_state` | `EvmYul.EVM.Ξ`, `EvmYul.EVM.Lambda`, `EvmYul.EVM.Θ`, `EvmYul.EVM.X`, `EvmYul.EVM.X_Z`, `EvmYul.EVM.X_H` (`EvmYul/EVM/Semantics.lean`), `EvmYul.EVM.Proof.Ξ_total_iff_XiExec` (`EvmYul/EVM/Proof/GasTermination.lean`) |
| **Eq. (326)** | Memory expansion function $M(s, f, l) = s \text{ if } l = 0 \text{ else } \max(s, \lceil (f + l)/32 \rceil)$ | `memory.calculate_memory_size` | `Memory.Expand` | `#memoryUsageUpdate` | `M_expansion` | `EvmYul.MachineState.M` (`EvmYul/MachineStateOps.lean`), `M_zero`, `M_ge`, `M_mono` (`EvmYul/Proof/Memory.lean`) |
| **Eq. (328)** | Memory gas cost $C_{\text{mem}}(a) = G_{\text{memory}} \cdot a + \lfloor a^2 / 512 \rfloor$ | `gas.calculate_memory_gas_cost` | `Gas.MemoryCost` | `Cmem(A)` | `C_mem` | `EvmYul.EVM.Cₘ` (`EvmYul/EVM/Gas.lean`), `Cm_zero` (`EvmYul/Specs/GasSpec.lean`), `yp_eq_328_memory_one`, `yp_eq_328_memory_monotone` (`EvmYul/Specs/YellowPaperTraceability.lean`) |
| **Eq. (331)** | EIP-150 all-but-one-64th cap $L(n) = n - \lfloor n / 64 \rfloor$ | `gas.max_message_call_gas` | `Gas.AllButOne64th` | `L(N)` (`allBut64th`) | `L_cap` | `EvmYul.EVM.L` (`EvmYul/EVM/Gas.lean`), `L_le_self`, `L_lt_self_of_ge_64`, `L_monotone` (`EvmYul/Specs/GasSpec.lean`), `yp_eq_331_cap_eq_self_of_lt_64` (`EvmYul/Specs/YellowPaperTraceability.lean`) |
| **Eq. (332–335)** | EIP-2929 / EIP-2200 / EIP-3529 `SSTORE` cost $C_{\text{SSTORE}}$ & warm/cold `SLOAD` | `instructions.storage.sstore`, `sload` | `Gas.SstoreGas`, `Gas.SloadGas` | `Csstore`, `Csload` | `C_sstore` | `EvmYul.EVM.CsstorePure`, `EvmYul.EVM.CsloadPure` (`EvmYul/EVM/Gas.lean`), `csloadPure_warm_le_cold`, `csstorePure_warm_le_cold`, `csstorePure_noop_eq_warm` (`EvmYul/Specs/GasSpec.lean`) |
| **Eq. (336–339)** | Message call cost $C_{\text{CALL}}$, stipends $G_{\text{callstipend}}$, value transfer $G_{\text{callvalue}}$, new account $G_{\text{newaccount}}$ | `gas.calculate_message_call_gas` | `Gas.CallGas` | `Ccall`, `Ccallgas` | `C_call` | `EvmYul.EVM.Ccall`, `EvmYul.EVM.Ccallgas`, `EvmYul.EVM.Cextra` (`EvmYul/EVM/Gas.lean`), `Ccallgas_lt_Ccall` (`EvmYul/EVM/Proof/GasTermination.lean`) |
| **Appendix G** | Fee schedule constants ($G_{\text{zero}}, G_{\text{base}}, G_{\text{verylow}}, G_{\text{low}}, G_{\text{mid}}, G_{\text{high}}, \dots$) | `vm.gas.GasCosts` | `Gas.Constants` | `schedule.md` | `fee_schedule` | `EvmYul.EVM.GasConstants.*` (`EvmYul/EVM/GasConstants.lean`) |
| **Appendix H.1** | Third gas summand $C'(\sigma, \mu, A, I)$ + memory delta $C_{\text{mem}}(\mu'_i) - C_{\text{mem}}(\mu_i)$ | `interpreter.step_gas` | `Gas.StepGas` | `#gasExec` | `meter_gas` | `EvmYul.EVM.C'`, `EvmYul.EVM.memoryExpansionCost`, `EvmYul.EVM.memoryExpansionCostPure` (`EvmYul/EVM/Gas.lean`), `C'_pos_of_non_halting` (`EvmYul/EVM/Proof/GasTermination.lean`) |

---

## 3. Multi-Fork Evolution Matrix (`Shanghai` → `Cancun` → `Prague` → `Osaka`)

| Fork | Key EIPs | Formalization in `EVMYulLean 2.0` |
| :--- | :--- | :--- |
| **Shanghai** | **EIP-3651** (Warm `COINBASE`), **EIP-3855** (`PUSH0` in $W_{\text{base}}$), **EIP-3860** (Limit & meter initcode $R(x) = 2 \cdot \lceil x / 32 \rceil$, max $49152$ bytes) | `Operation.PUSH0 ∈ Wbase`, `EvmYul.EVM.R` (`EvmYul/EVM/Gas.lean`), `maxInitcodeSize = 49152`, `yp_eq_65_initcode_word_bound_tight` (`EvmYul/Specs/YellowPaperTraceability.lean`) |
| **Cancun** | **EIP-1153** (`TLOAD`/`TSTORE` at $100$ gas), **EIP-4844** (`BLOBHASH` at $3$ gas, `BLOBBASEFEE` at $2$ gas), **EIP-5656** (`MCOPY` in $W_{\text{copy}}$), **EIP-6780** (`SELFDESTRUCT` only deletes in same-tx creation) | `Ctload`, `Ctstore`, `HASH_OPCODE_GAS`, `.MCOPY ∈ Wcopy` (`EvmYul/EVM/Gas.lean`), `shouldDeleteAccountEIP6780`, `eip6780_preserves_preexisting_account` (`EvmYul/EVM/PragueOsakaSpecs.lean`), `State.selfDestruct` (`EvmYul/Semantics.lean`) |
| **Prague (Pectra)** | **EIP-7702** (EOA code delegation designator `0xef0100 \|\| address`), **EIP-2537** (BLS12-381 gas schedule constants), **EIP-2935** (Historical block hashes at `0x0000F90827F1C53a10cb7A02335B175320002935`, window `8191`), **EIP-7623** (Calldata floor gas $21000 + 10 \cdot \text{tokens}$) | `Fork.Prague`, `Fork.hasEIP7623`, `Fork.hasEIP7702`, `intrinsicGas` (`EvmYul/EVM/Gas.lean`), `process_authorizations` (`EvmYul/EVM/Semantics.lean`), `eip7702Prefix`, `bls12*Gas`, `historyServeWindow`, `eip2935RingSlot` (`EvmYul/EVM/PragueOsakaSpecs.lean`); BLS12-381 constants are standalone specs (`PrecompiledContract` wires `0x01`–`0x0a` in `EvmYul/State/Account.lean`) |
| **Osaka (Fusaka)** | **EIP-7823** / **EIP-7883** (`MODEXP` 1024-byte length cap and updated gas formula), **EIP-7951** (`P256VERIFY` gas constant `6900`), **EIP-7939** (`CLZ` opcode), plus Prague set | `Fork.Osaka`, `Fork.isOsaka` (`EvmYul/EVM/Gas.lean`), `expModLengthLimit`, `expModGasCost` (`EvmYul/PurePrecompiles.lean`), `p256VerifyGas` (`EvmYul/EVM/PragueOsakaSpecs.lean`, standalone constant not yet wired as a precompile), `.CLZ` (`EvmYul/Operations.lean`, `EvmYul/Semantics.lean`) |

---

## 4. Key Architectural Invariants

1. **`UInt256` Internal Representation (`EvmYul/UInt256.lean` & `EvmYul/Proof/UInt256.lean`)**:
   - `structure UInt256 where toBitVec : BitVec 256` with `@[inline, reducible] def val (a : UInt256) : Fin UInt256.size := a.toBitVec.toFin`.
   - `@[csimp]` theorems `fromBytes'_eq_fast` and `toBytes'_eq_fast` in `EvmYul/UInt256.lean` bridge kernel-reducible byte conversions to fast runtime implementations; `EvmYul/Proof/UInt256.lean` provides algebraic, signed (`int256`/`uint256OfInt`), bitwise, shift, and `clz` lemmas.
2. **Total Indexing in `EvmYul/EVM/Gas.lean`**:
   - Uses total stack/account accessors (`μₛ[i]?.getD ⟨0⟩`, `σ.get?`) and pure typed operand helpers (`CsstorePure`, `CsloadPure`, `CselfdestructPure`, `CexpPure`, `Ckeccak256Pure`, `CcopyPure`, `ClogPure`, `memoryExpansionCostPure`).
3. **Total `JUMPDEST` Analysis (`EvmYul/EVM/Semantics.lean`)**:
   - `D_J_aux` and `D_J` compute valid `JUMPDEST` offsets in `ByteArray` code using structural fuel `c.size`.
4. **Unified Yul Message Call Combinator (`EvmYul/Yul/MessageCallCombinator.lean`) & Yul Gas Accounting (`EvmYul/Yul/GasInterpreter.lean`)**:
   - Factors the four Yul call modes (`YulCallMode.Call`, `CallCode`, `DelegateCall`, `StaticCall`) and bridges `.Yul` operations to `EvmYul.EVM.Gas` via `yulPrimOpDynamicGas`, `yulMemoryExpansionGas`, `consumeYulGas` (throwing `.error .OutOfFuel` on insufficient gas), and `primCallWithGas`.
