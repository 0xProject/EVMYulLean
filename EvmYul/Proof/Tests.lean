import EvmYul.Proof.UInt256
import EvmYul.Proof.Memory
import EvmYul.Proof.Storage
import EvmYul.Yul.Proof.Rules
import EvmYul.Yul.ScopingEquiv

/-!
# Compile-time tests for the shared proof libraries

Targeted `example` declarations exercising:
- `EvmYul.Proof.UInt256` (arithmetic, signed, bitwise, shift, `clz`),
- `EvmYul.Proof.Memory` (unconditional `mstore`, `mstore8`, `mcopy`, `keccak256`,
  `MemoryOnlyUpdate`),
- `EvmYul.Proof.Storage` (dialect-polymorphic `State τ` `sload`, `sstore`, `tload`, `tstore`, and
  `Std.TreeMap` in-place update lemmas),
- `EvmYul.Yul.Proof.Fuel`, `EvmYul.Yul.Proof.Interpreter`, and `EvmYul.Yul.Proof.Rules`
  (blocks, `let`/`assign`, `if`, `switch`, `for`, `PrimCall` opcodes, `Call.of_exec_body_ok`,
  `Call.of_exec_body_error`).
-/

set_option autoImplicit false

namespace EvmYul.Proof.Tests

section UInt256Tests

open EvmYul

-- Arithmetic
example (a b : UInt256) : (a + b) - b = a :=
  UInt256.add_sub_cancel a b

example (a b : UInt256) (h : a.toNat * b.toNat < 2 ^ 256) :
    (a * b).toNat = a.toNat * b.toNat :=
  UInt256.mul_toNat_of_lt h

example (a b : UInt256)
    (h1 : -(2 ^ 255) ≤ int256 a.toNat + int256 b.toNat)
    (h2 : int256 a.toNat + int256 b.toNat < 2 ^ 255) :
    int256 (a + b).toNat = int256 a.toNat + int256 b.toNat :=
  UInt256.add_int256 h1 h2

example (a b : UInt256)
    (h1 : -(2 ^ 255) ≤ int256 a.toNat - int256 b.toNat)
    (h2 : int256 a.toNat - int256 b.toNat < 2 ^ 255) :
    int256 (a - b).toNat = int256 a.toNat - int256 b.toNat :=
  UInt256.sub_int256 h1 h2

-- Signed
example (a : UInt256) : UInt256.fromSigned a = int256 a.toNat :=
  UInt256.fromSigned_eq_int256 a

example (x : Int) (h1 : -(2 ^ 255) ≤ x) (h2 : x < 2 ^ 255) :
    int256 (uint256OfInt x) = x :=
  UInt256.int256_uint256OfInt h1 h2

example (w : Nat) (h : w < 2 ^ 256) : uint256OfInt (int256 w) = w :=
  UInt256.uint256OfInt_int256 h

example (a b : UInt256) (h : int256 a.toNat < int256 b.toNat) :
    UInt256.slt a b ≠ UInt256.ofNat 0 :=
  UInt256.slt_ne_zero.mpr h

example (a b : UInt256) (h : int256 a.toNat ≤ int256 b.toNat) :
    UInt256.sgt a b = UInt256.ofNat 0 :=
  UInt256.sgt_eq_zero.mpr h

example (a b : UInt256) (h : int256 b.toNat ≠ 0) :
    int256 (UInt256.smod a b).toNat = (int256 a.toNat).tmod (int256 b.toNat) :=
  UInt256.smod_int256 h

example (a b : UInt256) (ha : a.toNat ≤ 31) :
    int256 (UInt256.signextend a b).toNat =
      if b.toNat % 2 ^ (8 * (a.toNat + 1)) < 2 ^ (8 * a.toNat + 7) then
        (b.toNat % 2 ^ (8 * (a.toNat + 1)) : Int)
      else (b.toNat % 2 ^ (8 * (a.toNat + 1)) : Int) - 2 ^ (8 * (a.toNat + 1)) :=
  UInt256.signextend_int256 ha

-- Bitwise
example (v : UInt256) :
    (UInt256.land v (UInt256.ofNat 0xffffffff)).toNat = v.toNat % 2 ^ 32 :=
  UInt256.land_mask_toNat (k := 32) (by decide)

example (v : UInt256) (h : v.toNat < 2 ^ 48) :
    UInt256.land v (UInt256.ofNat 0xffffffffffff) = v :=
  UInt256.land_mask_of_lt (k := 48) (by decide) h

example (a : UInt256) : (UInt256.lnot a).toNat = 2 ^ 256 - 1 - a.toNat :=
  UInt256.lnot_toNat a

example (c d : Bool) :
    UInt256.lor (UInt256.fromBool c) (UInt256.fromBool d) = UInt256.fromBool (c || d) :=
  UInt256.lor_fromBool c d

-- Shift and `clz`
example (hi lo : UInt256) (h : hi.toNat < 2 ^ 128) :
    (UInt256.lor (UInt256.shiftLeft hi (UInt256.ofNat 128)) lo).toNat =
      hi.toNat * 2 ^ 128 ||| lo.toNat := by
  have h128 : (UInt256.ofNat 128).toNat = 128 := UInt256.toNat_ofNat_of_lt (by decide)
  have hs : hi.toNat * 2 ^ (UInt256.ofNat 128).toNat < 2 ^ 256 := by rw [h128]; omega
  rw [UInt256.lor_toNat, UInt256.shiftLeft_toNat_of_lt hs, h128]

example (w : UInt256) :
    (UInt256.shiftRight w (UInt256.ofNat 96)).toNat = w.toNat / 2 ^ 96 := by
  rw [UInt256.shiftRight_toNat, UInt256.toNat_ofNat_of_lt (by decide : 96 < 2 ^ 256)]

example (key coord : UInt256) (hc : coord.toNat < 2 ^ 58) :
    UInt256.lor (UInt256.shiftLeft key (UInt256.ofNat 58)) coord =
      UInt256.shiftLeft key (UInt256.ofNat 58) + coord :=
  UInt256.lor_shiftLeft_eq_add
    (by rw [UInt256.toNat_ofNat_of_lt (by decide : 58 < 2 ^ 256)]; exact hc)

example (shift value : UInt256) :
    int256 (UInt256.sar shift value).toNat = int256 value.toNat / 2 ^ shift.toNat :=
  UInt256.sar_int256 shift value

example : (UInt256.clz ⟨0⟩).toNat = 256 := by
  rw [UInt256.clz_toNat]
  rfl

example (a : UInt256) (h : a.toNat ≠ 0) :
    (UInt256.clz a).toNat = 255 - Nat.log2 a.toNat := by
  rw [UInt256.clz_toNat, ite_eq_right h]

example (x v : UInt256) :
    let mask := UInt256.ofNat (2 ^ 256 - 1)
    let packed := (x.land (mask.shiftLeft 0).lnot).lor (v.shiftLeft 0)
    ((packed.shiftRight 0).land mask).toNat = v.toNat :=
  UInt256.bitfield_extract_insert_self (w := 256) (by decide) (by decide) v.toNat_lt_pow256

example (x : UInt256) :
    let packed := (x.land ((UInt256.ofNat 0).shiftLeft 256).lnot).lor ((0 : UInt256).shiftLeft 256)
    packed.toNat = x.toNat := by
  have h := UInt256.bitfield_insert_toNat (x := x) (shift := 256) (v := 0)
    (m := 0) (w := 0) (by decide) (by decide) (by decide)
  simpa only [Nat.pow_zero, Nat.mod_one, Nat.zero_mul, Nat.sub_zero, Nat.add_zero,
    show (0 : UInt256).toNat = 0 from rfl] using h

end UInt256Tests

section MemoryTests

open EvmYul

example (mem : ByteArray) (start : Nat) :
    (mem.readWithPadding start (2 ^ 64)).getByte (2 ^ 64 - 1) =
      mem.getByte (start + (2 ^ 64 - 1)) :=
  ByteArray.readWithPadding_getByte _ _ _ _ (by decide)

example (m : MachineState) (a v : UInt256) :
    (m.mstore a v).memory.readWithPadding (a.toNat + 28) 4 = v.toByteArray.extract 28 32 :=
  MachineState.readWithPadding_mstore_slice m a v 28 4 (by decide)

example (m : MachineState) (a v : UInt256) :
    (m.mstore a v).memory.readWithPadding a.toNat 32 = v.toByteArray :=
  MachineState.readWithPadding_memory_mstore m a v

example (m : MachineState) (a v : UInt256) :
    (m.mstore8 a v).memory.readWithPadding a.toNat 1 = ⟨#[UInt8.ofNat v.toNat]⟩ :=
  MachineState.readWithPadding_memory_mstore8 m a v

example (m : MachineState) (a v : UInt256) :
    (m.mstore a v).lookupMemory a = v :=
  MachineState.lookupMemory_mstore_self m a v

example (m : MachineState) (a v b : UInt256)
    (h : a.toNat + 32 ≤ b.toNat ∨ b.toNat + 32 ≤ a.toNat)
    (hsize : m.memory.size ≤ m.activeWords.toNat * 32) :
    (m.mstore a v).lookupMemory b = m.lookupMemory b :=
  MachineState.lookupMemory_mstore_of_disjoint m a v b h hsize

example (m : MachineState) (a₁ v₁ a₂ v₂ : UInt256)
    (h : a₁.toNat + 32 ≤ a₂.toNat ∨ a₂.toNat + 32 ≤ a₁.toNat) :
    ((m.mstore a₁ v₁).mstore a₂ v₂).memory = ((m.mstore a₂ v₂).mstore a₁ v₁).memory :=
  MachineState.mstore_memory_comm m a₁ v₁ a₂ v₂ h

example (m : MachineState) (a v : UInt256) (addr : Nat) :
    MachineState.memoryByte (m.mstore8 a v) addr =
      if addr = a.toNat then UInt8.ofNat v.toNat else MachineState.memoryByte m addr :=
  MachineState.memoryByte_mstore8 m a v addr

example (m : MachineState) (dst src len : UInt256) (hpos : len.toNat ≠ 0) :
    (m.mcopy dst src len).memory.size = max m.memory.size (dst.toNat + len.toNat) := by
  rw [MachineState.size_memory_mcopy, ite_eq_right hpos]

example (m : MachineState) (dst src len : UInt256) (addr len' : Nat)
    (hdisj : dst.toNat + len.toNat ≤ addr ∨ addr + len' ≤ dst.toNat) :
    (m.mcopy dst src len).memory.readWithPadding addr len' = m.memory.readWithPadding addr len' :=
  MachineState.readWithPadding_mcopy_of_disjoint m dst src len (Or.inr hdisj)

example (m : MachineState) (offset size b : UInt256)
    (hsize : m.memory.size ≤ m.activeWords.toNat * 32) :
    (m.keccak256 offset size).2.lookupMemory b = m.lookupMemory b :=
  MachineState.lookupMemory_keccak256 m offset size b hsize

example (m : MachineState) (a v d dst src len off sz : UInt256) :
    MemoryOnlyUpdate m
      (((((m.mstore a v).mstore8 a d).mcopy dst src len).keccak256 off sz).2) :=
  (((MemoryOnlyUpdate.of_mstore m a v).mstore8 a d).mcopy dst src len).keccak256 off sz

example {m₀ m₁ m₂ : MachineState}
    (h₁ : MemoryOnlyUpdate m₀ m₁) (h₂ : MemoryOnlyUpdate m₁ m₂) :
    m₂.activeWords = m₂.activeWords ∧ MemoryOnlyUpdate m₀ m₂ :=
  ⟨rfl, h₁.trans h₂⟩

end MemoryTests

section StorageTests

open EvmYul

-- Polymorphic `State τ` `sload`, `sstore`, `tload`, `tstore`
example {τ : OperationType} (σ : State τ) (k k' v : UInt256) (acc : Account τ)
    (hacc : σ.lookupAccount σ.executionEnv.codeOwner = some acc) (hne : k ≠ k') :
    (σ.sstore k v).storageAt σ.executionEnv.codeOwner k = v ∧
      (σ.sstore k v).storageAt σ.executionEnv.codeOwner k' =
        σ.storageAt σ.executionEnv.codeOwner k' :=
  ⟨State.storageAt_sstore_self hacc, State.storageAt_sstore_of_ne_key hne⟩

example {τ : OperationType} (σ : State τ) (k v : UInt256) (a : AccountAddress) (k' : UInt256)
    (ha : a ≠ σ.executionEnv.codeOwner) (hperm : σ.executionEnv.perm = true) :
    (σ.sstore k v).storageAt a k' = σ.storageAt a k' ∧
      (σ.sstore k v).transientStorageAt a k' = σ.transientStorageAt a k' ∧
      (σ.sstore k v).executionEnv.perm = true :=
  ⟨State.storageAt_sstore_of_ne_addr ha,
    State.transientStorageAt_sstore σ k v a k',
    State.perm_sstore σ k v hperm⟩

example {τ : OperationType} (σ : State τ) (k : UInt256) (hperm : σ.executionEnv.perm = true) :
    (σ.sload k).2 = σ.storageAt σ.executionEnv.codeOwner k ∧
      (σ.sload k).1.executionEnv.perm = true ∧
      (σ.tload k).2 = σ.transientStorageAt σ.executionEnv.codeOwner k ∧
      (σ.tload k).1.executionEnv.perm = true :=
  ⟨State.sload_snd_eq σ k, State.perm_sload σ k hperm,
    State.tload_snd_eq σ k, State.perm_tload σ k hperm⟩

example {τ : OperationType} (σ : State τ) (k k' v : UInt256) (acc : Account τ)
    (hacc : σ.lookupAccount σ.executionEnv.codeOwner = some acc) (hne : k ≠ k') :
    (σ.tstore k v).transientStorageAt σ.executionEnv.codeOwner k = v ∧
      (σ.tstore k v).transientStorageAt σ.executionEnv.codeOwner k' =
        σ.transientStorageAt σ.executionEnv.codeOwner k' ∧
      (σ.tstore k v).storageAt σ.executionEnv.codeOwner k' =
        σ.storageAt σ.executionEnv.codeOwner k' :=
  ⟨State.transientStorageAt_tstore_self hacc,
    State.transientStorageAt_tstore_of_ne_key hne,
    State.storageAt_tstore σ k v σ.executionEnv.codeOwner k'⟩

-- `Std.TreeMap` in-place update lemmas
example {α β : Type} {cmp : α → α → Ordering} [Std.LawfulEqCmp cmp]
    (t : Std.TreeMap α β cmp) (k : α) (v₀ v₁ v₂ : β) (h : t[k]? = some v₀) :
    t.insert k v₀ = t ∧ (t.insert k v₁).insert k v₂ = t.insert k v₂ :=
  ⟨treeMap_insert_eq_self t k v₀ h, treeMap_insert_insert_of_mem t k v₀ v₁ v₂ h⟩

end StorageTests

section YulProofTests

open EvmYul EvmYul.Yul EvmYul.Yul.Proof
open EvmYul.Yul.Ast (YulContract FunctionDefinition YulFunctionName Expr Stmt)

-- `Fuel` monotonicity and `OutOfFuelOrEq` helpers
example {fuel fuel' : Nat} (hle : fuel ≤ fuel') {st : Stmt} {code : Option YulContract}
    {s : Yul.State} {r : Except Yul.Exception Yul.State}
    (h : Yul.exec fuel st code s = r) (hr : r ≠ .error .OutOfFuel) :
    0 < fuel ∧ Yul.exec fuel' st code s = r :=
  ⟨Fuel.exec_fuel_pos h hr, Fuel.exec_fuel_mono hle h hr⟩

example {α : Type} {a b c : Except Yul.Exception α}
    (hab : Fuel.OutOfFuelOrEq a b) (hbc : Fuel.OutOfFuelOrEq b c) (ha : a ≠ .error .OutOfFuel) :
    c = a :=
  (hab.trans hbc).eq_of_ne ha

example {st : Stmt} {code : Option YulContract} {s : Yul.State}
    {r₁ r₂ : Except Yul.Exception Yul.State}
    (h₁ : Exec st code s r₁) (h₂ : Exec st code s r₂) : r₁ = r₂ :=
  h₁.unique h₂

-- `Interpreter` one-step equations and `sharedFor`
example (contract : YulContract) : Found (sharedFor contract) :=
  ⟨accountFor contract, Interpreter.sharedFor_account_lookup contract⟩

example (fuel : Nat) (shared : SharedState .Yul) (store : VarStore) (a b : UInt256) :
    Yul.primCall (fuel + 1) (.Ok shared store) (Operation.ADD : Operation .Yul) [a, b] =
      .ok (.Ok shared store, [a + b]) :=
  Interpreter.primCall_add fuel shared store a b

-- `Rules`: blocks, `let` / `assign`, `if`, `switch`, `for`, `PrimCall`, `Call.of_exec_body_*`
example {code : Option YulContract} {shared : SharedState .Yul} {store : VarStore}
    {x y : Identifier} {v : UInt256} (hy : store.get? y = some v) :
    Exec (.Block [.Let [x] (.some (.Var y)), .Assign [x] (.Lit v), .Leave])
      code (.Ok shared store)
      (.ok (.Checkpoint (.Leave shared ((store.insert x v).insert x v)))) :=
  Exec.block_cons (Exec.let_var_of_lookup hy)
    (Exec.block_cons Exec.assign_lit (Exec.block_singleton Exec.leave))

example {code : Option YulContract} {shared : SharedState .Yul} {store : VarStore}
    {c : Identifier} {v k₁ k₂ : UInt256} {s₁ s₂ sdef : List Stmt} {r : Except Yul.Exception Yul.State}
    (hc : store.get? c = some v) (h₁ : v ≠ k₁) (h₂ : v = k₂)
    (hbody : Exec (.Block s₂) code (.Ok shared store) r) :
    Exec (.Switch (.Var c) [(k₁, s₁), (k₂, s₂)] sdef) code (.Ok shared store) r :=
  Exec.switch_case (Eval.var_of_lookup hc)
    ((selectSwitchCase_cons_skip h₁).trans (selectSwitchCase_cons_hit h₂)) hbody

example {code : Option YulContract} {shared : SharedState .Yul} {store store₁ : VarStore}
    {flag : Identifier}
    (hflag0 : store.get? flag = some (UInt256.ofNat 0))
    (hflag1 : store₁.get? flag = some (⟨1⟩ : UInt256))
    (hpost : Exec (.Block [.Let [flag] (.some (.Lit (⟨1⟩ : UInt256)))]) code
      (.Ok shared store) (.ok (.Ok shared store₁))) :
    Exec (.For [] (.Lit (⟨1⟩ : UInt256)) [.Let [flag] (.some (.Lit (⟨1⟩ : UInt256)))]
        [.If (.Var flag) [.Break], .Continue])
      code (.Ok shared store) (.ok (.Ok shared store₁)) :=
  Exec.for_step_continue Eval.lit (by decide)
    (Exec.block_cons (Exec.if_false (Eval.var_of_lookup hflag0)) (Exec.block_singleton Exec.continue))
    hpost
    (Exec.for_break Eval.lit (by decide)
      (Exec.block_cons
        (Exec.if_true (Eval.var_of_lookup hflag1) (by decide) (Exec.block_singleton Exec.break))
        Exec.checkpoint))

example {code : Option YulContract} {shared : SharedState .Yul} {store : VarStore}
    {i acc : Identifier} :
    Exec (.For [.Let [i] (.some (.Lit (⟨1⟩ : UInt256)))] (.Var i)
        [.Assign [i] (.Lit (UInt256.ofNat 0))] [.Assign [acc] (.Var i)])
      code (.Ok shared store)
      (.ok (.Ok shared
        (((store.insert i (⟨1⟩ : UInt256)).insert acc (⟨1⟩ : UInt256)).insert i (UInt256.ofNat 0)))) :=
  Exec.for_init
    (Exec.block_cons Exec.let_lit
      (Exec.block_singleton
        (Exec.for_step_ok
          (Eval.var_of_lookup (Std.TreeMap.get?_eq_getElem?.trans Std.TreeMap.getElem?_insert_self))
          (by decide)
          (Exec.block_singleton
            (Exec.assign_var_of_lookup
              (Std.TreeMap.get?_eq_getElem?.trans Std.TreeMap.getElem?_insert_self)))
          (Exec.block_singleton Exec.assign_lit)
          (Exec.for_exit
            (Eval.var_of_lookup
              (Std.TreeMap.get?_eq_getElem?.trans Std.TreeMap.getElem?_insert_self))))))

#guard
  let loopStmt : Stmt :=
    .For [.Let ["i"] (.some (.Lit (UInt256.ofNat 0)))]
      (.Call (.inl (Operation.LT : Operation .Yul)) [.Var "i", .Lit (UInt256.ofNat 4)])
      [.Assign ["i"] (.Call (.inl (Operation.ADD : Operation .Yul)) [.Var "i", .Lit (UInt256.ofNat 1)])]
      [.Assign ["acc"] (.Call (.inl (Operation.ADD : Operation .Yul)) [.Var "acc", .Var "i"])]
  let initStore : VarStore := (∅ : VarStore).insert "acc" (UInt256.ofNat 0)
  match execStrict 40 loopStmt .none (.Ok default initStore) with
  | .ok (.Ok _ st) => st.get? "acc" == some (UInt256.ofNat 6) && st.get? "i" == none
  | _ => false

example {shared : SharedState .Yul} {store : VarStore}
    {a b : UInt256} (hperm : shared.executionEnv.perm = true) :
    PrimCall (Operation.ADD : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok shared store, [a + b])) ∧
    PrimCall (Operation.CLZ : Operation .Yul) [a] (.Ok shared store)
      (.ok (.Ok shared store, [UInt256.clz a])) ∧
    PrimCall (Operation.MLOAD : Operation .Yul) [a] (.Ok shared store)
      (.ok ((Yul.State.Ok shared store).setMachineState
          (shared.toMachineState.mload a).2,
        [(shared.toMachineState.mload a).1])) ∧
    PrimCall (Operation.MSTORE : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok { shared with toMachineState := shared.toMachineState.mstore a b } store, [])) ∧
    PrimCall (Operation.SLOAD : Operation .Yul) [a] (.Ok shared store)
      (.ok (.Ok { shared with toState := (shared.toState.sload a).1 } store,
        [(shared.toState.sload a).2])) ∧
    PrimCall (Operation.SSTORE : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok { shared with toState := shared.toState.sstore a b } store, [])) ∧
    PrimCall (Operation.TLOAD : Operation .Yul) [a] (.Ok shared store)
      (.ok (.Ok shared store, [(shared.toState.tload a).2])) ∧
    PrimCall (Operation.TSTORE : Operation .Yul) [a, b] (.Ok shared store)
      (.ok (.Ok { shared with toState := shared.toState.tstore a b } store, [])) ∧
    PrimCall (Operation.REVERT : Operation .Yul) [a, b] (.Ok shared store)
      (.error (.Revert (shared.toMachineState.memory.readWithPadding a.toNat b.toNat))) :=
  ⟨PrimCall.add, PrimCall.clz, PrimCall.mload_setMachineState, PrimCall.mstore,
    PrimCall.sload, PrimCall.sstore hperm, PrimCall.tload, PrimCall.tstore hperm, PrimCall.revert⟩

example {code : Option YulContract} {shared : SharedState .Yul} {store : VarStore}
    {x : Identifier} {a b : UInt256} :
    Exec (.Block [.Let [x] (.some (.Call (.inl (Operation.ADD : Operation .Yul)) [.Lit a, .Lit b])),
        .ExprStmtCall (.Call (.inl (Operation.MSTORE : Operation .Yul)) [.Lit a, .Var x])])
      code (.Ok shared store)
      (.ok (.Ok { shared with toMachineState := shared.toMachineState.mstore a (a + b) }
        (store.insert x (a + b)))) :=
  Exec.block_append
    (Exec.block_singleton
      (Exec.let_prim (EvalArgs.cons Eval.lit (EvalArgs.cons Eval.lit EvalArgs.nil)) PrimCall.add))
    (Exec.block_singleton
      (Exec.exprstmt_prim
        (EvalArgs.cons (Eval.var_of_lookup
          (Std.TreeMap.get?_eq_getElem?.trans Std.TreeMap.getElem?_insert_self))
          (EvalArgs.cons Eval.lit EvalArgs.nil))
        PrimCall.mstore))

example {code : Option YulContract} {shared shared' : SharedState .Yul} {store store' : VarStore}
    {fn : YulFunctionName} {args rets : List UInt256} {e : Yul.Exception}
    (hok : Call args (.some fn) code (.Ok shared store) (.ok (.Ok shared' store, rets)))
    (herr : Call args (.some fn) code (.Ok shared store) (.error e)) :
    Call args (.some fn) code (.Ok shared store') (.ok (.Ok shared' store', rets)) ∧
      Call args (.some fn) code (.Ok shared store') (.error e) :=
  ⟨hok.change_store store', herr.change_store_error store'⟩

example {contract : YulContract} {fnName : YulFunctionName} {f : FunctionDefinition}
    {args : List UInt256} {shared : SharedState .Yul} {store initStore : VarStore}
    {s₂ sOut : Yul.State} {rets : List UInt256}
    (hacct : Found shared) (hfn : contract.functions.get? fnName = some f)
    (hinit : (List.zip f.params args).foldr (fun p m => m.insert p.1 p.2)
      (f.rets.foldr (fun r m => m.insert r (UInt256.ofNat 0)) ∅) = initStore)
    (hbody : Exec (.Block f.body) (.some contract) (.Ok shared initStore) (.ok s₂))
    (hsOut : s₂.reviveJump.setStore (.Ok shared store) = sOut)
    (hrets : f.rets.map s₂.lookup! = rets)
    (harity : f.params.length = args.length) :
    Call args (.some fnName) (.some contract) (.Ok shared store) (.ok (sOut, rets)) :=
  Call.of_exec_body_ok hacct hfn hinit hbody hsOut hrets harity

example {contract : YulContract} {fnName : YulFunctionName} {f : FunctionDefinition}
    {args : List UInt256} {shared : SharedState .Yul} {store initStore : VarStore}
    {e : Yul.Exception}
    (hacct : Found shared) (hfn : contract.functions.get? fnName = some f)
    (hinit : (List.zip f.params args).foldr (fun p m => m.insert p.1 p.2)
      (f.rets.foldr (fun r m => m.insert r (UInt256.ofNat 0)) ∅) = initStore)
    (hbody : Exec (.Block f.body) (.some contract) (.Ok shared initStore) (.error e))
    (harity : f.params.length = args.length) :
    Call args (.some fnName) (.some contract) (.Ok shared store) (.error e) :=
  Call.of_exec_body_error hacct hfn hinit hbody harity

-- `CexpPure` byte-length boundaries (`Nat.log2 n / 8` equals `⌊log_256 n⌋` for all `n ≥ 1`)
example :
    EvmYul.EVM.CexpPure (UInt256.ofNat 0) = 10 ∧
    EvmYul.EVM.CexpPure (UInt256.ofNat 1) = 60 ∧
    EvmYul.EVM.CexpPure (UInt256.ofNat 255) = 60 ∧
    EvmYul.EVM.CexpPure (UInt256.ofNat 256) = 110 ∧
    EvmYul.EVM.CexpPure (UInt256.ofNat 65535) = 110 ∧
    EvmYul.EVM.CexpPure (UInt256.ofNat 65536) = 160 ∧
    EvmYul.EVM.CexpPure (UInt256.ofNat (2 ^ 248 - 1)) = 10 + 50 * 31 ∧
    EvmYul.EVM.CexpPure (UInt256.ofNat (2 ^ 248)) = 10 + 50 * 32 ∧
    EvmYul.EVM.CexpPure (UInt256.ofNat (2 ^ 256 - 1)) = 10 + 50 * 32 := by
  decide

end YulProofTests

end EvmYul.Proof.Tests
