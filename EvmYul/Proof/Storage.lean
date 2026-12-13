import EvmYul.StateOps
import EvmYul.SharedStateOps

/-! # Storage, transient storage, account map, and `Std.TreeMap` locality lemmas

Dialect-polymorphic (`τ : OperationType`) locality and frame lemmas for `Storage`,
`Account`, and `State` (`sload`, `sstore`, `tload`, `tstore`), together with in-place
`Std.TreeMap` update lemmas (`treeMap_insert_eq_self`, `treeMap_insert_insert_of_mem`).
-/

set_option autoImplicit false

namespace EvmYul

/-! ## In-place `Std.TreeMap` update lemmas -/

section TreeMapInPlace

universe u v

open Std.DTreeMap.Internal.Impl in
private theorem balanceL!_no_rot {α : Type u} {β : α → Type v} (k : α) (v : β k)
    (l r : Std.DTreeMap.Internal.Impl α β) (hlb : l.Balanced) (hrb : r.Balanced)
    (hbar : BalancedAtRoot l.size r.size) :
    balanceL! k v l r = .inner (l.size + 1 + r.size) k v l r := by
  cases r with
  | leaf =>
      cases l with
      | leaf => rfl
      | inner ls lk lv ll lr =>
          cases hlb with
          | inner hllb hlrb _ hsz =>
              have hls : ls ≤ 1 := by
                simp [BalancedAtRoot, size, Std.DTreeMap.Internal.delta] at hbar; omega
              cases ll with
              | inner _ _ _ _ _ => cases hllb; simp [size] at hsz; omega
              | leaf =>
                  cases lr with
                  | inner _ _ _ _ _ => cases hlrb; simp [size] at hsz; omega
                  | leaf => simp [size] at hsz; subst hsz; rfl
  | inner rs rk rv rl rr =>
      cases l with
      | leaf => simp [balanceL!, size, Nat.add_comm]
      | inner ls lk lv ll lr =>
          cases hlb; cases hrb
          have hnot : ¬ Std.DTreeMap.Internal.delta * rs < ls := by
            simp only [BalancedAtRoot, size, Std.DTreeMap.Internal.delta] at hbar ⊢
            omega
          simp only [balanceL!, size, hnot, ↓reduceIte]
          congr 1; omega

open Std.DTreeMap.Internal.Impl in
private theorem balanceR!_no_rot {α : Type u} {β : α → Type v} (k : α) (v : β k)
    (l r : Std.DTreeMap.Internal.Impl α β) (hlb : l.Balanced) (hrb : r.Balanced)
    (hbar : BalancedAtRoot l.size r.size) :
    balanceR! k v l r = .inner (l.size + 1 + r.size) k v l r := by
  cases l with
  | leaf =>
      cases r with
      | leaf => rfl
      | inner rs rk rv rl rr =>
          cases hrb with
          | inner hrlb hrrb _ hsz =>
              have hrs : rs ≤ 1 := by
                simp [BalancedAtRoot, size, Std.DTreeMap.Internal.delta] at hbar; omega
              cases rl with
              | inner _ _ _ _ _ => cases hrlb; simp [size] at hsz; omega
              | leaf =>
                  cases rr with
                  | inner _ _ _ _ _ => cases hrrb; simp [size] at hsz; omega
                  | leaf => simp [size] at hsz; subst hsz; rfl
  | inner ls lk lv ll lr =>
      cases r with
      | leaf => simp [balanceR!, size, Nat.add_comm]
      | inner rs rk rv rl rr =>
          cases hlb; cases hrb
          have hnot : ¬ rs > Std.DTreeMap.Internal.delta * ls := by
            simp only [BalancedAtRoot, size, Std.DTreeMap.Internal.delta] at hbar ⊢
            omega
          simp only [balanceR!, size, hnot, ↓reduceIte]
          congr 1; omega

open Std.DTreeMap.Internal.Impl in
private theorem impl_insert!_props_of_get? {α : Type u} {β : Type v} [Ord α] [Std.LawfulEqOrd α]
    (t : Std.DTreeMap.Internal.Impl α (fun _ => β)) (hbal : t.Balanced) (k : α) (v₀ : β)
    (hget : Const.get? t k = some v₀) :
    t.insert! k v₀ = t ∧
      ∀ v₁, (t.insert! k v₁).size = t.size ∧ (t.insert! k v₁).Balanced ∧
        ∀ v₂, (t.insert! k v₁).insert! k v₂ = t.insert! k v₂ := by
  induction t with
  | leaf => simp [Const.get?] at hget
  | inner sz k' v' l r ihl ihr =>
      cases hbal with
      | inner hlb hrb hbar hsz =>
          unfold Const.get? at hget
          split at hget <;> rename_i hcmp
          · obtain ⟨hselfL, hL⟩ := ihl hlb hget
            have hstep : ∀ v, (inner sz k' v' l r).insert! k v =
                inner sz k' v' (l.insert! k v) r := by
              intro v
              obtain ⟨hszV, hbalV, _⟩ := hL v
              conv => lhs; unfold insert!
              rw [hcmp]
              have hbar' : BalancedAtRoot (l.insert! k v).size r.size := by rw [hszV]; exact hbar
              rw [balanceL!_no_rot k' v' _ r hbalV hrb hbar', hszV, ← hsz]
            refine ⟨by rw [hstep v₀, hselfL], fun v₁ => ?_⟩
            obtain ⟨hsz1, hbal1, htwice1⟩ := hL v₁
            refine ⟨by rw [hstep v₁]; rfl, ?_, fun v₂ => ?_⟩
            · rw [hstep v₁]
              exact Balanced.inner hbal1 hrb (by rw [hsz1]; exact hbar) (by rw [hsz1]; exact hsz)
            · rw [hstep v₁, hstep v₂]
              conv => lhs; unfold insert!
              rw [hcmp, htwice1 v₂]
              obtain ⟨hsz2, hbal2, _⟩ := hL v₂
              have hbar' : BalancedAtRoot (l.insert! k v₂).size r.size := by rw [hsz2]; exact hbar
              rw [balanceL!_no_rot k' v' _ r hbal2 hrb hbar', hsz2, ← hsz]
          · obtain ⟨hselfR, hR⟩ := ihr hrb hget
            have hstep : ∀ v, (inner sz k' v' l r).insert! k v =
                inner sz k' v' l (r.insert! k v) := by
              intro v
              obtain ⟨hszV, hbalV, _⟩ := hR v
              conv => lhs; unfold insert!
              rw [hcmp]
              have hbar' : BalancedAtRoot l.size (r.insert! k v).size := by rw [hszV]; exact hbar
              rw [balanceR!_no_rot k' v' l _ hlb hbalV hbar', hszV, ← hsz]
            refine ⟨by rw [hstep v₀, hselfR], fun v₁ => ?_⟩
            obtain ⟨hsz1, hbal1, htwice1⟩ := hR v₁
            refine ⟨by rw [hstep v₁]; rfl, ?_, fun v₂ => ?_⟩
            · rw [hstep v₁]
              exact Balanced.inner hlb hbal1 (by rw [hsz1]; exact hbar) (by rw [hsz1]; exact hsz)
            · rw [hstep v₁, hstep v₂]
              conv => lhs; unfold insert!
              rw [hcmp, htwice1 v₂]
              obtain ⟨hsz2, hbal2, _⟩ := hR v₂
              have hbar' : BalancedAtRoot l.size (r.insert! k v₂).size := by rw [hsz2]; exact hbar
              rw [balanceR!_no_rot k' v' l _ hlb hbal2 hbar', hsz2, ← hsz]
          · have hk : k = k' := Std.LawfulEqOrd.eq_of_compare hcmp
            injection hget with hv
            subst hk; subst hv
            have h1 : ∀ v, (inner sz k v' l r).insert! k v = inner sz k v l r := by
              intro v
              conv => lhs; unfold insert!
              rw [hcmp]
            refine ⟨h1 v', fun v₁ => ?_⟩
            refine ⟨by rw [h1 v₁]; rfl, ?_, fun v₂ => ?_⟩
            · rw [h1 v₁]; exact Balanced.inner hlb hrb hbar hsz
            · rw [h1 v₁]
              conv => lhs; unfold insert!
              conv => rhs; unfold insert!
              rw [hcmp]

private theorem dTreeMap_mk_eq {α : Type u} {β : α → Type v} {cmp : α → α → Ordering}
    {a b : Std.DTreeMap.Internal.Impl α β}
    {ha : @Std.DTreeMap.Internal.Impl.WF α ⟨cmp⟩ β a}
    {hb : @Std.DTreeMap.Internal.Impl.WF α ⟨cmp⟩ β b} (h : a = b) :
    Std.DTreeMap.mk a ha = Std.DTreeMap.mk b hb := by
  subst h; rfl

theorem treeMap_insert_eq_self {α : Type u} {β : Type v} {cmp : α → α → Ordering}
    [Std.LawfulEqCmp cmp] (t : Std.TreeMap α β cmp) (k : α) (v : β) (h : t[k]? = some v) :
    t.insert k v = t := by
  let _ : Ord α := ⟨cmp⟩
  have _ : Std.LawfulEqOrd α := ⟨Std.LawfulEqCmp.eq_of_compare⟩
  rcases t with ⟨⟨impl, hwf⟩⟩
  have hget : Std.DTreeMap.Internal.Impl.Const.get? impl k = some v := h
  have hEq : (impl.insert k v hwf.balanced).impl = impl := by
    rw [Std.DTreeMap.Internal.Impl.insert_eq_insert!]
    exact (impl_insert!_props_of_get? impl hwf.balanced k v hget).1
  exact congrArg Std.TreeMap.mk (dTreeMap_mk_eq hEq)

theorem treeMap_insert_insert_of_mem {α : Type u} {β : Type v} {cmp : α → α → Ordering}
    [Std.LawfulEqCmp cmp] (t : Std.TreeMap α β cmp) (k : α) (v₀ v₁ v₂ : β)
    (h : t[k]? = some v₀) :
    (t.insert k v₁).insert k v₂ = t.insert k v₂ := by
  let _ : Ord α := ⟨cmp⟩
  have _ : Std.LawfulEqOrd α := ⟨Std.LawfulEqCmp.eq_of_compare⟩
  rcases t with ⟨⟨impl, hwf⟩⟩
  have hget : Std.DTreeMap.Internal.Impl.Const.get? impl k = some v₀ := h
  have hEq : ((impl.insert k v₁ hwf.balanced).impl.insert k v₂
      (hwf.insert (k := k) (v := v₁)).balanced).impl = (impl.insert k v₂ hwf.balanced).impl := by
    simp only [Std.DTreeMap.Internal.Impl.insert_eq_insert!]
    exact ((impl_insert!_props_of_get? impl hwf.balanced k v₀ hget).2 v₁).2.2 v₂
  exact congrArg Std.TreeMap.mk (dTreeMap_mk_eq hEq)

end TreeMapInPlace

/-! ## Storage is a key-local map -/

namespace Storage

/-- Writing one storage key leaves every other key alone. -/
theorem getD_insert_of_ne (σ : Storage) {k k' v d : UInt256} (h : k ≠ k') :
    (σ.insert k v).getD k' d = σ.getD k' d := by
  rw [Std.TreeMap.getD_insert, ite_eq_right]
  simpa using h

/-- Clearing one storage key leaves every other key alone. -/
theorem getD_erase_of_ne (σ : Storage) {k k' d : UInt256} (h : k ≠ k') :
    (σ.erase k).getD k' d = σ.getD k' d := by
  rw [Std.TreeMap.getD_erase, ite_eq_right]
  simpa using h

theorem getD_insert_self (σ : Storage) {k v d : UInt256} :
    (σ.insert k v).getD k d = v := by
  rw [Std.TreeMap.getD_insert, ite_eq_left]
  simp

theorem getD_erase_self (σ : Storage) {k d : UInt256} :
    (σ.erase k).getD k d = d := by
  rw [Std.TreeMap.getD_erase, ite_eq_left]
  simp

end Storage

/-! ## Account storage and transient storage are key-local -/

namespace Account

variable {τ : OperationType}

/-- Reading back the key just written yields the value written — including when
the value is zero and the key was therefore erased rather than inserted. -/
@[simp] theorem lookupStorage_updateStorage_self (acc : Account τ) (k v : UInt256) :
    (acc.updateStorage k v).lookupStorage k = v := by
  unfold updateStorage lookupStorage
  by_cases hv : v = default
  · subst hv
    simp only [beq_self_eq_true, ite_true]
    exact Storage.getD_erase_self _
  · rw [ite_eq_right (by simpa using hv)]
    exact Storage.getD_insert_self _

/-- An `SSTORE` to one key is invisible at every other key of the same account. -/
theorem lookupStorage_updateStorage_of_ne (acc : Account τ) {k k' v : UInt256} (h : k ≠ k') :
    (acc.updateStorage k v).lookupStorage k' = acc.lookupStorage k' := by
  unfold updateStorage lookupStorage
  by_cases hv : v = default
  · rw [ite_eq_left (by simpa using hv)]
    exact Storage.getD_erase_of_ne _ h
  · rw [ite_eq_right (by simpa using hv)]
    exact Storage.getD_insert_of_ne _ h

@[simp] theorem updateStorage_nonce (acc : Account τ) (k v : UInt256) :
    (acc.updateStorage k v).nonce = acc.nonce := by
  unfold updateStorage; split <;> rfl

@[simp] theorem updateStorage_balance (acc : Account τ) (k v : UInt256) :
    (acc.updateStorage k v).balance = acc.balance := by
  unfold updateStorage; split <;> rfl

@[simp] theorem updateStorage_code (acc : Account τ) (k v : UInt256) :
    (acc.updateStorage k v).code = acc.code := by
  unfold updateStorage; split <;> rfl

@[simp] theorem updateStorage_tstorage (acc : Account τ) (k v : UInt256) :
    (acc.updateStorage k v).tstorage = acc.tstorage := by
  unfold updateStorage; split <;> rfl

/-- Reading back the transient storage key just written yields the value written — including when
the value is zero and the key was therefore erased rather than inserted. -/
@[simp] theorem lookupTransientStorage_updateTransientStorage_self (acc : Account τ) (k v : UInt256) :
    (acc.updateTransientStorage k v).lookupTransientStorage k = v := by
  unfold updateTransientStorage lookupTransientStorage
  by_cases hv : v = default
  · subst hv
    simp only [beq_self_eq_true, ite_true]
    exact Storage.getD_erase_self _
  · rw [ite_eq_right (by simpa using hv)]
    exact Storage.getD_insert_self _

/-- A `TSTORE` to one key is invisible at every other key of the same account. -/
theorem lookupTransientStorage_updateTransientStorage_of_ne (acc : Account τ) {k k' v : UInt256}
    (h : k ≠ k') :
    (acc.updateTransientStorage k v).lookupTransientStorage k' = acc.lookupTransientStorage k' := by
  unfold updateTransientStorage lookupTransientStorage
  by_cases hv : v = default
  · rw [ite_eq_left (by simpa using hv)]
    exact Storage.getD_erase_of_ne _ h
  · rw [ite_eq_right (by simpa using hv)]
    exact Storage.getD_insert_of_ne _ h

@[simp] theorem updateTransientStorage_nonce (acc : Account τ) (k v : UInt256) :
    (acc.updateTransientStorage k v).nonce = acc.nonce := by
  unfold updateTransientStorage; split <;> rfl

@[simp] theorem updateTransientStorage_balance (acc : Account τ) (k v : UInt256) :
    (acc.updateTransientStorage k v).balance = acc.balance := by
  unfold updateTransientStorage; split <;> rfl

@[simp] theorem updateTransientStorage_code (acc : Account τ) (k v : UInt256) :
    (acc.updateTransientStorage k v).code = acc.code := by
  unfold updateTransientStorage; split <;> rfl

@[simp] theorem updateTransientStorage_storage (acc : Account τ) (k v : UInt256) :
    (acc.updateTransientStorage k v).storage = acc.storage := by
  unfold updateTransientStorage; split <;> rfl

end Account

/-! ## The account map is address-local -/

namespace State

variable {τ : OperationType}

@[simp] theorem lookupAccount_setAccount_self (σ : State τ) (a : AccountAddress) (acc : Account τ) :
    (σ.setAccount a acc).lookupAccount a = some acc := by
  unfold setAccount lookupAccount
  simp

/-- Writing one account leaves every other account alone. -/
theorem lookupAccount_setAccount_of_ne (σ : State τ) {a b : AccountAddress} (acc : Account τ)
    (h : a ≠ b) : (σ.setAccount a acc).lookupAccount b = σ.lookupAccount b := by
  unfold setAccount lookupAccount
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_insert, ite_eq_right]
  simpa using h

@[simp] theorem lookupAccount_updateAccount_self (σ : State τ) (a : AccountAddress)
    (acc : Account τ) :
    (σ.updateAccount a acc).lookupAccount a = some acc :=
  σ.lookupAccount_setAccount_self a acc

theorem lookupAccount_updateAccount_of_ne (σ : State τ) {a b : AccountAddress} (acc : Account τ)
    (h : a ≠ b) : (σ.updateAccount a acc).lookupAccount b = σ.lookupAccount b :=
  σ.lookupAccount_setAccount_of_ne acc h

/-- Any state whose `accountMap` was obtained by inserting an account at `codeOwner` looks up that
account at `codeOwner`. -/
theorem lookupAccount_of_accountMap_insert_self (σ : State τ) (am : AccountMap τ)
    (acct : Account τ) (h : σ.accountMap = am.insert σ.executionEnv.codeOwner acct) :
    σ.lookupAccount σ.executionEnv.codeOwner = some acct := by
  unfold lookupAccount
  rw [h]
  exact Std.TreeMap.getElem?_insert_self

/-- The persistent storage of account `a` at key `k`, defaulting to zero if absent. -/
def storageAt (σ : State τ) (a : AccountAddress) (k : UInt256) : UInt256 :=
  (σ.lookupAccount a).option ⟨0⟩ (Account.lookupStorage (k := k))

theorem storageAt_of_lookup_some {σ : State τ} {a : AccountAddress} {k : UInt256}
    {acc : Account τ} (h : σ.lookupAccount a = some acc) :
    σ.storageAt a k = acc.lookupStorage k := by
  simp only [storageAt, h, Option.option]

theorem storageAt_of_lookup_none {σ : State τ} {a : AccountAddress} {k : UInt256}
    (h : σ.lookupAccount a = none) : σ.storageAt a k = ⟨0⟩ := by
  simp only [storageAt, h, Option.option]

/-- The transient storage of account `a` at key `k`, defaulting to zero if absent. -/
def transientStorageAt (σ : State τ) (a : AccountAddress) (k : UInt256) : UInt256 :=
  (σ.lookupAccount a).option ⟨0⟩ (Account.lookupTransientStorage (k := k))

theorem transientStorageAt_of_lookup_some {σ : State τ} {a : AccountAddress} {k : UInt256}
    {acc : Account τ} (h : σ.lookupAccount a = some acc) :
    σ.transientStorageAt a k = acc.lookupTransientStorage k := by
  simp only [transientStorageAt, h, Option.option]

theorem transientStorageAt_of_lookup_none {σ : State τ} {a : AccountAddress} {k : UInt256}
    (h : σ.lookupAccount a = none) : σ.transientStorageAt a k = ⟨0⟩ := by
  simp only [transientStorageAt, h, Option.option]

/-! ## `SSTORE` -/

/-- `sstore` is guarded by a lookup of the executing account: with no such account it is a no-op. -/
theorem sstore_of_lookup_none {σ : State τ} {k v : UInt256}
    (hacc : σ.lookupAccount σ.executionEnv.codeOwner = none) : σ.sstore k v = σ := by
  simp only [State.sstore, State.lookupAccount] at hacc ⊢
  simp only [hacc, Option.option]

/-- With the executing account present, `sstore` is one account write in `accountMap`. -/
theorem sstore_accountMap {σ : State τ} {k v : UInt256} {acc : Account τ}
    (hacc : σ.lookupAccount σ.executionEnv.codeOwner = some acc) :
    (σ.sstore k v).accountMap
      = σ.accountMap.insert σ.executionEnv.codeOwner (acc.updateStorage k v) := by
  simp only [State.sstore, State.lookupAccount] at hacc ⊢
  simp only [hacc, Option.option]
  rfl

/-- The executing account after an `SSTORE` is the pre-state account with the key written. -/
theorem lookupAccount_sstore_self {σ : State τ} {k v : UInt256} {acc : Account τ}
    (hacc : σ.lookupAccount σ.executionEnv.codeOwner = some acc) :
    (σ.sstore k v).lookupAccount σ.executionEnv.codeOwner = some (acc.updateStorage k v) := by
  show (σ.sstore k v).accountMap.get? _ = _
  rw [sstore_accountMap hacc]
  exact lookupAccount_setAccount_self σ _ _

/-- `SSTORE` writes the key it was given. -/
theorem storageAt_sstore_self {σ : State τ} {k v : UInt256} {acc : Account τ}
    (hacc : σ.lookupAccount σ.executionEnv.codeOwner = some acc) :
    (σ.sstore k v).storageAt σ.executionEnv.codeOwner k = v := by
  rw [storageAt_of_lookup_some (lookupAccount_sstore_self hacc)]
  exact Account.lookupStorage_updateStorage_self acc k v

/-- **Storage key locality.** `SSTORE` is invisible at every other key of the
executing account. -/
theorem storageAt_sstore_of_ne_key {σ : State τ} {k k' v : UInt256}
    (h : k ≠ k') :
    (σ.sstore k v).storageAt σ.executionEnv.codeOwner k'
      = σ.storageAt σ.executionEnv.codeOwner k' := by
  cases hacc : σ.lookupAccount σ.executionEnv.codeOwner with
  | none => rw [sstore_of_lookup_none hacc]
  | some acc =>
      rw [storageAt_of_lookup_some (lookupAccount_sstore_self hacc),
        storageAt_of_lookup_some hacc]
      exact Account.lookupStorage_updateStorage_of_ne acc h

/-- **Unrelated accounts.** `SSTORE` writes only the executing account. -/
theorem lookupAccount_sstore_of_ne {σ : State τ} {k v : UInt256} {a : AccountAddress}
    (h : a ≠ σ.executionEnv.codeOwner) :
    (σ.sstore k v).lookupAccount a = σ.lookupAccount a := by
  cases hacc : σ.lookupAccount σ.executionEnv.codeOwner with
  | none => rw [sstore_of_lookup_none hacc]
  | some acc =>
      show (σ.sstore k v).accountMap.get? a = _
      rw [sstore_accountMap hacc]
      exact lookupAccount_setAccount_of_ne σ _ (Ne.symm h)

/-- **Unrelated storage.** `SSTORE` is invisible at every key of every other account. -/
theorem storageAt_sstore_of_ne_addr {σ : State τ} {k k' v : UInt256} {a : AccountAddress}
    (h : a ≠ σ.executionEnv.codeOwner) :
    (σ.sstore k v).storageAt a k' = σ.storageAt a k' := by
  unfold storageAt
  rw [lookupAccount_sstore_of_ne h]

/-- `SSTORE` leaves transient storage of every account untouched. -/
theorem transientStorageAt_sstore (σ : State τ) (k v : UInt256) (a : AccountAddress) (k' : UInt256) :
    (σ.sstore k v).transientStorageAt a k' = σ.transientStorageAt a k' := by
  by_cases ha : a = σ.executionEnv.codeOwner
  · subst ha
    cases hacc : σ.lookupAccount σ.executionEnv.codeOwner with
    | none => rw [sstore_of_lookup_none hacc]
    | some acc =>
        rw [transientStorageAt_of_lookup_some (lookupAccount_sstore_self hacc),
          transientStorageAt_of_lookup_some hacc]
        unfold Account.lookupTransientStorage
        rw [Account.updateStorage_tstorage]
  · unfold transientStorageAt
    rw [lookupAccount_sstore_of_ne ha]

/-- `SSTORE` emits no log. -/
@[simp] theorem sstore_logSeries (σ : State τ) (k v : UInt256) :
    (σ.sstore k v).substate.logSeries = σ.substate.logSeries := by
  cases hacc : σ.lookupAccount σ.executionEnv.codeOwner with
  | none => rw [sstore_of_lookup_none hacc]
  | some acc =>
      simp only [State.sstore, State.lookupAccount] at hacc ⊢
      simp only [hacc, Option.option]
      rfl

/-- `SSTORE` does not change `executionEnv`. -/
@[simp] theorem sstore_executionEnv (σ : State τ) (k v : UInt256) :
    (σ.sstore k v).executionEnv = σ.executionEnv := by
  cases hacc : σ.lookupAccount σ.executionEnv.codeOwner with
  | none => rw [sstore_of_lookup_none hacc]
  | some acc =>
      simp only [State.sstore, State.lookupAccount] at hacc ⊢
      simp only [hacc, Option.option]
      rfl

/-- `SSTORE` preserves `executionEnv.perm = true`. -/
theorem perm_sstore (σ : State τ) (k v : UInt256) (h : σ.executionEnv.perm = true) :
    (σ.sstore k v).executionEnv.perm = true := by
  rw [sstore_executionEnv]
  exact h

/-- `SSTORE` does not touch the pre-transaction snapshot `σ₀`. -/
@[simp] theorem sstore_σ₀ (σ : State τ) (k v : UInt256) : (σ.sstore k v).σ₀ = σ.σ₀ := by
  cases hacc : σ.lookupAccount σ.executionEnv.codeOwner with
  | none => rw [sstore_of_lookup_none hacc]
  | some acc =>
      simp only [State.sstore, State.lookupAccount] at hacc ⊢
      simp only [hacc, Option.option]
      rfl

/-! ## `SLOAD` -/

@[simp] theorem sload_fst_accountMap (σ : State τ) (k : UInt256) :
    (σ.sload k).1.accountMap = σ.accountMap := rfl

@[simp] theorem sload_fst_lookupAccount (σ : State τ) (k : UInt256) (a : AccountAddress) :
    (σ.sload k).1.lookupAccount a = σ.lookupAccount a := rfl

@[simp] theorem sload_fst_storageAt (σ : State τ) (k : UInt256) (a : AccountAddress) (k' : UInt256) :
    (σ.sload k).1.storageAt a k' = σ.storageAt a k' := rfl

@[simp] theorem sload_fst_transientStorageAt (σ : State τ) (k : UInt256) (a : AccountAddress)
    (k' : UInt256) :
    (σ.sload k).1.transientStorageAt a k' = σ.transientStorageAt a k' := rfl

@[simp] theorem sload_fst_executionEnv (σ : State τ) (k : UInt256) :
    (σ.sload k).1.executionEnv = σ.executionEnv := rfl

theorem perm_sload (σ : State τ) (k : UInt256) (h : σ.executionEnv.perm = true) :
    (σ.sload k).1.executionEnv.perm = true := h

@[simp] theorem sload_fst_logSeries (σ : State τ) (k : UInt256) :
    (σ.sload k).1.substate.logSeries = σ.substate.logSeries := rfl

@[simp] theorem sload_fst_σ₀ (σ : State τ) (k : UInt256) :
    (σ.sload k).1.σ₀ = σ.σ₀ := rfl

theorem sload_snd_eq (σ : State τ) (k : UInt256) :
    (σ.sload k).2 = σ.storageAt σ.executionEnv.codeOwner k := rfl

/-! ## `TLOAD` and `TSTORE` -/

@[simp] theorem tload_fst_eq (σ : State τ) (k : UInt256) :
    (σ.tload k).1 = σ := rfl

theorem tload_snd_eq (σ : State τ) (k : UInt256) :
    (σ.tload k).2 = σ.transientStorageAt σ.executionEnv.codeOwner k := rfl

theorem perm_tload (σ : State τ) (k : UInt256) (h : σ.executionEnv.perm = true) :
    (σ.tload k).1.executionEnv.perm = true := h

theorem tstore_of_lookup_none {σ : State τ} {k v : UInt256}
    (hacc : σ.lookupAccount σ.executionEnv.codeOwner = none) : σ.tstore k v = σ := by
  simp only [State.tstore, State.lookupAccount] at hacc ⊢
  simp only [hacc, Option.option]

theorem tstore_accountMap {σ : State τ} {k v : UInt256} {acc : Account τ}
    (hacc : σ.lookupAccount σ.executionEnv.codeOwner = some acc) :
    (σ.tstore k v).accountMap
      = σ.accountMap.insert σ.executionEnv.codeOwner (acc.updateTransientStorage k v) := by
  simp only [State.tstore, State.lookupAccount] at hacc ⊢
  simp only [hacc, Option.option]
  rfl

theorem lookupAccount_tstore_self {σ : State τ} {k v : UInt256} {acc : Account τ}
    (hacc : σ.lookupAccount σ.executionEnv.codeOwner = some acc) :
    (σ.tstore k v).lookupAccount σ.executionEnv.codeOwner = some (acc.updateTransientStorage k v) := by
  show (σ.tstore k v).accountMap.get? _ = _
  rw [tstore_accountMap hacc]
  exact lookupAccount_setAccount_self σ _ _

theorem transientStorageAt_tstore_self {σ : State τ} {k v : UInt256} {acc : Account τ}
    (hacc : σ.lookupAccount σ.executionEnv.codeOwner = some acc) :
    (σ.tstore k v).transientStorageAt σ.executionEnv.codeOwner k = v := by
  rw [transientStorageAt_of_lookup_some (lookupAccount_tstore_self hacc)]
  exact Account.lookupTransientStorage_updateTransientStorage_self acc k v

theorem transientStorageAt_tstore_of_ne_key {σ : State τ} {k k' v : UInt256} (h : k ≠ k') :
    (σ.tstore k v).transientStorageAt σ.executionEnv.codeOwner k'
      = σ.transientStorageAt σ.executionEnv.codeOwner k' := by
  cases hacc : σ.lookupAccount σ.executionEnv.codeOwner with
  | none => rw [tstore_of_lookup_none hacc]
  | some acc =>
      rw [transientStorageAt_of_lookup_some (lookupAccount_tstore_self hacc),
        transientStorageAt_of_lookup_some hacc]
      exact Account.lookupTransientStorage_updateTransientStorage_of_ne acc h

theorem lookupAccount_tstore_of_ne {σ : State τ} {k v : UInt256} {a : AccountAddress}
    (h : a ≠ σ.executionEnv.codeOwner) :
    (σ.tstore k v).lookupAccount a = σ.lookupAccount a := by
  cases hacc : σ.lookupAccount σ.executionEnv.codeOwner with
  | none => rw [tstore_of_lookup_none hacc]
  | some acc =>
      show (σ.tstore k v).accountMap.get? a = _
      rw [tstore_accountMap hacc]
      exact lookupAccount_setAccount_of_ne σ _ (Ne.symm h)

theorem transientStorageAt_tstore_of_ne_addr {σ : State τ} {k k' v : UInt256} {a : AccountAddress}
    (h : a ≠ σ.executionEnv.codeOwner) :
    (σ.tstore k v).transientStorageAt a k' = σ.transientStorageAt a k' := by
  unfold transientStorageAt
  rw [lookupAccount_tstore_of_ne h]

/-- `TSTORE` leaves persistent storage of every account untouched. -/
theorem storageAt_tstore (σ : State τ) (k v : UInt256) (a : AccountAddress) (k' : UInt256) :
    (σ.tstore k v).storageAt a k' = σ.storageAt a k' := by
  by_cases ha : a = σ.executionEnv.codeOwner
  · subst ha
    cases hacc : σ.lookupAccount σ.executionEnv.codeOwner with
    | none => rw [tstore_of_lookup_none hacc]
    | some acc =>
        rw [storageAt_of_lookup_some (lookupAccount_tstore_self hacc),
          storageAt_of_lookup_some hacc]
        unfold Account.lookupStorage
        rw [Account.updateTransientStorage_storage]
  · unfold storageAt
    rw [lookupAccount_tstore_of_ne ha]

@[simp] theorem tstore_substate (σ : State τ) (k v : UInt256) :
    (σ.tstore k v).substate = σ.substate := by
  cases hacc : σ.lookupAccount σ.executionEnv.codeOwner with
  | none => rw [tstore_of_lookup_none hacc]
  | some acc =>
      simp only [State.tstore, State.lookupAccount] at hacc ⊢
      simp only [hacc, Option.option]
      rfl

@[simp] theorem tstore_logSeries (σ : State τ) (k v : UInt256) :
    (σ.tstore k v).substate.logSeries = σ.substate.logSeries := by
  rw [tstore_substate]

@[simp] theorem tstore_executionEnv (σ : State τ) (k v : UInt256) :
    (σ.tstore k v).executionEnv = σ.executionEnv := by
  cases hacc : σ.lookupAccount σ.executionEnv.codeOwner with
  | none => rw [tstore_of_lookup_none hacc]
  | some acc =>
      simp only [State.tstore, State.lookupAccount] at hacc ⊢
      simp only [hacc, Option.option]
      rfl

theorem perm_tstore (σ : State τ) (k v : UInt256) (h : σ.executionEnv.perm = true) :
    (σ.tstore k v).executionEnv.perm = true := by
  rw [tstore_executionEnv]
  exact h

@[simp] theorem tstore_σ₀ (σ : State τ) (k v : UInt256) : (σ.tstore k v).σ₀ = σ.σ₀ := by
  cases hacc : σ.lookupAccount σ.executionEnv.codeOwner with
  | none => rw [tstore_of_lookup_none hacc]
  | some acc =>
      simp only [State.tstore, State.lookupAccount] at hacc ⊢
      simp only [hacc, Option.option]
      rfl

end State

end EvmYul
