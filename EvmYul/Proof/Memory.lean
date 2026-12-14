import EvmYul.MachineStateOps
import EvmYul.SharedStateOps
import EvmYul.Proof.UInt256

/-! # Memory read-over-write, framing, and `MachineState`/`ByteArray` lemmas

`MachineState.memory` is a flat `ByteArray`, written through `ByteArray.write`
and read back through `ByteArray.readWithPadding`. `ByteArray.write` computes on
lists of bytes (`List.take`/`List.drop`/`List.replicate`), while
`ByteArray.readWithPadding` clamps the slice and appends zero padding. Neither
reduces directly to `Array.extract` splices, so proofs about `MSTORE`, `MSTORE8`,
`MCOPY`, `MLOAD`, `KECCAK256`, and `RETURN` use the normal forms below.

Everything rests on `EvmYul.MachineStateOps`, `EvmYul.SharedStateOps`,
`EvmYul.Proof.UInt256`, and Lean core `ByteArray` lemmas.
-/

set_option autoImplicit false

namespace ByteArray

@[simp] theorem self_append_empty (b : ByteArray) : b ++ ByteArray.empty = b := by ext1; simp

@[simp] theorem empty_append_self (b : ByteArray) : ByteArray.empty ++ b = b := by ext1; simp

/-! ## Splicing -/

/-- The middle summand of a three-way append is exactly what sits at its offset. -/
theorem _root_.Array.extract_append_middle (A B C : Array UInt8) (i j : Nat)
    (hi : i = A.size) (hj : j = A.size + B.size) :
    (A ++ B ++ C).extract i j = B := by
  subst hi; subst hj; apply Array.ext'; simp

/-- A span ending inside the first summand only sees the first summand. -/
theorem _root_.Array.extract_append_of_le (A B C : Array UInt8) (i j : Nat) (h : j ≤ A.size) :
    (A ++ B ++ C).extract i j = A.extract i j := by
  apply Array.ext'
  simp only [Array.toList_extract, Array.toList_append, List.extract_eq_take_drop,
    List.append_assoc, ← List.drop_take]
  rw [List.take_append_of_le_length (by simpa using h)]

/-- A span starting past the middle summand only sees the last summand. -/
theorem _root_.Array.extract_append_of_ge (A B C : Array UInt8) (i j : Nat)
    (hij : i ≤ j) (h : A.size + B.size ≤ i) :
    (A ++ B ++ C).extract i j = C.extract (i - (A.size + B.size)) (j - (A.size + B.size)) := by
  apply Array.ext'
  simp only [Array.toList_extract, Array.toList_append, List.extract_eq_take_drop,
    List.append_assoc]
  rw [List.drop_append, List.drop_append,
      List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp; omega),
      show j - (A.size + B.size) - (i - (A.size + B.size)) = j - i from by omega]
  simp [Nat.sub_sub]

/-- The last summand of a two-way append is exactly what sits at its offset. -/
theorem _root_.Array.extract_append_tail (A B : Array UInt8) (i j : Nat)
    (hi : i = A.size) (hj : j = A.size + B.size) :
    (A ++ B).extract i j = B := by
  subst hi; subst hj; rw [Array.extract_append_right, Array.extract_size]

/-- Taking the first `n` elements of `A ++ Z` when `Z` has length `n - A.size` yields
`A.extract 0 n ++ Z`. -/
theorem _root_.Array.extract_zero_append (A Z : Array UInt8) (n : Nat)
    (hZ : Z.size = n - A.size) :
    (A ++ Z).extract 0 n = A.extract 0 n ++ Z := by
  rcases Nat.le_total n A.size with h | h
  · rw [Array.eq_empty_of_size_eq_zero (by omega : Z.size = 0)]
    simp
  · rw [Array.extract_eq_self_of_le (by simp; omega),
        Array.extract_eq_self_of_le h]

/-! ## Normal forms -/

/-- **`write` reduced.** Writing the whole of `src` at `destAddr`, with the span
inside `dest`, is the three-way splice. -/
theorem write_eq_of_fits (src dest : ByteArray) (destAddr len : Nat)
    (hlen : 0 < len) (hsrc : src.size = len) (hfit : destAddr + len ≤ dest.size) :
    ByteArray.write src 0 dest destAddr len
      = ⟨dest.data.extract 0 destAddr ++ src.data
          ++ dest.data.extract (destAddr + len) dest.size⟩ := by
  have hsd : src.data.toList.length = len := by
    rw [Array.length_toList]; exact hsrc
  have hdl : dest.data.toList.length = dest.size := Array.length_toList
  unfold ByteArray.write
  rw [ite_eq_right (by omega)]
  ext1
  apply Array.ext'
  simp only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hsd), hsd, hdl, Nat.sub_self,
    List.replicate_zero, List.append_nil, Array.toList_append, Array.toList_extract,
    List.extract_eq_take_drop, Nat.sub_zero]
  rw [show destAddr - dest.size = 0 from by omega, List.replicate_zero, List.append_nil]
  congr 1
  exact (List.take_of_length_le (by rw [List.length_drop, hdl]; exact Nat.le_refl _)).symm

/-- An in-bounds write does not resize the destination. -/
theorem size_write_of_fits (src dest : ByteArray) (destAddr len : Nat)
    (hlen : 0 < len) (hsrc : src.size = len) (hfit : destAddr + len ≤ dest.size) :
    (ByteArray.write src 0 dest destAddr len).size = dest.size := by
  rw [write_eq_of_fits src dest destAddr len hlen hsrc hfit]
  show (_ : Array UInt8).size = _
  simp only [Array.size_append, Array.size_extract, ByteArray.size_data]
  have hs : src.data.size = len := by simpa using hsrc
  omega

/-- **`write` reduced, growing case.** When the written span reaches the end of
`dest` or past it, `write` zero-extends `dest` up to `destAddr` and appends `src`. -/
theorem write_eq_of_grows (src dest : ByteArray) (destAddr len : Nat)
    (hlen : 0 < len) (hsrc : src.size = len) (hcov : dest.size ≤ destAddr + len) :
    ByteArray.write src 0 dest destAddr len
      = ⟨dest.data.extract 0 destAddr ++ Array.replicate (destAddr - dest.size) 0
          ++ src.data⟩ := by
  have hsd : src.data.toList.length = len := by
    rw [Array.length_toList]; exact hsrc
  have hdl : dest.data.toList.length = dest.size := Array.length_toList
  unfold ByteArray.write
  rw [ite_eq_right (by omega)]
  ext1
  apply Array.ext'
  simp only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hsd), hsd, hdl, Nat.sub_self,
    List.replicate_zero, List.append_nil, Array.toList_append, Array.toList_extract,
    Array.toList_replicate, List.extract_eq_take_drop, Nat.sub_zero]
  rw [List.drop_eq_nil_of_le (by rw [hdl]; exact hcov), List.append_nil, List.take_append, hdl,
      List.take_replicate, Nat.min_self]

/-- Size of a general `ByteArray.write` for any `srcAddr` and `src.size`. -/
theorem size_write_general (src dest : ByteArray) (srcAddr destAddr len : Nat)
    (hlen : 0 < len) :
    (ByteArray.write src srcAddr dest destAddr len).size = max dest.size (destAddr + len) := by
  change (ByteArray.write src srcAddr dest destAddr len).data.size = _
  rw [← Array.length_toList]
  unfold ByteArray.write
  rw [ite_eq_right (by omega)]
  have hdl : dest.data.toList.length = dest.size := Array.length_toList
  dsimp only
  simp only [List.length_append, List.length_take, List.length_replicate, List.length_drop, hdl]
  omega

/-- **How far a `write` grows its destination.** -/
theorem size_write (src dest : ByteArray) (destAddr len : Nat)
    (hlen : 0 < len) (hsrc : src.size = len) :
    (ByteArray.write src 0 dest destAddr len).size = max dest.size (destAddr + len) := by
  have _ := hsrc
  exact size_write_general src dest 0 destAddr len hlen

/-- **`readWithPadding` reduced.** An in-bounds read needs no padding and no
clamping, so it is a plain `extract`. -/
theorem readWithPadding_eq_extract (source : ByteArray) (addr len : Nat)
    (hlen : 0 < len) (hlen64 : len < 2 ^ 64) (hfit : addr + len ≤ source.size) :
    source.readWithPadding addr len = source.extract addr (addr + len) := by
  unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
  rw [ite_eq_right (by omega)]
  simp only []
  rw [ite_eq_right (by omega), show min len (source.size - addr) = len from by omega]
  have hEq : (⟨⟨(source.data.toList.drop addr).take len⟩⟩ : ByteArray) =
      source.extract addr (addr + len) := by
    ext1
    apply Array.ext'
    simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
    rw [show addr + len - addr = len from by omega]
  rw [hEq]
  have hsize : (source.extract addr (addr + len)).size = len := by
    simp; omega
  rw [hsize, Nat.sub_self]
  ext1
  simp

/-- `readWithoutPadding` is an `Array.extract` slice of the underlying data. -/
theorem readWithoutPadding_eq_extract (source : ByteArray) (addr len : Nat) :
    source.readWithoutPadding addr len = ⟨source.data.extract addr (addr + len)⟩ := by
  unfold ByteArray.readWithoutPadding
  split
  · ext1
    simp only [ByteArray.data_empty]
    exact (Array.extract_eq_empty_of_le (by rw [ByteArray.size_data]; omega)).symm
  · dsimp only
    ext1
    apply Array.ext'
    simp only [Array.toList_extract, List.extract_eq_take_drop]
    rw [show addr + len - addr = len from by omega]
    rcases Nat.le_total len (source.size - addr) with hle | hle
    · rw [Nat.min_eq_left hle]
    · rw [Nat.min_eq_right hle,
        List.take_of_length_le
          (by rw [List.length_drop, Array.length_toList, ByteArray.size_data]; exact Nat.le_refl _)]
      exact (List.take_of_length_le
        (by rw [List.length_drop, Array.length_toList, ByteArray.size_data]; exact hle)).symm

/-- `readWithPadding` always produces `len` bytes when `len < 2 ^ 64`. -/
theorem readWithPadding_size (m : ByteArray) (addr len : Nat) (hl64 : len < 2 ^ 64) :
    (m.readWithPadding addr len).size = len := by
  unfold ByteArray.readWithPadding
  rw [ite_eq_right (by omega)]
  dsimp only
  rw [readWithoutPadding_eq_extract, ByteArray.size_append]
  simp only [ByteArray.size, Array.size_extract, Array.size_replicate]
  omega

/-- The `i`-th byte of `m`, or `0` when `i ≥ m.size`. -/
def getByte (m : ByteArray) (i : Nat) : UInt8 :=
  (m.data[i]?).getD 0

/-- General pointwise byte semantics of `ByteArray.write`, valid for any `srcAddr`, `src.size`,
and `dest.size`. -/
theorem write_getByte_general (src dest : ByteArray) (srcAddr destAddr len j : Nat)
    (hlen : 0 < len) :
    getByte (ByteArray.write src srcAddr dest destAddr len) j =
      if destAddr ≤ j ∧ j < destAddr + len then
        getByte src (srcAddr + (j - destAddr))
      else getByte dest j := by
  unfold ByteArray.write getByte
  rw [ite_eq_right (by omega)]
  dsimp only
  let sourceBytes := (src.data.toList.drop srcAddr).take len
  let writeBytes := sourceBytes ++ List.replicate (len - sourceBytes.length) 0
  have hwb_len : writeBytes.length = len := by
    dsimp only [writeBytes]
    rw [List.length_append, List.length_replicate]
    have hsl : sourceBytes.length ≤ len := by
      dsimp only [sourceBytes]
      rw [List.length_take]
      exact Nat.min_le_left _ _
    omega
  let pre := dest.data.toList ++ List.replicate (destAddr - dest.data.toList.length) 0
  have hpre_len : (pre.take destAddr).length = destAddr := by
    rw [List.length_take]
    dsimp only [pre]
    rw [List.length_append, List.length_replicate]
    omega
  have hmid_len : (pre.take destAddr ++ writeBytes).length = destAddr + len := by
    rw [List.length_append, hpre_len, hwb_len]
  change ((Array.mk (pre.take destAddr ++ writeBytes ++ dest.data.toList.drop (destAddr + len)))[j]?).getD 0 = _
  simp only [← Array.getElem?_toList]
  by_cases h1 : j < destAddr
  · rw [ite_eq_right (by omega)]
    rw [List.getElem?_append_left (by rw [hmid_len]; omega),
        List.getElem?_append_left (by rw [hpre_len]; omega),
        List.getElem?_take_of_lt h1]
    dsimp only [pre]
    by_cases h2 : j < dest.data.toList.length
    · rw [List.getElem?_append_left h2]
    · rw [List.getElem?_append_right (by omega), List.getElem?_replicate,
          List.getElem?_eq_none (by omega)]
      split <;> rfl
  · by_cases h2 : j < destAddr + len
    · rw [ite_eq_left (by omega)]
      rw [List.getElem?_append_left (by rw [hmid_len]; omega),
          List.getElem?_append_right (by rw [hpre_len]; omega), hpre_len]
      dsimp only [writeBytes, sourceBytes]
      have hk : j - destAddr < len := by omega
      by_cases h3 : j - destAddr < ((src.data.toList.drop srcAddr).take len).length
      · rw [List.getElem?_append_left h3, List.getElem?_take_of_lt hk, List.getElem?_drop]
      · rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
        have hlen_drop : (src.data.toList.drop srcAddr).length ≤ j - destAddr := by
          rw [List.length_take] at h3
          omega
        rw [List.length_drop] at hlen_drop
        rw [List.getElem?_eq_none (by omega)]
        split <;> rfl
    · rw [ite_eq_right (by omega)]
      rw [List.getElem?_append_right (by rw [hmid_len]; omega), hmid_len, List.getElem?_drop,
          show destAddr + len + (j - (destAddr + len)) = j from by omega]

/-- Pointwise byte semantics of `ByteArray.write` at `srcAddr = 0` when `src.size = len`. -/
theorem write_getByte (src dest : ByteArray) (destAddr len j : Nat)
    (hlen : 0 < len) (hsrc : src.size = len) :
    getByte (ByteArray.write src 0 dest destAddr len) j =
      if destAddr ≤ j ∧ j < destAddr + len then getByte src (j - destAddr) else getByte dest j := by
  have _ := hsrc
  simpa only [Nat.zero_add] using write_getByte_general src dest 0 destAddr len j hlen

/-- Reading byte `k < len` from a padded read at `addr` yields byte `addr + k` of `m`
(or `0` beyond `m.size`). -/
theorem readWithPadding_getByte (m : ByteArray) (addr len k : Nat)
    (hl64 : len < 2 ^ 64) (hk : k < len) :
    getByte (m.readWithPadding addr len) k = getByte m (addr + k) := by
  unfold ByteArray.readWithPadding
  rw [ite_eq_right (by omega)]
  dsimp only
  rw [readWithoutPadding_eq_extract]
  unfold getByte
  rw [ByteArray.data_append]
  dsimp only
  rw [Array.getElem?_append]
  split
  · rename_i h
    rw [Array.size_extract] at h
    rw [Array.getElem?_extract, ite_eq_left h]
  · rename_i h
    rw [Array.size_extract] at h
    rw [Array.getElem?_replicate, Array.getElem?_eq_none (by omega)]
    split <;> rfl

/-- Two memories that agree on every byte in `[addr, addr + len)` produce equal
padded reads of that span. -/
theorem readWithPadding_congr (m₁ m₂ : ByteArray) (addr len : Nat) (hl64 : len < 2 ^ 64)
    (h : ∀ k < len, getByte m₁ (addr + k) = getByte m₂ (addr + k)) :
    m₁.readWithPadding addr len = m₂.readWithPadding addr len := by
  have h₁ : (m₁.readWithPadding addr len).size = len := readWithPadding_size m₁ addr len hl64
  have h₂ : (m₂.readWithPadding addr len).size = len := readWithPadding_size m₂ addr len hl64
  refine ByteArray.ext_getElem (by omega) fun k hk₁ hk₂ => ?_
  have hk : k < len := by omega
  have heq := h k hk
  rw [← readWithPadding_getByte m₁ addr len k hl64 hk,
      ← readWithPadding_getByte m₂ addr len k hl64 hk] at heq
  unfold getByte at heq
  have hk₁' : k < (m₁.readWithPadding addr len).data.size := by rwa [ByteArray.size_data]
  have hk₂' : k < (m₂.readWithPadding addr len).data.size := by rwa [ByteArray.size_data]
  rw [Array.getElem?_eq_getElem hk₁', Array.getElem?_eq_getElem hk₂'] at heq
  simpa only [Option.getD_some, ByteArray.getElem_eq_getElem_data] using heq

theorem readWithPadding_data_toList (mem : ByteArray) {off len : Nat}
    (hlen : len < 2 ^ 64) :
    (mem.readWithPadding off len).data.toList =
      (List.range len).map (fun i => mem.data.toList.getD (off + i) 0) := by
  have hsz : (mem.readWithPadding off len).data.toList.length = len := by
    rw [Array.length_toList]
    exact ByteArray.readWithPadding_size mem off len hlen
  refine List.ext_getElem (by simp [hsz]) fun i h₁ h₂ => ?_
  have hi : i < len := by simpa using h₂
  have hgb := ByteArray.readWithPadding_getByte mem off len i hlen hi
  unfold ByteArray.getByte at hgb
  rw [← Array.getElem?_toList, ← Array.getElem?_toList, List.getElem?_eq_getElem h₁,
    Option.getD_some, ← List.getD_eq_getElem?_getD] at hgb
  rw [List.getElem_map, List.getElem_range]
  exact hgb

theorem readWithPadding_zero (mem : ByteArray) (off : Nat) :
    mem.readWithPadding off 0 = ByteArray.empty := by
  ext1; apply Array.ext'
  exact readWithPadding_data_toList mem (by decide : (0 : Nat) < 2 ^ 64)

theorem readWithPadding_exact (mem : ByteArray) (off : Nat) (bs : List UInt8)
    (hlen : bs.length < 2 ^ 64)
    (hsize : off + bs.length ≤ mem.size)
    (hslice : (mem.data.toList.drop off).take bs.length = bs) :
    mem.readWithPadding off bs.length = ByteArray.mk ⟨bs⟩ := by
  cases bs with
  | nil =>
      rw [List.length_nil, readWithPadding_zero]
      ext1; apply Array.ext'
      rfl
  | cons b bs' =>
      rw [ByteArray.readWithPadding_eq_extract mem off (b :: bs').length (Nat.succ_pos _) hlen
        hsize]
      ext1; apply Array.ext'
      rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
        Nat.add_sub_cancel_left, hslice]

theorem readWithPadding_eq_of_bytes_eq {m₁ m₂ : ByteArray} {off len : Nat}
    (hlen : len < 2 ^ 64)
    (hbytes : ∀ i < len, m₁.data.toList.getD (off + i) 0 = m₂.data.toList.getD (off + i) 0) :
    m₁.readWithPadding off len = m₂.readWithPadding off len :=
  ByteArray.readWithPadding_congr m₁ m₂ off len hlen fun i hi => by
    unfold ByteArray.getByte
    rw [← Array.getElem?_toList, ← Array.getElem?_toList,
      ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
    exact hbytes i hi

/-! ## Read-over-write -/

/-- **Read-over-write, in-bounds case.** -/
theorem readWithPadding_write_self_of_fits (src dest : ByteArray) (destAddr len : Nat)
    (hlen : 0 < len) (hlen64 : len < 2 ^ 64) (hsrc : src.size = len)
    (hfit : destAddr + len ≤ dest.size) :
    (ByteArray.write src 0 dest destAddr len).readWithPadding destAddr len = src := by
  rw [readWithPadding_eq_extract _ _ _ hlen hlen64
        (by rw [size_write_of_fits src dest destAddr len hlen hsrc hfit]; omega),
      write_eq_of_fits src dest destAddr len hlen hsrc hfit]
  have hA : (dest.data.extract 0 destAddr).size = destAddr := by
    simp only [Array.size_extract, ByteArray.size_data]
    omega
  have hB : src.data.size = len := by simpa using hsrc
  ext1
  simp only [ByteArray.data_extract]
  exact Array.extract_append_middle _ _ _ _ _ hA.symm (by omega)

/-- **Read-over-write, growing case.** -/
theorem readWithPadding_write_self_of_grows (src dest : ByteArray) (destAddr len : Nat)
    (hlen : 0 < len) (hlen64 : len < 2 ^ 64) (hsrc : src.size = len)
    (hcov : dest.size ≤ destAddr + len) :
    (ByteArray.write src 0 dest destAddr len).readWithPadding destAddr len = src := by
  have hsz := size_write src dest destAddr len hlen hsrc
  have hsd : src.data.size = len := by simpa using hsrc
  rw [readWithPadding_eq_extract _ _ _ hlen hlen64 (by omega),
      write_eq_of_grows src dest destAddr len hlen hsrc hcov]
  have hP : (dest.data.extract 0 destAddr
      ++ Array.replicate (destAddr - dest.size) (0 : UInt8)).size = destAddr := by
    simp only [Array.size_append, Array.size_extract, Array.size_replicate,
      ByteArray.size_data, Nat.sub_zero]
    omega
  ext1
  simp only [ByteArray.data_extract]
  exact Array.extract_append_tail _ _ _ _ hP.symm (by omega)

/-- **Read-over-write, unconditional.** Reading back the span that was written returns
the source whatever `dest.size` was. -/
theorem readWithPadding_write_self (src dest : ByteArray) (destAddr len : Nat)
    (hlen : 0 < len) (hlen64 : len < 2 ^ 64) (hsrc : src.size = len) :
    (ByteArray.write src 0 dest destAddr len).readWithPadding destAddr len = src := by
  rcases Nat.lt_or_ge (destAddr + len) dest.size with h | h
  · exact readWithPadding_write_self_of_fits src dest destAddr len hlen hlen64 hsrc (by omega)
  · exact readWithPadding_write_self_of_grows src dest destAddr len hlen hlen64 hsrc h

/-- **Frame, below (arbitrary destination size).** A read entirely below the written
span is unaffected, whether or not the write fits inside `dest`. -/
theorem readWithPadding_write_of_le_uncond (src dest : ByteArray) (destAddr len a l : Nat)
    (hlen : 0 < len) (hsrc : src.size = len)
    (hl64 : l < 2 ^ 64) (hbelow : a + l ≤ destAddr) :
    (ByteArray.write src 0 dest destAddr len).readWithPadding a l
      = dest.readWithPadding a l := by
  refine readWithPadding_congr _ _ a l hl64 fun k hk => ?_
  rw [write_getByte src dest destAddr len (a + k) hlen hsrc, ite_eq_right (by omega)]

/-- **Frame, above (arbitrary destination size).** A read entirely above the written
span is unaffected, whether or not the write or read fits inside `dest`. -/
theorem readWithPadding_write_of_ge_uncond (src dest : ByteArray) (destAddr len a l : Nat)
    (hlen : 0 < len) (hsrc : src.size = len)
    (hl64 : l < 2 ^ 64) (habove : destAddr + len ≤ a) :
    (ByteArray.write src 0 dest destAddr len).readWithPadding a l
      = dest.readWithPadding a l := by
  refine readWithPadding_congr _ _ a l hl64 fun k hk => ?_
  rw [write_getByte src dest destAddr len (a + k) hlen hsrc, ite_eq_right (by omega)]

/-- **Frame, below.** A read entirely below the written span is unaffected. -/
theorem readWithPadding_write_of_le (src dest : ByteArray) (destAddr len a l : Nat)
    (hlen : 0 < len) (hsrc : src.size = len) (hfit : destAddr + len ≤ dest.size)
    (hl : 0 < l) (hl64 : l < 2 ^ 64) (hbelow : a + l ≤ destAddr) :
    (ByteArray.write src 0 dest destAddr len).readWithPadding a l
      = dest.readWithPadding a l := by
  have _ := hfit; have _ := hl
  exact readWithPadding_write_of_le_uncond src dest destAddr len a l hlen hsrc hl64 hbelow

/-- **Frame, above.** A read entirely above the written span is unaffected. -/
theorem readWithPadding_write_of_ge (src dest : ByteArray) (destAddr len a l : Nat)
    (hlen : 0 < len) (hsrc : src.size = len) (hfit : destAddr + len ≤ dest.size)
    (hl : 0 < l) (hl64 : l < 2 ^ 64) (habove : destAddr + len ≤ a)
    (hend : a + l ≤ dest.size) :
    (ByteArray.write src 0 dest destAddr len).readWithPadding a l
      = dest.readWithPadding a l := by
  have _ := hfit; have _ := hl; have _ := hend
  exact readWithPadding_write_of_ge_uncond src dest destAddr len a l hlen hsrc hl64 habove

end ByteArray

namespace EvmYul

/-- `UInt256.toByteArray` always produces 32 bytes. -/
theorem UInt256.size_toByteArray (v : UInt256) : (UInt256.toByteArray v).size = 32 :=
  UInt256.toByteArray_size v

/-! ## What is in a stored word -/

/-- The contents of a stored word, as a list of 32 bytes. -/
theorem UInt256.toList_data_toByteArray (v : UInt256) :
    (UInt256.toByteArray v).data.toList = toBeBytesFixed v.toNat 32 := by
  have hlt : v.toNat < 256 ^ 32 := by
    rw [show (256 : Nat) ^ 32 = UInt256.size from by decide]
    exact v.val.isLt
  rw [toBeBytesFixed_eq_zeroPad v.toNat 32 hlt, UInt256.toByteArray_data_toList]

/-- A single byte of a stored word, read out with `ByteArray.get!` and as a `Nat`. -/
theorem UInt256.toNat_get!_toByteArray (v : UInt256) (i : Nat) (h : i < 32) :
    ((UInt256.toByteArray v).get! i).toNat = v.toNat / 256 ^ (31 - i) % 256 := by
  have hlist : i < (UInt256.toByteArray v).data.toList.length := by
    rw [UInt256.toList_data_toByteArray, length_toBeBytesFixed]; exact h
  have hidx : i < (UInt256.toByteArray v).data.size := by
    rwa [← Array.length_toList]
  show ((UInt256.toByteArray v).data[i]!).toNat = _
  rw [getElem!_pos (UInt256.toByteArray v).data i hidx, ← Array.getElem_toList hidx]
  rw [List.getElem_of_eq (UInt256.toList_data_toByteArray v) hlist,
      toNat_getElem_toBeBytesFixed]

/-- The contents of a stored word as a `List Nat` of 32 bytes. -/
theorem UInt256.map_toNat_get!_toByteArray (v : UInt256) :
    (List.range (UInt256.toByteArray v).size).map
        (fun i => ((UInt256.toByteArray v).get! i).toNat)
      = (List.range 32).map (fun i => v.toNat / 256 ^ (32 - 1 - i) % 256) := by
  rw [UInt256.size_toByteArray]
  refine List.ext_getElem (by simp) fun i h₁ _ => ?_
  have hi : i < 32 := by simpa using h₁
  simpa using UInt256.toNat_get!_toByteArray v i hi

/-- The first four bytes of a word are its 32 highest bits. -/
theorem UInt256.toByteArray_take_4 (w : UInt256) :
    w.toByteArray.data.toList.take 4 = toBeBytesFixed (w.toNat / 2 ^ 224) 4 := by
  rw [UInt256.toList_data_toByteArray]
  refine List.ext_getElem (by simp) fun i _ h₂ => ?_
  have hi : i < 4 := by simpa using h₂
  rw [List.getElem_take, getElem_toBeBytesFixed, getElem_toBeBytesFixed,
    show 32 - 1 - i = 28 + (4 - 1 - i) by omega, Nat.pow_add, Nat.div_div_eq_div_mul]

/-- The last four bytes of a word are its 32 lowest bits. -/
theorem UInt256.toByteArray_drop_28 (w : UInt256) :
    w.toByteArray.data.toList.drop 28 = toBeBytesFixed w.toNat 4 := by
  rw [UInt256.toList_data_toByteArray]
  refine List.ext_getElem (by simp) fun i _ h₂ => ?_
  have hi : i < 4 := by simpa using h₂
  rw [List.getElem_drop, getElem_toBeBytesFixed, getElem_toBeBytesFixed,
    show 32 - 1 - (28 + i) = 4 - 1 - i by omega]

namespace MachineState

/-! ## `MachineState.M` monotonicity, rounding, and bounds -/

theorem M_zero (s f : Nat) : MachineState.M s f 0 = s := rfl

theorem M_ge (s f l : Nat) : s ≤ MachineState.M s f l := by
  cases l with
  | zero => exact Nat.le_refl _
  | succ l' => exact Nat.le_max_left _ _

theorem M_mono {s₁ s₂ f₁ f₂ l₁ l₂ : Nat} (hs : s₁ ≤ s₂) (hfl : l₁ ≠ 0 → f₁ + l₁ ≤ f₂ + l₂ ∧ l₂ ≠ 0) :
    MachineState.M s₁ f₁ l₁ ≤ MachineState.M s₂ f₂ l₂ := by
  cases l₁ with
  | zero => exact Nat.le_trans hs (M_ge _ _ _)
  | succ l₁' =>
    obtain ⟨hsum, hl₂⟩ := hfl (Nat.succ_ne_zero l₁')
    cases l₂ with
    | zero => exact absurd rfl hl₂
    | succ l₂' =>
      change max s₁ ((f₁ + (l₁' + 1) + 31) / 32) ≤ max s₂ ((f₂ + (l₂' + 1) + 31) / 32)
      have hdiv : (f₁ + (l₁' + 1) + 31) / 32 ≤ (f₂ + (l₂' + 1) + 31) / 32 := by omega
      omega

theorem M_mul_32_ge_of_pos {s f l : Nat} (hl : 0 < l) :
    f + l ≤ MachineState.M s f l * 32 := by
  cases l with
  | zero => omega
  | succ l' =>
    change f + (l' + 1) ≤ max s ((f + (l' + 1) + 31) / 32) * 32
    have h1 : (f + (l' + 1) + 31) / 32 ≤ max s ((f + (l' + 1) + 31) / 32) := Nat.le_max_right _ _
    omega

theorem M_mul_32_ge {s f : Nat} : f + 32 ≤ MachineState.M s f 32 * 32 :=
  M_mul_32_ge_of_pos (by decide)

theorem M_le_of_bound {limitWords s f l : Nat} (hs : s ≤ limitWords)
    (hfl : l ≠ 0 → f + l ≤ limitWords * 32) :
    MachineState.M s f l ≤ limitWords := by
  cases l with
  | zero => exact hs
  | succ l' =>
    have hfl' := hfl (Nat.succ_ne_zero l')
    change max s ((f + (l' + 1) + 31) / 32) ≤ limitWords
    omega

theorem M_mul_32_le_of_bound {limit s f l : Nat} (hdiv : limit % 32 = 0)
    (hs : s * 32 ≤ limit) (hfl : l ≠ 0 → f + l ≤ limit) :
    MachineState.M s f l * 32 ≤ limit := by
  cases l with
  | zero => exact hs
  | succ l' =>
    have hfl' := hfl (Nat.succ_ne_zero l')
    change max s ((f + (l' + 1) + 31) / 32) * 32 ≤ limit
    have hmul : (f + (l' + 1) + 31) / 32 * 32 ≤ limit := by omega
    by_cases h : s ≤ (f + (l' + 1) + 31) / 32
    · rw [Nat.max_eq_right h]; exact hmul
    · rw [Nat.max_eq_left (by omega)]; exact hs

theorem M_mul_32_le_of_bound_32 {limit s f : Nat} (hdiv : limit % 32 = 0)
    (hs : s * 32 ≤ limit) (hf : f + 32 ≤ limit) :
    MachineState.M s f 32 * 32 ≤ limit :=
  M_mul_32_le_of_bound hdiv hs (fun _ => hf)

/-! ## `activeWords` and `lookupMemory` -/

/-- Updating `activeWords` leaves `memory` unchanged. -/
theorem memory_activeWords_update (μ : MachineState) (n : UInt256) :
    ({ μ with activeWords := n } : MachineState).memory = μ.memory := rfl

/-- Growing `activeWords` without wrapping `UInt256` preserves every `lookupMemory` whenever
`m.memory.size ≤ m.activeWords.toNat ⋅ 32`. -/
theorem lookupMemory_activeWords_mono (m : MachineState) {aw' : Nat}
    (hsize : m.memory.size ≤ m.activeWords.toNat * 32)
    (hle : m.activeWords.toNat ≤ aw') (hbound : aw' < 2 ^ 256)
    (b : UInt256) :
    ({ m with activeWords := UInt256.ofNat aw' }).lookupMemory b = m.lookupMemory b := by
  unfold MachineState.lookupMemory
  dsimp only
  rw [UInt256.toNat_ofNat_of_lt hbound]
  by_cases hge : b.toNat ≥ m.memory.size
  · have h1 : b.toNat ≥ m.memory.size ∨ b.toNat ≥ aw' * 32 := Or.inl hge
    have h2 : b.toNat ≥ m.memory.size ∨ b.toNat ≥ m.activeWords.toNat * 32 := Or.inl hge
    rw [ite_eq_left h1, ite_eq_left h2]
  · have hc1 : ¬ (b.toNat ≥ m.memory.size ∨ b.toNat ≥ aw' * 32) := by omega
    have hc2 : ¬ (b.toNat ≥ m.memory.size ∨ b.toNat ≥ m.activeWords.toNat * 32) := by omega
    rw [ite_eq_right hc1, ite_eq_right hc2]

/-- Growing `activeWords` via `MachineState.M m.activeWords.toNat f l` changes no word of memory
provided the new word count does not wrap `UInt256`. -/
theorem lookupMemory_activeWords_M (m : MachineState) (f l : Nat) (b : UInt256)
    (hsize : m.memory.size ≤ m.activeWords.toNat * 32)
    (hbound : MachineState.M m.activeWords.toNat f l < 2 ^ 256) :
    ({ m with
        activeWords := UInt256.ofNat (MachineState.M m.activeWords.toNat f l) }).lookupMemory
      b = m.lookupMemory b :=
  lookupMemory_activeWords_mono m hsize (M_ge _ _ _) hbound b

/-! ## Record-update normalization -/

/-- If `m₁` differs from `m₀` only in `memory` and `activeWords`, then updating `m₁.activeWords`
to `aw` does too. -/
theorem activeWords_update_eq {m₀ m₁ : MachineState} (aw : UInt256)
    (h : { m₀ with memory := m₁.memory, activeWords := m₁.activeWords } = m₁) :
    { m₀ with memory := m₁.memory, activeWords := aw } = { m₁ with activeWords := aw } := by
  conv => rhs; rw [← h]

/-- Transitivity of `MachineState` record-update equality on `memory` and `activeWords`. -/
theorem machineState_update_trans {m₀ m₁ m₂ : MachineState}
    (h₁ : { m₀ with memory := m₁.memory, activeWords := m₁.activeWords } = m₁)
    (h₂ : { m₁ with memory := m₂.memory, activeWords := m₂.activeWords } = m₂) :
    { m₀ with memory := m₂.memory, activeWords := m₂.activeWords } = m₂ := by
  calc { m₀ with memory := m₂.memory, activeWords := m₂.activeWords }
      = { m₁ with memory := m₂.memory, activeWords := m₂.activeWords } := by
          conv => rhs; rw [← h₁]
    _ = m₂ := h₂

/-- If `m₁` differs from `m₀` only in `memory` and `activeWords`, then `(m₁.mload pos).2` does
too. -/
theorem mload_snd_update {m₀ m₁ : MachineState} (pos : UInt256)
    (h : { m₀ with memory := m₁.memory, activeWords := m₁.activeWords } = m₁) :
    { m₀ with
      memory := (m₁.mload pos).2.memory,
      activeWords := (m₁.mload pos).2.activeWords } = (m₁.mload pos).2 :=
  activeWords_update_eq (m₁ := m₁) (m₁.mload pos).2.activeWords h

/-- Single-step `mload` modifies only `memory` and `activeWords` of `m`. -/
theorem mload_snd_update_self (m : MachineState) (pos : UInt256) :
    { m with
      memory := (m.mload pos).2.memory,
      activeWords := (m.mload pos).2.activeWords } = (m.mload pos).2 :=
  mload_snd_update pos rfl

/-- `mload` does not modify `memory`. -/
theorem mload_snd_memory (m : MachineState) (addr : UInt256) :
    (m.mload addr).2.memory = m.memory :=
  rfl

/-- If `m₁` differs from `m₀` only in `memory` and `activeWords`, then `m₁.mstore pos v` does
too. -/
theorem mstore_update_eq {m₀ m₁ : MachineState} (pos v : UInt256)
    (h : { m₀ with memory := m₁.memory, activeWords := m₁.activeWords } = m₁) :
    { m₀ with
      memory := (m₁.mstore pos v).memory,
      activeWords := (m₁.mstore pos v).activeWords } = m₁.mstore pos v := by
  have hstep : m₁.mstore pos v =
      { m₁ with
        memory := (m₁.mstore pos v).memory,
        activeWords := (m₁.mstore pos v).activeWords } := rfl
  conv => rhs; rw [hstep]
  generalize (m₁.mstore pos v).memory = mem
  generalize (m₁.mstore pos v).activeWords = aw
  conv => rhs; rw [← h]

/-- Single-step `mstore` modifies only `memory` and `activeWords` of `m`. -/
theorem mstore_update_eq_self (m : MachineState) (pos v : UInt256) :
    { m with
      memory := (m.mstore pos v).memory,
      activeWords := (m.mstore pos v).activeWords } = m.mstore pos v :=
  mstore_update_eq pos v rfl

/-- If `m₁` differs from `m₀` only in `memory` and `activeWords`, then `m₁.mstore8 pos v` does
too. -/
theorem mstore8_update_eq {m₀ m₁ : MachineState} (pos v : UInt256)
    (h : { m₀ with memory := m₁.memory, activeWords := m₁.activeWords } = m₁) :
    { m₀ with
      memory := (m₁.mstore8 pos v).memory,
      activeWords := (m₁.mstore8 pos v).activeWords } = m₁.mstore8 pos v := by
  have hstep : m₁.mstore8 pos v =
      { m₁ with
        memory := (m₁.mstore8 pos v).memory,
        activeWords := (m₁.mstore8 pos v).activeWords } := rfl
  conv => rhs; rw [hstep]
  generalize (m₁.mstore8 pos v).memory = mem
  generalize (m₁.mstore8 pos v).activeWords = aw
  conv => rhs; rw [← h]

/-- Single-step `mstore8` modifies only `memory` and `activeWords` of `m`. -/
theorem mstore8_update_eq_self (m : MachineState) (pos v : UInt256) :
    { m with
      memory := (m.mstore8 pos v).memory,
      activeWords := (m.mstore8 pos v).activeWords } = m.mstore8 pos v :=
  mstore8_update_eq pos v rfl

/-- If `m₁` differs from `m₀` only in `memory` and `activeWords`, then `m₁.mcopy dst src s` does
too. -/
theorem mcopy_update_eq {m₀ m₁ : MachineState} (dst src s : UInt256)
    (h : { m₀ with memory := m₁.memory, activeWords := m₁.activeWords } = m₁) :
    { m₀ with
      memory := (m₁.mcopy dst src s).memory,
      activeWords := (m₁.mcopy dst src s).activeWords } = m₁.mcopy dst src s := by
  have hstep : m₁.mcopy dst src s =
      { m₁ with
        memory := (m₁.mcopy dst src s).memory,
        activeWords := (m₁.mcopy dst src s).activeWords } := rfl
  conv => rhs; rw [hstep]
  generalize (m₁.mcopy dst src s).memory = mem
  generalize (m₁.mcopy dst src s).activeWords = aw
  conv => rhs; rw [← h]

/-- Single-step `mcopy` modifies only `memory` and `activeWords` of `m`. -/
theorem mcopy_update_eq_self (m : MachineState) (dst src s : UInt256) :
    { m with
      memory := (m.mcopy dst src s).memory,
      activeWords := (m.mcopy dst src s).activeWords } = m.mcopy dst src s :=
  mcopy_update_eq dst src s rfl

/-! ## `mstore`, `mstore8`, `mcopy`: byte layout, size, read-after-write, and frames -/

/-- The `i`-th byte of `m.memory`, or `0` when `i ≥ m.memory.size`. -/
abbrev memoryByte (m : MachineState) (i : Nat) : UInt8 :=
  m.memory.getByte i

/-- Exact byte-list representation of memory after `m.mstore a v`. -/
theorem mstore_memory_data_toList (m : MachineState) (a v : UInt256) :
    (m.mstore a v).memory.data.toList =
      m.memory.data.toList.take a.toNat ++
      List.replicate (a.toNat - m.memory.data.toList.length) 0 ++
      v.toByteArray.data.toList ++
      m.memory.data.toList.drop (a.toNat + 32) := by
  show (ByteArray.write v.toByteArray 0 m.memory a.toNat 32).data.toList = _
  have hvLen : v.toByteArray.data.toList.length = 32 := by
    rw [Array.length_toList]
    exact UInt256.size_toByteArray v
  unfold ByteArray.write
  rw [ite_eq_right (by decide)]
  simp only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hvLen), hvLen, Nat.sub_self,
    List.replicate_zero, List.append_nil, List.take_append,
    List.take_of_length_le (Nat.le_of_eq (List.length_replicate))]

/-- Reading back the word written by `MSTORE`. -/
theorem readWithPadding_memory_mstore (μ : MachineState) (spos sval : UInt256) :
    (μ.mstore spos sval).memory.readWithPadding spos.toNat 32 = sval.toByteArray := by
  show (ByteArray.write sval.toByteArray 0 μ.memory spos.toNat 32).readWithPadding _ _ = _
  exact ByteArray.readWithPadding_write_self _ _ _ _ (by omega) (by decide)
    (UInt256.size_toByteArray sval)

/-- Reading back the byte written by `MSTORE8`. -/
theorem readWithPadding_memory_mstore8 (μ : MachineState) (spos sval : UInt256) :
    (μ.mstore8 spos sval).memory.readWithPadding spos.toNat 1
      = ⟨#[UInt8.ofNat sval.toNat]⟩ := by
  show (ByteArray.write ⟨#[UInt8.ofNat sval.toNat]⟩ 0 μ.memory spos.toNat 1).readWithPadding _ _ = _
  exact ByteArray.readWithPadding_write_self _ _ _ _ (by omega) (by decide) rfl

/-- How far an `MSTORE` grows memory. -/
theorem size_memory_mstore (μ : MachineState) (spos sval : UInt256) :
    (μ.mstore spos sval).memory.size = max μ.memory.size (spos.toNat + 32) := by
  show (ByteArray.write sval.toByteArray 0 μ.memory spos.toNat 32).size = _
  exact ByteArray.size_write _ _ _ _ (by omega) (UInt256.size_toByteArray sval)

/-- An in-bounds `MSTORE` does not resize memory. -/
theorem size_memory_mstore_of_fits (μ : MachineState) (spos sval : UInt256)
    (hfit : spos.toNat + 32 ≤ μ.memory.size) :
    (μ.mstore spos sval).memory.size = μ.memory.size := by
  rw [size_memory_mstore, Nat.max_eq_left hfit]

/-- After an `MSTORE`, `spos.toNat + 32` is within `memory.size`. -/
theorem le_size_memory_mstore (μ : MachineState) (spos sval : UInt256) :
    spos.toNat + 32 ≤ (μ.mstore spos sval).memory.size := by
  rw [size_memory_mstore]
  omega

/-- How far an `MSTORE8` grows memory. -/
theorem size_memory_mstore8 (μ : MachineState) (spos sval : UInt256) :
    (μ.mstore8 spos sval).memory.size = max μ.memory.size (spos.toNat + 1) := by
  show (ByteArray.write ⟨#[UInt8.ofNat sval.toNat]⟩ 0 μ.memory spos.toNat 1).size = _
  exact ByteArray.size_write _ _ _ _ (by omega) rfl

/-- An in-bounds `MSTORE8` does not resize memory. -/
theorem size_memory_mstore8_of_fits (μ : MachineState) (spos sval : UInt256)
    (hfit : spos.toNat + 1 ≤ μ.memory.size) :
    (μ.mstore8 spos sval).memory.size = μ.memory.size := by
  rw [size_memory_mstore8, Nat.max_eq_left hfit]

/-- How far an `MCOPY` grows memory. -/
theorem size_memory_mcopy (μ : MachineState) (dst src s : UInt256) :
    (μ.mcopy dst src s).memory.size =
      if s.toNat = 0 then μ.memory.size else max μ.memory.size (dst.toNat + s.toNat) := by
  show (ByteArray.write μ.memory src.toNat μ.memory dst.toNat s.toNat).size = _
  by_cases hs : s.toNat = 0
  · rw [ite_eq_left hs]
    unfold ByteArray.write
    rw [ite_eq_left hs]
  · rw [ite_eq_right hs]
    exact ByteArray.size_write_general _ _ _ _ _ (Nat.pos_of_ne_zero hs)

theorem mstore_activeWords_toNat (m : MachineState) (a v : UInt256)
    (hbound : MachineState.M m.activeWords.toNat a.toNat 32 < 2 ^ 256) :
    (m.mstore a v).activeWords.toNat = MachineState.M m.activeWords.toNat a.toNat 32 :=
  UInt256.toNat_ofNat_of_lt hbound

theorem mstore_size_le_active (m : MachineState) (a v : UInt256)
    (hsize : m.memory.size ≤ m.activeWords.toNat * 32)
    (hbound : MachineState.M m.activeWords.toNat a.toNat 32 < 2 ^ 256) :
    (m.mstore a v).memory.size ≤ (m.mstore a v).activeWords.toNat * 32 := by
  rw [size_memory_mstore, mstore_activeWords_toNat m a v hbound]
  have h1 := M_ge m.activeWords.toNat a.toNat 32
  have h2 := M_mul_32_ge (s := m.activeWords.toNat) (f := a.toNat)
  omega

/-- Read-after-write at the same address via `lookupMemory`. -/
theorem lookupMemory_mstore_self (m : MachineState) (a v : UInt256)
    (hbound : MachineState.M m.activeWords.toNat a.toNat 32 < 2 ^ 256) :
    (m.mstore a v).lookupMemory a = v := by
  have hmge : a.toNat + 32 ≤ (m.mstore a v).activeWords.toNat * 32 := by
    rw [mstore_activeWords_toNat m a v hbound]; exact M_mul_32_ge
  have hsz : a.toNat + 32 ≤ (m.mstore a v).memory.size := le_size_memory_mstore m a v
  have hnot : ¬ (a.toNat ≥ (m.mstore a v).memory.size ∨
      a.toNat ≥ (m.mstore a v).activeWords.toNat * 32) := by omega
  unfold MachineState.lookupMemory
  rw [ite_eq_right hnot]
  dsimp only
  rw [readWithPadding_memory_mstore, UInt256.fromByteArrayBigEndian_toByteArray,
    UInt256.ofNat_toNat]

/-- In a state whose memory array lies within its active words, `lookupMemory addr` is the
big-endian word of the 32 bytes that `readWithPadding` reads at `addr`. -/
theorem lookupMemory_eq_readWithPadding (m : MachineState)
    (hsize : m.memory.size ≤ m.activeWords.toNat * 32) (addr : UInt256) :
    m.lookupMemory addr =
      UInt256.ofNat (fromByteArrayBigEndian (m.memory.readWithPadding addr.toNat 32)) := by
  unfold MachineState.lookupMemory
  by_cases hge : addr.toNat ≥ m.memory.size
  · have hcond : addr.toNat ≥ m.memory.size ∨ addr.toNat ≥ m.activeWords.toNat * 32 := Or.inl hge
    rw [ite_eq_left hcond]
    have hread0 : m.memory.readWithoutPadding addr.toNat 32 = ByteArray.empty := by
      unfold ByteArray.readWithoutPadding
      rw [ite_eq_left hge]
    have hread : m.memory.readWithPadding addr.toNat 32 = ⟨Array.replicate 32 0⟩ := by
      unfold ByteArray.readWithPadding
      rw [ite_eq_right (by decide : ¬ (32 ≥ 2 ^ 64)), hread0]
      rfl
    rw [hread]
    decide
  · have hcond : ¬ (addr.toNat ≥ m.memory.size ∨ addr.toNat ≥ m.activeWords.toNat * 32) := by omega
    rw [ite_eq_right hcond]

/-- Two states whose memory arrays lie within their active words hold the same word at `addr`
when their bytes from `addr` to `addr + 31` are equal. -/
theorem lookupMemory_eq_of_bytes_eq {m₁ m₂ : MachineState}
    (hsize₁ : m₁.memory.size ≤ m₁.activeWords.toNat * 32)
    (hsize₂ : m₂.memory.size ≤ m₂.activeWords.toNat * 32) (addr : UInt256)
    (hbytes : ∀ i < 32, memoryByte m₁ (addr.toNat + i) = memoryByte m₂ (addr.toNat + i)) :
    m₁.lookupMemory addr = m₂.lookupMemory addr := by
  rw [lookupMemory_eq_readWithPadding m₁ hsize₁ addr,
    lookupMemory_eq_readWithPadding m₂ hsize₂ addr,
    ByteArray.readWithPadding_congr m₁.memory m₂.memory addr.toNat 32 (by decide) hbytes]

/-- A write of one word changes no byte outside the 32 bytes at its address. -/
theorem memoryByte_mstore_of_outside (m : MachineState) (a v : UInt256) (address : Nat)
    (hout : address < a.toNat ∨ a.toNat + 32 ≤ address) :
    memoryByte (m.mstore a v) address = memoryByte m address := by
  change ByteArray.getByte (ByteArray.write v.toByteArray 0 m.memory a.toNat 32) address =
    ByteArray.getByte m.memory address
  rw [ByteArray.write_getByte v.toByteArray m.memory a.toNat 32 address (by omega)
    (UInt256.size_toByteArray v), ite_eq_right (by omega)]

/-- A byte inside the 32-byte range written by `m.mstore a v` holds the corresponding byte of
`v.toByteArray`. -/
theorem memoryByte_mstore_of_inside (m : MachineState) (a v : UInt256) (address : Nat)
    (hlo : a.toNat ≤ address) (hhi : address < a.toNat + 32) :
    memoryByte (m.mstore a v) address = v.toByteArray.data.toList[address - a.toNat]?.getD 0 := by
  change ByteArray.getByte (ByteArray.write v.toByteArray 0 m.memory a.toNat 32) address = _
  rw [ByteArray.write_getByte v.toByteArray m.memory a.toNat 32 address (by omega)
    (UInt256.size_toByteArray v), ite_eq_left ⟨hlo, hhi⟩]
  unfold ByteArray.getByte
  rw [← Array.getElem?_toList]

/-- Pointwise byte semantics of `mstore8`. -/
theorem memoryByte_mstore8 (m : MachineState) (a v : UInt256) (address : Nat) :
    memoryByte (m.mstore8 a v) address =
      if address = a.toNat then UInt8.ofNat v.toNat else memoryByte m address := by
  change ByteArray.getByte (ByteArray.write ⟨#[UInt8.ofNat v.toNat]⟩ 0 m.memory a.toNat 1) address = _
  rw [ByteArray.write_getByte _ m.memory a.toNat 1 address (by omega) rfl]
  by_cases h : address = a.toNat
  · subst h
    rw [ite_eq_left ⟨Nat.le_refl _, by omega⟩, ite_eq_left rfl, Nat.sub_self]
    rfl
  · rw [ite_eq_right (by omega), ite_eq_right h]

/-- Pointwise byte semantics of `mcopy`. -/
theorem memoryByte_mcopy (m : MachineState) (dst src s : UInt256) (address : Nat) :
    memoryByte (m.mcopy dst src s) address =
      if dst.toNat ≤ address ∧ address < dst.toNat + s.toNat then
        memoryByte m (src.toNat + (address - dst.toNat))
      else memoryByte m address := by
  change ByteArray.getByte (ByteArray.write m.memory src.toNat m.memory dst.toNat s.toNat) address = _
  by_cases hs : s.toNat = 0
  · have hno : ¬ (dst.toNat ≤ address ∧ address < dst.toNat + s.toNat) := by omega
    rw [ite_eq_right hno]
    unfold ByteArray.write
    rw [ite_eq_left hs]
  · exact ByteArray.write_getByte_general m.memory m.memory src.toNat dst.toNat s.toNat address
      (Nat.pos_of_ne_zero hs)

/-- An `mstore` whose 32-byte range `[addr, addr + 32)` is disjoint from `[start, start + len)`
does not affect `readWithPadding start len`. -/
theorem readWithPadding_mstore_of_disjoint (m : MachineState) (addr word : UInt256)
    {start len : Nat} (hlen : len < 2 ^ 64)
    (hdisj : addr.toNat + 32 ≤ start ∨ start + len ≤ addr.toNat) :
    (m.mstore addr word).memory.readWithPadding start len =
      m.memory.readWithPadding start len := by
  rcases hdisj with hge | hle
  · exact ByteArray.readWithPadding_write_of_ge_uncond word.toByteArray m.memory addr.toNat 32
      start len (by omega) (UInt256.size_toByteArray word) hlen hge
  · exact ByteArray.readWithPadding_write_of_le_uncond word.toByteArray m.memory addr.toNat 32
      start len (by omega) (UInt256.size_toByteArray word) hlen hle

/-- An `mstore8` outside `[start, start + len)` does not affect `readWithPadding start len`. -/
theorem readWithPadding_mstore8_of_disjoint (m : MachineState) (addr val : UInt256)
    {start len : Nat} (hlen : len < 2 ^ 64)
    (hdisj : addr.toNat < start ∨ start + len ≤ addr.toNat) :
    (m.mstore8 addr val).memory.readWithPadding start len =
      m.memory.readWithPadding start len := by
  refine ByteArray.readWithPadding_congr _ _ start len hlen fun k hk => ?_
  change memoryByte (m.mstore8 addr val) (start + k) = memoryByte m (start + k)
  rw [memoryByte_mstore8, ite_eq_right (by omega)]

/-- An `mcopy` whose destination range `[dst, dst + s)` is disjoint from `[start, start + len)`
does not affect `readWithPadding start len`. -/
theorem readWithPadding_mcopy_of_disjoint (m : MachineState) (dst src s : UInt256)
    {start len : Nat} (hlen : len < 2 ^ 64)
    (hdisj : s.toNat = 0 ∨ dst.toNat + s.toNat ≤ start ∨ start + len ≤ dst.toNat) :
    (m.mcopy dst src s).memory.readWithPadding start len =
      m.memory.readWithPadding start len := by
  refine ByteArray.readWithPadding_congr _ _ start len hlen fun k hk => ?_
  change memoryByte (m.mcopy dst src s) (start + k) = memoryByte m (start + k)
  rw [memoryByte_mcopy, ite_eq_right (by omega)]

/-- Reading the 64 bytes written by two consecutive `mstore`s at `a₀` and `a₁` (with
`a₁.toNat = a₀.toNat + 32`) returns `w₀.toByteArray ++ w₁.toByteArray`. -/
theorem readWithPadding_mstore_two_at (m : MachineState) (a₀ a₁ w₀ w₁ : UInt256)
    (haddr : a₁.toNat = a₀.toNat + 32) :
    ((m.mstore a₀ w₀).mstore a₁ w₁).memory.readWithPadding a₀.toNat 64 =
      w₀.toByteArray ++ w₁.toByteArray := by
  ext1
  apply Array.ext'
  rw [ByteArray.readWithPadding_data_toList _ (by decide : (64 : Nat) < 2 ^ 64),
    ByteArray.data_append, Array.toList_append]
  have hw0 : w₀.toByteArray.data.toList.length = 32 := by
    rw [Array.length_toList]; exact UInt256.size_toByteArray w₀
  have hw1 : w₁.toByteArray.data.toList.length = 32 := by
    rw [Array.length_toList]; exact UInt256.size_toByteArray w₁
  refine List.ext_getElem
    (by rw [List.length_map, List.length_range, List.length_append, hw0, hw1]) fun i hi₁ hi₂ => ?_
  have hi : i < 64 := by simpa using hi₁
  simp only [List.getElem_map, List.getElem_range]
  have hmb : ((m.mstore a₀ w₀).mstore a₁ w₁).memory.data.toList.getD (a₀.toNat + i) 0 =
      memoryByte ((m.mstore a₀ w₀).mstore a₁ w₁) (a₀.toNat + i) := by
    rw [List.getD_eq_getElem?_getD, Array.getElem?_toList]; rfl
  rw [hmb]
  by_cases hlt : i < 32
  · rw [memoryByte_mstore_of_outside (m.mstore a₀ w₀) a₁ w₁ (a₀.toNat + i) (by omega),
      memoryByte_mstore_of_inside m a₀ w₀ (a₀.toNat + i) (by omega) (by omega),
      Nat.add_sub_cancel_left, List.getElem_append_left (by omega),
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  · rw [memoryByte_mstore_of_inside (m.mstore a₀ w₀) a₁ w₁ (a₀.toNat + i) (by omega) (by omega),
      show a₀.toNat + i - a₁.toNat = i - 32 by omega,
      List.getElem_append_right (by omega),
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    simp only [hw0]

/-- Reading the 64 bytes written by two consecutive `mstore`s at `base` and `base + 32` returns
`w₀.toByteArray ++ w₁.toByteArray`. -/
theorem readWithPadding_mstore_two (m : MachineState) (base w₀ w₁ : UInt256)
    (haddr : (base + UInt256.ofNat 32).toNat = base.toNat + 32) :
    ((m.mstore base w₀).mstore (base + UInt256.ofNat 32) w₁).memory.readWithPadding
        base.toNat 64 =
      w₀.toByteArray ++ w₁.toByteArray :=
  readWithPadding_mstore_two_at m base (base + UInt256.ofNat 32) w₀ w₁ haddr

/-- Read-after-write at a non-overlapping address. -/
theorem lookupMemory_mstore_of_disjoint (m : MachineState) (a v b : UInt256)
    (hdisj : a.toNat + 32 ≤ b.toNat ∨ b.toNat + 32 ≤ a.toNat)
    (hsize : m.memory.size ≤ m.activeWords.toNat * 32)
    (hbound : MachineState.M m.activeWords.toNat a.toNat 32 < 2 ^ 256) :
    (m.mstore a v).lookupMemory b = m.lookupMemory b :=
  lookupMemory_eq_of_bytes_eq (mstore_size_le_active m a v hsize hbound) hsize b fun i _ =>
    memoryByte_mstore_of_outside m a v (b.toNat + i) (by omega)

/-- Two `mstore`s to disjoint 32-byte ranges commute on `.memory`. -/
theorem mstore_memory_comm (m : MachineState) (a₁ v₁ a₂ v₂ : UInt256)
    (hdisj : a₁.toNat + 32 ≤ a₂.toNat ∨ a₂.toNat + 32 ≤ a₁.toNat) :
    ((m.mstore a₁ v₁).mstore a₂ v₂).memory = ((m.mstore a₂ v₂).mstore a₁ v₁).memory := by
  have hsz₁ : ((m.mstore a₁ v₁).mstore a₂ v₂).memory.size =
      max (max m.memory.size (a₁.toNat + 32)) (a₂.toNat + 32) := by
    rw [size_memory_mstore, size_memory_mstore]
  have hsz₂ : ((m.mstore a₂ v₂).mstore a₁ v₁).memory.size =
      max (max m.memory.size (a₂.toNat + 32)) (a₁.toNat + 32) := by
    rw [size_memory_mstore, size_memory_mstore]
  refine ByteArray.ext_getElem (by omega) fun k hk₁ hk₂ => ?_
  have hb : ByteArray.getByte ((m.mstore a₁ v₁).mstore a₂ v₂).memory k =
      ByteArray.getByte ((m.mstore a₂ v₂).mstore a₁ v₁).memory k := by
    change ByteArray.getByte (ByteArray.write v₂.toByteArray 0
        (ByteArray.write v₁.toByteArray 0 m.memory a₁.toNat 32) a₂.toNat 32) k =
      ByteArray.getByte (ByteArray.write v₁.toByteArray 0
        (ByteArray.write v₂.toByteArray 0 m.memory a₂.toNat 32) a₁.toNat 32) k
    rw [ByteArray.write_getByte v₂.toByteArray _ a₂.toNat 32 k (by omega)
          (UInt256.size_toByteArray v₂),
        ByteArray.write_getByte v₁.toByteArray m.memory a₁.toNat 32 k (by omega)
          (UInt256.size_toByteArray v₁),
        ByteArray.write_getByte v₁.toByteArray _ a₁.toNat 32 k (by omega)
          (UInt256.size_toByteArray v₁),
        ByteArray.write_getByte v₂.toByteArray m.memory a₂.toNat 32 k (by omega)
          (UInt256.size_toByteArray v₂)]
    by_cases h1 : a₁.toNat ≤ k ∧ k < a₁.toNat + 32
    · have h2 : ¬ (a₂.toNat ≤ k ∧ k < a₂.toNat + 32) := by omega
      rw [ite_eq_right h2, ite_eq_left h1, ite_eq_left h1]
    · by_cases h2 : a₂.toNat ≤ k ∧ k < a₂.toNat + 32
      · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
      · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2]
  unfold ByteArray.getByte at hb
  have hk₁' : k < ((m.mstore a₁ v₁).mstore a₂ v₂).memory.data.size := by rwa [ByteArray.size_data]
  have hk₂' : k < ((m.mstore a₂ v₂).mstore a₁ v₁).memory.data.size := by rwa [ByteArray.size_data]
  rw [Array.getElem?_eq_getElem hk₁', Array.getElem?_eq_getElem hk₂'] at hb
  simpa only [Option.getD_some, ByteArray.getElem_eq_getElem_data] using hb

/-! ## `keccak256` memory lemmas -/

/-- The hash word returned by `m.keccak256 offset size`. -/
theorem keccak256_fst_eq (m : MachineState) (offset size : UInt256) :
    (m.keccak256 offset size).1 =
      UInt256.ofNat (fromByteArrayBigEndian
        (EvmYul.SpongeHash.Keccak256.keccak256
          (m.memory.readWithPadding offset.toNat size.toNat))) :=
  rfl

/-- `keccak256` updates `activeWords` via `MachineState.M`. -/
theorem keccak256_activeWords (m : MachineState) (offset size : UInt256) :
    (m.keccak256 offset size).2.activeWords =
      UInt256.ofNat (MachineState.M m.activeWords.toNat offset.toNat size.toNat) :=
  rfl

/-- `keccak256` does not modify `memory`. -/
theorem keccak256_snd_memory (m : MachineState) (offset size : UInt256) :
    (m.keccak256 offset size).2.memory = m.memory :=
  rfl

/-- Hashing a range of memory changes no word of memory provided `activeWords` does not wrap. -/
theorem lookupMemory_keccak256 (m : MachineState) (offset size b : UInt256)
    (hsize : m.memory.size ≤ m.activeWords.toNat * 32)
    (hbound : MachineState.M m.activeWords.toNat offset.toNat size.toNat < 2 ^ 256) :
    (m.keccak256 offset size).2.lookupMemory b = m.lookupMemory b :=
  lookupMemory_activeWords_M m offset.toNat size.toNat b hsize hbound

/-- If `m₁` differs from `m₀` only in `memory` and `activeWords`, then
`(m₁.keccak256 offset size).2` does too. -/
theorem keccak256_snd_update {m₀ m₁ : MachineState} (offset size : UInt256)
    (h : { m₀ with memory := m₁.memory, activeWords := m₁.activeWords } = m₁) :
    { m₀ with
      memory := (m₁.keccak256 offset size).2.memory,
      activeWords := (m₁.keccak256 offset size).2.activeWords } =
      (m₁.keccak256 offset size).2 :=
  activeWords_update_eq (m₁ := m₁) (m₁.keccak256 offset size).2.activeWords h

/-- Single-step `keccak256` modifies only `memory` and `activeWords` of `m`. -/
theorem keccak256_snd_update_self (m : MachineState) (offset size : UInt256) :
    { m with
      memory := (m.keccak256 offset size).2.memory,
      activeWords := (m.keccak256 offset size).2.activeWords } =
      (m.keccak256 offset size).2 :=
  keccak256_snd_update offset size rfl

/-! ## The `RETURN` bridge -/

/-- `RETURN` publishes a padded read of memory. -/
theorem H_return_evmReturn (μ : MachineState) (mstart s : UInt256) :
    (μ.evmReturn mstart s).H_return = μ.memory.readWithPadding mstart.toNat s.toNat := rfl

/-- **`MSTORE` then `RETURN`.** The bytes returned by a fragment that stores a
word and returns exactly that word are the word itself. -/
theorem H_return_evmReturn_mstore (μ : MachineState) (spos sval s : UInt256)
    (hs : s.toNat = 32) :
    ((μ.mstore spos sval).evmReturn spos s).H_return = sval.toByteArray := by
  rw [H_return_evmReturn, hs]
  exact readWithPadding_memory_mstore μ spos sval

/-- **`MSTORE(0, v)` then `RETURN(0, 32)`** returns `v` for any starting machine state. -/
theorem H_return_evmReturn_mstore_zero (μ : MachineState) (sval s : UInt256)
    (hs : s.toNat = 32) :
    ((μ.mstore ⟨0⟩ sval).evmReturn ⟨0⟩ s).H_return = sval.toByteArray :=
  H_return_evmReturn_mstore μ ⟨0⟩ sval s hs

/-- Reading back an `MSTORE`d word, as bytes rather than as a `ByteArray`. -/
theorem toList_data_readWithPadding_memory_mstore
    (μ : MachineState) (spos sval : UInt256) :
    ((μ.mstore spos sval).memory.readWithPadding spos.toNat 32).data.toList
      = toBeBytesFixed sval.toNat 32 := by
  rw [readWithPadding_memory_mstore μ spos sval,
      UInt256.toList_data_toByteArray]

/-- **`MSTORE(0, v)` then `RETURN(0, 32)`, byte by byte.** -/
theorem toNat_get!_H_return_evmReturn_mstore_zero (μ : MachineState) (sval s : UInt256)
    (hs : s.toNat = 32) (i : Nat) (hi : i < 32) :
    ((((μ.mstore ⟨0⟩ sval).evmReturn ⟨0⟩ s).H_return).get! i).toNat
      = sval.toNat / 256 ^ (31 - i) % 256 := by
  rw [H_return_evmReturn_mstore_zero μ sval s hs]
  exact UInt256.toNat_get!_toByteArray sval i hi

/-- **The same residual as a `List Nat`.** -/
theorem map_toNat_get!_H_return_evmReturn_mstore_zero (μ : MachineState) (sval s : UInt256)
    (hs : s.toNat = 32) :
    (List.range ((μ.mstore ⟨0⟩ sval).evmReturn ⟨0⟩ s).H_return.size).map
        (fun i => (((μ.mstore ⟨0⟩ sval).evmReturn ⟨0⟩ s).H_return.get! i).toNat)
      = (List.range 32).map (fun i => sval.toNat / 256 ^ (32 - 1 - i) % 256) := by
  rw [H_return_evmReturn_mstore_zero μ sval s hs]
  exact UInt256.map_toNat_get!_toByteArray sval

end MachineState

namespace SharedState

/-- If `m` differs from `shared.toMachineState` only in `memory` and `activeWords`, updating
`shared` at those two fields equals replacing `toMachineState` with `m`. -/
theorem sharedState_update_eq {τ : OperationType} {shared : SharedState τ} {m : MachineState}
    (h : { shared.toMachineState with memory := m.memory, activeWords := m.activeWords } = m) :
    ({ shared with memory := m.memory, activeWords := m.activeWords } : SharedState τ) =
      { shared with toMachineState := m } := by
  cases shared
  exact congrArg (SharedState.mk _) h

/-- Single-step `mload` on `shared.toMachineState` in record-update form. -/
theorem sharedState_update_mload {τ : OperationType} (shared : SharedState τ) (pos : UInt256) :
    ({ shared with
        memory := (shared.toMachineState.mload pos).2.memory,
        activeWords := (shared.toMachineState.mload pos).2.activeWords } : SharedState τ) =
      { shared with toMachineState := (shared.toMachineState.mload pos).2 } :=
  sharedState_update_eq (MachineState.mload_snd_update_self shared.toMachineState pos)

/-- Single-step `mstore` on `shared.toMachineState` in record-update form. -/
theorem sharedState_update_mstore {τ : OperationType} (shared : SharedState τ) (pos v : UInt256) :
    ({ shared with
        memory := (shared.toMachineState.mstore pos v).memory,
        activeWords := (shared.toMachineState.mstore pos v).activeWords } : SharedState τ) =
      { shared with toMachineState := shared.toMachineState.mstore pos v } :=
  sharedState_update_eq (MachineState.mstore_update_eq_self shared.toMachineState pos v)

/-- Single-step `keccak256` on `shared.toMachineState` in record-update form. -/
theorem sharedState_update_keccak256 {τ : OperationType} (shared : SharedState τ)
    (offset size : UInt256) :
    ({ shared with
        memory := (shared.toMachineState.keccak256 offset size).2.memory,
        activeWords := (shared.toMachineState.keccak256 offset size).2.activeWords } :
      SharedState τ) =
      { shared with toMachineState := (shared.toMachineState.keccak256 offset size).2 } :=
  sharedState_update_eq (MachineState.keccak256_snd_update_self shared.toMachineState offset size)

end SharedState

/-! ## `MemoryOnlyUpdate` -/

/-- `m₁` differs from `m₀` only in `memory` and `activeWords`. -/
abbrev MemoryOnlyUpdate (m₀ m₁ : MachineState) : Prop :=
  { m₀ with memory := m₁.memory, activeWords := m₁.activeWords } = m₁

/-- `MemoryOnlyUpdate` is reflexive. -/
theorem MemoryOnlyUpdate.refl (m : MachineState) :
    MemoryOnlyUpdate m m := rfl

/-- Composes two sequential `MemoryOnlyUpdate` equalities. -/
theorem MemoryOnlyUpdate.trans {m₀ m₁ m₂ : MachineState}
    (h₁ : MemoryOnlyUpdate m₀ m₁) (h₂ : MemoryOnlyUpdate m₁ m₂) :
    MemoryOnlyUpdate m₀ m₂ :=
  MachineState.machineState_update_trans h₁ h₂

/-- Extends `MemoryOnlyUpdate` across `mload`. -/
theorem MemoryOnlyUpdate.mload {m₀ m₁ : MachineState}
    (h : MemoryOnlyUpdate m₀ m₁) (addr : UInt256) :
    MemoryOnlyUpdate m₀ (m₁.mload addr).2 :=
  MachineState.mload_snd_update addr h

/-- Single-step `mload` satisfies `MemoryOnlyUpdate`. -/
theorem MemoryOnlyUpdate.of_mload (m : MachineState) (addr : UInt256) :
    MemoryOnlyUpdate m (m.mload addr).2 :=
  MachineState.mload_snd_update_self m addr

/-- Extends `MemoryOnlyUpdate` across `mstore`. -/
theorem MemoryOnlyUpdate.mstore {m₀ m₁ : MachineState}
    (h : MemoryOnlyUpdate m₀ m₁) (addr val : UInt256) :
    MemoryOnlyUpdate m₀ (m₁.mstore addr val) :=
  MachineState.mstore_update_eq addr val h

/-- Single-step `mstore` satisfies `MemoryOnlyUpdate`. -/
theorem MemoryOnlyUpdate.of_mstore (m : MachineState) (addr val : UInt256) :
    MemoryOnlyUpdate m (m.mstore addr val) :=
  MachineState.mstore_update_eq_self m addr val

/-- Extends `MemoryOnlyUpdate` across `mstore8`. -/
theorem MemoryOnlyUpdate.mstore8 {m₀ m₁ : MachineState}
    (h : MemoryOnlyUpdate m₀ m₁) (addr val : UInt256) :
    MemoryOnlyUpdate m₀ (m₁.mstore8 addr val) :=
  MachineState.mstore8_update_eq addr val h

/-- Single-step `mstore8` satisfies `MemoryOnlyUpdate`. -/
theorem MemoryOnlyUpdate.of_mstore8 (m : MachineState) (addr val : UInt256) :
    MemoryOnlyUpdate m (m.mstore8 addr val) :=
  MachineState.mstore8_update_eq_self m addr val

/-- Extends `MemoryOnlyUpdate` across `mcopy`. -/
theorem MemoryOnlyUpdate.mcopy {m₀ m₁ : MachineState}
    (h : MemoryOnlyUpdate m₀ m₁) (dst src s : UInt256) :
    MemoryOnlyUpdate m₀ (m₁.mcopy dst src s) :=
  MachineState.mcopy_update_eq dst src s h

/-- Single-step `mcopy` satisfies `MemoryOnlyUpdate`. -/
theorem MemoryOnlyUpdate.of_mcopy (m : MachineState) (dst src s : UInt256) :
    MemoryOnlyUpdate m (m.mcopy dst src s) :=
  MachineState.mcopy_update_eq_self m dst src s

/-- Extends `MemoryOnlyUpdate` across `keccak256`. -/
theorem MemoryOnlyUpdate.keccak256 {m₀ m₁ : MachineState}
    (h : MemoryOnlyUpdate m₀ m₁) (offset size : UInt256) :
    MemoryOnlyUpdate m₀ (m₁.keccak256 offset size).2 :=
  MachineState.keccak256_snd_update offset size h

/-- Single-step `keccak256` satisfies `MemoryOnlyUpdate`. -/
theorem MemoryOnlyUpdate.of_keccak256 (m : MachineState) (offset size : UInt256) :
    MemoryOnlyUpdate m (m.keccak256 offset size).2 :=
  MachineState.keccak256_snd_update_self m offset size

/-- Extends `MemoryOnlyUpdate` across an `activeWords`-only update. -/
theorem MemoryOnlyUpdate.activeWords {m₀ m₁ : MachineState}
    (h : MemoryOnlyUpdate m₀ m₁) (aw : UInt256) :
    MemoryOnlyUpdate m₀ { m₁ with activeWords := aw } :=
  MachineState.activeWords_update_eq (m₁ := m₁) aw h

end EvmYul

namespace EvmYul.Proof

/-- Zero-padded memory slice `[offset, offset + size)`. -/
def paddedBytes (memory : ByteArray) (offset size : Nat) : ByteArray :=
  ⟨memory.data.extract offset (offset + size) ++ Array.replicate (size - (memory.size - offset)) 0⟩

/-- `ByteArray.readWithPadding` agrees with `paddedBytes` for every `size < 2 ^ 64`. -/
theorem read_paddedBytes (memory : ByteArray) (offset size : Nat) (h64 : size < 2 ^ 64) :
    memory.readWithPadding offset size = paddedBytes memory offset size := by
  unfold ByteArray.readWithPadding paddedBytes
  rw [ite_eq_right (by omega)]
  dsimp only
  rw [ByteArray.readWithoutPadding_eq_extract]
  ext1
  rw [ByteArray.data_append]
  dsimp only
  have hsz : (⟨memory.data.extract offset (offset + size)⟩ : ByteArray).size
      = min (offset + size) memory.size - offset := by
    show (memory.data.extract offset (offset + size)).size = _
    rw [Array.size_extract, ByteArray.size_data]
  rw [hsz, show size - (min (offset + size) memory.size - offset) = size - (memory.size - offset)
    from by omega]

end EvmYul.Proof
