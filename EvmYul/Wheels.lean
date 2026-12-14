import EvmYul.UInt256
import Mathlib.Data.Finmap
import EvmYul.FFI.ffi

-- (195)
def BE : ℕ → ByteArray := List.toByteArray ∘ EvmYul.toBytesBigEndian

namespace EvmYul

def chainId : ℕ := 1

/-- Encodes a 256-bit word as 32 big-endian bytes. Departure from upstream: uses pure `List`
operations so the kernel can unfold it; see `ByteArray.write` for the trade-off. -/
def UInt256.toByteArray (val : UInt256) : ByteArray :=
  let b := toBytesBigEndian val.toNat
  List.toByteArray (List.replicate (32 - b.length) 0 ++ b)

@[simp]
theorem List.toByteArray_loop_data_toList (xs : List UInt8) (acc : ByteArray) :
    (List.toByteArray.loop xs acc).data.toList = acc.data.toList ++ xs := by
  induction xs generalizing acc with
  | nil => simp [List.toByteArray.loop]
  | cons b bs ih =>
      simp [List.toByteArray.loop, ih, ByteArray.push, Array.toList_push, List.append_assoc]

theorem List.toByteArray_data_toList (xs : List UInt8) :
    (List.toByteArray xs).data.toList = xs :=
  _root_.List.toList_data_toByteArray

@[simp]
theorem UInt256.toByteArray_data_toList (val : UInt256) :
    val.toByteArray.data.toList =
      List.replicate (32 - (toBytesBigEndian val.toNat).length) 0 ++
        toBytesBigEndian val.toNat := by
  unfold UInt256.toByteArray
  simp

@[simp]
theorem UInt256.toByteArray_size (val : UInt256) : val.toByteArray.size = 32 := by
  change val.toByteArray.data.size = 32
  rw [← Array.length_toList, UInt256.toByteArray_data_toList]
  have h := toBytesBigEndian_UInt256_len_le val
  simp [Nat.sub_add_cancel h]

@[simp]
theorem UInt256.fromByteArrayBigEndian_toByteArray (val : UInt256) :
    fromByteArrayBigEndian val.toByteArray = val.toNat := by
  unfold UInt256.toByteArray fromByteArrayBigEndian
  simp

abbrev Literal := UInt256

-- 2^160 https://www.wolframalpha.com/input?i=2%5E160
def AccountAddress.size : Nat := 1461501637330902918203684832716283019655932542976

instance : NeZero AccountAddress.size where
  out := (by unfold AccountAddress.size; simp)

abbrev AccountAddress : Type := Fin AccountAddress.size

instance : Ord AccountAddress where
  compare a₁ a₂ := compare a₁.val a₂.val

instance : Inhabited AccountAddress := ⟨Fin.ofNat _ 0⟩

namespace AccountAddress

def ofNat (n : ℕ) : AccountAddress := Fin.ofNat _ n
def ofUInt256 (v : UInt256) : AccountAddress := Fin.ofNat _ (v.val % AccountAddress.size)
instance {n : Nat} : OfNat AccountAddress n := ⟨Fin.ofNat _ n⟩

def toByteArray (a : AccountAddress) : ByteArray :=
  let b := BE a
  ffi.ByteArray.zeroes ⟨20 - b.size⟩ ++ b

end AccountAddress

def hexOfByte (byte : UInt8) : String :=
  hexDigitRepr (byte.toNat >>> 4 &&& 0b00001111) ++
  hexDigitRepr (byte.toNat &&& 0b00001111)

def toHex (bytes : ByteArray) : String :=
  bytes.foldl (init := "") λ acc byte ↦ acc ++ hexOfByte byte

instance : Repr ByteArray where
  reprPrec s _ := toHex s

@[implicit_reducible] def Identifier := String
instance : ToString Identifier := inferInstanceAs (ToString String)
instance : Inhabited Identifier := inferInstanceAs (Inhabited String)
instance : DecidableEq Identifier := inferInstanceAs (DecidableEq String)
instance : Repr Identifier := inferInstanceAs (Repr String)

namespace NaryNotation

scoped syntax "!nary[" ident "^" num "]" : term

open Lean in
scoped macro_rules
  | `(!nary[ $idn:ident ^ $nat:num ]) =>
    let rec go (n : ℕ) : MacroM Term :=
      match n with
        | 0     => `($idn)
        | n + 1 => do `($idn → $(←go n))
    go nat.getNat

end NaryNotation

namespace Primop

section

open NaryNotation

def Nullary    := !nary[UInt256 ^ 0]
def Unary      := !nary[UInt256 ^ 1]
def Binary     := !nary[UInt256 ^ 2]
def Ternary    := !nary[UInt256 ^ 3]
def Quaternary := !nary[UInt256 ^ 4]

end

end Primop

end EvmYul

/--
TODO(rework later to a sane version)
-/
instance : DecidableEq ByteArray := by
  rintro ⟨a⟩ ⟨b⟩
  rw [ByteArray.mk.injEq]
  apply decEq

def Option.option {α β : Type} (dflt : β) (f : α -> β) : Option α → β
  | .none => dflt
  | .some x => f x

def Option.toExceptWith {α β : Type} (dflt : β) (x : Option α) : Except β α :=
  x.option (.error dflt) Except.ok

def ByteArray.get? (self : ByteArray) (n : Nat) : Option UInt8 :=
  if h : n < self.size
  then self.get n h
  else .none

partial def Nat.toHex (n : Nat) : String :=
  if n < 16
  then hexDigitRepr n
  else (toHex (n / 16)) ++ hexDigitRepr (n % 16)

def hexOfByte (byte : UInt8) : String :=
  hexDigitRepr (byte.toNat >>> 4 &&& 0b00001111) ++
  hexDigitRepr (byte.toNat &&& 0b00001111)

def toHex (bytes : ByteArray) : String :=
  bytes.foldl (init := "") λ acc byte ↦ acc ++ hexOfByte byte

/-- Add `0`s to make the hex representation valid for `ByteArray.ofBlob` -/
def padLeft (n : ℕ) (s : String) :=
  let l := s.length
  if l < n then String.replicate (n - l) '0' ++ s else s

/--
TODO - Well this is ever so slightly unfortunate.
It appears to be the case that some (all?) definitions that have C++ implementations
use 64bit-width integers to hold numeric arguments.

When this assumption is broken, e.g. `n : Nat := 2^64`, the Lean (4.9.0) gives
inernal out of memory error.

This implementation works around the issue at the price of using a slower implementation
in case either of the arguments is too big.
-/
def ByteArray.extract' (a : ByteArray) (b e : Nat) : ByteArray :=
  -- TODO: Shouldn't (`e` - `b`) be < `2^64` instead of `e` since eventually `a.copySlice b empty 0 (e - b)` is called?
  if b < 2^64 && e < 2^64
  then a.extract b e -- NB only when `b` and `e` are sufficiently small
  else ⟨⟨a.toList.drop b |>.take (e - b)⟩⟩

def HexPrefix := "0x"

def TargetSchedule := "Cancun"

def isHexDigitChar (c : Char) : Bool :=
  '0' <= c && c <= '9' || 'a' <= c.toLower && c.toLower <= 'f'

def cToHex? (c : Char) : Except String Nat :=
  if '0' ≤ c ∧ c ≤ '9'
  then .ok <| c.toString.toNat!
  else if 'a' ≤ c.toLower ∧ c.toLower ≤ 'f'
        then let Δ := c.toLower.toNat - 'a'.toNat
            .ok <| 10 + Δ
        else .error s!"Not a hex digit: {c}"

def ofHex? : List Char → Except String UInt8
  | [] => pure 0
  | [msb, lsb] => do pure ∘ UInt8.ofNat <| (← cToHex? msb) * 16 + (← cToHex? lsb)
  | _ => throw "Need two hex digits for every byte."

def Blob := String

instance : Inhabited Blob := inferInstanceAs (Inhabited String)

def Blob.toString : Blob → String := λ blob ↦ blob

instance : ToString Blob := ⟨Blob.toString⟩

def getBlob? (s : String) : Except String Blob :=
  if isHex s then
    let rest := s.drop HexPrefix.length
    if rest.any (not ∘ isHexDigitChar)
    then .error "Blobs must consist of valid hex digits."
    else .ok rest.toString.toLower
  else .error "Input does not begin with 0x."
  where
    isHex (s : String) := s.startsWith HexPrefix

def getBlob! (s : String) : Blob := getBlob? s |>.toOption.get!

def ByteArray.ofBlob (self : Blob) : Except String ByteArray := do
  let chunks ← self.toList.toChunks 2 |>.mapM ofHex?
  pure ⟨chunks.toArray⟩

/-- Reads `size` bytes from `start`, zero-padding on the right. Departure from upstream: slices via
`List.drop`/`List.take` so the kernel can unfold it, and pads with `Array.replicate` instead of
`ffi.ByteArray.zeroes`, whose `USize` length wraps modulo `2 ^ System.Platform.numBits` (which can
be `2³²`); see `ByteArray.write`. -/
def ByteArray.readBytes (source : ByteArray) (start size : ℕ) : ByteArray :=
  let read :=
    ⟨⟨source.data.toList.drop start |>.take size⟩⟩
  read ++ ⟨Array.replicate (size - read.size) 0⟩

/-- Reads up to `len` bytes from `addr` without padding. Departure from upstream: clamps to
`source.size - addr` and slices via `List` operations; see `ByteArray.write`. -/
def ByteArray.readWithoutPadding (source : ByteArray) (addr len : ℕ) : ByteArray :=
  if addr ≥ source.size then .empty else
    let len := min len (source.size - addr)
    ⟨⟨source.data.toList.drop addr |>.take len⟩⟩

private def inf := 2^66

/-- Reads `len` bytes from `addr`, zero-padding on the right.
Departure from upstream: pads with `Array.replicate` instead of `ffi.ByteArray.zeroes`, whose
`USize` length wraps modulo `2 ^ System.Platform.numBits` (which can be `2³²`); see
`ByteArray.write`. -/
def ByteArray.readWithPadding (source : ByteArray) (addr len : ℕ) : ByteArray :=
  let read := source.readWithoutPadding addr len
  read ++ ⟨Array.replicate (len - read.size) 0⟩

theorem ByteArray.readWithPadding_data_toList (mem : ByteArray) (off len : Nat) :
    (mem.readWithPadding off len).data.toList =
      (List.range len).map (fun i => mem.data.toList.getD (off + i) 0) := by
  have hms : mem.data.toList.length = mem.size := Array.length_toList
  unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
  by_cases hge : off ≥ mem.size
  · simp only [hge, ↓reduceIte, ByteArray.data_append, Array.toList_append, Array.toList_replicate]
    have hsz0 : ByteArray.empty.size = 0 := rfl
    have hempty : ByteArray.empty.data.toList = [] := rfl
    rw [hsz0, hempty, List.nil_append, Nat.sub_zero]
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    have hi : i < len := by simpa using h₁
    simp only [List.getElem_replicate, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl
  · simp only [hge, ↓reduceIte, ByteArray.data_append, Array.toList_append, Array.toList_replicate]
    set rlen := min len (mem.size - off)
    have htakeLen : ((mem.data.toList.drop off).take rlen).length = rlen := by
      simp only [List.length_take, List.length_drop, hms]; omega
    have hsz : (ByteArray.mk ⟨(mem.data.toList.drop off).take rlen⟩).size = rlen := by
      change ((mem.data.toList.drop off).take rlen).length = rlen
      exact htakeLen
    rw [hsz]
    refine List.ext_getElem (by simp [htakeLen]; omega) fun i h₁ h₂ => ?_
    have hi : i < len := by simpa using h₂
    simp only [List.getElem_map, List.getElem_range]
    by_cases hir : i < rlen
    · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_drop,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
    · rw [List.getElem_append_right (by omega), List.getElem_replicate,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl

theorem ByteArray.size_readWithPadding (mem : ByteArray) (off len : Nat) :
    (mem.readWithPadding off len).size = len := by
  rw [← ByteArray.size_data, ← Array.length_toList, ByteArray.readWithPadding_data_toList]
  simp

theorem ByteArray.getElem_readWithPadding (mem : ByteArray) (off len i : Nat) (hi : i < len) :
    (mem.readWithPadding off len).data[i]'(by simpa [size_readWithPadding] using hi) =
      mem.data[off + i]?.getD 0 := by
  rw [← Array.getElem_toList]
  simp [readWithPadding_data_toList, List.getD_eq_getElem?_getD]

inductive 𝕋 where
  | 𝔹 : ByteArray → 𝕋
  | 𝕃 : (List 𝕋) → 𝕋
  deriving Repr, BEq


def lengthRLP (rlp : ByteArray) : Option ℕ :=
  let len := rlp.size
  if len = 0 then
    none
  else
    let rlp₀ := rlp.get! 0
    if rlp₀ ≤ 0x7f then
      some 1
    else
      let strLen := rlp₀.toNat - 0x80
      if rlp₀ ≤ 0xb7 ∧ len > strLen then
        some (1 + strLen)
      else
        let lenOfStrLen := rlp₀.toNat - 0xb7
        if rlp₀ ≤ 0xbf ∧ len > lenOfStrLen + strLen then
          let strLen :=
            EvmYul.fromByteArrayBigEndian
              (rlp.readWithoutPadding 1 lenOfStrLen)
          some (1 + lenOfStrLen + strLen)
        else
          let listLen := rlp₀.toNat - 0xc0
          if rlp₀ ≤ 0xf7 ∧ len > listLen then do
            some (1 + listLen)
          else
            let lenOfListLen := rlp₀.toNat - 0xf7
            let listLen :=
              EvmYul.fromByteArrayBigEndian
                (rlp.readWithoutPadding 1 lenOfListLen)
            if len > lenOfListLen + listLen then do
              some (1 + lenOfListLen + listLen)
            else
              none

partial def separateListRLP (rlp : ByteArray) : Option (List ByteArray) := do
  if rlp.isEmpty then pure []
  else
    let headLen ← lengthRLP rlp
    let head := rlp.readWithoutPadding 0 headLen
    let tail ← separateListRLP (rlp.readWithoutPadding headLen rlp.size)
    pure <| head :: tail

def oneStepRLP (rlp : ByteArray) : Option (Sum ByteArray (List ByteArray)) :=
  let len := rlp.size
  if len = 0 then
    none
  else
    let rlp₀ := rlp.get! 0
    if rlp₀ ≤ 0x7f then
      let data := .inl ⟨#[rlp₀]⟩
      some data
    else
      let strLen := rlp₀.toNat - 0x80
      if rlp₀ ≤ 0xb7 ∧ len > strLen then
        let data := .inl (rlp.readWithoutPadding 1 strLen)
        some data
      else
        let lenOfStrLen := rlp₀.toNat - 0xb7
        if rlp₀ ≤ 0xbf ∧ len > lenOfStrLen + strLen then
          let strLen :=
            EvmYul.fromByteArrayBigEndian
              (rlp.readWithoutPadding 1 lenOfStrLen)
          let data := .inl (rlp.readWithoutPadding (1 + lenOfStrLen) strLen)
          some data
        else
          let listLen := rlp₀.toNat - 0xc0
          if rlp₀ ≤ 0xf7 ∧ len > listLen then do
            let list ← separateListRLP (rlp.readWithoutPadding 1 listLen)
            some <| .inr list
          else
            let lenOfListLen := rlp₀.toNat - 0xf7
            let listLen :=
              EvmYul.fromByteArrayBigEndian
                (rlp.readWithoutPadding 1 lenOfListLen)
            if len > lenOfListLen + listLen then do
              let list ← separateListRLP (rlp.readWithoutPadding (1 + lenOfListLen) listLen)
              some <| .inr list
            else
              none

partial def deserializeRLP (rlp : ByteArray) : Option 𝕋 := do
  match ← oneStepRLP rlp with
    | .inl byteArray =>
      some (.𝔹 byteArray)
    | .inr list =>
      let l ← list.mapM deserializeRLP
      some (.𝕃 l)

private def R_b (x : ByteArray) : Option ByteArray :=
  if x.size = 1 ∧ x.get! 0 < 128 then some x
  else
    if x.size < 56 then some <| [⟨128 + x.size⟩].toByteArray ++ x
    else
      if x.size < 2^64 then
        let be := BE x.size
        some <| [⟨183 + be.size⟩].toByteArray ++ be ++ x
      else none

mutual

private def s (l : List 𝕋) : Option ByteArray :=
  match l with
    | [] => some .empty
    | t :: ts =>
      match RLP t, s ts with
        | none     , _         => none
        | _        , none      => none
        | some rlpₗ, some rlpᵣ => rlpₗ ++ rlpᵣ

def R_l (l : List 𝕋) : Option ByteArray :=
  match s l with
    | none => none
    | some s_x =>
      if s_x.size < 56 then
        some <| [⟨192 + s_x.size⟩].toByteArray ++ s_x
      else
        if s_x.size < 2^64 then
          let be := BE s_x.size
          some <| [⟨247 + be.size⟩].toByteArray ++ be ++ s_x
        else none

def RLP (t : 𝕋) : Option ByteArray :=
  match t with
    | .𝔹 ba => R_b ba
    | .𝕃 l => R_l l

end

def myByteArray : ByteArray := ⟨#[1, 2, 3]⟩

/-- Writes `len` bytes at `destAddr`: the bytes of `source` from `sourceAddr`, then zeroes if
`source` ends first. Zeroes fill any gap between the end of `dest` and `destAddr`, so the result
has size `max dest.size (destAddr + len)` when `len > 0`.

Departure from upstream: upstream uses `ByteArray.copySlice` and `ffi.ByteArray.zeroes`, whose
`USize` length wraps, and it does not grow `dest` when `sourceAddr ≥ source.size`. This version
uses only `List` operations, so the kernel can unfold it. Padded reads return the same bytes
whenever `destAddr - dest.size < 2 ^ System.Platform.numBits`; `memory.size` differs. Each write
performs several `List` traversals over `source`, `dest`, and materialized padding, taking time
proportional to `source.size + dest.size + destAddr + len`. -/
def ByteArray.write
  (source : ByteArray)
  (sourceAddr : ℕ)
  (dest : ByteArray)
  (destAddr len : ℕ)
  : ByteArray
:=
  if len = 0 then dest else
    let sourceBytes := source.data.toList.drop sourceAddr |>.take len
    let writeBytes := sourceBytes ++ List.replicate (len - sourceBytes.length) 0
    let destBytes := dest.data.toList
    let pre := destBytes ++ List.replicate (destAddr - destBytes.length) 0
    ⟨⟨pre.take destAddr ++ writeBytes ++ destBytes.drop (destAddr + len)⟩⟩
