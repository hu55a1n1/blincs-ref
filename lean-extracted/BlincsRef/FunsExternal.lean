-- [blincs_ref]: external functions.
-- This file is hand-written. It gives a model or a declaration for each item of
-- FunsExternal_Template.lean. The declarations have the same names and types as in the template.
--
-- Part 1: models of functions of `core`, `subtle` and `zeroize`. These are definitions.
-- Part 2: the hash seam. `hash.model` is an opaque constant of type `hash.Model`.
-- Part 3: crate functions that are opaque in the extraction. These are axioms.
module
public import Aeneas
public import BlincsRef.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false
open blincs_ref

/-! ## Part 1: models of `core`, `subtle` and `zeroize` -/

/-- [core::array::iter::{impl Iterator for IntoIter<T, N>}::next]
    Gives the first remaining item. -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::next"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
  {T : Type _} {N : Std.Usize} (it : core.array.iter.IntoIter T N) :
  Result ((Option T) × (core.array.iter.IntoIter T N)) :=
  match it.items with
  | [] => ok (none, it)
  | x :: xs => ok (some x, ⟨xs⟩)

/-- [core::array::iter::{impl IntoIterator for [T; N]}::into_iter]
    The iterator starts with all items of the array. -/
@[rust_fun
  "core::array::iter::{core::iter::traits::collect::IntoIterator<[@T; @N], @T, core::array::iter::IntoIter<@T, @N>>}::into_iter"]
def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
  {T : Type _} {N : Std.Usize} (a : Array T N) :
  Result (core.array.iter.IntoIter T N) :=
  ok ⟨a.val⟩

/-- [core::iter::range::{impl Iterator for RangeFrom<A>}::next]
    Gives `start` and adds 1 to `start`. The model fails when the addition overflows.
    Rust panics there when overflow checks are on. -/
@[rust_fun
  "core::iter::range::{core::iter::traits::iterator::Iterator<core::ops::range::RangeFrom<@A>, @A>}::next"]
def core.ops.range.RangeFrom.Insts.CoreIterTraitsIteratorIterator.next
  {A : Type _} (StepInst : core.iter.range.Step A)
  (r : core.ops.range.RangeFrom A) :
  Result ((Option A) × (core.ops.range.RangeFrom A)) := do
  let start ← StepInst.cloneInst.clone r.start
  let next ← StepInst.forward_checked start 1#usize
  match next with
  | none => fail .panic
  | some n => ok (some r.start, ⟨n⟩)

/-- [core::bool::{bool}::then_some] -/
@[rust_fun "core::bool::{bool}::then_some"]
def core.bool.Bool.then_some {T : Type _} (b : Bool) (t : T) : Result (Option T) :=
  ok (if b then some t else none)

/-- [core::ops::range::{core::ops::range::RangeInclusive<Idx>}::contains]
    `start ≤ item`, and then `item ≤ end`. For an exhausted range the second test is
    `item < end`, as in Rust. -/
@[rust_fun
  "core::ops::range::{core::ops::range::RangeInclusive<@Idx>}::contains"]
def core.ops.range.RangeInclusive.contains
  {Idx : Type _} {U : Type _} (cmpPartialOrdInst : core.cmp.PartialOrd Idx Idx)
  (cmpPartialOrdInst1 : core.cmp.PartialOrd Idx U) (cmpPartialOrdInst2 :
  core.cmp.PartialOrd U Idx)
  (r : core.ops.range.RangeInclusive Idx) (item : U) : Result Bool := do
  let a ← cmpPartialOrdInst1.le r.start item
  if a then
    if r.exhausted then cmpPartialOrdInst2.lt item r.«end»
    else cmpPartialOrdInst2.le item r.«end»
  else ok false

/-- [core::option::{core::option::Option<T>}::as_ref] -/
@[rust_fun "core::option::{core::option::Option<@T>}::as_ref"]
def core.option.Option.as_ref {T : Type _} (o : Option T) : Result (Option T) :=
  ok o

/-- [core::panicking::panic_const::panic_const_shl_overflow] -/
@[rust_fun "core::panicking::panic_const::panic_const_shl_overflow"]
def core.panicking.panic_const.panic_const_shl_overflow : Result Never :=
  fail .panic

/-- [signature::error::{signature::error::Error}::new] -/
@[rust_fun "signature::error::{signature::error::Error}::new"]
def signature.error.Error.new : Result signature.error.Error :=
  ok ()

/-- [core::num::{usize}::ilog2]
    The base 2 logarithm, rounded down. Fails for 0, as Rust does. -/
@[rust_fun "core::num::{usize}::ilog2"]
def core.num.Usize.ilog2 (x : Std.Usize) : Result Std.U32 :=
  if h : x.val = 0 then fail .panic
  else ok (U32.ofNatCore (Nat.log2 x.val) (by
    have h0 : x.val < 2 ^ System.Platform.numBits := x.bv.isLt
    have h1 : x.val < 2 ^ 64 := Nat.lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by decide)
      (by rcases System.Platform.numBits_eq with h | h <;> omega))
    have h2 : Nat.log2 x.val < 64 := (Nat.log2_lt h).mpr h1
    simp only [UScalarTy.U32_numBits_eq]; omega))

/-- Splits a list into arrays of `N` items. Returns the arrays and the items that remain. -/
def core.slice.chunksExact {T : Type u} (N : Std.Usize) (l : List T) :
  List (Array T N) × List T :=
  if h : 0 < N.val ∧ N.val ≤ l.length then
    let r := core.slice.chunksExact N (l.drop N.val)
    (Array.make N (l.take N.val) (by simp; omega) :: r.1, r.2)
  else ([], l)
termination_by l.length
decreasing_by simp; omega

theorem core.slice.chunksExact_length {T : Type u} (N : Std.Usize) (l : List T) :
  (core.slice.chunksExact N l).1.length ≤ l.length ∧
  (core.slice.chunksExact N l).2.length ≤ l.length := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    unfold core.slice.chunksExact
    split
    · have := ih (l.drop N.val).length (by simp; omega) (l.drop N.val) rfl
      simp at this ⊢; omega
    · simp; omega

/-- [core::slice::{[T]}::as_chunks]
    Splits the slice into arrays of `N` items and a remainder. Fails for `N = 0`, as Rust does. -/
@[rust_fun "core::slice::{[@T]}::as_chunks"]
def core.slice.Slice.as_chunks
  {T : Type _} (N : Std.Usize) (s : Slice T) :
  Result ((Slice (Array T N)) × (Slice T)) :=
  if N.val = 0 then fail .panic
  else
    have h := core.slice.chunksExact_length N s.val
    have hs := s.property
    ok (Slice.from (core.slice.chunksExact N s.val).1 (by omega),
        Slice.from (core.slice.chunksExact N s.val).2 (by omega))

/-- [core::slice::{[[T; N]]}::as_flattened]
    Concatenates the arrays. Fails when the length is above `usize::MAX`, as Rust does. -/
@[rust_fun "core::slice::{[[@T; @N]]}::as_flattened"]
def core.slice.SliceArray.as_flattened
  {T : Type _} {N : Std.Usize} (s : Slice (Array T N)) : Result (Slice T) :=
  if h : (s.val.flatMap Array.val).length ≤ Usize.max then
    ok (Slice.from (s.val.flatMap Array.val) h)
  else fail .panic

/-- [subtle::{impl From<Choice> for bool}::from] -/
@[rust_fun "subtle::{core::convert::From<bool, subtle::Choice>}::from"]
def Bool.Insts.CoreConvertFromChoice.from (c : subtle.Choice) : Result Bool :=
  ok c

/-- [subtle::{impl ConstantTimeEq for [T]}::ct_eq]
    False for different lengths. Otherwise the conjunction of `ct_eq` on all pairs of items.
    The model gives the result only. It does not model time. -/
@[rust_fun "subtle::{subtle::ConstantTimeEq<[@T]>}::ct_eq"]
def Slice.Insts.SubtleConstantTimeEq.ct_eq
  {T : Type _} (ConstantTimeEqInst : subtle.ConstantTimeEq T)
  (a b : Slice T) : Result subtle.Choice :=
  if a.val.length ≠ b.val.length then ok false
  else
    (a.val.zip b.val).foldlM (init := true) fun acc (p : T × T) => do
      let c ← ConstantTimeEqInst.ct_eq p.1 p.2
      ok (acc && c)

/-- [subtle::{impl ConstantTimeEq for u8}::ct_eq] -/
@[rust_fun "subtle::{subtle::ConstantTimeEq<u8>}::ct_eq"]
def U8.Insts.SubtleConstantTimeEq.ct_eq (a b : Std.U8) : Result subtle.Choice :=
  ok (decide (a = b))

/-- [zeroize::{impl Zeroize for Z}::zeroize], for `Z : DefaultIsZeroes`
    Writes the default value. -/
@[rust_fun "zeroize::{zeroize::Zeroize<@Z>}::zeroize"]
def zeroize.Zeroize.Blanket.zeroize
  {Z : Type _} (DefaultIsZeroesInst : zeroize.DefaultIsZeroes Z) (_ : Z) :
  Result Z :=
  DefaultIsZeroesInst.coredefaultDefaultInst.default

/-- Applies `f` to each item. The result has the same length. -/
def zeroize.mapItems {Z : Type u} (f : Z → Result Z) :
  (l : List Z) → Result { l' : List Z // l'.length = l.length }
  | [] => ok ⟨[], rfl⟩
  | x :: xs => do
    let y ← f x
    let ys ← zeroize.mapItems f xs
    ok ⟨y :: ys.val, by simp [ys.property]⟩

/-- [zeroize::{impl Zeroize for [Z; N]}::zeroize]
    Applies `zeroize` to each item. -/
@[rust_fun "zeroize::{zeroize::Zeroize<[@Z; @N]>}::zeroize"]
def Array.Insts.ZeroizeZeroize.zeroize
  {Z : Type _} {N : Std.Usize} (ZeroizeInst : zeroize.Zeroize Z)
  (a : Array Z N) : Result (Array Z N) := do
  let l ← zeroize.mapItems ZeroizeInst.zeroize a.val
  ok (Array.make N l.val (by simp [l.property]))

/-- [zeroize::{zeroize::Zeroizing<Z>}::new] -/
@[rust_fun "zeroize::{zeroize::Zeroizing<@Z>}::new"]
def zeroize.Zeroizing.new
  {Z : Type _} (ZeroizeInst : zeroize.Zeroize Z) (z : Z) :
  Result (zeroize.Zeroizing Z) :=
  ok z

/-- [zeroize::{impl Deref for Zeroizing<Z>}::deref] -/
@[rust_fun
  "zeroize::{core::ops::deref::Deref<zeroize::Zeroizing<@Z>, @Z>}::deref"]
def zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
  {Z : Type _} (ZeroizeInst : zeroize.Zeroize Z) (z : zeroize.Zeroizing Z) :
  Result Z :=
  ok z

/-- [zeroize::{impl DerefMut for Zeroizing<Z>}::deref_mut] -/
@[rust_fun
  "zeroize::{core::ops::deref::DerefMut<zeroize::Zeroizing<@Z>, @Z>}::deref_mut"]
def zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
  {Z : Type _} (ZeroizeInst : zeroize.Zeroize Z) (z : zeroize.Zeroizing Z) :
  Result (Z × (Z → zeroize.Zeroizing Z)) :=
  ok (z, fun z' => z')

/-- [zeroize::{impl Clone for Zeroizing<Z>}::clone]
    Clones the wrapped value. -/
@[rust_fun "zeroize::{core::clone::Clone<zeroize::Zeroizing<@Z>>}::clone"]
def zeroize.Zeroizing.Insts.CoreCloneClone.clone
  {Z : Type _} (ZeroizeInst : zeroize.Zeroize Z) (corecloneCloneInst :
  core.clone.Clone Z) (z : zeroize.Zeroizing Z) :
  Result (zeroize.Zeroizing Z) :=
  corecloneCloneInst.clone z

/-- [zeroize::{impl AsMut<T> for Zeroizing<Z>}::as_mut]
    `as_mut` of the wrapped value. -/
@[rust_fun
  "zeroize::{core::convert::AsMut<zeroize::Zeroizing<@Z>, @T>}::as_mut"]
def zeroize.Zeroizing.Insts.CoreConvertAsMut.as_mut
  {T : Type _} {Z : Type _} (coreconvertAsMutInst : core.convert.AsMut Z T)
  (ZeroizeInst : zeroize.Zeroize Z) (z : zeroize.Zeroizing Z) :
  Result (T × (T → zeroize.Zeroizing Z)) :=
  coreconvertAsMutInst.as_mut z

/-! ## Part 2: the hash seam

The Rust module `hash` is the only module that calls BLAKE3. The extraction does not translate it.
`hash.Model` holds its four functions. `hash.model` is one opaque value of this type: Lean knows
its type only. A proof that connects the extracted code to the specification takes a hypothesis
that relates `hash.model` to the `Prims` value of the specification. -/

/-- The four functions of the Rust module `hash`. -/
structure hash.Model where
  /-- [blincs_ref::hash::prf] -/
  prf : Array Std.U8 32#usize → Slice Std.U8 → tweak.Tweak →
    Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  /-- [blincs_ref::hash::thf32] -/
  thf32 : Array Std.U8 32#usize → Array Std.U8 32#usize → tweak.Tweak →
    Result (Array Std.U8 32#usize)
  /-- [blincs_ref::hash::thf16] -/
  thf16 : Array Std.U8 32#usize → Slice Std.U8 → tweak.Tweak →
    Result (Array Std.U8 16#usize)
  /-- [blincs_ref::hash::msg] -/
  msg : Array Std.U8 32#usize → Slice (Slice Std.U8) →
    Result (Array Std.U8 32#usize)

instance : Inhabited hash.Model :=
  ⟨⟨fun _ _ _ => fail .panic, fun _ _ _ => fail .panic, fun _ _ _ => fail .panic,
    fun _ _ => fail .panic⟩⟩

/-- The hash functions of the Rust crate. -/
opaque hash.model : hash.Model

/-- [blincs_ref::hash::msg]:
    Source: 'src/hash.rs' -/
@[reducible] def hash.msg := hash.model.msg

/-- [blincs_ref::hash::thf32]:
    Source: 'src/hash.rs' -/
@[reducible] def hash.thf32 := hash.model.thf32

/-- [blincs_ref::hash::thf16]:
    Source: 'src/hash.rs' -/
@[reducible] def hash.thf16 := hash.model.thf16

/-- [blincs_ref::hash::prf]:
    Source: 'src/hash.rs' -/
@[reducible] def hash.prf := hash.model.prf
