import BlincsRef.Proofs.HashSeam

/-! # Byte strings of Rust lists, and step lemmas for the hash seam

`bytesOf` and `bytesOfSlice` are both `bytesOfList` of the list of items. The lemmas of this file
move `++` and `extract` through the conversion. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

/-- The byte string of the specification that has the bytes of a list of Rust bytes. -/
def bytesOfList (l : List U8) : ByteArray := ⟨(l.map fun b => UInt8.ofNat b.val).toArray⟩

theorem bytesOf_eq {n : Usize} (x : Array U8 n) : bytesOf x = bytesOfList x.val := rfl

theorem bytesOfSlice_eq (s : Slice U8) : bytesOfSlice s = bytesOfList s.val := rfl

@[simp] theorem bytesOfList_size (l : List U8) : (bytesOfList l).size = l.length := by
  simp [bytesOfList, ByteArray.size]

theorem bytesOfList_append (a b : List U8) :
    bytesOfList (a ++ b) = bytesOfList a ++ bytesOfList b := by
  apply ByteArray.ext
  simp [bytesOfList, ByteArray.data_append]

theorem bytesOfList_extract (l : List U8) (i j : Nat) :
    (bytesOfList l).extract i j = bytesOfList ((l.drop i).take (j - i)) := by
  apply ByteArray.ext
  simp [bytesOfList, ByteArray.data_extract]

/-! ## The constants of `src/params.rs` -/

@[simp] theorem params.N_eq : params.N = 16#usize := by simp [params.N]

@[simp] theorem params.FORS_HEIGHT_eq : params.FORS_HEIGHT = 11#u32 := by simp [params.FORS_HEIGHT]

@[simp] theorem params.FORS_TREES_eq : params.FORS_TREES = 16#usize := by simp [params.FORS_TREES]

/-- A function that has a specification with one result returns this result. -/
theorem eq_ok_of_spec {α : Type} {x : Result α} {c : α} (h : x ⦃ v => v = c ⦄) : x = ok c := by
  cases x with
  | ret r => rw [WP.spec_ok] at h; rw [h]
  | vis e k => exact absurd h (by rw [WP.spec_vis]; exact id)
  | div => exact absurd h (by rw [WP.spec_div]; exact id)

@[simp] theorem params.FORS_RECORD_LEN_eq : params.FORS_RECORD_LEN = ok 192#usize := by
  apply eq_ok_of_spec
  unfold params.FORS_RECORD_LEN
  simp only [params.FORS_HEIGHT, params.N]
  step*

@[simp] theorem params.TOP_HEIGHT_eq : params.TOP_HEIGHT = ok 14#u32 := by
  apply eq_ok_of_spec
  unfold params.TOP_HEIGHT params.HT_HEIGHTS
  step*
  simp [*]

/-! ## The model of `as_flattened` -/

/-- The model of `as_flattened` gives the concatenation of the arrays. -/
theorem as_flattened_spec {T : Type} {N : Usize} (s : Slice (Array T N))
    (h : N.val * s.length ≤ Usize.max) :
    core.slice.SliceArray.as_flattened s ⦃ r => r.val = s.val.flatMap (·.val) ⦄ := by
  unfold core.slice.SliceArray.as_flattened
  have : s.val.length * N.val ≤ Usize.max := by
    rw [Nat.mul_comm]
    exact h
  simp [this]

/-! ## The hash seam as step lemmas -/

variable {p : Blincs.Prims}

theorem hash.thf16.spec (hr : HashRefines p) (key : Array U8 32#usize) (input : Slice U8)
    (t : tweak.Tweak) (h : input.length ≤ 64) (ht : t.val < 2 ^ 58) :
    hash.thf16 key input t
      ⦃ out => bytesOf out = p.xof16 (bytesOf key) (bytesOfSlice input) t.val ⦄ := by
  obtain ⟨out, h1, h2⟩ := hr.thf16 key input t h ht
  rw [show hash.thf16 key input t = ok out from h1]
  simpa using h2

theorem hash.prf.spec (hr : HashRefines p) (key : Array U8 32#usize) (input : Slice U8)
    (t : tweak.Tweak) (h : input.length ≤ 64) (ht : t.val < 2 ^ 58) :
    hash.prf key input t
      ⦃ out => bytesOf out = p.xof32 (bytesOf key) (bytesOfSlice input) t.val ⦄ := by
  obtain ⟨out, h1, h2⟩ := hr.prf key input t h ht
  rw [show hash.prf key input t = ok out from h1]
  simpa using h2

end blincs_ref
