import BlincsChain.Security

/-! # The hypothesis `HashRefines` for the BLAKE3 primitives has a model

`HashRefines p` is `HashRefinesFor hash.model p`, for the opaque model `hash.model` of the Rust
module `hash`. This file builds a model `primsModel p hp : hash.Model` from each primitive pair `p`
with 32-byte outputs, and proves `HashRefinesFor (primsModel p hp) p`. For the BLAKE3 primitives
this gives `hashRefinesFor_blake3_exists`. -/

open Aeneas Aeneas.Std Result
open blincs_ref BlincsSecurity

namespace BlincsChain

/-- The Rust array that holds the bytes of a byte string of `n` bytes. -/
def arrOf {n : Usize} (b : ByteArray) (h : b.size = n.val) : Array U8 n :=
  arr b.data.toList (by rw [length_data, h])

theorem bytesOf_arrOf {n : Usize} (b : ByteArray) (h : b.size = n.val) :
    bytesOf (arrOf b h : Array U8 n) = b := by
  rw [arrOf, bytesOf_arr, ofList_data]

/-- The model of the Rust module `hash` that the primitives `p` give. Each function returns `Ok`
of the array that holds the bytes of `H` or `D` on the bytes of its arguments. -/
def primsModel (p : Blincs.Prims) (hp : WF p) : hash.Model where
  prf key input t :=
    ok (arrOf (p.xof32 (bytesOf key) (bytesOfSlice input) t.val)
      (by rw [Blincs.Prims.xof32, hp.H_size]; rfl))
  thf32 key input t :=
    ok (arrOf (p.xof32 (bytesOf key) (bytesOf input) t.val)
      (by rw [Blincs.Prims.xof32, hp.H_size]; rfl))
  thf16 key input t :=
    ok (arrOf (p.xof16 (bytesOf key) (bytesOfSlice input) t.val)
      (by rw [Blincs.Prims.xof16, ByteArray.size_extract, hp.H_size]; rfl))
  msg key parts :=
    ok (arrOf (p.D (bytesOf key) (Blincs.concat (parts.val.map bytesOfSlice)))
      (by rw [hp.D_size]; rfl))

/-- The model `primsModel p hp` computes the primitives `p`, for each input. -/
theorem hashRefinesFor_primsModel (p : Blincs.Prims) (hp : WF p) :
    HashRefinesFor (primsModel p hp) p where
  prf _ _ _ _ _ := ⟨_, rfl, bytesOf_arrOf _ _⟩
  thf32 _ _ _ _ := ⟨_, rfl, bytesOf_arrOf _ _⟩
  thf16 _ _ _ _ _ := ⟨_, rfl, bytesOf_arrOf _ _⟩
  msg _ _ _ := ⟨_, rfl, bytesOf_arrOf _ _⟩

/-- A model of the Rust module `hash` exists that computes the BLAKE3 primitives of the
specification. Thus the property `HashRefinesFor · Blincs.blake3Prims` is satisfiable, and the
hypothesis `HashRefines Blincs.blake3Prims` is consistent with the type of `hash.model`.

The theorem makes a statement about a model that this file builds from `Blincs.blake3Prims`. It
makes no statement about the opaque constant `hash.model`. The property of the real Rust module
`hash` (`src/hash.rs` and the `blake3` crate) stays the hypothesis `HashRefines`. -/
theorem hashRefinesFor_blake3_exists : ∃ m : hash.Model, HashRefinesFor m Blincs.blake3Prims :=
  ⟨_, hashRefinesFor_primsModel _ blake3Prims_wf⟩

end BlincsChain
