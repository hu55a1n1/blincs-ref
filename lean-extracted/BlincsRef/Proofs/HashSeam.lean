import BlincsRef.Funs
import BlincsRef.Proofs.Parse
import Blincs.Prims

/-! # The hash seam: the Rust module `hash` computes the primitives of the specification

The module `hash` of the Rust crate is opaque in the translation. `hash.model` is its abstract
model. The proposition `HashRefinesFor m p` says that the four functions of a model `m` compute
the primitives `p : Blincs.Prims` of the specification. `HashRefines p` is `HashRefinesFor` for
`hash.model`. Each refinement theorem about a function that calls a hash function takes
`HashRefines p` as a hypothesis. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

/-- The byte string of the specification that has the bytes of a Rust byte slice. -/
def bytesOfSlice (s : Slice U8) : ByteArray :=
  ⟨(s.val.map fun b => UInt8.ofNat b.val).toArray⟩

/-- The four functions of the model `m` compute the primitives `p`.

`prf`, `thf32` and `thf16` are `H` at a tweak. `thf16` gives the first 16 bytes. `msg` is `D` on
the concatenation of the message parts. The short functions accept an input of at most 64 bytes
and a tweak below `2^58`. Each tweak of the crate is below `2^58`. `msg` accepts message parts
with a total length below `2^64` bytes. This is the input range of the `blake3` crate. -/
structure HashRefinesFor (m : hash.Model) (p : Blincs.Prims) : Prop where
  prf : ∀ (key : Array U8 32#usize) (input : Slice U8) (t : tweak.Tweak), input.length ≤ 64 →
    t.val < 2 ^ 58 →
    ∃ out : Array U8 32#usize, m.prf key input t = ok out ∧
      bytesOf out = p.xof32 (bytesOf key) (bytesOfSlice input) t.val
  thf32 : ∀ (key input : Array U8 32#usize) (t : tweak.Tweak), t.val < 2 ^ 58 →
    ∃ out, m.thf32 key input t = ok out ∧
      bytesOf out = p.xof32 (bytesOf key) (bytesOf input) t.val
  thf16 : ∀ (key : Array U8 32#usize) (input : Slice U8) (t : tweak.Tweak), input.length ≤ 64 →
    t.val < 2 ^ 58 →
    ∃ out, m.thf16 key input t = ok out ∧
      bytesOf out = p.xof16 (bytesOf key) (bytesOfSlice input) t.val
  msg : ∀ (key : Array U8 32#usize) (parts : Slice (Slice U8)),
    (Blincs.concat (parts.val.map bytesOfSlice)).size < 2 ^ 64 →
    ∃ out, m.msg key parts = ok out ∧
      bytesOf out = p.D (bytesOf key) (Blincs.concat (parts.val.map bytesOfSlice))

/-- The hash functions of the Rust crate compute the primitives `p`: `HashRefinesFor` for the
opaque model `hash.model` of the Rust module `hash`. The fields are those of `HashRefinesFor`,
with `hash.prf`, `hash.thf32`, `hash.thf16` and `hash.msg` as the four functions. -/
abbrev HashRefines (p : Blincs.Prims) : Prop := HashRefinesFor hash.model p

end blincs_ref
