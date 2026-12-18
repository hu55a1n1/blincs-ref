import BlincsRef
import BlincsSecurity.Security

/-! # Total functions for the three Rust `hazmat` functions

The Aeneas translation gives `hazmat.keygen`, `hazmat.sign` and `hazmat.verify` as functions with a
`Result` value. This file defines one total function for each: `rustKeygen`, `rustSign` and
`rustVerify`. For `HashRefines p`, each total function is equal to the Level 2 function
(`Blincs.keyGenInternal`, `Blincs.signInternal`, `Blincs.verify`) on the same bytes. -/

open Aeneas Aeneas.Std Result
open blincs_ref

namespace BlincsChain

variable {p : Blincs.Prims}

/-- A computation with a specification returns a value, and the value satisfies the
postcondition. -/
theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ a, m = ok a ∧ P a := by
  cases m with
  | ret r => exact ⟨r, rfl, (WP.spec_ok r).mp h⟩
  | vis i k => exact ((WP.spec_vis i k).mp h).elim
  | div => simp at h

/-! ## The total functions -/

/-- `hazmat::verify` as a total function. The value is `true` exactly when `hazmat.verify`
returns `Ok(())`. -/
def rustVerify (key : Array U8 48#usize) (message : Slice (Slice U8))
    (signature : Array U8 6656#usize) : Bool :=
  match (hazmat.verify key message signature).match with
  | .ok (core.result.Result.Ok _) => true
  | _ => false

/-- `hazmat::sign` as a total function. The value is `some sig` exactly when `hazmat.sign`
returns `Ok(sig)`. -/
def rustSign (seed : Array U8 64#usize) (layer2 : hazmat.Layer2) (message : Slice (Slice U8))
    (opt_rand : Array U8 32#usize) : Option (Array U8 6656#usize) :=
  match (hazmat.sign seed layer2 message opt_rand).match with
  | .ok (core.result.Result.Ok a) => some a
  | _ => none

/-- The `HMin` value of the Rust crate for the height `hmin`. -/
def hminU8 (hmin : Nat) : hazmat.HMin := (⟨BitVec.ofNat 8 hmin⟩ : U8)

theorem hminU8_val {hmin : Nat} (h : hmin ≤ 14) : (hminU8 hmin).val = hmin := by
  show (BitVec.ofNat 8 hmin).toNat = hmin
  rw [BitVec.toNat_ofNat]
  omega

theorem buf_bound (hmin : Nat) :
    (List.replicate (2 ^ (15 - hmin) - 1) (Array.repeat 16#usize 0#u8)).length ≤ Usize.max := by
  have h1 : 2 ^ (15 - hmin) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 := Usize.bounds_eq
  rw [List.length_replicate]
  scalar_tac

/-- The buffer that the caller of `hazmat::keygen` gives: `2^(15 - hmin) - 1` nodes of zero
bytes. -/
def zeroBuf (hmin : Nat) : Slice (Array U8 16#usize) :=
  Slice.from (List.replicate (2 ^ (15 - hmin) - 1) (Array.repeat 16#usize 0#u8)) (buf_bound hmin)

/-- `hazmat::keygen` as a total function, on a zero buffer of the correct length for `hmin`. The
value is `some layer2` exactly when `hazmat.keygen` returns `Ok(())` and writes `layer2`. -/
def rustKeygen (seed : Array U8 64#usize) (hmin : Nat) : Option hazmat.Layer2 :=
  match (hazmat.keygen seed (hminU8 hmin) (zeroBuf hmin)).match with
  | .ok (core.result.Result.Ok _, layer2) => some layer2
  | _ => none

/-- The public key bytes for a seed and the layer-2 slice of key generation: the public seed and
the root (the first node of the slice). -/
def rustPk (seed : Array U8 64#usize) (layer2 : hazmat.Layer2) : ByteArray :=
  (bytesOf seed).extract 32 64 ++ bytesOf layer2.val[0]!

/-! ## Each total function is equal to the Level 2 function -/

/-- `rustVerify` is Level 2 `verify` on the same key, the concatenation of the message parts and
the same signature.

- `hM`: the message is shorter than `2^64` bytes. -/
theorem rustVerify_eq (hr : HashRefines p) (key : Array U8 48#usize)
    (message : Slice (Slice U8)) (signature : Array U8 6656#usize)
    (hM : (Blincs.concat (message.val.map bytesOfSlice)).size < 2 ^ 64) :
    rustVerify key message signature =
      Blincs.verify p (bytesOf key) (Blincs.concat (message.val.map bytesOfSlice))
        (bytesOf signature) := by
  obtain ⟨r, hm, hpost⟩ := ok_of_spec (hazmat.verify.spec hr key message signature hM)
  unfold rustVerify
  rw [hm]
  cases r with
  | Ok u =>
    have := hpost.mp rfl
    simp [this]
  | Err e =>
    have : ¬ Blincs.verify p (bytesOf key) (Blincs.concat (message.val.map bytesOfSlice))
        (bytesOf signature) = true := fun h => by cases hpost.mpr h
    simp [this]

/-- `rustSign` is Level 2 `signInternal` with the cache bytes of the layer-2 slice.

- `hv`: `layer2` is a valid slice for `hmin`.
- `hM`: the message is shorter than `2^64` bytes. -/
theorem rustSign_eq (hr : HashRefines p) (seed : Array U8 64#usize) (layer2 : hazmat.Layer2)
    (message : Slice (Slice U8)) (opt_rand : Array U8 32#usize) (hmin : Nat)
    (hv : Layer2Valid layer2 hmin)
    (hM : (Blincs.concat (message.val.map bytesOfSlice)).size < 2 ^ 64) :
    (rustSign seed layer2 message opt_rand).map bytesOf =
      Blincs.signInternal p (bytesOf seed) (rustPk seed layer2) (bytesOf opt_rand)
        (Blincs.concat (message.val.map bytesOfSlice)) (some (nodesBytes layer2.val)) := by
  obtain ⟨r, hm, hok, herr⟩ :=
    ok_of_spec (hazmat.sign.spec hr seed layer2 message opt_rand hmin hv hM)
  unfold rustSign rustPk
  rw [hm]
  cases r with
  | Ok a => exact ((hok a).mp rfl).symm
  | Err e => exact (herr.mp ⟨e, rfl⟩).symm

/-- `rustKeygen` gives the public key and the cache of Level 2 `keyGenInternal`, for
`hmin ≤ 14`. The slice is a valid layer-2 slice for `hmin`. -/
theorem rustKeygen_eq (hr : HashRefines p) (seed : Array U8 64#usize) (hmin : Nat)
    (h : hmin ≤ 14) :
    ∃ layer2, rustKeygen seed hmin = some layer2 ∧ Layer2Valid layer2 hmin ∧
      Blincs.keyGenInternal p (bytesOf seed) hmin =
        some (rustPk seed layer2, nodesBytes layer2.val) := by
  have hpos := Nat.two_pow_pos (15 - hmin)
  have hlen : (zeroBuf hmin).length = 2 ^ (15 - (hminU8 hmin).val) - 1 := by
    rw [hminU8_val h]
    simp [zeroBuf]
  obtain ⟨⟨r, layer2⟩, hm, hpost⟩ := ok_of_spec
    (hazmat.keygen.spec hr seed (hminU8 hmin) (zeroBuf hmin) (by rw [hminU8_val h]; exact h))
  simp only [WP.uncurry'_pair, hlen, ↓reduceIte] at hpost
  obtain ⟨rfl, hl, hk⟩ := hpost
  rw [hminU8_val h] at hk hlen
  refine ⟨layer2, ?_, ⟨h, ?_⟩, hk⟩
  · unfold rustKeygen
    rw [hm]
    rfl
  · have : layer2.length = 2 ^ (15 - hmin) - 1 := by rw [hl, hminU8_val h]
    omega

end BlincsChain
