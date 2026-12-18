import BlincsRef.Proofs.WotsCapture
import BlincsRef.Proofs.WotsSign
import BlincsRef.Proofs.QuadFold

/-! # Output buffer lengths of `wots::sign` and `wots::public_key_capture`

`wots.sign.spec` and `wots.public_key_capture.spec_some` give the bytes of the signature buffer.
The theorems of this file give the same bytes and the length of the buffer, which is 1,024
bytes. The callers `hypertree::sign_subtree` and `hazmat::sign_top_layer` join the buffer with
other buffers and need its length. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

variable {p : Blincs.Prims}

/-- `public_key_capture` with digits is `WOTS_SignCapture`, and the signature buffer keeps its
length. The hypotheses are the hypotheses of `wots.public_key_capture.spec_some`. -/
theorem wots.public_key_capture.spec_some_len (hr : HashRefines p)
    (sk_seed public_seed : Array U8 32#usize) (address : tweak.HtAddress)
    (digits : Array U8 64#usize) (signature : Slice U8) (d : ByteArray)
    (h1 : address.layer.val < 3) (h2 : address.tree.val < 2 ^ 22) (h3 : address.leaf.val < 2 ^ 14)
    (hlen : signature.length = 1024)
    (hd : digits.val.map (·.val) = (Blincs.wotsMtUnrank d).toList)
    (hrange : ∀ u ∈ digits.val, u.val ≤ 4) :
    wots.public_key_capture sk_seed public_seed address (some digits) signature ⦃ pk sg =>
      sg.length = 1024 ∧
      (bytesOf pk, bytesOfSlice sg) = Blincs.wotsSignCapture p (bytesOf sk_seed)
        (bytesOf public_seed) d address.layer.val address.tree.val address.leaf.val ⦄ := by
  apply WP.spec_mono (wots.public_key_capture.spec_gen hr (wots.fold.spec hr) sk_seed public_seed
    address (some digits) signature h1 h2 h3 (fun dg h => by cases h; exact hrange) ⟨hlen, rfl⟩)
  rintro ⟨pk, sg⟩ ⟨hpk, hsg⟩
  simp only [WP.uncurry']
  have hsg' : SigPrefix sg (sigNode p sk_seed public_seed address digits) 64 := hsg
  refine ⟨hsg'.1, ?_⟩
  rw [wotsSignCapture_eq sk_seed public_seed address digits d hd hrange, hpk,
    SigPrefix.full hsg]

/-- `sign` is `WOTS_Sign`, and the signature buffer keeps its length. The hypotheses are the
hypotheses of `wots.sign.spec`. -/
theorem wots.sign.spec_len (hr : HashRefines p) (sk_seed public_seed : Array U8 32#usize)
    (address : tweak.HtAddress) (digits : Array U8 64#usize) (signature : Slice U8)
    (d : ByteArray)
    (h1 : address.layer.val < 3) (h2 : address.tree.val < 2 ^ 22) (h3 : address.leaf.val < 2 ^ 14)
    (hlen : signature.length = 1024)
    (hd : digits.val.map (·.val) = (Blincs.wotsMtUnrank d).toList)
    (hrange : ∀ u ∈ digits.val, u.val ≤ 4) :
    wots.sign sk_seed public_seed address digits signature ⦃ sg =>
      sg.length = 1024 ∧
      bytesOfSlice sg = Blincs.wotsSign p (bytesOf sk_seed) (bytesOf public_seed) d
        address.layer.val address.tree.val address.leaf.val ⦄ := by
  unfold wots.sign
  simp only [wotsChains]
  step as ⟨i, hi⟩
  have hi32 : i = 32#usize := by scalar_tac
  subst hi32
  apply WP.spec_mono (wots.sign_loop0.spec hr sk_seed public_seed address digits signature
    h1 h2 h3 hrange ⟨hlen, rfl⟩)
  intro sg hsg
  exact ⟨hsg.1, by rw [hsg.full, wotsSign_eq sk_seed public_seed address digits d hd]⟩

end blincs_ref
