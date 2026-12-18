import BlincsRef.Proofs.MerkleBytes
import BlincsRef.Proofs.Tweak
import Blincs.Message

/-! # `digest::message_digest` agrees with the message digest `X` of the specification

The Rust function is `message_digest` in `src/digest.rs`. The specification function is
`Blincs.hMsg` in `lean/Blincs/Message.lean`. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

variable {p : Blincs.Prims}

theorem hash.thf32.spec (hr : HashRefines p) (key input : Array U8 32#usize) (t : tweak.Tweak)
    (ht : t.val < 2 ^ 58) :
    hash.thf32 key input t
      ⦃ out => bytesOf out = p.xof32 (bytesOf key) (bytesOf input) t.val ⦄ := by
  obtain ⟨out, h1, h2⟩ := hr.thf32 key input t ht
  rw [show hash.thf32 key input t = ok out from h1]
  simpa using h2

theorem hash.msg.spec (hr : HashRefines p) (key : Array U8 32#usize) (parts : Slice (Slice U8))
    (hM : (Blincs.concat (parts.val.map bytesOfSlice)).size < 2 ^ 64) :
    hash.msg key parts
      ⦃ out => bytesOf out = p.D (bytesOf key) (Blincs.concat (parts.val.map bytesOfSlice)) ⦄ := by
  obtain ⟨out, h1, h2⟩ := hr.msg key parts hM
  rw [show hash.msg key parts = ok out from h1]
  simpa using h2

/-- `message_digest` returns the digest `X = H_msg(P, R, M)` of the specification. `M` is the
concatenation of the message parts.

- `hr`: the Rust hash functions compute the primitives `p`.
- `hM`: the message is shorter than `2^64` bytes. -/
theorem digest.message_digest.spec (hr : HashRefines p) (public_seed salt : Array U8 32#usize)
    (message : Slice (Slice U8))
    (hM : (Blincs.concat (message.val.map bytesOfSlice)).size < 2 ^ 64) :
    digest.message_digest public_seed salt message
      ⦃ x => bytesOf x = Blincs.hMsg p (bytesOf public_seed) (bytesOf salt)
        (Blincs.concat (message.val.map bytesOfSlice)) ⦄ := by
  unfold digest.message_digest
  step with tweak.K_MSG.spec as ⟨t, ht⟩
  step with hash.thf32.spec hr as ⟨k_msg, hk⟩
  step with hash.msg.spec hr _ _ hM as ⟨d_msg, hd⟩
  step with tweak.H_MSG_FIN.spec as ⟨t1, ht1⟩
  step with hash.thf32.spec hr as ⟨x, hx⟩
  rw [hx, hd, hk, ht, ht1]
  rfl

end blincs_ref
