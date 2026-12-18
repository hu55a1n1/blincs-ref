import BlincsRef.Proofs.ApiCache

/-! # The randomized methods take 32 or 64 bytes from the generator

The Rust items are in `src/signing_key.rs`: `RandomizedMultipartSigner::try_multipart_sign_with_rng`,
`RandomizedSigner::try_sign_with_rng` and `SigningKey::try_generate_from_rng`. Each method is
generic in the generator `R: TryCryptoRng`.

The theorems hold for each generator. The hypothesis `hfill` gives the one result of the call
`try_fill_bytes` on a buffer of zero bytes: the status `r`, the new generator `rng1` and the
buffer `s1`. The hypothesis `hs1` says that the buffer keeps its length: `o` is the array of its
bytes. A Rust function cannot change the length of a `&mut [u8]`. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

/-- The result of the randomized signing methods for a result of `sign_parts`. The error type
`signature::Error` has one value in the Lean model. -/
def sigResult : core.result.Result sig.Signature error.Error →
    core.result.Result sig.Signature signature.error.Error
  | .Ok s => .Ok s
  | .Err _ => .Err ()

/-- `try_multipart_sign_with_rng` fills a buffer of 32 zero bytes with the generator.
- The generator gives `Ok`: the result is `sign_parts` with the 32 bytes of the buffer as
  `opt_rand`.
- The generator gives an error: the result is an error, and the function does not sign. -/
theorem signing_key.SigningKey.try_multipart_sign_with_rng_eq {R E : Type}
    (inst : rand_core.TryCryptoRng R E) (k : signing_key.SigningKey) (rng : R)
    (message : Slice (Slice U8)) (s0 : Slice U8) (hs0 : s0.val = List.replicate 32 0#u8)
    (r : core.result.Result Unit E) (rng1 : R) (s1 : Slice U8)
    (hfill : inst.TryRngInst.try_fill_bytes rng s0 = ok (r, rng1, s1))
    (o : Array U8 32#usize) (hs1 : s1.val = o.val) :
    signing_key.SigningKey.Insts.SignatureSignerRandomizedMultipartSignerSignature.try_multipart_sign_with_rng
      inst k rng message =
      match r with
      | .Ok _ => do
        let x ← signing_key.SigningKey.sign_parts k message o
        ok (sigResult x, rng1)
      | .Err _ => ok (.Err (), rng1) := by
  unfold signing_key.SigningKey.Insts.SignatureSignerRandomizedMultipartSignerSignature.try_multipart_sign_with_rng
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreConvertAsMut.as_mut,
    Array.Insts.CoreConvertAsMutSlice.as_mut, Aeneas.Std.bind_ok,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  have e0 : ∀ h, Slice.from (Array.repeat 32#usize 0#u8).val h = s0 := by
    intro h
    apply Slice.ext
    simp [hs0]
  have hl : s1.length = (32#usize).val := by simp [Slice.length, hs1]
  have eo : ∀ h, Array.from s1.val h = o := by
    intro h
    apply Aeneas.Std.Array.ext
    simp [hs1]
  have hl' : s1.val.length = 32 := by simp [hs1]
  simp only [e0]
  show (do
    let (r, rng1, s1) ← inst.TryRngInst.try_fill_bytes rng s0
    _) = _
  rw [hfill]
  cases r with
  | Ok u =>
    simp [hl', eo, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch]
    congr 1
    funext x
    cases x <;>
      simp [sigResult, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        signature.error.Error.Insts.CoreConvertFromError.from, signature.error.Error.new]
  | Err e =>
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      signature.error.Error.Insts.CoreConvertFromError.from, signature.error.Error.new,
      signing_key.RandomizedMultipartSignerSigningKeySignature.try_multipart_sign_with_rng.closure.Insts.CoreOpsFunctionFnOnceTupleClause0_Clause0_ErrorError.call_once]

/-- `try_sign_with_rng` is `try_multipart_sign_with_rng` with the message as one part. -/
theorem signing_key.SigningKey.try_sign_with_rng_eq {R E : Type}
    (inst : rand_core.TryCryptoRng R E) (k : signing_key.SigningKey) (rng : R)
    (message : Slice U8) :
    signing_key.SigningKey.Insts.SignatureSignerRandomizedSignerSignature.try_sign_with_rng
      inst k rng message =
    signing_key.SigningKey.Insts.SignatureSignerRandomizedMultipartSignerSignature.try_multipart_sign_with_rng
      inst k rng (Array.to_slice (Array.make 1#usize [message])) := by
  unfold signing_key.SigningKey.Insts.SignatureSignerRandomizedSignerSignature.try_sign_with_rng
  simp [lift]

/-- `try_generate_from_rng` fills a buffer of 64 zero bytes with the generator.
- The generator gives `Ok`: the result is `from_keypair_seed` on the 64 bytes of the buffer.
- The generator gives an error: the result is `Err(Rng)`, and the function makes no key. -/
theorem signing_key.SigningKey.try_generate_from_rng_eq {R E : Type}
    (inst : rand_core.TryCryptoRng R E) (rng : R)
    (s0 : Slice U8) (hs0 : s0.val = List.replicate 64 0#u8)
    (r : core.result.Result Unit E) (rng1 : R) (s1 : Slice U8)
    (hfill : inst.TryRngInst.try_fill_bytes rng s0 = ok (r, rng1, s1))
    (o : Array U8 64#usize) (hs1 : s1.val = o.val) :
    signing_key.SigningKey.try_generate_from_rng inst rng =
      match r with
      | .Ok _ => do
        let sk ← signing_key.SigningKey.from_keypair_seed o
        ok (.Ok sk, rng1)
      | .Err _ => ok (.Err error.Error.Rng, rng1) := by
  unfold signing_key.SigningKey.try_generate_from_rng
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreConvertAsMut.as_mut,
    Array.Insts.CoreConvertAsMutSlice.as_mut, Aeneas.Std.bind_ok,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  have e0 : ∀ h, Slice.from (Array.repeat 64#usize 0#u8).val h = s0 := by
    intro h
    apply Slice.ext
    simp [hs0]
  have eo : ∀ h, Array.from s1.val h = o := by
    intro h
    apply Aeneas.Std.Array.ext
    simp [hs1]
  have hl' : s1.val.length = 64 := by simp [hs1]
  simp only [e0]
  show (do
    let (r, rng1, s1) ← inst.TryRngInst.try_fill_bytes rng s0
    _) = _
  rw [hfill]
  cases r with
  | Ok u =>
    simp [hl', eo, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch]
  | Err e =>
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,
      signing_key.SigningKey.try_generate_from_rng.closure.Insts.CoreOpsFunctionFnOnceTupleClause0_Clause0_ErrorError.call_once]

end blincs_ref
