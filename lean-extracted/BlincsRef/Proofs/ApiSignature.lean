import BlincsRef.Proofs.ApiVerifyingKey

/-! # The type `Signature` is the array of the 6,656 signature bytes

The Rust items are in `src/sig.rs`. The Lean translation of `Signature` is the byte array itself,
so each conversion between the type and the array returns its argument. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

/-- `Signature::as_bytes` returns the bytes. -/
theorem sig.Signature.as_bytes_eq (s : sig.Signature) : sig.Signature.as_bytes s = ok s := rfl

/-- `Signature::from(bytes)` holds `bytes`. -/
theorem sig.Signature.from_eq (bytes : Array U8 6656#usize) :
    sig.Signature.Insts.CoreConvertFromArrayU86656.from bytes = ok bytes := rfl

/-- `<[u8; 6656]>::from(signature)` returns the bytes. -/
theorem sig.Signature.into_eq (s : sig.Signature) :
    ArrayU86656.Insts.CoreConvertFromSignature.from s = ok s := rfl

/-- `Signature::as_ref` returns the bytes as a slice. -/
theorem sig.Signature.as_ref_eq (s : sig.Signature) :
    sig.Signature.Insts.CoreConvertAsRefSliceU8.as_ref s = ok (Array.to_slice s) := rfl

/-- `Signature::try_from(bytes)` returns the signature that holds `bytes` when the slice has
6,656 bytes. For each other length the result is `Err(InvalidLength)`. -/
theorem sig.Signature.try_from.spec (bytes : Slice U8) :
    sig.Signature.Insts.CoreConvertTryFromShared0SliceU8Error.try_from bytes ⦃ r =>
      (bytes.length = 6656 → ∃ s : sig.Signature, r = .Ok s ∧ s.val = bytes.val) ∧
      (bytes.length ≠ 6656 → r = .Err error.Error.InvalidLength) ⦄ := by
  unfold sig.Signature.Insts.CoreConvertTryFromShared0SliceU8Error.try_from
    core.array.TryFromArrayCopySlice.try_from
  by_cases h : bytes.length = 6656
  · have h0 : bytes.length = (6656#usize).val := h
    simp [h0, core.result.Result.map, core.result.Result.map_err,
      P.Insts.CoreOpsFunctionFnOnceTupleArrayU86656Signature.call_once, sig.Signature.constructor]
  · simp [h, core.result.Result.map, core.result.Result.map_err,
      sig.TryFromSignatureShared0SliceU8Error.try_from.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once]

end blincs_ref
