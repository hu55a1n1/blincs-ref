import BlincsRef.Proofs.Verify

/-! # The type `VerifyingKey` is a wrapper of `hazmat::verify`

The Rust items are in `src/verifying_key.rs`: `VerifyingKey::to_bytes`, `From<[u8; 48]>`,
`TryFrom<&[u8]>`, `MultipartVerifier::multipart_verify` and `Verifier::verify`.

`KeyBytes k b` says that the 48 bytes `b` are the encoding `P || root` of the key `k`. The two
verification methods are equal to `hazmat::verify` on these bytes. These equations use no
hypothesis about the hash functions. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

/-- The 48 bytes `b` are the encoding `P || root` of the verifying key `k`. -/
def KeyBytes (k : verifying_key.VerifyingKey) (b : Array U8 48#usize) : Prop :=
  b.val = k.public_seed.val ++ k.root.val

/-- An array that takes all its items from the slice of an array `a` is `a`. -/
theorem from_slice_to_slice {n : Usize} (d a : Array U8 n) : d.from_slice a.to_slice = a := by
  apply Aeneas.Std.Array.ext
  simp [Array.from_slice]

/-- A function that has a specification returns a value, and the value satisfies the
specification. -/
theorem ok_of_spec {α : Type} {x : Result α} {P : α → Prop} (h : x ⦃ v => P v ⦄) :
    ∃ v, x = ok v ∧ P v := by
  cases x with
  | ret r => exact ⟨r, rfl, by rwa [WP.spec_ok] at h⟩
  | vis e k => exact absurd h (by rw [WP.spec_vis]; exact id)
  | div => exact absurd h (by rw [WP.spec_div]; exact id)

/-- `hazmat::verify` on the bytes `P || root` is `verify_parts` on `P` and `root`. -/
theorem hazmat.verify_eq (key : Array U8 48#usize) (message : Slice (Slice U8))
    (signature : Array U8 6656#usize) (ps : Array U8 32#usize) (root : Array U8 16#usize)
    (h : key.val = ps.val ++ root.val) :
    hazmat.verify key message signature = (do
      let b ← hazmat.verify_parts ps root message signature
      if b then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err ())) := by
  have e1 : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) key { «end» := 32#usize } =
      ok ps.to_slice := by
    apply eq_ok_of_spec
    step as ⟨s1, hs1⟩
    apply Slice.ext
    simp [hs1, List.slice, h]
  have e2 : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) key { start := 32#usize } =
      ok root.to_slice := by
    apply eq_ok_of_spec
    step as ⟨s1, hs1⟩
    apply Slice.ext
    simp [hs1, h]
  have l1 : (Array.repeat 32#usize 0#u8).to_slice.len = ps.to_slice.len := by scalar_tac
  have l2 : (Array.repeat 16#usize 0#u8).to_slice.len = root.to_slice.len := by scalar_tac
  unfold hazmat.verify
  simp [e1, e2, core.slice.Slice.copy_from_slice, lift, Array.to_slice_mut, l1, l2,
    from_slice_to_slice]

/-- `VerifyingKey::to_bytes` returns the encoding `P || root`. -/
theorem verifying_key.VerifyingKey.to_bytes.spec (k : verifying_key.VerifyingKey) :
    verifying_key.VerifyingKey.to_bytes k ⦃ b => KeyBytes k b ⦄ := by
  unfold verifying_key.VerifyingKey.to_bytes KeyBytes
  step*
  · simp [*]
  · have : s.length = 48 := by simp [Slice.length, s_post]
    simp [*]
  have hsl : s.length = 48 := by simp [Slice.length, s_post]
  obtain ⟨h1, h2⟩ := public_seed_post4 public_seed1 root1 (by simp [*]) (by simp [*])
  rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by simpa [Slice.length, hsl] using h2), h1]
  simp [*]

/-- `VerifyingKey::from(bytes)` returns the key that has the encoding `bytes`. -/
theorem verifying_key.VerifyingKey.from.spec (b : Array U8 48#usize) :
    verifying_key.VerifyingKey.Insts.CoreConvertFromArrayU848.from b ⦃ k => KeyBytes k b ⦄ := by
  unfold verifying_key.VerifyingKey.Insts.CoreConvertFromArrayU848.from KeyBytes
  step*
  have hb : s.val = b.val := by simp [s_post]
  have hl2 : s2.val.length = 32 := by rw [s2_post]; exact public_seed_post
  have hl4 : s4.val.length = 16 := by
    rw [s4_post, public_seed_post3, hb]
    simp
  rw [to_slice_mut_back_post, to_slice_mut_back1_post, Array.from_slice_val _ _ (by simpa using hl2),
    Array.from_slice_val _ _ (by simpa using hl4), s2_post, s4_post, public_seed_post2,
    public_seed_post3, hb, List.take_append_drop]

/-- A key has one encoding, and an encoding has one key. -/
theorem KeyBytes.key_eq {k k' : verifying_key.VerifyingKey} {b : Array U8 48#usize}
    (h : KeyBytes k b) (h' : KeyBytes k' b) : k = k' := by
  unfold KeyBytes at h h'
  rw [h] at h'
  have h1 : k.public_seed.val.length = k'.public_seed.val.length := by simp
  obtain ⟨e1, e2⟩ := List.append_inj h' h1
  cases k
  cases k'
  simp only [verifying_key.VerifyingKey.mk.injEq]
  exact ⟨Aeneas.Std.Array.ext _ _ e1, Aeneas.Std.Array.ext _ _ e2⟩

/-- `VerifyingKey::try_from(bytes)` returns the key that has the encoding `bytes` when the slice
has 48 bytes. For each other length the result is `Err(InvalidLength)`. -/
theorem verifying_key.VerifyingKey.try_from.spec (bytes : Slice U8) :
    verifying_key.VerifyingKey.Insts.CoreConvertTryFromShared0SliceU8Error.try_from bytes ⦃ r =>
      (bytes.length = 48 → ∃ k b, r = .Ok k ∧ KeyBytes k b ∧ b.val = bytes.val) ∧
      (bytes.length ≠ 48 → r = .Err error.Error.InvalidLength) ⦄ := by
  unfold verifying_key.VerifyingKey.Insts.CoreConvertTryFromShared0SliceU8Error.try_from
    core.array.TryFromArrayCopySlice.try_from
  by_cases h : bytes.length = 48
  · have h0 : bytes.length = (48#usize).val := h
    simp only [h0, ↓reduceDIte]
    obtain ⟨k, hk1, hk2⟩ := ok_of_spec (verifying_key.VerifyingKey.from.spec
      (Array.from bytes.val (by scalar_tac)))
    simp [hk1, core.result.Result.map, core.result.Result.map_err,
      P.Insts.CoreOpsFunctionFnOnceTupleArrayU848VerifyingKey.call_once]
    exact ⟨_, hk2, by simp⟩
  · have h0 : ¬ bytes.length = (48#usize).val := h
    simp [h, core.result.Result.map, core.result.Result.map_err,
      verifying_key.TryFromVerifyingKeyShared0SliceU8Error.try_from.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once]

/-- `multipart_verify` is `hazmat::verify` on the encoding of the key. The two error types have
one value each, and the Lean models of the two types are equal. -/
theorem verifying_key.VerifyingKey.multipart_verify_eq (k : verifying_key.VerifyingKey)
    (key : Array U8 48#usize) (hk : KeyBytes k key) (message : Slice (Slice U8))
    (candidate : sig.Signature) :
    verifying_key.VerifyingKey.Insts.SignatureVerifierMultipartVerifierSignature.multipart_verify
      k message candidate = hazmat.verify key message candidate := by
  rw [hazmat.verify_eq key message candidate k.public_seed k.root hk]
  unfold verifying_key.VerifyingKey.Insts.SignatureVerifierMultipartVerifierSignature.multipart_verify
  simp [signature.error.Error.new]

/-- `Verifier::verify` is `hazmat::verify` on the encoding of the key and the message as one
part. -/
theorem verifying_key.VerifyingKey.verify_eq (k : verifying_key.VerifyingKey)
    (key : Array U8 48#usize) (hk : KeyBytes k key) (message : Slice U8)
    (candidate : sig.Signature) :
    verifying_key.VerifyingKey.Insts.SignatureVerifierVerifierSignature.verify k message candidate =
      hazmat.verify key (Array.to_slice (Array.make 1#usize [message])) candidate := by
  unfold verifying_key.VerifyingKey.Insts.SignatureVerifierVerifierSignature.verify
  rw [← verifying_key.VerifyingKey.multipart_verify_eq k key hk]
  simp [lift]

variable {p : Blincs.Prims}

/-- `multipart_verify` returns `Ok(())` exactly when `Verify` of the specification accepts the
encoding of the key, the concatenation of the message parts and the signature.

- `hr`: the Rust hash functions compute the primitives `p`.
- `hM`: the message is shorter than `2^64` bytes. -/
theorem verifying_key.VerifyingKey.multipart_verify.spec (hr : HashRefines p)
    (k : verifying_key.VerifyingKey) (key : Array U8 48#usize) (hk : KeyBytes k key)
    (message : Slice (Slice U8)) (candidate : sig.Signature)
    (hM : (Blincs.concat (message.val.map bytesOfSlice)).size < 2 ^ 64) :
    verifying_key.VerifyingKey.Insts.SignatureVerifierMultipartVerifierSignature.multipart_verify
      k message candidate
      ⦃ r => r = core.result.Result.Ok () ↔
        Blincs.verify p (bytesOf key) (Blincs.concat (message.val.map bytesOfSlice))
          (bytesOf candidate) = true ⦄ := by
  rw [verifying_key.VerifyingKey.multipart_verify_eq k key hk]
  exact hazmat.verify.spec hr key message candidate hM

/-- `Verifier::verify` returns `Ok(())` exactly when `Verify` of the specification accepts the
encoding of the key, the message and the signature.

- `hr`: the Rust hash functions compute the primitives `p`.
- `hM`: the message is shorter than `2^64` bytes. -/
theorem verifying_key.VerifyingKey.verify.spec (hr : HashRefines p)
    (k : verifying_key.VerifyingKey) (key : Array U8 48#usize) (hk : KeyBytes k key)
    (message : Slice U8) (candidate : sig.Signature) (hM : (bytesOfSlice message).size < 2 ^ 64) :
    verifying_key.VerifyingKey.Insts.SignatureVerifierVerifierSignature.verify k message candidate
      ⦃ r => r = core.result.Result.Ok () ↔
        Blincs.verify p (bytesOf key) (bytesOfSlice message) (bytesOf candidate) = true ⦄ := by
  rw [verifying_key.VerifyingKey.verify_eq k key hk]
  have h := hazmat.verify.spec hr key (Array.to_slice (Array.make 1#usize [message])) candidate
    (by simpa [Blincs.concat] using hM)
  simpa [Blincs.concat] using h

end blincs_ref
