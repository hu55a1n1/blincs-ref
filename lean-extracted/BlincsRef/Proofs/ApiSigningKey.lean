import BlincsRef.Proofs.ApiSignature
import BlincsRef.Proofs.Layer2New
import BlincsRef.Proofs.Keygen
import BlincsRef.Proofs.Sign

/-! # The type `SigningKey` is a wrapper of `hazmat::sign` and `hazmat::build_layer2`

The Rust items are in `src/signing_key.rs`. The translation has the feature `alloc`: a key holds
an optional `Layer2Cache`.

- `sign_parts` is `hazmat::sign` on the seed of the key. A key with no cache gives the slice of
  one node, the root of its verifying key. A key with a cache gives the nodes of the cache.
  `apiSignResult` is the error mapping.
- The constructors keep the seed, and take the verifying key from the seed and the root. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

/-! ## The error mapping of `sign_parts` -/

/-- The error of `SigningKey::sign_parts` for an error of `hazmat::sign`. `hasCache` says that
the key has a layer-2 cache. -/
def apiSignError (hasCache : Bool) : hazmat.SignError → error.Error
  | .Layer2Mismatch => if hasCache then .InvalidCache else .KeyMismatch
  | .SelfCheck => .SelfCheck

/-- The result of `SigningKey::sign_parts` for a result of `hazmat::sign`. -/
def apiSignResult (hasCache : Bool) :
    core.result.Result (Array U8 6656#usize) hazmat.SignError →
    core.result.Result sig.Signature error.Error
  | .Ok s => .Ok s
  | .Err e => .Err (apiSignError hasCache e)

/-- `sign_with` is `hazmat::sign` on the seed of the key, with the error mapping. -/
theorem signing_key.SigningKey.sign_with_eq (k : signing_key.SigningKey) (layer2 : hazmat.Layer2)
    (message : Slice (Slice U8)) (opt_rand : Array U8 32#usize) :
    signing_key.SigningKey.sign_with k layer2 message opt_rand = (do
      let r ← hazmat.sign k.seed layer2 message opt_rand
      ok (apiSignResult k.cache.isSome r)) := by
  unfold signing_key.SigningKey.sign_with
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Aeneas.Std.bind_ok]
  congr 1
  funext r
  cases r with
  | Ok s =>
    simp [core.result.Result.map, core.result.Result.map_err, apiSignResult,
      P.Insts.CoreOpsFunctionFnOnceTupleArrayU86656Signature.call_once, sig.Signature.constructor]
  | Err e =>
    cases e <;> cases hc : k.cache <;>
      simp [core.result.Result.map, core.result.Result.map_err, apiSignResult, apiSignError,
        signing_key.SigningKey.sign_with.closure.Insts.CoreOpsFunctionFnOnceTupleSignErrorError.call_once,
        signing_key.SigningKey.layer2_error, hc]

/-- The layer-2 slice of a key with no cache: one node, the root of the verifying key. -/
def rootSlice (root : Array U8 16#usize) : hazmat.Layer2 :=
  Array.to_slice (Array.make 1#usize [root])

/-- `sign_parts` of a key with no cache is `hazmat::sign` with the one-node slice. The error
`Layer2Mismatch` becomes `KeyMismatch`, and `SelfCheck` stays `SelfCheck`. -/
theorem signing_key.SigningKey.sign_parts_eq_no_cache (k : signing_key.SigningKey)
    (hc : k.cache = none) (message : Slice (Slice U8)) (opt_rand : Array U8 32#usize) :
    signing_key.SigningKey.sign_parts k message opt_rand = (do
      let r ← hazmat.sign k.seed (rootSlice k.verifying_key.root) message opt_rand
      ok (apiSignResult false r)) := by
  unfold signing_key.SigningKey.sign_parts
  simp [hc, signing_key.SigningKey.sign_with_eq, lift, rootSlice]

/-- `sign_parts` of a key with a cache is `hazmat::sign` with the nodes of the cache. The error
`Layer2Mismatch` becomes `InvalidCache`, and `SelfCheck` stays `SelfCheck`. -/
theorem signing_key.SigningKey.sign_parts_eq_cache (k : signing_key.SigningKey)
    (c : cache.Layer2Cache) (hc : k.cache = some c) (message : Slice (Slice U8))
    (opt_rand : Array U8 32#usize) :
    signing_key.SigningKey.sign_parts k message opt_rand = (do
      let r ← hazmat.sign k.seed (alloc.vec.Vec.deref c.nodes) message opt_rand
      ok (apiSignResult true r)) := by
  unfold signing_key.SigningKey.sign_parts
  simp [hc, signing_key.SigningKey.sign_with_eq, cache.Layer2Cache.as_layer2]

/-! ## The model of `==` on byte arrays -/

theorem allM_zip_eq (f : U8 × U8 → Result Bool) (hf : ∀ x y, f (x, y) = ok (decide (x = y)))
    (l1 l2 : List U8) (h : l1.length = l2.length) :
    List.allM f (l1.zip l2) = ok (decide (l1 = l2)) := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons => simp at h
  | cons a l1 ih =>
    cases l2 with
    | nil => simp at h
    | cons b l2 =>
      have ih' := ih l2 (by simpa using h)
      simp only [List.zip_cons_cons, List.allM, hf]
      by_cases hab : a = b
      · simp [hab, ih']
      · simp [hab]
        rfl

/-- `==` on two byte arrays is the equality of the arrays. -/
theorem array_eq_spec {n : Usize} (a b : Array U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  unfold core.array.equality.PartialEqArray.eq
  have hl : a.length = b.length := by simp
  simp only [hl, ↓reduceIte]
  rw [allM_zip_eq _ _ _ _ (by simp)]
  · simp [Aeneas.Std.Array.eq_iff]
  · intro x y
    simp [liftFun2, core.cmp.impls.PartialEqU8.ne]
    exact ⟨UScalar.eq_of_val_eq, fun h => by rw [h]⟩

/-! ## The constructors and the accessors -/

/-- `from_parts` keeps the seed, takes the public seed from the last 32 bytes of the seed, and
has no cache. -/
theorem signing_key.SigningKey.from_parts.spec (seed : Array U8 64#usize)
    (root : Array U8 16#usize) :
    signing_key.SigningKey.from_parts seed root ⦃ k =>
      k.seed = seed ∧ k.verifying_key.root = root ∧
      k.verifying_key.public_seed.val = seed.val.drop 32 ∧ k.cache = none ⦄ := by
  unfold signing_key.SigningKey.from_parts
  simp only [zeroize.Zeroizing.new]
  step*
  have hl : s2.val.length = 32 := by
    rw [s2_post, s1_post]
    simp
  rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by simpa using hl), s2_post, s1_post]
  simp

/-- `Keypair::verifying_key` returns the verifying key of the key. -/
theorem signing_key.SigningKey.verifying_key_eq (k : signing_key.SigningKey) :
    signing_key.SigningKey.Insts.SignatureKeypairKeypairVerifyingKey.verifying_key k =
      ok k.verifying_key := rfl

/-- `to_keypair_seed` returns the seed of the key. -/
theorem signing_key.SigningKey.to_keypair_seed.spec (k : signing_key.SigningKey) :
    signing_key.SigningKey.to_keypair_seed k ⦃ s => s = k.seed ⦄ := by
  unfold signing_key.SigningKey.to_keypair_seed zeroize.Zeroizing.Insts.CoreCloneClone.clone
  step*

/-- `from_keypair_seed_and_verifying_key` returns the key with the seed `seed`, the verifying
key `vk` and no cache, when the public seed of `vk` is the last 32 bytes of the seed. In the
other case the result is `Err(KeyMismatch)`. -/
theorem signing_key.SigningKey.from_keypair_seed_and_verifying_key.spec
    (seed : Array U8 64#usize) (vk : verifying_key.VerifyingKey) :
    signing_key.SigningKey.from_keypair_seed_and_verifying_key seed vk ⦃ r =>
      (vk.public_seed.val = seed.val.drop 32 →
        r = .Ok { seed := seed, verifying_key := vk, cache := none }) ∧
      (vk.public_seed.val ≠ seed.val.drop 32 → r = .Err error.Error.KeyMismatch) ⦄ := by
  unfold signing_key.SigningKey.from_keypair_seed_and_verifying_key
  step with signing_key.SigningKey.from_parts.spec as ⟨k, hs, hroot, hps, hc⟩
  rw [array_eq_spec]
  simp only [Aeneas.Std.bind_ok, decide_eq_true_eq]
  split
  · rename_i heq
    simp only [WP.spec_ok]
    refine ⟨fun _ => ?_, fun hne => absurd (by rw [← heq, hps]) hne⟩
    congr 1
    cases k with
    | mk s v c =>
      cases v
      cases vk
      simp_all
  · rename_i hne
    simp only [WP.spec_ok]
    refine ⟨fun h => absurd (Aeneas.Std.Array.ext _ _ (by rw [hps, h])) hne, fun _ => trivial⟩

variable {p : Blincs.Prims}

/-- `from_keypair_seed` returns the key with the seed `seed`, no cache, and the verifying key of
`KeyGen_internal` of the specification.

- `hr`: the Rust hash functions compute the primitives `p`. -/
theorem signing_key.SigningKey.from_keypair_seed.spec (hr : HashRefines p)
    (seed : Array U8 64#usize) :
    signing_key.SigningKey.from_keypair_seed seed ⦃ k =>
      k.seed = seed ∧ k.cache = none ∧
      Blincs.keyGenInternal p (bytesOf seed) 14 =
        some (bytesOf k.verifying_key.public_seed ++ bytesOf k.verifying_key.root,
          nodesBytes [k.verifying_key.root]) ⦄ := by
  unfold signing_key.SigningKey.from_keypair_seed
  simp only [hazmat.HMin.MAX]
  step*
  have hv : Layer2Valid s (14#u8).val := ⟨by decide, by simp [Slice.length, s_post]⟩
  step with hazmat.build_layer2.spec hr seed 14#u8 s hv as ⟨s1, hl, hroot, hbytes⟩
  have hl1 : s1.val.length = 1 := by
    have : s1.length = s1.val.length := rfl
    rw [← this, hl]
    simp [Slice.length, s_post]
  have hsz : (bytesOf seed).size = 64 := by simp [bytesOf_eq]
  have hk : Blincs.keyGenInternal p (bytesOf seed) 14 =
      some ((bytesOf seed).extract 32 64 ++ bytesOf s1.val[0]!, nodesBytes s1.val) := by
    simp only [Blincs.keyGenInternal, hsz, ne_eq, not_true_eq_false, ↓reduceIte, hroot, hbytes]
  step*
  have hs1 : s1.val = [a1] := by
    have hv1 : (to_slice_mut_back s1).val = s1.val := by
      rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by simpa using hl1)]
    obtain ⟨x, hx⟩ : ∃ x, s1.val = [x] := by
      match hs : s1.val, hl1 with
      | [x], _ => exact ⟨x, rfl⟩
    have hv2 : (to_slice_mut_back s1).val = [x] := hv1.trans hx
    rw [a1_post, hx]
    simp [hv2]
  step with signing_key.SigningKey.from_parts.spec as ⟨k, hs, hroot', hps, hc⟩
  refine ⟨hs, hc, ?_⟩
  have hpsb : bytesOf k.verifying_key.public_seed = (bytesOf seed).extract 32 64 := by
    rw [bytesOf_eq, hps, bytesOf_eq, bytesOfList_extract]
    congr 1
    simp
  rw [hk, hpsb, hroot', hs1]
  simp

/-! ## `sign_parts` against `Sign_internal` of the specification -/

/-- `hazmat::sign` with the error mapping of `sign_parts` is `Sign_internal` of the
specification. The hypotheses are the hypotheses of `hazmat.sign.spec`. -/
theorem apiSign.spec (hr : HashRefines p) (seed : Array U8 64#usize)
    (layer2 : hazmat.Layer2) (message : Slice (Slice U8)) (opt_rand : Array U8 32#usize)
    (hmin : Nat) (hv : Layer2Valid layer2 hmin)
    (hM : (Blincs.concat (message.val.map bytesOfSlice)).size < 2 ^ 64) (b : Bool) :
    (do
      let r ← hazmat.sign seed layer2 message opt_rand
      ok (apiSignResult b r)) ⦃ res =>
      (∀ a, res = core.result.Result.Ok a ↔
        Blincs.signInternal p (bytesOf seed)
          ((bytesOf seed).extract 32 64 ++ bytesOf layer2.val[0]!) (bytesOf opt_rand)
          (Blincs.concat (message.val.map bytesOfSlice)) (some (nodesBytes layer2.val)) =
            some (bytesOf a)) ∧
      ((∃ e, res = core.result.Result.Err e) ↔
        Blincs.signInternal p (bytesOf seed)
          ((bytesOf seed).extract 32 64 ++ bytesOf layer2.val[0]!) (bytesOf opt_rand)
          (Blincs.concat (message.val.map bytesOfSlice)) (some (nodesBytes layer2.val)) =
            none) ⦄ := by
  obtain ⟨x, hx, h1, h2⟩ := ok_of_spec (hazmat.sign.spec hr seed layer2 message opt_rand hmin hv hM)
  rw [hx]
  simp only [Aeneas.Std.bind_ok, WP.spec_ok]
  cases x with
  | Ok s =>
    refine ⟨fun a => ?_, ?_⟩
    · simpa [apiSignResult] using h1 a
    · rw [← h2]
      simp [apiSignResult]
  | Err e =>
    refine ⟨fun a => ?_, ?_⟩
    · simpa [apiSignResult] using h1 a
    · rw [← h2]
      simp [apiSignResult]

/-- The one-node slice of a key with no cache is valid for `h_min = 14`. -/
theorem rootSlice_valid (root : Array U8 16#usize) : Layer2Valid (rootSlice root) 14 :=
  ⟨by decide, by simp [rootSlice, Slice.length]⟩

/-- `sign_parts` of a key with no cache is `Sign_internal` of the specification, for the
verifying key of the key and the cache of one node.

- `hr`: the Rust hash functions compute the primitives `p`.
- `hc`: the key has no cache.
- `hM`: the message is shorter than `2^64` bytes. -/
theorem signing_key.SigningKey.sign_parts.spec_no_cache (hr : HashRefines p)
    (k : signing_key.SigningKey) (hc : k.cache = none) (message : Slice (Slice U8))
    (opt_rand : Array U8 32#usize)
    (hM : (Blincs.concat (message.val.map bytesOfSlice)).size < 2 ^ 64) :
    signing_key.SigningKey.sign_parts k message opt_rand ⦃ res =>
      (∀ a, res = core.result.Result.Ok a ↔
        Blincs.signInternal p (bytesOf k.seed)
          ((bytesOf k.seed).extract 32 64 ++ bytesOf k.verifying_key.root) (bytesOf opt_rand)
          (Blincs.concat (message.val.map bytesOfSlice))
          (some (nodesBytes [k.verifying_key.root])) = some (bytesOf a)) ∧
      ((∃ e, res = core.result.Result.Err e) ↔
        Blincs.signInternal p (bytesOf k.seed)
          ((bytesOf k.seed).extract 32 64 ++ bytesOf k.verifying_key.root) (bytesOf opt_rand)
          (Blincs.concat (message.val.map bytesOfSlice))
          (some (nodesBytes [k.verifying_key.root])) = none) ⦄ := by
  rw [signing_key.SigningKey.sign_parts_eq_no_cache k hc]
  have h := apiSign.spec hr k.seed (rootSlice k.verifying_key.root) message opt_rand 14
    (rootSlice_valid _) hM false
  simpa [rootSlice] using h

/-- `sign_parts` of a key with a cache is `Sign_internal` of the specification, for the
verifying key `P ∥ cache root` and the nodes of the cache.

- `hr`: the Rust hash functions compute the primitives `p`.
- `hc`: the key has the cache `c`.
- `hv`: the cache holds the nodes of the heights `hmin ..= 14`. Each constructor of
  `Layer2Cache` gives this.
- `hM`: the message is shorter than `2^64` bytes. -/
theorem signing_key.SigningKey.sign_parts.spec_cache (hr : HashRefines p)
    (k : signing_key.SigningKey) (c : cache.Layer2Cache) (hc : k.cache = some c)
    (hmin : Nat) (hv : Layer2Valid (alloc.vec.Vec.deref c.nodes) hmin)
    (message : Slice (Slice U8)) (opt_rand : Array U8 32#usize)
    (hM : (Blincs.concat (message.val.map bytesOfSlice)).size < 2 ^ 64) :
    signing_key.SigningKey.sign_parts k message opt_rand ⦃ res =>
      (∀ a, res = core.result.Result.Ok a ↔
        Blincs.signInternal p (bytesOf k.seed)
          ((bytesOf k.seed).extract 32 64 ++ bytesOf c.nodes.val[0]!) (bytesOf opt_rand)
          (Blincs.concat (message.val.map bytesOfSlice))
          (some (nodesBytes c.nodes.val)) = some (bytesOf a)) ∧
      ((∃ e, res = core.result.Result.Err e) ↔
        Blincs.signInternal p (bytesOf k.seed)
          ((bytesOf k.seed).extract 32 64 ++ bytesOf c.nodes.val[0]!) (bytesOf opt_rand)
          (Blincs.concat (message.val.map bytesOfSlice))
          (some (nodesBytes c.nodes.val)) = none) ⦄ := by
  rw [signing_key.SigningKey.sign_parts_eq_cache k c hc]
  have h := apiSign.spec hr k.seed (alloc.vec.Vec.deref c.nodes) message opt_rand hmin hv hM true
  simpa [alloc.vec.Vec.deref] using h

end blincs_ref
