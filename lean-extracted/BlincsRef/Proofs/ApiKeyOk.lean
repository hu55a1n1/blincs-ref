import BlincsRef.Proofs.ApiRng

/-! # A `SigningKey` signs for its own verifying key

`KeyOk k` says that the parts of the key `k` agree: the public seed of the verifying key is the
second half of the seed, and a cache is valid and has the root of the verifying key. Each public
constructor gives a key with `KeyOk`. For a key with `KeyOk`, each signature that `sign_parts`
returns is accepted by `Verify` of the specification for the verifying key of the key, and by
`multipart_verify`. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

variable {p : Blincs.Prims}

/-! ## `Sign_internal` releases only signatures that `Verify` accepts -/

/-- A signature of `Blincs.signInternal` is accepted by `Blincs.verify`, for the same public key
and message. `signInternal` runs `verifyCore` on the signature before it returns.

- `hR`: the salt has 32 bytes.
- `hs`: the signature has 6,656 bytes. -/
theorem signInternal_verify (seed PK optRand M sig : ByteArray) (cache : Option ByteArray)
    (h : Blincs.signInternal p seed PK optRand M cache = some sig)
    (hR : (Blincs.salt p (seed.extract 0 32) (seed.extract 32 64) optRand M).size = 32)
    (hs : sig.size = 6656) : Blincs.verify p PK M sig = true := by
  unfold Blincs.signInternal at h
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, hg1, _, hg2, h⟩ := h
  have hg1' : PK.size = 48 := by
    by_contra hne
    simp [guard, hne] at hg1
  have hP : PK.extract 0 32 = seed.extract 32 64 := by
    by_contra hne
    simp [guard, hne] at hg2
  clear hg1 hg2
  generalize Blincs.salt p (seed.extract 0 32) (seed.extract 32 64) optRand M = R at h hR
  generalize Blincs.signLower p _ _ _ _ = low at h
  have fin : ∀ (l2 : ByteArray) (u : Unit),
      (if Blincs.verifyCore p PK (Blincs.hMsg p (seed.extract 32 64) R M) (R ++ low.1 ++ l2) = true
        then pure () else failure : Option Unit) = some u →
      some (R ++ low.1 ++ l2) = some sig → Blincs.verify p PK M sig = true := by
    intro l2 u hv he
    cases he
    have hv' : Blincs.verifyCore p PK (Blincs.hMsg p (seed.extract 32 64) R M)
        (R ++ low.1 ++ l2) = true := by
      by_contra hne
      simp [hne] at hv
    have hx : (R ++ low.1 ++ l2).extract 0 32 = R := by
      rw [ByteArray.append_assoc]
      exact ByteArray.extract_append_eq_left hR.symm
    simp only [Blincs.verify, hg1', hs, hx, hP]
    simpa using hv'
  cases cache <;> simp only [Option.bind_eq_some_iff, opt_bind_some, guard] at h
  · obtain ⟨l2, -, u, hv, he⟩ := h
    exact fin l2 u hv he
  · obtain ⟨c, -, -, -, l2, -, u, hv, he⟩ := h
    exact fin l2 u hv he

/-- For `HashRefines p`, the salt of the specification has 32 bytes: it is the output of the Rust
function `hash::msg`. -/
theorem salt_size (hr : HashRefines p) (seed : Array U8 64#usize) (opt_rand : Array U8 32#usize)
    (message : Slice (Slice U8))
    (hM : (Blincs.concat (message.val.map bytesOfSlice)).size < 2 ^ 64) :
    (Blincs.salt p ((bytesOf seed).extract 0 32) ((bytesOf seed).extract 32 64)
      (bytesOf opt_rand) (Blincs.concat (message.val.map bytesOfSlice))).size = 32 := by
  obtain ⟨⟨sk, pk⟩, -, hsp⟩ := ok_of_spec (hazmat.split_seed.spec seed)
  simp only [WP.uncurry'_pair] at hsp
  obtain ⟨hsk, hpk⟩ := hsp
  obtain ⟨t, -, ht, ht'⟩ := ok_of_spec tweak.SK_PRF.spec
  obtain ⟨o1, -, h1⟩ := ok_of_spec (hash.prf.spec hr sk pk.to_slice t (by scalar_tac) ht')
  obtain ⟨t1, -, ht1, ht1'⟩ := ok_of_spec tweak.KDF_SALT.spec
  obtain ⟨o2, -, h2⟩ := ok_of_spec (hash.prf.spec hr o1 opt_rand.to_slice t1 (by scalar_tac) ht1')
  obtain ⟨o3, -, h3⟩ := ok_of_spec (hash.msg.spec hr o2 message hM)
  have e : bytesOf o3 = Blincs.salt p ((bytesOf seed).extract 0 32)
      ((bytesOf seed).extract 32 64) (bytesOf opt_rand)
      (Blincs.concat (message.val.map bytesOfSlice)) := by
    rw [h3, h2, h1, ht, ht1, bytesOfSlice_to_slice, bytesOfSlice_to_slice, hsk, hpk]
    rfl
  rw [← e]
  simp [bytesOf_eq]

/-! ## The predicate `KeyOk` -/

/-- The parts of the signing key `k` agree.

- The public seed of the verifying key is the second half of the seed.
- A cache is valid, and its root node is the root of the verifying key. -/
def KeyOk (k : signing_key.SigningKey) : Prop :=
  k.verifying_key.public_seed.val = k.seed.val.drop 32 ∧
  ∀ c, k.cache = some c →
    (∃ hmin, CacheValid c hmin) ∧ c.nodes.val[0]! = k.verifying_key.root

/-- The bytes of the public seed of a key with `KeyOk` are the bytes 32 to 63 of the seed. -/
theorem KeyOk.ps_bytes {k : signing_key.SigningKey} (hk : KeyOk k) :
    bytesOf k.verifying_key.public_seed = (bytesOf k.seed).extract 32 64 := by
  rw [bytesOf_eq, hk.1, bytesOf_eq, bytesOfList_extract]
  congr 1
  simp

/-- A verifying key `P ∥ root` of `KeyGen_internal` has the second half of the seed as `P`. -/
theorem ps_of_keygen (seed : Array U8 64#usize) (ps : Array U8 32#usize)
    (root : Array U8 16#usize) (hmin : Nat) (c : ByteArray)
    (h : Blincs.keyGenInternal p (bytesOf seed) hmin = some (bytesOf ps ++ bytesOf root, c)) :
    ps.val = seed.val.drop 32 := by
  have hsz : (bytesOf seed).size = 64 := by simp [bytesOf_eq]
  simp only [Blincs.keyGenInternal, hsz, ne_eq, not_true_eq_false, ↓reduceIte, Option.some.injEq,
    Prod.mk.injEq] at h
  have h1 := ByteArray.append_inj_left h.1 (by simp [bytesOf_eq, bytesOfList_extract])
  rw [bytesOf_eq, bytesOf_eq, bytesOfList_extract] at h1
  rw [← bytesOfList_inj h1]
  simp

/-! ## Each constructor gives a key with `KeyOk` -/

/-- `from_keypair_seed` gives a key with `KeyOk`. -/
theorem signing_key.SigningKey.from_keypair_seed.keyOk (hr : HashRefines p)
    (seed : Array U8 64#usize) :
    signing_key.SigningKey.from_keypair_seed seed ⦃ k => KeyOk k ⦄ := by
  apply WP.spec_mono (signing_key.SigningKey.from_keypair_seed.spec hr seed)
  rintro k ⟨hs, hc, hk⟩
  exact ⟨by rw [hs]; exact ps_of_keygen _ _ _ _ _ hk, fun c h => by rw [hc] at h; cases h⟩

/-- `from_keypair_seed_with_cache` gives a key with `KeyOk`, for `h_min ≤ 14`. -/
theorem signing_key.SigningKey.from_keypair_seed_with_cache.keyOk (hr : HashRefines p)
    (seed : Array U8 64#usize) (h_min : hazmat.HMin) (h : h_min.val ≤ 14) :
    signing_key.SigningKey.from_keypair_seed_with_cache seed h_min ⦃ k => KeyOk k ⦄ := by
  apply WP.spec_mono (signing_key.SigningKey.from_keypair_seed_with_cache.spec hr seed h_min h)
  rintro k ⟨hs, c, hc, hv, hroot, hk⟩
  refine ⟨by rw [hs]; exact ps_of_keygen _ _ _ _ _ hk, fun c' h' => ?_⟩
  rw [hc] at h'
  obtain rfl := Option.some.inj h'
  exact ⟨⟨_, hv⟩, hroot⟩

/-- Each key that `from_keypair_seed_and_verifying_key` returns has `KeyOk`. -/
theorem signing_key.SigningKey.from_keypair_seed_and_verifying_key.keyOk
    (seed : Array U8 64#usize) (vk : verifying_key.VerifyingKey) :
    signing_key.SigningKey.from_keypair_seed_and_verifying_key seed vk ⦃ r =>
      ∀ k, r = core.result.Result.Ok k → KeyOk k ⦄ := by
  apply WP.spec_mono (signing_key.SigningKey.from_keypair_seed_and_verifying_key.spec seed vk)
  rintro r ⟨h1, h2⟩ k hr'
  by_cases h : vk.public_seed.val = seed.val.drop 32
  · rw [h1 h] at hr'
    cases hr'
    exact ⟨h, fun c hc => by cases hc⟩
  · rw [h2 h] at hr'
    cases hr'

/-- Each key that `with_layer2_cache` returns has `KeyOk`, for a key with `KeyOk` and a valid
cache. -/
theorem signing_key.SigningKey.with_layer2_cache.keyOk (k : signing_key.SigningKey)
    (hk : KeyOk k) (c : cache.Layer2Cache) (hmin : Nat) (hv : CacheValid c hmin) :
    signing_key.SigningKey.with_layer2_cache k c ⦃ r =>
      ∀ k', r = core.result.Result.Ok k' → KeyOk k' ⦄ := by
  apply WP.spec_mono (signing_key.SigningKey.with_layer2_cache.spec k c hmin hv)
  rintro r ⟨h1, h2⟩ k' hr'
  by_cases h : c.nodes.val[0]! = k.verifying_key.root
  · rw [h1 h] at hr'
    cases hr'
    refine ⟨hk.1, fun c' hc => ?_⟩
    obtain rfl := Option.some.inj hc
    exact ⟨⟨hmin, hv⟩, h⟩
  · rw [h2 h] at hr'
    cases hr'

/-- Each key that `try_generate_from_rng` returns has `KeyOk`. The hypotheses about the generator
are those of `try_generate_from_rng_eq`. -/
theorem signing_key.SigningKey.try_generate_from_rng.keyOk (hr : HashRefines p) {R E : Type}
    (inst : rand_core.TryCryptoRng R E) (rng : R)
    (s0 : Slice U8) (hs0 : s0.val = List.replicate 64 0#u8)
    (r : core.result.Result Unit E) (rng1 : R) (s1 : Slice U8)
    (hfill : inst.TryRngInst.try_fill_bytes rng s0 = ok (r, rng1, s1))
    (o : Array U8 64#usize) (hs1 : s1.val = o.val) :
    signing_key.SigningKey.try_generate_from_rng inst rng ⦃ res =>
      ∀ k, res.1 = core.result.Result.Ok k → KeyOk k ⦄ := by
  rw [signing_key.SigningKey.try_generate_from_rng_eq inst rng s0 hs0 r rng1 s1 hfill o hs1]
  cases r with
  | Ok u =>
    obtain ⟨k, hk, hok⟩ := ok_of_spec (signing_key.SigningKey.from_keypair_seed.keyOk hr o)
    simp only [hk, Aeneas.Std.bind_ok, WP.spec_ok]
    intro k' h
    cases h
    exact hok
  | Err e =>
    simp only [WP.spec_ok]
    intro k h
    cases h

/-! ## A key with `KeyOk` signs for its own verifying key -/

/-- Each signature that `sign_parts` returns for a key with `KeyOk` is accepted by `Verify` of the
specification, for the encoding `P ∥ root` of the verifying key of the key and the same message.

- `hr`: the Rust hash functions compute the primitives `p`.
- `hk`: the parts of the key agree. Each constructor gives this.
- `hM`: the message is shorter than `2^64` bytes. -/
theorem signing_key.SigningKey.sign_parts.verify_ok (hr : HashRefines p)
    (k : signing_key.SigningKey) (hk : KeyOk k) (message : Slice (Slice U8))
    (opt_rand : Array U8 32#usize)
    (hM : (Blincs.concat (message.val.map bytesOfSlice)).size < 2 ^ 64) :
    signing_key.SigningKey.sign_parts k message opt_rand ⦃ res =>
      ∀ sig, res = core.result.Result.Ok sig →
        Blincs.verify p (bytesOf k.verifying_key.public_seed ++ bytesOf k.verifying_key.root)
          (Blincs.concat (message.val.map bytesOfSlice)) (bytesOf sig) = true ⦄ := by
  have hps := hk.ps_bytes
  have hR := salt_size hr k.seed opt_rand message hM
  cases hc : k.cache with
  | none =>
    apply WP.spec_mono
      (signing_key.SigningKey.sign_parts.spec_no_cache hr k hc message opt_rand hM)
    rintro res ⟨h1, -⟩ sig rfl
    rw [hps]
    exact signInternal_verify _ _ _ _ _ _ ((h1 sig).mp rfl) hR (by simp [bytesOf_eq])
  | some c =>
    obtain ⟨⟨hmin, hv⟩, hroot⟩ := hk.2 c hc
    apply WP.spec_mono
      (signing_key.SigningKey.sign_parts.spec_cache hr k c hc hmin hv message opt_rand hM)
    rintro res ⟨h1, -⟩ sig rfl
    rw [hps, ← hroot]
    exact signInternal_verify _ _ _ _ _ _ ((h1 sig).mp rfl) hR (by simp [bytesOf_eq])

/-- Each signature that `sign_parts` returns for a key with `KeyOk` is accepted by
`multipart_verify` of the verifying key of the key, for the same message. The hypotheses are
those of `sign_parts.verify_ok`. -/
theorem signing_key.SigningKey.sign_parts.multipart_verify_ok (hr : HashRefines p)
    (k : signing_key.SigningKey) (hk : KeyOk k) (message : Slice (Slice U8))
    (opt_rand : Array U8 32#usize)
    (hM : (Blincs.concat (message.val.map bytesOfSlice)).size < 2 ^ 64) :
    signing_key.SigningKey.sign_parts k message opt_rand ⦃ res =>
      ∀ sig, res = core.result.Result.Ok sig →
        verifying_key.VerifyingKey.Insts.SignatureVerifierMultipartVerifierSignature.multipart_verify
          k.verifying_key message sig = ok (core.result.Result.Ok ()) ⦄ := by
  apply WP.spec_mono (signing_key.SigningKey.sign_parts.verify_ok hr k hk message opt_rand hM)
  intro res h sig hres
  have hkb : KeyBytes k.verifying_key (Array.make 48#usize
      (k.verifying_key.public_seed.val ++ k.verifying_key.root.val) (by simp)) := by
    simp [KeyBytes]
  obtain ⟨r, hr1, hr2⟩ := ok_of_spec
    (verifying_key.VerifyingKey.multipart_verify.spec hr k.verifying_key _ hkb message sig hM)
  rw [hr1, hr2.mpr (by simpa [bytesOf_eq, bytesOfList_append] using h sig hres)]

end blincs_ref
