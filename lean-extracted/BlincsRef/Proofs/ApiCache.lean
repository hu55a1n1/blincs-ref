import BlincsRef.Proofs.ApiSigningKey

/-! # The type `Layer2Cache` and the keys with a cache

The Rust items are in `src/cache.rs` and `src/signing_key.rs`.

`CacheValid c hmin` says that the cache `c` holds the `2^(15 - hmin) - 1` nodes of the heights
`hmin ..= 14`. `Layer2Cache::new` and `Layer2Cache::from_bytes` give only valid caches. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

/-- The cache `c` holds the nodes of the heights `hmin ..= 14`. -/
def CacheValid (c : cache.Layer2Cache) (hmin : Nat) : Prop :=
  Layer2Valid (alloc.vec.Vec.deref c.nodes) hmin

/-- The model of `clone` on a byte array returns the array. -/
theorem clone_node {n : Usize} (a : Array U8 n) :
    (core.clone.CloneArray n core.clone.CloneU8).clone a = ok a := by
  apply eq_ok_of_spec
  exact WP.spec_mono (core.array.CloneArray.clone_spec core.clone.CloneU8 a (fun _ _ => rfl))
    (fun _ h => h.symm)

/-- `chunksExact` keeps all items: the arrays and then the remainder give the list. The
remainder has `length % N` items, and there are `length / N` arrays. -/
theorem chunksExact_props {T : Type} (N : Usize) (hN : 0 < N.val) (l : List T) :
    (core.slice.chunksExact N l).1.flatMap (·.val) ++ (core.slice.chunksExact N l).2 = l ∧
    (core.slice.chunksExact N l).2.length = l.length % N.val ∧
    (core.slice.chunksExact N l).1.length = l.length / N.val := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    unfold core.slice.chunksExact
    split
    · rename_i hc
      obtain ⟨i1, i2, i3⟩ := ih (l.drop N.val).length (by simp; omega) (l.drop N.val) rfl
      simp only [List.flatMap_cons, Array.make_val, List.append_assoc, i1, List.take_append_drop,
        i2, List.length_cons, i3, List.length_drop, true_and]
      constructor
      · rw [← hn]
        exact (Nat.mod_eq_sub_mod hc.2).symm
      · rw [← hn, Nat.div_eq l.length N.val]
        simp [hc]
    · rename_i hc
      have hlt : l.length < N.val := by omega
      subst hn
      simp [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]

/-- `as_chunks::<16>` keeps all bytes: the nodes and then the remainder give the slice. -/
theorem as_chunks16_spec (s : Slice U8) :
    core.slice.Slice.as_chunks 16#usize s ⦃ c rest =>
      c.val.flatMap (·.val) ++ rest.val = s.val ∧ rest.length = s.length % 16 ∧
      c.length = s.length / 16 ⦄ := by
  unfold core.slice.Slice.as_chunks
  simp only [show ¬ (16#usize).val = 0 by decide, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
  simpa [Slice.length] using chunksExact_props 16#usize (by decide) s.val

/-- `layer2` returns the nodes of the cache. -/
theorem cache.Layer2Cache.layer2_eq (c : cache.Layer2Cache) :
    cache.Layer2Cache.layer2 c = ok (alloc.vec.Vec.deref c.nodes) := rfl

/-- `as_layer2` returns the nodes of the cache. -/
theorem cache.Layer2Cache.as_layer2_eq (c : cache.Layer2Cache) :
    cache.Layer2Cache.as_layer2 c = ok (alloc.vec.Vec.deref c.nodes) := by
  simp [cache.Layer2Cache.as_layer2, cache.Layer2Cache.layer2_eq]

/-- `Layer2Cache::new` returns a valid cache of zero nodes, for `h_min ≤ 14`. -/
theorem cache.Layer2Cache.new.spec (h_min : hazmat.HMin) (h : h_min.val ≤ 14) :
    cache.Layer2Cache.new h_min ⦃ c =>
      CacheValid c h_min.val ∧
      c.nodes.val = List.replicate (2 ^ (15 - h_min.val) - 1) (Array.repeat 16#usize 0#u8) ⦄ := by
  unfold cache.Layer2Cache.new
  step with hazmat.HMin.node_count.spec h_min h as ⟨i, hi⟩
  step*
  · exact clone_node _
  have hpos := Nat.two_pow_pos (15 - h_min.val)
  refine ⟨⟨h, ?_⟩, by rw [v_post, hi]⟩
  have : (alloc.vec.Vec.deref v).length = v.length := by simp [alloc.vec.Vec.deref, Slice.length]
  simp only [this, v_post1, hi]
  omega

/-- `Layer2Cache::h_min` returns `hmin` for a valid cache. -/
theorem cache.Layer2Cache.h_min.spec (c : cache.Layer2Cache) (hmin : Nat)
    (hv : CacheValid c hmin) :
    cache.Layer2Cache.h_min c ⦃ r => r.val = hmin ⦄ := by
  unfold cache.Layer2Cache.h_min
  simp only [cache.Layer2Cache.layer2_eq, Aeneas.Std.bind_ok]
  step with hazmat.Layer2.h_min.spec _ hmin hv as ⟨h, hh⟩
  simp [U8.Insts.CoreConvertFromHMin.from, hh]

/-- `Layer2Cache::node` returns the node `(height, index)` of the compact layout. -/
theorem cache.Layer2Cache.node.spec (c : cache.Layer2Cache) (hmin : Nat) (height index : U32)
    (hv : CacheValid c hmin) (h1 : hmin ≤ height.val) (h2 : height.val ≤ 14)
    (hi : index.val < 2 ^ (14 - height.val)) :
    cache.Layer2Cache.node c height index
      ⦃ r => r = c.nodes.val[Blincs.topHeapSlot height.val index.val - 1]! ⦄ := by
  unfold cache.Layer2Cache.node
  simp only [cache.Layer2Cache.layer2_eq, Aeneas.Std.bind_ok]
  step with hazmat.Layer2.node.spec _ hmin height index hv h1 h2 hi as ⟨r, hr⟩
  simpa [alloc.vec.Vec.deref] using hr

/-- `Layer2Cache::as_bytes` returns the concatenation of the nodes of a valid cache. -/
theorem cache.Layer2Cache.as_bytes.spec (c : cache.Layer2Cache) (hmin : Nat)
    (hv : CacheValid c hmin) :
    cache.Layer2Cache.as_bytes c ⦃ s => bytesOfSlice s = nodesBytes c.nodes.val ⦄ := by
  unfold cache.Layer2Cache.as_bytes
  have hle : 2 ^ (15 - hmin) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
  have hl := hv.2
  step with as_flattened_spec as ⟨s, hs⟩
  rw [bytesOfSlice_eq, hs, nodesBytes]
  simp [alloc.vec.Vec.deref]

/-- `Layer2Cache::from_bytes` returns a valid cache with the bytes `bytes` when the slice has
`16 * (2^(15 - hmin) - 1)` bytes for one `hmin ≤ 14`. For each other length the result is
`Err(InvalidCache)`. -/
theorem cache.Layer2Cache.from_bytes.spec (bytes : Slice U8) :
    cache.Layer2Cache.from_bytes bytes ⦃ r =>
      (∀ hmin, hmin ≤ 14 → bytes.length = 16 * (2 ^ (15 - hmin) - 1) →
        ∃ c, r = .Ok c ∧ CacheValid c hmin ∧ nodesBytes c.nodes.val = bytesOfSlice bytes) ∧
      ((¬ ∃ hmin, hmin ≤ 14 ∧ bytes.length = 16 * (2 ^ (15 - hmin) - 1)) →
        r = .Err error.Error.InvalidCache) ⦄ := by
  unfold cache.Layer2Cache.from_bytes
  step with as_chunks16_spec as ⟨nodes, rest, h1, h2, h3⟩
  have hb : bytes.length ≤ Usize.max := bytes.property
  step as ⟨b, hb'⟩
  have hvalid : ∀ hmin, hmin ≤ 14 → bytes.length = 16 * (2 ^ (15 - hmin) - 1) →
      rest.length = 0 ∧ Layer2Valid nodes hmin := by
    intro hmin hh hlen
    have hpos := Nat.two_pow_pos (15 - hmin)
    refine ⟨by rw [h2, hlen]; exact Nat.mul_mod_right _ _, hh, ?_⟩
    rw [h3, hlen, Nat.mul_div_cancel_left _ (by decide)]
    omega
  have hinv : rest.length = 0 → ∀ hmin, Layer2Valid nodes hmin →
      hmin ≤ 14 ∧ bytes.length = 16 * (2 ^ (15 - hmin) - 1) := by
    intro hr hmin hv
    obtain ⟨hh, hl⟩ := hv
    have := Nat.div_add_mod bytes.length 16
    refine ⟨hh, ?_⟩
    rw [h3] at hl
    omega
  split
  · rename_i hbt
    have hr0 : rest.length = 0 := by rwa [hb'] at hbt
    step with hazmat.Layer2.new.spec nodes (by scalar_tac) as ⟨o, ho1, ho2⟩
    by_cases hex : ∃ hmin, Layer2Valid nodes hmin
    · have ho := ho1 hex.choose hex.choose_spec
      subst ho
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        Aeneas.Std.bind_ok]
      step with alloc.slice.Slice.to_vec_spec _ nodes (fun x _ => clone_node x) as ⟨v, hv⟩
      have hvv : v.val = nodes.val := by rw [hv]; rfl
      constructor
      · intro hmin hh hlen
        refine ⟨_, rfl, ?_, ?_⟩
        · have h := (hvalid hmin hh hlen).2
          have hd : alloc.vec.Vec.deref v = nodes := by
            apply Slice.ext
            simp [alloc.vec.Vec.deref, hvv]
          unfold CacheValid
          rw [hd]
          exact h
        · have hrest : rest.val = [] := List.eq_nil_of_length_eq_zero hr0
          rw [nodesBytes, bytesOfSlice_eq, hvv, ← h1, hrest, List.append_nil]
      · intro hne
        obtain ⟨hmin, hv'⟩ := hex
        exact absurd ⟨hmin, hinv hr0 hmin hv'⟩ hne
    · have ho := ho2 hex
      subst ho
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        Aeneas.Std.bind_ok]
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      intro hmin hh hlen
      exact hex ⟨hmin, (hvalid hmin hh hlen).2⟩
  · rename_i hbf
    simp only [WP.spec_ok]
    refine ⟨fun hmin hh hlen => ?_, fun _ => trivial⟩
    have := (hvalid hmin hh hlen).1
    rw [← hb'] at this
    exact absurd this hbf

/-! ## The keys with a cache -/

/-- The nodes of a `Vec` as a slice. -/
theorem vec_deref_eq {T : Type} (v : alloc.vec.Vec T) : alloc.vec.Vec.deref v = v.slice := by
  apply Slice.ext
  simp [alloc.vec.Vec.deref]
  rfl

/-- `layer2_cache` returns the cache of the key. -/
theorem signing_key.SigningKey.layer2_cache_eq (k : signing_key.SigningKey) :
    signing_key.SigningKey.layer2_cache k = ok k.cache := rfl

/-- `with_layer2_cache` attaches a valid cache when the root of the cache is the root of the
verifying key (rule C1). In the other case the result is `Err(InvalidCache)`. -/
theorem signing_key.SigningKey.with_layer2_cache.spec (k : signing_key.SigningKey)
    (c : cache.Layer2Cache) (hmin : Nat) (hv : CacheValid c hmin) :
    signing_key.SigningKey.with_layer2_cache k c ⦃ r =>
      (c.nodes.val[0]! = k.verifying_key.root → r = .Ok { k with cache := some c }) ∧
      (c.nodes.val[0]! ≠ k.verifying_key.root → r = .Err error.Error.InvalidCache) ⦄ := by
  unfold signing_key.SigningKey.with_layer2_cache
  simp only [params.TOP_HEIGHT_eq, Aeneas.Std.bind_ok]
  step with cache.Layer2Cache.node.spec c hmin 14#u32 0#u32 hv (by have := hv.1; scalar_tac)
    (by scalar_tac) (by simp) as ⟨a, ha⟩
  have ha0 : a = c.nodes.val[0]! := by
    rw [ha]
    simp [Blincs.topHeapSlot]
  simp only [core.array.equality.PartialEqArray.ne, array_eq_spec, Aeneas.Std.bind_ok]
  by_cases h : a = k.verifying_key.root
  · simp [h, ← ha0]
  · simp [h, ← ha0]

variable {p : Blincs.Prims}

/-- `from_keypair_seed_with_cache` returns the key with the seed `seed`, a valid cache for
`h_min`, and the verifying key and the cache bytes of `KeyGen_internal` of the specification.

- `hr`: the Rust hash functions compute the primitives `p`.
- `h`: `h_min ≤ 14`. The type `HMin` of the Rust crate has this invariant. -/
theorem signing_key.SigningKey.from_keypair_seed_with_cache.spec (hr : HashRefines p)
    (seed : Array U8 64#usize) (h_min : hazmat.HMin) (h : h_min.val ≤ 14) :
    signing_key.SigningKey.from_keypair_seed_with_cache seed h_min ⦃ k =>
      k.seed = seed ∧ ∃ c, k.cache = some c ∧ CacheValid c h_min.val ∧
      c.nodes.val[0]! = k.verifying_key.root ∧
      Blincs.keyGenInternal p (bytesOf seed) h_min.val =
        some (bytesOf k.verifying_key.public_seed ++ bytesOf k.verifying_key.root,
          nodesBytes c.nodes.val) ⦄ := by
  unfold signing_key.SigningKey.from_keypair_seed_with_cache
  step with cache.Layer2Cache.new.spec h_min h as ⟨c0, hc0, hc0'⟩
  have hv0 : Layer2Valid c0.nodes.slice h_min.val := by
    rw [← vec_deref_eq]
    exact hc0
  simp only [lift, alloc.vec.Vec.deref_mut, Aeneas.Std.bind_ok, params.TOP_HEIGHT_eq]
  step with hazmat.build_layer2.spec hr seed h_min _ hv0 as ⟨s1, hl, hroot, hbytes⟩
  have hv1 : CacheValid { nodes := { slice := s1 } } h_min.val := by
    unfold CacheValid
    rw [vec_deref_eq]
    exact ⟨hv0.1, by rw [hl]; exact hv0.2⟩
  step with cache.Layer2Cache.node.spec _ h_min.val 14#u32 0#u32 hv1 (by scalar_tac)
    (by scalar_tac) (by simp) as ⟨a, ha⟩
  have ha0 : a = s1.val[0]! := by
    rw [ha]
    simp [Blincs.topHeapSlot]
    rfl
  step with signing_key.SigningKey.from_parts.spec as ⟨k, hs, hroot', hps, hc⟩
  have hsz : (bytesOf seed).size = 64 := by simp [bytesOf_eq]
  have hk : Blincs.keyGenInternal p (bytesOf seed) h_min.val =
      some ((bytesOf seed).extract 32 64 ++ bytesOf s1.val[0]!, nodesBytes s1.val) := by
    simp only [Blincs.keyGenInternal, hsz, ne_eq, not_true_eq_false, ↓reduceIte, hroot, hbytes]
  have hpsb : bytesOf k.verifying_key.public_seed = (bytesOf seed).extract 32 64 := by
    rw [bytesOf_eq, hps, bytesOf_eq, bytesOfList_extract]
    congr 1
    simp
  refine ⟨hs, _, rfl, hv1, ?_, ?_⟩
  · rw [hroot', ha0]
    rfl
  · rw [hk, hpsb, hroot', ha0]
    rfl

end blincs_ref
