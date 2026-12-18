import BlincsRef.Proofs.MerkleBytes
import Blincs.Merkle

/-! # `merkle::root_from_path` agrees with `Blincs.rootFromPath`

The Rust function is `root_from_path` in `src/merkle.rs`. The specification function is
`Blincs.rootFromPath` in `lean/Blincs/Merkle.lean`. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

variable {p : Blincs.Prims}

/-- The 32-byte block that `root_from_path` builds from two nodes. -/
theorem block_val (a b : Slice U8) (s : Slice U8) (back : Slice U8 × Slice U8 → Slice U8)
    (ha : a.length = 16) (hb : b.length = 16)
    (hs : s.val = (Array.repeat 32#usize 0#u8).val)
    (hback : ∀ s0' s1' : Slice U8, s0'.length = 16 → s1'.length = s.length - 16 →
      (back (s0', s1')).val = s0'.val ++ s1'.val ∧ (back (s0', s1')).length = s.length) :
    ((Array.from_slice (Array.repeat 32#usize 0#u8) (back (a, b))).to_slice).val =
      a.val ++ b.val := by
  have hl : s.length = 32 := by simp [Slice.length, hs]
  obtain ⟨h1, h2⟩ := hback a b ha (by simp [hl, hb])
  have h3 : (back (a, b)).val.length = (32#usize).val := by
    simpa [Slice.length, hl] using h2
  unfold Array.from_slice
  rw [dite_eq_left_of_eq_true (eq_true h3)]
  simpa [Array.to_slice] using h1

/-- The siblings that the loop of `root_from_path` did not consume yet. -/
theorem range_drop_cons (k s : Nat) (h : s < k) :
    (List.range k).drop s = s :: (List.range k).drop (s + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp

/-- The loop of `root_from_path`. `iter.start` is the number of siblings that the loop has
consumed. -/
theorem merkle.root_from_path_loop.spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (U32 × U32) tweak.Tweak) (hr : HashRefines p)
    (tw : Nat → Nat → Nat) (k : Nat)
    (iter : core.ops.range.Range Usize)
    (public_seed : Array U8 32#usize) (node : Array U8 16#usize) (index : U32)
    (auth : Slice U8) (tweak : T0)
    (hstart : iter.start.val = 0) (hend : iter.end.val = k)
    (hlen : auth.length = 16 * k)
    (hk : k ≤ U32.max)
    (htw : ∀ (h u : U32), 1 ≤ h.val → h.val ≤ k → u.val = index.val >>> h.val →
      inst.call tweak (h, u) ⦃ t => t.val = tw h.val u.val ∧ t.val < 2 ^ 58 ⦄) :
    merkle.root_from_path_loop inst iter public_seed node index auth tweak
      ⦃ r => bytesOf r = Blincs.rootFromPath
        (fun h u blk => p.xof16 (bytesOf public_seed) blk (tw h u)) (bytesOf node) index.val
        ((List.range k).map fun j => Blincs.node16 (bytesOfSlice auth) j) ⦄ := by
  unfold merkle.root_from_path_loop
  apply loop.spec_decr_nat
    (measure := fun (x : core.ops.range.Range Usize × Array U8 16#usize × U32) =>
      k - x.1.start.val)
    (inv := fun (it, nd, ix) =>
      it.end.val = k ∧ it.start.val ≤ k ∧ ix.val = index.val >>> it.start.val ∧
      Blincs.rootFromPath (fun h u blk => p.xof16 (bytesOf public_seed) blk (tw h u)) (bytesOf nd)
        ix.val (((List.range k).drop it.start.val).map
          fun j => Blincs.node16 (bytesOfSlice auth) j) (it.start.val + 1) =
      Blincs.rootFromPath (fun h u blk => p.xof16 (bytesOf public_seed) blk (tw h u))
        (bytesOf node) index.val ((List.range k).map fun j => Blincs.node16 (bytesOfSlice auth) j))
  · rintro ⟨it, nd, ix⟩ ⟨h1, h2, h5, h6⟩
    simp only
    unfold merkle.root_from_path_loop.body
    step as ⟨o, it1, hcase, hend1⟩
    split at hcase
    · obtain ⟨rfl, hs1⟩ := hcase
      simp only [params.N_eq]
      have hlt : it.start.val < k := by omega
      have hal : auth.val.length = 16 * k := hlen
      rw [range_drop_cons k it.start.val hlt, List.map_cons, Blincs.rootFromPath] at h6
      step as ⟨i1, i1_post⟩
      step as ⟨i2, i2_post⟩
      step as ⟨i3, i3_post⟩
      step as ⟨sibling, sibling_post, sibling_len⟩
      have hsib : bytesOfSlice sibling = Blincs.node16 (bytesOfSlice auth) it.start.val := by
        rw [bytesOfSlice_eq, bytesOfSlice_eq, sibling_post, List.slice, Blincs.node16,
          bytesOfList_extract]
        congr 2
        all_goals scalar_tac
      have hsl : sibling.length = 16 := by scalar_tac
      step*
      have hcast : (UScalar.cast UScalarTy.U32 it.start).val = it.start.val := by
        rw [UScalar.cast_val_eq]
        simp only [UScalarTy.U32_numBits_eq]
        apply Nat.mod_eq_of_lt
        scalar_tac
      split
      · step*
        · have : s.length = 32 := by simp [Slice.length, s_post]
          simp [*]
        · rw [index1_post, h5, i6_post, i5_post, hcast, ← Nat.shiftRight_add]
        step with hash.thf16.spec hr as ⟨node1, hnode1⟩
        · have hs2 : s2.val = sibling.val ++ nd.val := by
            subst_vars
            refine (block_val _ _ s split_at_mut_back ?_ ?_ s_post left_post4).trans ?_ <;>
            first | assumption | simp
          simp [Slice.length, hs2]
          scalar_tac
        have hs2 : s2.val = sibling.val ++ nd.val := by
          subst_vars
          refine (block_val _ _ s split_at_mut_back ?_ ?_ s_post left_post4).trans ?_ <;>
            first | assumption | simp
        have hix : ix.val % 2 = 1 := by
          have : i4.val = 1 := by simp [*]
          rw [i4_post, UScalar.val_and] at this
          simpa [Nat.and_one_is_mod] using this
        rw [hix] at h6
        simp only [↓reduceIte] at h6
        refine ⟨by rw [hend1, h1], by omega, ?_, ?_, by omega⟩
        · rw [index1_post, h5, hs1, ← Nat.shiftRight_add]
        · rw [← h6, hnode1, t_post, bytesOfSlice_eq, hs2, bytesOfList_append, index1_post, i6_post,
            i5_post, hcast, hs1, Nat.shiftRight_one, ← hsib]
          rfl
      · rename_i hne
        step*
        · simp [*]
        · rw [left_post1, hsl]
          simp [Slice.length, s_post]
        · rw [index1_post, h5, i6_post, i5_post, hcast, ← Nat.shiftRight_add]
        step with hash.thf16.spec hr as ⟨node1, hnode1⟩
        · have hs2 : s2.val = nd.val ++ sibling.val := by
            subst_vars
            refine (block_val _ _ s split_at_mut_back ?_ ?_ s_post left_post4).trans ?_ <;>
            first | assumption | simp
          simp [Slice.length, hs2]
          scalar_tac
        have hs2 : s2.val = nd.val ++ sibling.val := by
          subst_vars
          refine (block_val _ _ s split_at_mut_back ?_ ?_ s_post left_post4).trans ?_ <;>
            first | assumption | simp
        have hix : ¬ ix.val % 2 = 1 := by
          intro hc
          apply hne
          apply UScalar.eq_of_val_eq
          rw [i4_post, UScalar.val_and]
          simpa [Nat.and_one_is_mod] using hc
        simp only [hix, ↓reduceIte] at h6
        refine ⟨by rw [hend1, h1], by omega, ?_, ?_, by omega⟩
        · rw [index1_post, h5, hs1, ← Nat.shiftRight_add]
        · rw [← h6, hnode1, t_post, bytesOfSlice_eq, hs2, bytesOfList_append, index1_post, i6_post,
            i5_post, hcast, hs1, Nat.shiftRight_one, ← hsib]
          rfl
    · obtain ⟨rfl, -⟩ := hcase
      simp only [WP.spec_ok]
      have : (List.range k).drop it.start.val = [] := by
        apply List.drop_eq_nil_of_le
        simp
        omega
      rw [this] at h6
      simpa [Blincs.rootFromPath] using h6
  · simp [hstart, hend]

/-- `root_from_path` returns the node that `Blincs.rootFromPath` gives for the same leaf node,
leaf index and siblings.

- `hr`: the Rust hash functions compute the primitives `p`.
- `tw h u` is the tweak of the node `(h, u)`. The node hash of the specification is
  `fun h u blk => p.xof16 P blk (tw h u)`.
- `hlen`: `auth` holds `k` nodes of 16 bytes. This is the condition of the `debug_assert!`.
- `hk`: the height of a node is a `u32`.
- `htw`: the closure `tweak` returns `tw h u` for each node `(h, index >> h)` on the path,
  `1 ≤ h ≤ k`. Each of these tweaks is below `2^58`. -/
theorem merkle.root_from_path.spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (U32 × U32) tweak.Tweak) (hr : HashRefines p)
    (tw : Nat → Nat → Nat) (k : Nat)
    (public_seed : Array U8 32#usize) (node : Array U8 16#usize) (index : U32)
    (auth : Slice U8) (tweak : T0)
    (hlen : auth.length = 16 * k)
    (hk : k ≤ U32.max)
    (htw : ∀ (h u : U32), 1 ≤ h.val → h.val ≤ k → u.val = index.val >>> h.val →
      inst.call tweak (h, u) ⦃ t => t.val = tw h.val u.val ∧ t.val < 2 ^ 58 ⦄) :
    merkle.root_from_path inst public_seed node index auth tweak
      ⦃ r => bytesOf r = Blincs.rootFromPath
        (fun h u blk => p.xof16 (bytesOf public_seed) blk (tw h u)) (bytesOf node) index.val
        ((List.range k).map fun j => Blincs.node16 (bytesOfSlice auth) j) ⦄ := by
  unfold merkle.root_from_path
  have hal : auth.val.length = 16 * k := hlen
  have hmul : core.num.Usize.is_multiple_of auth.len params.N = ok true := by
    simp [core.num.Usize.is_multiple_of, UScalar.is_multiple_of]
    omega
  simp only [hmul]
  simp only [params.N_eq]
  step
  step as ⟨i2, i2_post⟩
  step with merkle.root_from_path_loop.spec inst hr tw k as ⟨r, hr'⟩
  · scalar_tac

end blincs_ref
