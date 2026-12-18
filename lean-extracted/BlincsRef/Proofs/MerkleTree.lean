import BlincsRef.Proofs.MerkleBytes
import Blincs.Merkle

/-! # `merkle::root_from_path` agrees with `Blincs.rootFromPath`

The Rust function is `root_from_path` in `src/merkle.rs`. The specification function is
`Blincs.rootFromPath` in `lean/Blincs/Merkle.lean`. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

/-! ## The model of `as_chunks` -/

/-- For a list of `N * k` items, `chunksExact` gives `k` arrays and no remainder. Array `j` holds
the items `N * j .. N * j + N - 1`. -/
theorem chunksExact_spec {T : Type} (N : Usize) (hN : 0 < N.val) (k : Nat) (l : List T)
    (hl : l.length = N.val * k) :
    (core.slice.chunksExact N l).1.map (·.val) =
      (List.range k).map (fun j => (l.drop (N.val * j)).take N.val) ∧
    (core.slice.chunksExact N l).2 = [] := by
  induction k generalizing l with
  | zero =>
    unfold core.slice.chunksExact
    have : ¬ (0 < N.val ∧ N.val ≤ l.length) := by omega
    simp only [this, ↓reduceDIte]
    simp at hl
    simp [hl]
  | succ k ih =>
    unfold core.slice.chunksExact
    have hk : N.val * (k + 1) = N.val * k + N.val := by ring
    have hc : 0 < N.val ∧ N.val ≤ l.length := by omega
    simp only [hc, and_self, ↓reduceDIte]
    obtain ⟨ih1, ih2⟩ := ih (l.drop N.val) (by simp; omega)
    refine ⟨?_, ih2⟩
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, Array.make_val, Nat.mul_zero, List.drop_zero, List.map_map, ih1]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp, List.drop_drop]
    congr 2
    rw [Nat.mul_succ]
    omega

/-- `as_chunks::<16>` on a slice of `16 * k` items. -/
theorem as_chunks_spec {T : Type} (s : Slice T) (k : Nat) (h : s.length = 16 * k) :
    core.slice.Slice.as_chunks 16#usize s
      ⦃ c _ => c.val.map (·.val) = (List.range k).map (fun j => (s.val.drop (16 * j)).take 16) ⦄ := by
  unfold core.slice.Slice.as_chunks
  simp only [show ¬ (16#usize).val = 0 by decide, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
  simpa using (chunksExact_spec 16#usize (by decide) k s.val h).1

/-! ## The iterator `(1..).zip(chunks)` -/

/-- `next` of `(start..).zip(slice.iter())`. The model of `RangeFrom::next` adds 1 to `start` in
each call, so `start + 1` must be a `u32`. -/
theorem zip_rangeFrom_iter_next_spec {T : Type}
    (z : core.iter.adapters.zip.Zip (core.ops.range.RangeFrom U32) (core.slice.iter.Iter T))
    (h : z.fst.start.val + 1 ≤ U32.max) :
    core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.ops.range.RangeFrom.Insts.CoreIterTraitsIteratorIterator core.iter.range.StepU32)
      (core.iter.traits.iterator.IteratorSliceIter T) z
      ⦃ o z' => z'.fst.start.val = z.fst.start.val + 1 ∧ z'.snd.slice = z.snd.slice ∧
        ((z.snd.i < z.snd.slice.length ∧ z'.snd.i = z.snd.i + 1 ∧
            ∃ x, z.snd.slice.val[z.snd.i]? = some x ∧ o = some (z.fst.start, x)) ∨
         (z.snd.slice.length ≤ z.snd.i ∧ z'.snd.i = z.snd.i ∧ o = none)) ⦄ := by
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
  simp only [core.ops.range.RangeFrom.Insts.CoreIterTraitsIteratorIterator.next,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
    core.slice.iter.IteratorSliceIter.next]
  have h1 : z.fst.start.val < U32.max := by omega
  by_cases h2 : z.snd.i < z.snd.slice.val.length
  · simp [h1, h2]
    rfl
  · simp [h1, h2]
    omega

variable {p : Blincs.Prims}

/-- The 32-byte block that `root_from_path` builds from two nodes. -/
theorem block_val (a b : Array U8 16#usize) (s : Slice U8) (back : Slice U8 × Slice U8 → Slice U8)
    (hs : s.val = (Array.repeat 32#usize 0#u8).val)
    (hback : ∀ s0' s1' : Slice U8, s0'.length = 16 → s1'.length = s.length - 16 →
      (back (s0', s1')).val = s0'.val ++ s1'.val ∧ (back (s0', s1')).length = s.length) :
    ((Array.from_slice (Array.repeat 32#usize 0#u8) (back (a.to_slice, b.to_slice))).to_slice).val =
      a.val ++ b.val := by
  have hl : s.length = 32 := by simp [Slice.length, hs]
  obtain ⟨h1, h2⟩ := hback a.to_slice b.to_slice (by simp) (by simp [hl])
  have h3 : (back (a.to_slice, b.to_slice)).val.length = (32#usize).val := by
    simpa [Slice.length, hl] using h2
  unfold Array.from_slice
  rw [dite_eq_left_of_eq_true (eq_true h3)]
  simpa [Array.to_slice] using h1

/-- The loop of `root_from_path`. `j` is the number of siblings that the loop has consumed. -/
theorem merkle.root_from_path_loop.spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (U32 × U32) tweak.Tweak) (hr : HashRefines p)
    (tw : Nat → Nat → Nat)
    (iter : core.iter.adapters.zip.Zip (core.ops.range.RangeFrom U32)
      (core.slice.iter.Iter (Array U8 16#usize)))
    (public_seed : Array U8 32#usize) (node : Array U8 16#usize) (index : U32) (tweak : T0)
    (hstart : iter.fst.start.val = iter.snd.i + 1)
    (hmax : iter.snd.slice.length + 2 ≤ U32.max)
    (hi : iter.snd.i ≤ iter.snd.slice.length)
    (htw : ∀ (h u : U32), iter.snd.i < h.val → h.val ≤ iter.snd.slice.length →
      u.val = index.val >>> (h.val - iter.snd.i) →
      inst.call tweak (h, u) ⦃ t => t.val = tw h.val u.val ⦄) :
    merkle.root_from_path_loop inst iter public_seed node index tweak
      ⦃ r => bytesOf r = Blincs.rootFromPath
        (fun h u blk => p.xof16 (bytesOf public_seed) blk (tw h u)) (bytesOf node) index.val
        ((iter.snd.slice.val.drop iter.snd.i).map bytesOf) (iter.snd.i + 1) ⦄ := by
  unfold merkle.root_from_path_loop
  apply loop.spec_decr_nat
    (measure := fun (x : _ × Array U8 16#usize × U32) => iter.snd.slice.length - x.1.snd.i)
    (inv := fun (it, nd, ix) =>
      it.fst.start.val = it.snd.i + 1 ∧ it.snd.slice = iter.snd.slice ∧
      iter.snd.i ≤ it.snd.i ∧ it.snd.i ≤ iter.snd.slice.length ∧
      ix.val = index.val >>> (it.snd.i - iter.snd.i) ∧
      Blincs.rootFromPath (fun h u blk => p.xof16 (bytesOf public_seed) blk (tw h u)) (bytesOf nd)
        ix.val ((iter.snd.slice.val.drop it.snd.i).map bytesOf) (it.snd.i + 1) =
      Blincs.rootFromPath (fun h u blk => p.xof16 (bytesOf public_seed) blk (tw h u))
        (bytesOf node) index.val ((iter.snd.slice.val.drop iter.snd.i).map bytesOf)
        (iter.snd.i + 1))
  · rintro ⟨it, nd, ix⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    simp only
    unfold merkle.root_from_path_loop.body
    step with zip_rangeFrom_iter_next_spec as ⟨o, it1, hs1, hsl, hcase⟩
    rcases hcase with ⟨hlt, hi1, sib, hx, rfl⟩ | ⟨hge, hi1, rfl⟩
    · simp only [params.N_eq]
      have hdrop : iter.snd.slice.val.drop it.snd.i = sib :: iter.snd.slice.val.drop it1.snd.i := by
        rw [h2] at hx hlt
        rw [hi1, List.drop_eq_getElem_cons hlt]
        rw [List.getElem?_eq_getElem hlt] at hx
        simp at hx
        rw [hx]
      rw [hdrop, List.map_cons, Blincs.rootFromPath] at h6
      step*
      split
      · step*
        · rw [index1_post, h5, h1, ← Nat.shiftRight_add]
          congr 1
          omega
        step with hash.thf16.spec hr as ⟨node1, hnode1⟩
        have hs2 : s2.val = sib.val ++ nd.val := by
          subst_vars
          exact block_val _ _ _ _ s_post left_post4
        have hix : ix.val % 2 = 1 := by
          have : i.val = 1 := by simp [*]
          rw [i_post, UScalar.val_and] at this
          simpa [Nat.and_one_is_mod] using this
        rw [hix] at h6
        simp only [↓reduceIte] at h6
        rw [h2] at hlt
        refine ⟨by omega, by rw [hsl, h2], by omega, by omega, ?_, ?_, by omega⟩
        · rw [index1_post, h5, hi1, ← Nat.shiftRight_add]
          congr 1
          omega
        · rw [← h6, hnode1, t_post, bytesOfSlice_eq, hs2, bytesOfList_append, index1_post, h1, hi1,
            Nat.shiftRight_one]
          rfl
      · rename_i hne
        step*
        · rw [index1_post, h5, h1, ← Nat.shiftRight_add]
          congr 1
          omega
        step with hash.thf16.spec hr as ⟨node1, hnode1⟩
        have hs2 : s2.val = nd.val ++ sib.val := by
          subst_vars
          exact block_val _ _ _ _ s_post left_post4
        have hix : ¬ ix.val % 2 = 1 := by
          intro hc
          apply hne
          apply UScalar.eq_of_val_eq
          rw [i_post, UScalar.val_and]
          simpa [Nat.and_one_is_mod] using hc
        simp only [hix, ↓reduceIte] at h6
        rw [h2] at hlt
        refine ⟨by omega, by rw [hsl, h2], by omega, by omega, ?_, ?_, by omega⟩
        · rw [index1_post, h5, hi1, ← Nat.shiftRight_add]
          congr 1
          omega
        · rw [← h6, hnode1, t_post, bytesOfSlice_eq, hs2, bytesOfList_append, index1_post, h1, hi1,
            Nat.shiftRight_one]
          rfl
    · simp only [WP.spec_ok]
      have : iter.snd.slice.val.drop it.snd.i = [] := by
        rw [h2] at hge
        exact List.drop_eq_nil_of_le hge
      rw [this] at h6
      simpa [Blincs.rootFromPath] using h6
  · simp [hstart, hi]

/-- `root_from_path` returns the node that `Blincs.rootFromPath` gives for the same leaf node,
leaf index and siblings.

- `hr`: the Rust hash functions compute the primitives `p`.
- `tw h u` is the tweak of the node `(h, u)`. The node hash of the specification is
  `fun h u blk => p.xof16 P blk (tw h u)`.
- `hlen`: `auth` holds `k` nodes of 16 bytes. This is the condition of the `debug_assert!`.
- `hk`: the model of `(1..)` adds 1 to the counter after each item, so `k + 2` must be a `u32`.
- `htw`: the closure `tweak` returns `tw h u` for each node `(h, index >> h)` on the path,
  `1 ≤ h ≤ k`. -/
theorem merkle.root_from_path.spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (U32 × U32) tweak.Tweak) (hr : HashRefines p)
    (tw : Nat → Nat → Nat) (k : Nat)
    (public_seed : Array U8 32#usize) (node : Array U8 16#usize) (index : U32)
    (auth : Slice U8) (tweak : T0)
    (hlen : auth.length = 16 * k)
    (hk : k + 2 ≤ U32.max)
    (htw : ∀ (h u : U32), 1 ≤ h.val → h.val ≤ k → u.val = index.val >>> h.val →
      inst.call tweak (h, u) ⦃ t => t.val = tw h.val u.val ⦄) :
    merkle.root_from_path inst public_seed node index auth tweak
      ⦃ r => bytesOf r = Blincs.rootFromPath
        (fun h u blk => p.xof16 (bytesOf public_seed) blk (tw h u)) (bytesOf node) index.val
        ((List.range k).map fun j => Blincs.node16 (bytesOfSlice auth) j) ⦄ := by
  unfold merkle.root_from_path
  have hmul : core.num.Usize.is_multiple_of auth.len params.N = ok true := by
    have : auth.val.length = 16 * k := hlen
    simp [core.num.Usize.is_multiple_of, UScalar.is_multiple_of]
    omega
  simp only [hmul]
  step
  step with as_chunks_spec auth k hlen as ⟨s, rem, hs⟩
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default,
    core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  have hsl : s.val.length = k := by simpa using congrArg List.length hs
  have hchunks : s.val.map bytesOf =
      (List.range k).map fun j => Blincs.node16 (bytesOfSlice auth) j := by
    have : s.val.map bytesOf = (s.val.map (·.val)).map bytesOfList := by
      rw [List.map_map]
      rfl
    rw [this, hs, List.map_map]
    apply List.map_congr_left
    intro j _
    simp only [Function.comp, Blincs.node16, bytesOfSlice_eq, bytesOfList_extract]
    congr 2
    omega
  step with merkle.root_from_path_loop.spec inst hr tw as ⟨r, hr'⟩
  rw [hr', ← hchunks]
  simp

end blincs_ref
