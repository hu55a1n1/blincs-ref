import BlincsRef.Proofs.MerkleBytes
import BlincsRef.Proofs.Tweak
import Blincs.QuadFold

/-! # `merkle::quad_fold` agrees with `QuadFold16` and `QuadFold64`

The Rust functions are `quad_fold` in `src/merkle.rs`, `fold` in `src/fors.rs` and `fold` in
`src/wots.rs`. The specification functions are in `lean/Blincs/QuadFold.lean`. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

variable {p : Blincs.Prims}

/-- Four consecutive items of a list. -/
theorem slice4 {T : Type} [Inhabited T] (l : List T) (i : Nat) (h : i + 4 ≤ l.length) :
    List.slice i (i + 4) l = [l[i]!, l[i + 1]!, l[i + 2]!, l[i + 3]!] := by
  simp only [List.slice]
  apply List.ext_getElem
  · simp; omega
  · intro n h1 h2
    simp at h1
    have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hn with rfl | rfl | rfl | rfl <;> simp [getElem!_pos, show i < l.length by omega,
      show i + 1 < l.length by omega, show i + 2 < l.length by omega, show i + 3 < l.length by omega]

/-- The 64-byte input of the fold node `j`: the nodes `4 * j .. 4 * j + 3`. -/
def quad4 (xs : List (Array U8 16#usize)) (j : Nat) : ByteArray :=
  bytesOf xs[4 * j]! ++ bytesOf xs[4 * j + 1]! ++ bytesOf xs[4 * j + 2]! ++ bytesOf xs[4 * j + 3]!

/-- The inner loop of `quad_fold`: one fold level. The loop writes the fold node `j` to
`nodes[j]` for each `j < iter.end`. -/
theorem merkle.quad_fold_loop0_loop0.spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (U32 × U32) tweak.Tweak) (hr : HashRefines p)
    (tw : Nat → Nat → Nat)
    (iter : core.ops.range.Range Usize) (public_seed : Array U8 32#usize)
    (nodes : Slice (Array U8 16#usize)) (tweak : T0) (level : U32)
    (hstart : iter.start.val = 0) (hend : 4 * iter.end.val ≤ nodes.length)
    (hu32 : iter.end.val ≤ U32.max)
    (htw : ∀ q : U32, q.val < iter.end.val →
      inst.call tweak (level, q) ⦃ t => t.val = tw level.val q.val ∧ t.val < 2 ^ 58 ⦄) :
    merkle.quad_fold_loop0_loop0 inst iter public_seed nodes tweak level
      ⦃ nodes' => nodes'.length = nodes.length ∧ ∀ j < iter.end.val,
        bytesOf nodes'.val[j]! =
          p.xof16 (bytesOf public_seed) (quad4 nodes.val j) (tw level.val j) ⦄ := by
  unfold merkle.quad_fold_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : core.ops.range.Range Usize × Slice (Array U8 16#usize)) =>
      iter.end.val - x.1.start.val)
    (inv := fun (it, cur) =>
      it.end = iter.end ∧ it.start.val ≤ iter.end.val ∧ cur.length = nodes.length ∧
      (∀ j < it.start.val, bytesOf cur.val[j]! =
        p.xof16 (bytesOf public_seed) (quad4 nodes.val j) (tw level.val j)) ∧
      (∀ j, it.start.val ≤ j → cur.val[j]! = nodes.val[j]!))
  · rintro ⟨it, cur⟩ ⟨h1, h2, h3, h4, h5⟩
    simp only
    unfold merkle.quad_fold_loop0_loop0.body
    step as ⟨o, it1, hcase, hend1⟩
    split at hcase
    · obtain ⟨rfl, hs1⟩ := hcase
      simp only
      step*
      step with as_flattened_spec as ⟨group, hgroup⟩
      have hq : it.start.val < iter.end.val := by rwa [← h1]
      have hlen : 4 * it.start.val + 4 ≤ cur.val.length := by
        have : cur.val.length = nodes.val.length := h3
        have : 4 * iter.end.val ≤ nodes.val.length := hend
        omega
      have hsl : s.val = [cur.val[4 * it.start.val]!, cur.val[4 * it.start.val + 1]!,
          cur.val[4 * it.start.val + 2]!, cur.val[4 * it.start.val + 3]!] := by
        rw [s_post, i1_post, i_post]
        exact slice4 _ _ hlen
      have hgb : bytesOfSlice group = quad4 nodes.val it.start.val := by
        rw [bytesOfSlice_eq, hgroup, hsl]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, bytesOfList_append,
          ← bytesOf_eq, quad4, ByteArray.append_assoc]
        rw [h5 _ (by omega), h5 _ (by omega), h5 _ (by omega), h5 _ (by omega)]
      have hgl : group.length = 64 := by
        simp [Slice.length, hgroup, hsl]
      step*
      step with hash.thf16.spec hr as ⟨a, ha⟩
      step*
      have hi2 : i2.val = it.start.val := by
        rw [i2_post]
        scalar_tac
      have hcl : it.start.val < cur.val.length := by omega
      refine ⟨by rw [hend1, h1], by omega, by simp [s1_post, h3], ?_, ?_, by omega⟩
      · intro j hj
        by_cases hjq : j = it.start.val
        · subst hjq
          rw [s1_post, Slice.set_val_eq]
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hcl, Option.getD_some]
          rw [ha, hgb, t_post, hi2]
        · rw [s1_post, Slice.set_val_eq]
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjq)]
          simpa [List.getElem!_eq_getElem?_getD] using h4 j (by omega)
      · intro j hj
        rw [s1_post, Slice.set_val_eq]
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show it.start.val ≠ j by omega)]
        simpa [List.getElem!_eq_getElem?_getD] using h5 j (by omega)
    · obtain ⟨rfl, hs1⟩ := hcase
      simp only [WP.spec_ok]
      refine ⟨h3, ?_⟩
      intro j hj
      exact h4 j (by rw [h1] at *; omega)
  · simp [hstart]

/-- One iteration of the outer loop of `quad_fold` for `len > 1`: the loop folds one level and
continues with `len / 4` and `level + 1`. `Q` is the post-condition of the remaining loop. -/
theorem merkle.quad_fold_loop0.step_spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (U32 × U32) tweak.Tweak) (hr : HashRefines p)
    (tw : Nat → Nat → Nat) (public_seed : Array U8 32#usize)
    (nodes : Slice (Array U8 16#usize)) (tweak : T0) (len : Usize) (level : U32)
    (Q : Slice (Array U8 16#usize) → Prop)
    (hlen : 1 < len.val) (hend : 4 * (len.val / 4) ≤ nodes.length)
    (hu32 : len.val / 4 ≤ U32.max) (hlevel : level.val < U32.max)
    (htw : ∀ q : U32, q.val < len.val / 4 →
      inst.call tweak (level, q) ⦃ t => t.val = tw level.val q.val ∧ t.val < 2 ^ 58 ⦄)
    (hnext : ∀ (nodes1 : Slice (Array U8 16#usize)) (len1 : Usize) (level1 : U32),
      len1.val = len.val / 4 → level1.val = level.val + 1 → nodes1.length = nodes.length →
      (∀ j < len.val / 4, bytesOf nodes1.val[j]! =
        p.xof16 (bytesOf public_seed) (quad4 nodes.val j) (tw level.val j)) →
      merkle.quad_fold_loop0 inst public_seed nodes1 tweak len1 level1 ⦃ Q ⦄) :
    merkle.quad_fold_loop0 inst public_seed nodes tweak len level ⦃ Q ⦄ := by
  unfold merkle.quad_fold_loop0
  unfold loop
  simp only [merkle.quad_fold_loop0.body, show len > 1#usize from hlen, ↓reduceIte]
  step as ⟨len1, hlen1⟩
  step with merkle.quad_fold_loop0_loop0.spec inst hr tw as ⟨nodes1, hn1, hn2⟩
  step as ⟨level1, hlevel1⟩
  have := hnext nodes1 len1 level1 hlen1 hlevel1 hn1 (by simpa [hlen1] using hn2)
  unfold merkle.quad_fold_loop0 at this
  exact this

/-- The outer loop of `quad_fold` for `len ≤ 1`: the loop returns `nodes`. -/
theorem merkle.quad_fold_loop0.done_spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (U32 × U32) tweak.Tweak) (public_seed : Array U8 32#usize)
    (nodes : Slice (Array U8 16#usize)) (tweak : T0) (len : Usize) (level : U32)
    (hlen : len.val ≤ 1) :
    merkle.quad_fold_loop0 inst public_seed nodes tweak len level ⦃ r => r = nodes ⦄ := by
  unfold merkle.quad_fold_loop0
  unfold loop
  simp only [merkle.quad_fold_loop0.body, show ¬ len > 1#usize by scalar_tac, ↓reduceIte]
  simp

/-! ## Fold levels as arrays of byte strings -/

theorem quadLevel_size (P : ByteArray) (t : Nat → Nat) (xs : _root_.Array ByteArray) :
    (Blincs.quadLevel p P t xs).size = xs.size / 4 := by
  simp [Blincs.quadLevel]

theorem quadLevel_getElem! (P : ByteArray) (t : Nat → Nat) (xs : _root_.Array ByteArray) (q : Nat)
    (h : q < xs.size / 4) :
    (Blincs.quadLevel p P t xs)[q]! =
      p.xof16 P (xs[4 * q]! ++ xs[4 * q + 1]! ++ xs[4 * q + 2]! ++ xs[4 * q + 3]!) (t q) := by
  simp [Blincs.quadLevel, h]

/-- The first `n` Rust nodes of `L` are the `n` byte strings of `xs`. -/
def IsLevel (xs : _root_.Array ByteArray) (L : List (Array U8 16#usize)) (n : Nat) : Prop :=
  xs.size = n ∧ ∀ j < n, bytesOf L[j]! = xs[j]!

theorem IsLevel.init (L : List (Array U8 16#usize)) :
    IsLevel (L.map bytesOf).toArray L L.length := by
  refine ⟨by simp, ?_⟩
  intro j hj
  simp [hj]

theorem IsLevel.next {xs : _root_.Array ByteArray} {L L1 : List (Array U8 16#usize)} {n : Nat}
    (P : ByteArray) (t : Nat → Nat) (h : IsLevel xs L n)
    (h1 : ∀ j < n / 4, bytesOf L1[j]! = p.xof16 P (quad4 L j) (t j)) :
    IsLevel (Blincs.quadLevel p P t xs) L1 (n / 4) := by
  obtain ⟨hs, hx⟩ := h
  refine ⟨by rw [quadLevel_size, hs], ?_⟩
  intro j hj
  rw [h1 j hj, quadLevel_getElem! P t xs j (by rw [hs]; exact hj), quad4,
    hx _ (by omega), hx _ (by omega), hx _ (by omega), hx _ (by omega)]

/-! ## `quad_fold` -/

/-- `quad_fold` on 16 nodes gives the node of the two fold levels of `QuadFold16`.

- `tw lvl q` is the tweak of the fold node `q` at level `lvl`.
- `hlen`: the slice holds 16 nodes.
- `htw`: the closure `tweak` returns `tw lvl q` for the 4 nodes of level 0 and the node of
  level 1. Each of these tweaks is below `2^58`. -/
theorem merkle.quad_fold.spec16 {T0 : Type}
    (inst : core.ops.function.Fn T0 (U32 × U32) tweak.Tweak) (hr : HashRefines p)
    (tw : Nat → Nat → Nat) (public_seed : Array U8 32#usize)
    (nodes : Slice (Array U8 16#usize)) (tweak : T0)
    (hlen : nodes.length = 16)
    (htw : ∀ level q : U32, level.val < 2 → q.val < 4 >>> (2 * level.val) →
      inst.call tweak (level, q) ⦃ t => t.val = tw level.val q.val ∧ t.val < 2 ^ 58 ⦄) :
    merkle.quad_fold inst public_seed nodes tweak
      ⦃ a nodes' => nodes'.length = 16 ∧ bytesOf a =
        (Blincs.quadLevel p (bytesOf public_seed) (tw 1)
          (Blincs.quadLevel p (bytesOf public_seed) (tw 0) (nodes.val.map bytesOf).toArray))[0]! ⦄ := by
  unfold merkle.quad_fold
  have hl : nodes.len = 16#usize := by scalar_tac
  simp only [hl]
  step
  apply WP.spec_bind (Pₘ := fun nodes' => nodes'.length = 16 ∧ bytesOf nodes'.val[0]! =
        (Blincs.quadLevel p (bytesOf public_seed) (tw 1)
          (Blincs.quadLevel p (bytesOf public_seed) (tw 0) (nodes.val.map bytesOf).toArray))[0]!)
  · have h0 := IsLevel.init nodes.val
    apply merkle.quad_fold_loop0.step_spec inst hr tw
    · decide
    · simp [hlen]
    · scalar_tac
    · scalar_tac
    · intro q hq
      exact htw 0#u32 q (by decide) (by simpa using hq)
    intro nodes1 len1 level1 hl1 hlv1 hn1 hq1
    have h1 := h0.next (bytesOf public_seed) (tw 0) (L1 := nodes1.val) (by
      intro j hj
      apply hq1
      simpa [show nodes.val.length = 16 from hlen] using hj)
    apply merkle.quad_fold_loop0.step_spec inst hr tw
    · simp [hl1]
    · simp [hl1, hn1, hlen]
    · scalar_tac
    · scalar_tac
    · intro q hq
      exact htw level1 q (by simp [hlv1]) (by simpa [hlv1, hl1] using hq)
    intro nodes2 len2 level2 hl2 hlv2 hn2 hq2
    have h2 := h1.next (bytesOf public_seed) (tw 1) (L1 := nodes2.val) (by
      intro j hj
      have := hq2 j (by simpa [hl1, show nodes.val.length = 16 from hlen] using hj)
      simpa [hlv1] using this)
    apply WP.spec_mono (merkle.quad_fold_loop0.done_spec inst public_seed nodes2 tweak len2 level2
      (by simp [hl2, hl1]))
    rintro _ rfl
    refine ⟨by rw [hn2, hn1, hlen], ?_⟩
    exact h2.2 0 (by simp [show nodes.val.length = 16 from hlen])
  · rintro nodes' ⟨hn, hb⟩
    step*
    rw [← hb]
    simp [*]

/-- `quad_fold` on 64 nodes gives the node of the three fold levels of `QuadFold64`.

- `tw lvl q` is the tweak of the fold node `q` at level `lvl`.
- `hlen`: the slice holds 64 nodes.
- `htw`: the closure `tweak` returns `tw lvl q` for the 16 nodes of level 0, the 4 nodes of
  level 1 and the node of level 2. Each of these tweaks is below `2^58`. -/
theorem merkle.quad_fold.spec64 {T0 : Type}
    (inst : core.ops.function.Fn T0 (U32 × U32) tweak.Tweak) (hr : HashRefines p)
    (tw : Nat → Nat → Nat) (public_seed : Array U8 32#usize)
    (nodes : Slice (Array U8 16#usize)) (tweak : T0)
    (hlen : nodes.length = 64)
    (htw : ∀ level q : U32, level.val < 3 → q.val < 16 >>> (2 * level.val) →
      inst.call tweak (level, q) ⦃ t => t.val = tw level.val q.val ∧ t.val < 2 ^ 58 ⦄) :
    merkle.quad_fold inst public_seed nodes tweak
      ⦃ a nodes' => nodes'.length = 64 ∧ bytesOf a =
        (Blincs.quadLevel p (bytesOf public_seed) (tw 2)
          (Blincs.quadLevel p (bytesOf public_seed) (tw 1)
            (Blincs.quadLevel p (bytesOf public_seed) (tw 0)
              (nodes.val.map bytesOf).toArray)))[0]! ⦄ := by
  unfold merkle.quad_fold
  have hl : nodes.len = 64#usize := by scalar_tac
  have hlen' : nodes.val.length = 64 := hlen
  simp only [hl]
  step
  apply WP.spec_bind (Pₘ := fun nodes' => nodes'.length = 64 ∧ bytesOf nodes'.val[0]! =
        (Blincs.quadLevel p (bytesOf public_seed) (tw 2)
          (Blincs.quadLevel p (bytesOf public_seed) (tw 1)
            (Blincs.quadLevel p (bytesOf public_seed) (tw 0)
              (nodes.val.map bytesOf).toArray)))[0]!)
  · have h0 := IsLevel.init nodes.val
    apply merkle.quad_fold_loop0.step_spec inst hr tw
    · decide
    · simp [hlen]
    · scalar_tac
    · scalar_tac
    · intro q hq
      exact htw 0#u32 q (by decide) (by simpa using hq)
    intro nodes1 len1 level1 hl1 hlv1 hn1 hq1
    have h1 := h0.next (bytesOf public_seed) (tw 0) (L1 := nodes1.val) (by
      intro j hj
      apply hq1
      simpa [hlen'] using hj)
    apply merkle.quad_fold_loop0.step_spec inst hr tw
    · simp [hl1]
    · simp [hl1, hn1, hlen]
    · scalar_tac
    · scalar_tac
    · intro q hq
      exact htw level1 q (by simp [hlv1]) (by simpa [hlv1, hl1] using hq)
    intro nodes2 len2 level2 hl2 hlv2 hn2 hq2
    have h2 := h1.next (bytesOf public_seed) (tw 1) (L1 := nodes2.val) (by
      intro j hj
      have := hq2 j (by simpa [hl1, hlen'] using hj)
      simpa [hlv1] using this)
    apply merkle.quad_fold_loop0.step_spec inst hr tw
    · simp [hl2, hl1]
    · simp [hl2, hl1, hn2, hn1, hlen]
    · scalar_tac
    · scalar_tac
    · intro q hq
      exact htw level2 q (by simp [hlv2, hlv1]) (by simpa [hlv2, hlv1, hl2, hl1] using hq)
    intro nodes3 len3 level3 hl3 hlv3 hn3 hq3
    have h3 := h2.next (bytesOf public_seed) (tw 2) (L1 := nodes3.val) (by
      intro j hj
      have := hq3 j (by simpa [hl2, hl1, hlen'] using hj)
      simpa [hlv2, hlv1] using this)
    apply WP.spec_mono (merkle.quad_fold_loop0.done_spec inst public_seed nodes3 tweak len3 level3
      (by simp [hl3, hl2, hl1]))
    rintro _ rfl
    refine ⟨by rw [hn3, hn2, hn1, hlen], ?_⟩
    exact h3.2 0 (by simp [hlen'])
  · rintro nodes' ⟨hn, hb⟩
    step*
    rw [← hb]
    simp [*]

/-! ## The two callers -/

/-- `fors::fold` is `QuadFold16` on the 16 tree roots. `hslot`: the slot is below `2^30`. -/
theorem fors.fold.spec (hr : HashRefines p) (public_seed : Array U8 32#usize) (slot : U32)
    (roots : Array (Array U8 16#usize) 16#usize) (hslot : slot.val < 2 ^ 30) :
    fors.fold public_seed slot roots
      ⦃ a _ => bytesOf a =
        Blincs.quadFold16 p (bytesOf public_seed) (roots.val.map bytesOf).toArray slot.val ⦄ := by
  unfold fors.fold
  step*
  step with merkle.quad_fold.spec16 _ hr (Blincs.tFq slot.val) as ⟨a, s1, hs1, ha⟩
  · intro level q h1 h2
    simp only [fors.fold.closure.Insts.CoreOpsFunctionFnPairU32U32Tweak.call]
    step*
  rw [ha, Blincs.quadFold16]
  simp [*]

/-- `wots::fold` is `QuadFold64` on the 64 chain end nodes. The three conditions are the field
ranges of the hypertree address. -/
theorem wots.fold.spec (hr : HashRefines p) (public_seed : Array U8 32#usize)
    (ends : Array (Array U8 16#usize) 64#usize) (address : tweak.HtAddress)
    (h1 : address.layer.val < 3) (h2 : address.tree.val < 2 ^ 22) (h3 : address.leaf.val < 2 ^ 14) :
    wots.fold public_seed ends address
      ⦃ a _ => bytesOf a =
        Blincs.quadFold64 p (bytesOf public_seed) (ends.val.map bytesOf).toArray
          address.layer.val address.tree.val address.leaf.val ⦄ := by
  unfold wots.fold
  step*
  step with merkle.quad_fold.spec64 _ hr
    (Blincs.tWq address.layer.val address.tree.val address.leaf.val) as ⟨a, s1, hs1, ha⟩
  · intro level q h1 h2
    simp only [wots.fold.closure.Insts.CoreOpsFunctionFnPairU32U32Tweak.call]
    step*
  rw [ha, Blincs.quadFold64]
  simp [*]

end blincs_ref
