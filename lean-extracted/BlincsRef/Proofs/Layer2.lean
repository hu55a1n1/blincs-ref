import BlincsRef.Proofs.Treehash
import BlincsRef.Proofs.Tweak
import Blincs.Hypertree

/-! # The helper functions of `src/hazmat.rs`

The Rust functions are `HMin::node_count`, `Layer2::root`, `Layer2::h_min`, `Layer2::node`,
`slot` and `split_seed`. The specification items are `Blincs.topHeapSlot` and `Blincs.Cache` in
`lean/Blincs/Hypertree.lean`.

The translation has no function for `Layer2::new`: the roots of the extraction do not reach it.
`Layer2Valid` states the condition that `Layer2::new` checks. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

/-- `1usize << k` is `2^k` for `k ≤ 15`. -/
theorem one_shl_usize (k : Nat) (hk : k ≤ 15) : 1 <<< k % Usize.size = 2 ^ k := by
  have h : 2 ^ k ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hk
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem lt_numBits {k : Nat} (hk : k ≤ 15) : k < System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> omega

/-- The index of a leaf at height `h` is below `2^(14 - h)`. -/
theorem shr_lt_pow14 {g h : Nat} (hg : g < 2 ^ 14) (hh : h ≤ 14) : g >>> h < 2 ^ (14 - h) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
    show 14 - h + h = 14 by omega]
  exact hg

/-- `HMin::node_count` returns `2^(15 - h_min) - 1`, for `h_min ≤ 14`. -/
theorem hazmat.HMin.node_count.spec (h_min : hazmat.HMin) (h : h_min.val ≤ 14) :
    hazmat.HMin.node_count h_min ⦃ r => r.val = 2 ^ (15 - h_min.val) - 1 ⦄ := by
  unfold hazmat.HMin.node_count
  simp only [params.TOP_HEIGHT_eq]
  step*
  · exact lt_numBits (by scalar_tac)
  · have hi3 : i3.val = 15 - h_min.val := by scalar_tac
    have := Nat.two_pow_pos (15 - h_min.val)
    rw [i4_post, hi3, one_shl_usize _ (by omega)]
    scalar_tac
  · have hi3 : i3.val = 15 - h_min.val := by scalar_tac
    rw [r_post, i4_post, hi3, one_shl_usize _ (by omega)]

/-- `slot(height, index)` returns the index `top_heap_slot(height, index) - 1` of the compact
layout, for a node `(height, index)` of the layer-2 tree. -/
theorem hazmat.slot.spec (height index : U32) (hh : height.val ≤ 14)
    (hi : index.val < 2 ^ (14 - height.val)) :
    hazmat.slot height index ⦃ r => r.val = Blincs.topHeapSlot height.val index.val - 1 ⦄ := by
  have h14 : 2 ^ (14 - height.val) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos := Nat.two_pow_pos (14 - height.val)
  unfold hazmat.slot
  simp only [params.TOP_HEIGHT_eq]
  step*
  · exact lt_numBits (by scalar_tac)
  · rw [i2_post, i1_post, one_shl_usize _ (by omega)]
    scalar_tac
  · rw [i4_post, i2_post, i1_post, one_shl_usize _ (by omega)]
    scalar_tac
  · rw [r_post, i4_post, i2_post, i1_post, one_shl_usize _ (by omega), Blincs.topHeapSlot]
    scalar_tac

/-- The condition that `Layer2::new` checks: the slice holds the `2^(15 - hmin) - 1` nodes of a
compact cache for `hmin`, and `hmin ≤ 14`. -/
def Layer2Valid (layer2 : hazmat.Layer2) (hmin : Nat) : Prop :=
  hmin ≤ 14 ∧ layer2.length + 1 = 2 ^ (15 - hmin)

theorem Layer2Valid.length_pos {layer2 : hazmat.Layer2} {hmin : Nat} (hv : Layer2Valid layer2 hmin) :
    0 < layer2.length := by
  have : 2 ^ 1 ≤ 2 ^ (15 - hmin) := Nat.pow_le_pow_right (by decide) (by have := hv.1; omega)
  have := hv.2
  omega

/-- The slot of a node of a height that the slice covers is inside the slice. -/
theorem Layer2Valid.slot_lt {layer2 : hazmat.Layer2} {hmin : Nat} (hv : Layer2Valid layer2 hmin)
    {h u : Nat} (h1 : hmin ≤ h) (h2 : h ≤ 14) (hu : u < 2 ^ (14 - h)) :
    Blincs.topHeapSlot h u - 1 < layer2.length := by
  have hle : 2 ^ (14 - h + 1) ≤ 2 ^ (15 - hmin) := Nat.pow_le_pow_right (by decide) (by omega)
  have := hv.2
  rw [Nat.pow_succ] at hle
  simp only [Blincs.topHeapSlot]
  omega

/-- `Layer2::root` returns the first node. -/
theorem hazmat.Layer2.root.spec (layer2 : hazmat.Layer2) (h : 0 < layer2.length) :
    hazmat.Layer2.root layer2 ⦃ r => r = layer2.val[0]! ⦄ := by
  unfold hazmat.Layer2.root
  step as ⟨r, hr⟩
  rw [hr, getElem!_pos layer2.val 0 h]

/-- `Layer2::h_min` returns `hmin` for a valid slice. -/
theorem hazmat.Layer2.h_min.spec (layer2 : hazmat.Layer2) (hmin : Nat)
    (hv : Layer2Valid layer2 hmin) :
    hazmat.Layer2.h_min layer2 ⦃ h => h.val = hmin ⦄ := by
  obtain ⟨h1, h2⟩ := hv
  unfold hazmat.Layer2.h_min
  simp only [params.TOP_HEIGHT_eq]
  have hle : 2 ^ (15 - hmin) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
  step as ⟨i1, i1_post⟩
  step as ⟨i3, i3_post⟩
  have hi3 : i3.val = 2 ^ (15 - hmin) := by
    rw [i3_post, ← h2]
    simp
  have hlog : core.num.Usize.ilog2 i3 ⦃ r => r.val = 15 - hmin ⦄ := by
    unfold core.num.Usize.ilog2
    have hpos := Nat.two_pow_pos (15 - hmin)
    rw [dite_eq_right (by omega)]
    simp only [WP.spec_ok, U32.ofNatCore_val_eq, hi3, Nat.log2_two_pow]
  step with hlog as ⟨i4, i4_post⟩
  step*

/-- `Layer2::node(height, index)` returns the node at the index `top_heap_slot - 1`, for a valid
slice and a node of a height that the slice covers.

`h1`, `h2` and `hi` are the conditions of the `debug_assert!`. -/
theorem hazmat.Layer2.node.spec (layer2 : hazmat.Layer2) (hmin : Nat) (height index : U32)
    (hv : Layer2Valid layer2 hmin) (h1 : hmin ≤ height.val) (h2 : height.val ≤ 14)
    (hi : index.val < 2 ^ (14 - height.val)) :
    hazmat.Layer2.node layer2 height index
      ⦃ r => r = layer2.val[Blincs.topHeapSlot height.val index.val - 1]! ⦄ := by
  unfold hazmat.Layer2.node
  simp only [params.TOP_HEIGHT_eq]
  step with hazmat.Layer2.h_min.spec layer2 hmin hv as ⟨h, h_post⟩
  step*
  · have : i3.val = 2 ^ (14 - height.val) := by
      rw [i3_post, i2_post, one_shl_mod _ (by omega)]
    scalar_tac
  step with hazmat.slot.spec height index h2 hi as ⟨i4, i4_post⟩
  have hlt := hv.slot_lt h1 h2 hi
  step as ⟨r, hr⟩
  simp only [hr, i4_post]
  rw [getElem!_pos layer2.val _ hlt]

/-! ## The bytes of a slice of nodes -/

/-- The byte string of a slice of nodes: the concatenation of the nodes. This is the byte string
of a compact layer-2 cache. -/
def nodesBytes (l : List (Array U8 16#usize)) : ByteArray := bytesOfList (l.flatMap (·.val))

theorem nodesBytes_size (l : List (Array U8 16#usize)) : (nodesBytes l).size = 16 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [nodesBytes, bytesOfList_size, List.flatMap_cons, List.length_append,
      List.length_cons] at ih ⊢
    have : a.val.length = 16 := by simp
    omega

theorem chunk16_flatMap (l : List (Array U8 16#usize)) (i : Nat) (hi : i < l.length) :
    chunk16 (l.flatMap (·.val)) i = l[i]!.val := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    have ha : a.val.length = 16 := by simp
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [chunk16, Nat.mul_zero, List.drop_zero, List.getElem!_cons_zero]
      exact List.take_left' ha
    | succ i =>
      rw [List.getElem!_cons_succ, ← ih i (by simpa using hi), chunk16, chunk16,
        show 16 * (i + 1) = a.val.length + 16 * i by omega, List.drop_append,
        List.drop_of_length_le (by omega), List.nil_append, Nat.add_sub_cancel_left]

/-- Node `i` of the byte string of a slice of nodes is the bytes of item `i`. -/
theorem node16_nodesBytes (l : List (Array U8 16#usize)) (i : Nat) (hi : i < l.length) :
    Blincs.node16 (nodesBytes l) i = bytesOf l[i]! := by
  rw [nodesBytes, ← bytesOfList_chunk16, chunk16_flatMap l i hi, bytesOf_eq]

/-- The cache of the specification that a valid slice of nodes holds. -/
def layer2Cache (layer2 : hazmat.Layer2) (hmin : Nat) : Blincs.Cache :=
  ⟨hmin, nodesBytes layer2.val⟩

/-- The node `(h, u)` of the cache of a valid slice is the item at the index
`top_heap_slot(h, u) - 1`. -/
theorem layer2Cache_node (layer2 : hazmat.Layer2) (hmin h u : Nat) (hv : Layer2Valid layer2 hmin)
    (h1 : hmin ≤ h) (h2 : h ≤ 14) (hu : u < 2 ^ (14 - h)) :
    (layer2Cache layer2 hmin).node h u = bytesOf layer2.val[Blincs.topHeapSlot h u - 1]! := by
  simp only [layer2Cache, Blincs.Cache.node]
  exact node16_nodesBytes _ _ (hv.slot_lt h1 h2 hu)

/-- `Cache.ofBytes` reads the cache of a valid slice from its bytes. -/
theorem cache_ofBytes (layer2 : hazmat.Layer2) (hmin : Nat) (hv : Layer2Valid layer2 hmin) :
    Blincs.Cache.ofBytes (nodesBytes layer2.val) = some (layer2Cache layer2 hmin) := by
  obtain ⟨h1, h2⟩ := hv
  have hsz : (nodesBytes layer2.val).size = 16 * (2 ^ (15 - hmin) - 1) := by
    rw [nodesBytes_size, ← h2]
    rfl
  have huniq : ∀ k, k < 15 → 16 * (2 ^ (15 - hmin) - 1) = 16 * (2 ^ (15 - k) - 1) → k = hmin := by
    intro k hk he
    have hp1 := Nat.two_pow_pos (15 - hmin)
    have hp2 := Nat.two_pow_pos (15 - k)
    have : 2 ^ (15 - hmin) = 2 ^ (15 - k) := by omega
    have := Nat.pow_right_injective (Nat.le_refl 2) this
    omega
  simp only [Blincs.Cache.ofBytes, layer2Cache, hsz]
  have hfind : (List.range 15).find? (fun k => decide (16 * (2 ^ (15 - hmin) - 1) =
      16 * (2 ^ (15 - k) - 1))) = some hmin := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp, hmin, by simpa using (show hmin < 15 by omega), by simp, ?_⟩
    intro j hj
    have : ¬ (16 * (2 ^ (15 - hmin) - 1) = 16 * (2 ^ (15 - j) - 1)) := by
      intro he
      have := huniq j (by omega) he
      omega
    simpa using this
  rw [hfind]
  rfl

/-! ## `split_seed` -/

/-- `split_seed` returns `sk_seed = seed[0:32)` and `P = seed[32:64)`. -/
theorem hazmat.split_seed.spec (seed : Array U8 64#usize) :
    hazmat.split_seed seed ⦃ sk_seed public_seed =>
      bytesOf sk_seed = (bytesOf seed).extract 0 32 ∧
      bytesOf public_seed = (bytesOf seed).extract 32 64 ⦄ := by
  have hl : seed.val.length = 64 := by simp
  unfold hazmat.split_seed
  step as ⟨s, hs⟩
  have hsv : s.val = seed.val := by rw [hs]; simp [Array.to_slice]
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b : Array U8 32#usize, (core.slice.chunksExact 32#usize s.val).1 = [a, b] ∧
      a.val = seed.val.take 32 ∧ b.val = (seed.val.drop 32).take 32 := by
    rw [hsv]
    unfold core.slice.chunksExact
    rw [dite_eq_left (by simp [hl])]
    unfold core.slice.chunksExact
    rw [dite_eq_left (by simp [hl])]
    unfold core.slice.chunksExact
    rw [dite_eq_right (by simp [hl])]
    exact ⟨_, _, rfl, by simp [Array.make], by simp [Array.make]⟩
  unfold core.slice.Slice.as_chunks
  simp only [show ¬ (32#usize).val = 0 by decide, ↓reduceIte]
  step as ⟨a1, a1_post⟩
  step as ⟨a2, a2_post⟩
  have hv : ∀ h, (Slice.from (core.slice.chunksExact 32#usize s.val).1 h).val = [a, b] :=
    fun h => by rw [Slice.from_val, hab]
  simp only [hv, List.getElem_cons_zero, List.getElem_cons_succ] at a1_post a2_post
  simp only [bytesOf_eq, bytesOfList_extract, a1_post, a2_post, ha, hb]
  simp
