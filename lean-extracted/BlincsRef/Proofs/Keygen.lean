import BlincsRef.Proofs.Layer2
import BlincsRef.Proofs.WotsCapture
import BlincsRef.Proofs.QuadFold
import Blincs.Scheme

/-! # `hazmat::keygen` agrees with `KeyGen_internal` of the specification

The Rust functions are `keygen` and `build_layer2` in `src/hazmat.rs`. The specification
function is `Blincs.keyGenInternal` in `lean/Blincs/Scheme.lean`. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

variable {p : Blincs.Prims}

/-! ## Arithmetic of the compact layout -/

/-- The slots of two heights are different. -/
theorem slot_lt_of_height_lt {h h' u u' : Nat} (hlt : h < h') (hh : h' ≤ 14)
    (hu' : u' < 2 ^ (14 - h')) :
    Blincs.topHeapSlot h' u' - 1 < Blincs.topHeapSlot h u - 1 := by
  have h1 : 2 ^ (14 - h' + 1) ≤ 2 ^ (14 - h) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp := Nat.two_pow_pos (14 - h')
  rw [Nat.pow_succ] at h1
  simp only [Blincs.topHeapSlot]
  omega

/-- The slot is injective on the nodes of the tree. -/
theorem slot_inj {h h' u u' : Nat} (hh : h ≤ 14) (hh' : h' ≤ 14) (hu : u < 2 ^ (14 - h))
    (hu' : u' < 2 ^ (14 - h'))
    (he : Blincs.topHeapSlot h u - 1 = Blincs.topHeapSlot h' u' - 1) : h = h' ∧ u = u' := by
  have hheq : h = h' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := slot_lt_of_height_lt (u := u) hlt hh' hu'
      omega
    · have := slot_lt_of_height_lt (u := u') hlt hh hu
      omega
  subst hheq
  have hp := Nat.two_pow_pos (14 - h)
  simp only [Blincs.topHeapSlot] at he
  exact ⟨rfl, by omega⟩

/-! ## The inner loop of `build_layer2`: the copy of the new nodes -/

/-- The inner loop of `build_layer2` for the leaf `leaf`. The loop writes `pending[h]` to the
slot of the node `(h, leaf >>> h)` for each height `h` in `hmin ..= top`. The other nodes do not
change. -/
theorem hazmat.build_layer2_loop0_loop0.spec (pending : Array (Array U8 16#usize) 15#usize)
    (leaf : U32) (iter : core.ops.range.RangeInclusive U32) (nodes : Slice (Array U8 16#usize))
    (hmin top : Nat) (hs : iter.start.val = hmin) (he : iter.end.val = top)
    (hx : iter.exhausted = false) (htop : top ≤ 14) (hleaf : leaf.val < 2 ^ 14)
    (hv : Layer2Valid nodes hmin) :
    hazmat.build_layer2_loop0_loop0 iter nodes pending leaf ⦃ nodes' =>
      nodes'.length = nodes.length ∧
      (∀ h, hmin ≤ h → h ≤ top →
        nodes'.val[Blincs.topHeapSlot h (leaf.val >>> h) - 1]! = pending.val[h]!) ∧
      (∀ i, (∀ h, hmin ≤ h → h ≤ top → i ≠ Blincs.topHeapSlot h (leaf.val >>> h) - 1) →
        nodes'.val[i]! = nodes.val[i]!) ⦄ := by
  unfold hazmat.build_layer2_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : core.ops.range.RangeInclusive U32 × Slice (Array U8 16#usize)) =>
      top + 1 - copyAuthPassed top x.1)
    (inv := fun (it, cur) =>
      it.end.val = top ∧ (it.exhausted = false → hmin ≤ it.start.val) ∧
      cur.length = nodes.length ∧
      (∀ h, hmin ≤ h → h ≤ top → h < copyAuthPassed top it →
        cur.val[Blincs.topHeapSlot h (leaf.val >>> h) - 1]! = pending.val[h]!) ∧
      (∀ i, (∀ h, hmin ≤ h → h ≤ top → h < copyAuthPassed top it →
          i ≠ Blincs.topHeapSlot h (leaf.val >>> h) - 1) →
        cur.val[i]! = nodes.val[i]!))
  · rintro ⟨it, cur⟩ ⟨h1, h2, h3, h4, h5⟩
    simp only
    unfold hazmat.build_layer2_loop0_loop0.body
    step as ⟨o, it1, hpost⟩
    by_cases hdone : it.exhausted = true ∨ it.end.val < it.start.val
    · simp only [hdone, ↓reduceIte] at hpost
      obtain ⟨rfl, -⟩ := hpost
      simp only [WP.spec_ok]
      have hpass : ∀ h, h ≤ top → h < copyAuthPassed top it := by
        intro h hh
        simp only [copyAuthPassed]
        split
        · omega
        · rcases hdone with hd | hd
          · simp_all
          · omega
      exact ⟨h3, fun h hh1 hh2 => h4 h hh1 hh2 (hpass h hh2),
        fun i hi => h5 i (fun h hh1 hh2 _ => hi h hh1 hh2)⟩
    · simp only [hdone, ↓reduceIte] at hpost
      have hnex : it.exhausted = false := by
        by_contra hc
        exact hdone (Or.inl (by simpa using hc))
      have hst : it.start.val ≤ top := by omega
      have hcom : o = some it.start ∧ copyAuthPassed top it1 = it.start.val + 1 ∧
          it1.end.val = top ∧ (it1.exhausted = false → hmin ≤ it1.start.val) := by
        have := h2 hnex
        split at hpost
        · obtain ⟨ho, hs, he, hx⟩ := hpost
          refine ⟨ho, by simp [copyAuthPassed, hx, hs], by rw [he, h1], ?_⟩
          intro _
          omega
        · obtain ⟨ho, hs, he, hx⟩ := hpost
          refine ⟨ho, ?_, by rw [he, h1], by simp [hx]⟩
          simp only [copyAuthPassed, hx, ↓reduceIte]
          omega
      obtain ⟨rfl, hn1, he1, hs1⟩ := hcom
      have hpassed : copyAuthPassed top it = it.start.val := by simp [copyAuthPassed, hnex]
      have hlo : hmin ≤ it.start.val := h2 hnex
      have hidx : leaf.val >>> it.start.val < 2 ^ (14 - it.start.val) :=
        shr_lt_pow14 hleaf (by omega)
      have hv' : Layer2Valid cur hmin := ⟨hv.1, by rw [h3]; exact hv.2⟩
      have hslt := hv'.slot_lt hlo (show it.start.val ≤ 14 by omega) hidx
      simp only
      step as ⟨i, hi⟩
      step as ⟨a, ha⟩
      step as ⟨i1, hi1⟩
      step with hazmat.slot.spec it.start i1 (by omega) (by rw [hi1]; exact hidx) as ⟨i2, hi2⟩
      rw [hi1] at hi2
      step as ⟨s, hs'⟩
      have hiv : i.val = it.start.val := by
        rw [hi]
        scalar_tac
      have hpl : it.start.val < pending.val.length := by scalar_tac
      have hav : a = pending.val[it.start.val]! := by
        rw [ha, getElem!_pos pending.val it.start.val hpl]
        simp [hiv]
      have hsl : Blincs.topHeapSlot it.start.val (leaf.val >>> it.start.val) - 1 <
          cur.val.length := hslt
      refine ⟨he1, hs1, by rw [hs']; simpa using h3, ?_, ?_, by rw [hn1, hpassed]; omega⟩
      · intro h hh1 hh2 hh3
        rw [hn1] at hh3
        rw [hs', Slice.set_val_eq, hi2]
        by_cases hhe : h = it.start.val
        · subst hhe
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hsl, Option.getD_some]
          simpa [List.getElem!_eq_getElem?_getD] using hav
        · have hne : Blincs.topHeapSlot it.start.val (leaf.val >>> it.start.val) - 1 ≠
              Blincs.topHeapSlot h (leaf.val >>> h) - 1 := by
            have := slot_lt_of_height_lt (u := leaf.val >>> h) (show h < it.start.val by omega)
              (by omega) hidx
            omega
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne hne]
          simpa [List.getElem!_eq_getElem?_getD] using h4 h hh1 hh2 (by rw [hpassed]; omega)
      · intro j hj
        have hne := hj it.start.val hlo hst (by rw [hn1]; omega)
        rw [hs', Slice.set_val_eq, hi2]
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]
        simpa [List.getElem!_eq_getElem?_getD] using
          h5 j (fun h hh1 hh2 hh3 => hj h hh1 hh2 (by rw [hn1]; rw [hpassed] at hh3; omega))
  · dsimp only
    refine ⟨he, fun _ => by omega, rfl, ?_, ?_⟩
    · intro h hh1 hh2 hh3
      simp only [copyAuthPassed, hx] at hh3
      simp at hh3
      omega
    · intro i _
      rfl

/-! ## The `pending` array of a pass over a whole tree -/

/-- The condition `hpend` of `merkle.treehash_step.spec` for the leaf `off` of a whole tree. -/
theorem pend_pre {T : Nat → Nat → ByteArray} {H off : Nat}
    {pending : Array (Array U8 16#usize) 15#usize}
    (hp : ∀ h ≤ H, 2 ^ h ≤ off → bytesOf pending.val[h]! = T h (off / 2 ^ h - 1)) :
    ∀ h < H, off % 2 ^ (h + 1) = 2 ^ (h + 1) - 1 →
      bytesOf pending.val[h]! = T h (off >>> h - 1) := by
  intro h hh hones
  have h1 := Nat.mod_le off (2 ^ (h + 1))
  have hP := Nat.two_pow_pos h
  rw [Nat.pow_succ] at hones h1
  rw [hp h (by omega) (by omega), Nat.shiftRight_eq_div_pow]

/-- `treehash_step` for the leaf `off` keeps the property of `pending`. -/
theorem pend_step {T : Nat → Nat → ByteArray} {H off top : Nat}
    {pending pending' : Array (Array U8 16#usize) 15#usize}
    (hp : ∀ h ≤ H, 2 ^ h ≤ off → bytesOf pending.val[h]! = T h (off / 2 ^ h - 1))
    (hs : TreehashStepPost T H off pending pending' top) :
    ∀ h ≤ H, 2 ^ h ≤ off + 1 → bytesOf pending'.val[h]! = T h ((off + 1) / 2 ^ h - 1) := by
  intro h hh hle
  by_cases hht : h ≤ top
  · rw [hs.nodes h hht, Nat.shiftRight_eq_div_pow, div_succ_of_ones (ones_mono hht hs.ones),
      Nat.add_sub_cancel]
  · have hbit0 : (off >>> top) % 2 = 0 := hs.stop.resolve_left (by omega)
    have hnot : off % 2 ^ h ≠ 2 ^ h - 1 := by
      intro hc
      have := ones_bit (show top < h by omega) hc
      omega
    rw [hs.rest h (by omega), div_succ_of_not_ones hnot]
    apply hp h hh
    by_contra hlt
    apply hnot
    have hP := Nat.two_pow_pos h
    rw [show off = 2 ^ h - 1 by omega, Nat.mod_eq_of_lt (by omega)]

/-! ## The outer loop of `build_layer2` -/

/-- The nodes of the layer-2 tree of the key `(sk_seed, P)`. -/
def layer2Node (p : Blincs.Prims) (skSeed P : ByteArray) : Nat → Nat → ByteArray :=
  treeNode (fun h u blk => p.xof16 P blk (Blincs.tHt 2 0 h u))
    (fun g => Blincs.wotsPk p skSeed P 2 0 g)

/-- The outer loop of `build_layer2` writes each node `(h, u)` of the layer-2 tree, for the
heights `h_min ..= 14`, to its slot. -/
theorem hazmat.build_layer2_loop0.spec (hr : HashRefines p)
    (sk_seed public_seed : Array U8 32#usize) (h_min : hazmat.HMin)
    (nodes : Slice (Array U8 16#usize)) (pending : Array (Array U8 16#usize) 15#usize)
    (iter : core.ops.range.Range U32) (hs : iter.start.val = 0) (he : iter.end.val = 2 ^ 14)
    (hv : Layer2Valid nodes h_min.val) :
    hazmat.build_layer2_loop0 14#u32 iter h_min nodes sk_seed public_seed pending ⦃ nodes' =>
      nodes'.length = nodes.length ∧
      ∀ h u, h_min.val ≤ h → h ≤ 14 → u < 2 ^ (14 - h) →
        bytesOf nodes'.val[Blincs.topHeapSlot h u - 1]! =
          layer2Node p (bytesOf sk_seed) (bytesOf public_seed) h u ⦄ := by
  unfold hazmat.build_layer2_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : core.ops.range.Range U32 × hazmat.HMin × Slice (Array U8 16#usize) ×
      Array (Array U8 16#usize) 15#usize) => 2 ^ 14 - x.1.start.val)
    (inv := fun (it, hm, cur, pend) =>
      it.end.val = 2 ^ 14 ∧ it.start.val ≤ 2 ^ 14 ∧ hm = h_min ∧ cur.length = nodes.length ∧
      (∀ h ≤ 14, 2 ^ h ≤ it.start.val → bytesOf pend.val[h]! =
        layer2Node p (bytesOf sk_seed) (bytesOf public_seed) h (it.start.val / 2 ^ h - 1)) ∧
      (∀ h u, h_min.val ≤ h → h ≤ 14 → (u + 1) * 2 ^ h ≤ it.start.val →
        bytesOf cur.val[Blincs.topHeapSlot h u - 1]! =
          layer2Node p (bytesOf sk_seed) (bytesOf public_seed) h u))
  · rintro ⟨it, hm, cur, pend⟩ ⟨h1, h2, rfl, h3, h4, h5⟩
    simp only
    unfold hazmat.build_layer2_loop0.body
    step as ⟨o, it1, hcase, hend1⟩
    split at hcase
    · obtain ⟨rfl, hs1⟩ := hcase
      have hlt : it.start.val < 2 ^ 14 := by omega
      simp only
      step with wots.public_key.spec hr (wots.fold.spec hr) as ⟨leaf_node, hln⟩
      step with merkle.treehash_step.spec (T0 := hazmat.build_layer2.closure)
        hazmat.build_layer2.closure.Insts.CoreOpsFunctionFnPairU32U32Tweak hr
        (Blincs.tHt 2 0) (fun g => Blincs.wotsPk p (bytesOf sk_seed) (bytesOf public_seed) 2 0 g)
        as ⟨top, pending1, hstep⟩
      · exact pend_pre h4
      · intro h u hh1 hh2 hu
        simp only [hazmat.build_layer2.closure.Insts.CoreOpsFunctionFnPairU32U32Tweak.call]
        step with tweak.ht_node.spec as ⟨t, ht, htb⟩
        · rw [hu]
          exact shr_lt_pow14 hlt hh2
        exact ⟨ht, htb⟩
      have hstep' : TreehashStepPost (layer2Node p (bytesOf sk_seed) (bytesOf public_seed)) 14
          it.start.val pend pending1 top.val := hstep
      have hv' : Layer2Valid cur hm.val := ⟨hv.1, by rw [h3]; exact hv.2⟩
      simp only [lift]
      step as ⟨iter2, hi2s, hi2e, hi2x⟩
      step with hazmat.build_layer2_loop0_loop0.spec pending1 it.start iter2 cur hm.val top.val
        as ⟨nodes1, hn1, hn2, hn3⟩
      · exact hstep'.top_le
      refine ⟨by rw [hend1]; exact h1, by omega, by rw [hn1]; exact h3,
        ?_, ?_, by omega⟩
      · rw [hs1]
        exact pend_step h4 hstep'
      · intro h u hh1 hh2 hu
        rw [hs1] at hu
        have hP := Nat.two_pow_pos h
        have e14 : 2 ^ (14 - h) * 2 ^ h = 2 ^ 14 := by
          rw [← Nat.pow_add, show 14 - h + h = 14 by omega]
        have eu : (u + 1) * 2 ^ h = u * 2 ^ h + 2 ^ h := by ring
        have hu14 : u < 2 ^ (14 - h) := by
          by_contra hc
          have := Nat.mul_le_mul_right (2 ^ h) (Nat.le_of_not_lt hc)
          omega
        by_cases hold : (u + 1) * 2 ^ h ≤ it.start.val
        · rw [hn3 _ ?_]
          · exact h5 h u hh1 hh2 hold
          · intro h' hh1' hh2' heq
            obtain ⟨rfl, rfl⟩ := slot_inj hh2 (by have := hstep'.top_le; omega) hu14
              (shr_lt_pow14 hlt (by have := hstep'.top_le; omega)) heq
            rw [Nat.shiftRight_eq_div_pow] at hold
            have := Nat.lt_mul_div_succ it.start.val hP
            rw [Nat.mul_comm] at this
            omega
        · have hdiv : it.start.val / 2 ^ h = u := by
            apply Nat.div_eq_of_lt_le <;> omega
          have hmod : it.start.val % 2 ^ h = 2 ^ h - 1 := by
            have h1 := Nat.div_add_mod it.start.val (2 ^ h)
            rw [hdiv, Nat.mul_comm] at h1
            omega
          have hht : h ≤ top.val := by
            by_contra hht
            have hbit0 : (it.start.val >>> top.val) % 2 = 0 :=
              hstep'.stop.resolve_left (by omega)
            have := ones_bit (show top.val < h by omega) hmod
            omega
          have hsh : it.start.val >>> h = u := by rw [Nat.shiftRight_eq_div_pow, hdiv]
          have := hn2 h hh1 hht
          rw [hsh] at this
          rw [this, hstep'.nodes h hht, hsh]
    · obtain ⟨rfl, hs1⟩ := hcase
      simp only [WP.spec_ok]
      have hfull : it.start.val = 2 ^ 14 := by omega
      refine ⟨h3, ?_⟩
      intro h u hh1 hh2 hu
      apply h5 h u hh1 hh2
      rw [hfull, ← show 2 ^ (14 - h) * 2 ^ h = 2 ^ 14 by
        rw [← Nat.pow_add, show 14 - h + h = 14 by omega]]
      exact Nat.mul_le_mul_right _ hu
  · dsimp only
    refine ⟨he, by omega, rfl, rfl, ?_, ?_⟩
    · intro h _ hle
      have := Nat.two_pow_pos h
      omega
    · intro h u _ _ hle
      have := Nat.two_pow_pos h
      have eu : (u + 1) * 2 ^ h = u * 2 ^ h + 2 ^ h := by ring
      omega

/-! ## The bytes of the compact cache -/

theorem concat_foldl (acc : ByteArray) (bs : List ByteArray) :
    bs.foldl (· ++ ·) acc = acc ++ bs.foldl (· ++ ·) ByteArray.empty := by
  induction bs generalizing acc with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rw [ih (acc ++ b), ih (ByteArray.empty ++ b)]
    simp [ByteArray.append_assoc]

theorem concat_cons (b : ByteArray) (bs : List ByteArray) :
    Blincs.concat (b :: bs) = b ++ Blincs.concat bs := by
  rw [Blincs.concat, List.foldl_cons, concat_foldl]
  simp [Blincs.concat]

theorem concat_append (xs ys : List ByteArray) :
    Blincs.concat (xs ++ ys) = Blincs.concat xs ++ Blincs.concat ys := by
  induction xs with
  | nil => simp [Blincs.concat]
  | cons a xs ih => rw [List.cons_append, concat_cons, concat_cons, ih, ByteArray.append_assoc]

theorem concat_flatMap {α : Type} (L : List α) (f : α → List ByteArray) :
    Blincs.concat (L.flatMap f) = Blincs.concat (L.map fun x => Blincs.concat (f x)) := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, concat_append, ih, List.map_cons, concat_cons]

/-- The byte string of a slice of nodes is the concatenation of the nodes. -/
theorem nodesBytes_eq_concat (l : List (Array U8 16#usize)) :
    nodesBytes l = Blincs.concat (l.map bytesOf) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, concat_cons, ← ih, nodesBytes, nodesBytes, List.flatMap_cons,
      bytesOfList_append, bytesOf_eq]

/-- A slice of nodes in the compact layout holds the bytes of the compact cache of the
specification, when each node `(h, u)` of the slice is node `u` of level `h`. -/
theorem nodesBytes_eq_cacheBytes (levels : _root_.Array (_root_.Array ByteArray))
    (l : List (Array U8 16#usize)) (hmin : Nat) (hm : hmin ≤ 14)
    (hlen : l.length + 1 = 2 ^ (15 - hmin))
    (hsz : ∀ h, hmin ≤ h → h ≤ 14 → levels[h]!.size = 2 ^ (14 - h))
    (hnode : ∀ h u, hmin ≤ h → h ≤ 14 → u < 2 ^ (14 - h) →
      bytesOf l[Blincs.topHeapSlot h u - 1]! = (levels[h]!)[u]!) :
    nodesBytes l = Blincs.cacheBytes levels hmin := by
  have key : ∀ k, k ≤ 15 - hmin → (l.take (2 ^ k - 1)).map bytesOf =
      ((List.range' (15 - k) k).reverse).flatMap (fun h => levels[h]!.toList) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hP := Nat.two_pow_pos k
      have hle : 2 ^ (k + 1) ≤ 2 ^ (15 - hmin) := Nat.pow_le_pow_right (by decide) hk
      rw [Nat.pow_succ] at hle
      rw [show 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k by rw [Nat.pow_succ]; omega, List.take_add,
        List.map_append, ih (by omega), show 15 - (k + 1) = 14 - k by omega, List.range'_succ,
        show 14 - k + 1 = 15 - k by omega, List.reverse_cons, List.flatMap_append,
        List.flatMap_singleton]
      congr 1
      have hs := hsz (14 - k) (by omega) (by omega)
      rw [show 14 - (14 - k) = k by omega] at hs
      apply List.ext_getElem
      · simp only [List.length_map, List.length_take, List.length_drop, Array.length_toList, hs]
        omega
      · intro u hu1 hu2
        simp only [Array.length_toList, hs] at hu2
        have := hnode (14 - k) u (by omega) (by omega)
          (by rw [show 14 - (14 - k) = k by omega]; exact hu2)
        simp only [Blincs.topHeapSlot, show 14 - (14 - k) = k by omega] at this
        rw [getElem!_pos l _ (by omega), getElem!_pos levels[14 - k]! u (by omega)] at this
        simp only [List.getElem_map, List.getElem_take, List.getElem_drop, Array.getElem_toList]
        rw [← this]
        congr 2
        omega
  have := key (15 - hmin) (Nat.le_refl _)
  rw [show 2 ^ (15 - hmin) - 1 = l.length by omega, List.take_length,
    show 15 - (15 - hmin) = hmin by omega] at this
  rw [nodesBytes_eq_concat, this, concat_flatMap, Blincs.cacheBytes]

/-! ## `build_layer2` and `keygen` -/

/-- The leaves of the layer-2 tree of the specification. -/
theorem layer2Tree_levels (skSeed P : ByteArray) (h u : Nat) (hh : h ≤ 14)
    (hu : u < 2 ^ (14 - h)) :
    ((Blincs.layer2Tree p skSeed P)[h]!).size = 2 ^ (14 - h) ∧
    ((Blincs.layer2Tree p skSeed P)[h]!)[u]! = layer2Node p skSeed P h u := by
  have hsize : (_root_.Array.ofFn (n := 2 ^ 14) fun leaf =>
      Blincs.wotsPk p skSeed P 2 0 leaf.val).size = 2 ^ 14 := by simp
  have h1 := (merkleLevels_treeNode (Blincs.htNode p P 2 0) _ 14 0 hsize (Nat.dvd_zero _) h hh).1
  have h2 := merkleLevels_treeNode_zero (Blincs.htNode p P 2 0) _ 14 hsize h u hh hu
  simp only [Nat.zero_shiftRight, Nat.zero_add] at h1
  refine ⟨h1, ?_⟩
  rw [Blincs.layer2Tree, h2, layer2Node]
  show treeNode (Blincs.htNode p P 2 0) _ h u = treeNode (Blincs.htNode p P 2 0) _ h u
  apply treeNode_congr
  intro g _ hg
  have e14 : 2 ^ (14 - h) * 2 ^ h = 2 ^ 14 := by
    rw [← Nat.pow_add, show 14 - h + h = 14 by omega]
  have := Nat.mul_le_mul_right (2 ^ h) (show u + 1 ≤ 2 ^ (14 - h) by omega)
  have hg14 : g < 2 ^ 14 := by omega
  rw [getElem!_pos _ g (by simpa using hg14), Array.getElem_ofFn]

/-- `build_layer2` writes the compact cache of the specification for `h_min` to `nodes`. The
first node is the root of the layer-2 tree.

- `hr`: the Rust hash functions compute the primitives `p`.
- `hv`: `h_min ≤ 14`, and `nodes` has `h_min.node_count()` items. The second part is the
  condition of the `debug_assert_eq!`. -/
theorem hazmat.build_layer2.spec (hr : HashRefines p) (seed : Array U8 64#usize)
    (h_min : hazmat.HMin) (nodes : Slice (Array U8 16#usize))
    (hv : Layer2Valid nodes h_min.val) :
    hazmat.build_layer2 seed h_min nodes ⦃ nodes' =>
      nodes'.length = nodes.length ∧
      bytesOf nodes'.val[0]! = ((Blincs.layer2Tree p ((bytesOf seed).extract 0 32)
        ((bytesOf seed).extract 32 64))[14]!)[0]! ∧
      nodesBytes nodes'.val = Blincs.cacheBytes (Blincs.layer2Tree p ((bytesOf seed).extract 0 32)
        ((bytesOf seed).extract 32 64)) h_min.val ⦄ := by
  have hlen := hv.2
  have hpos := Nat.two_pow_pos (15 - h_min.val)
  unfold hazmat.build_layer2
  step with hazmat.HMin.node_count.spec h_min hv.1 as ⟨rv, hrv⟩
  have hlv : (Slice.len nodes).val = nodes.length := by simp
  step
  step with hazmat.split_seed.spec as ⟨sk_seed, public_seed, hsk, hpk⟩
  simp only [params.TOP_HEIGHT_eq]
  step as ⟨i1, hi1⟩
  step with hazmat.build_layer2_loop0.spec hr sk_seed public_seed h_min nodes as ⟨nodes', hl, hn⟩
  rw [hsk, hpk] at hn
  have hv' : nodes'.val.length + 1 = 2 ^ (15 - h_min.val) := by
    have : nodes'.val.length = nodes'.length := rfl
    rw [this, hl]
    exact hlen
  refine ⟨hl, ?_, ?_⟩
  · have := hn 14 0 hv.1 (Nat.le_refl _) (by simp)
    rw [(layer2Tree_levels _ _ 14 0 (Nat.le_refl _) (by simp)).2, ← this]
    rfl
  · apply nodesBytes_eq_cacheBytes _ _ _ hv.1 hv'
    · intro h _ hh
      exact (layer2Tree_levels _ _ h 0 hh (Nat.two_pow_pos _)).1
    · intro h u hh1 hh2 hu
      rw [(layer2Tree_levels _ _ h u hh2 hu).2]
      exact hn h u hh1 hh2 hu

/-- `keygen` agrees with `KeyGen_internal` of the specification.

For a buffer of `h_min.node_count()` nodes, the function returns `Ok`. The specification gives
the verifying key `P ∥ layer2[0]` and the compact cache `layer2` for `h_min`. For a buffer of a
different length, the function returns the length error and keeps the buffer.

- `hr`: the Rust hash functions compute the primitives `p`.
- `h`: `h_min ≤ 14`. The type `HMin` of the Rust crate has this invariant. -/
theorem hazmat.keygen.spec (hr : HashRefines p) (seed : Array U8 64#usize)
    (h_min : hazmat.HMin) (layer2 : Slice (Array U8 16#usize)) (h : h_min.val ≤ 14) :
    hazmat.keygen seed h_min layer2 ⦃ r layer2' =>
      if layer2.length = 2 ^ (15 - h_min.val) - 1 then
        r = core.result.Result.Ok () ∧ layer2'.length = layer2.length ∧
        Blincs.keyGenInternal p (bytesOf seed) h_min.val =
          some ((bytesOf seed).extract 32 64 ++ bytesOf layer2'.val[0]!, nodesBytes layer2'.val)
      else r = core.result.Result.Err () ∧ layer2' = layer2 ⦄ := by
  have hpos := Nat.two_pow_pos (15 - h_min.val)
  have hlenv : (Slice.len layer2).val = layer2.length := by simp
  unfold hazmat.keygen
  step with hazmat.HMin.node_count.spec h_min h as ⟨i1, hi1⟩
  by_cases hlen : layer2.length = 2 ^ (15 - h_min.val) - 1
  · have heq : Slice.len layer2 = i1 := by scalar_tac
    simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hlen]
    step with hazmat.build_layer2.spec hr seed h_min layer2 ⟨h, by omega⟩ as ⟨layer21, hl, hroot, hbytes⟩
    refine ⟨hl.trans hlen, ?_⟩
    have hsz : (bytesOf seed).size = 64 := by simp [bytesOf_eq]
    simp only [Blincs.keyGenInternal, hsz, ne_eq, not_true_eq_false, ↓reduceIte, hroot, hbytes]
  · have hne : (Slice.len layer2 != i1) = true := by
      rw [bne_iff_ne]
      intro he
      apply hlen
      rw [← hlenv, he, hi1]
    simp only [hne, ↓reduceIte, hlen, WP.spec_ok]
    exact ⟨rfl, rfl⟩

end blincs_ref
