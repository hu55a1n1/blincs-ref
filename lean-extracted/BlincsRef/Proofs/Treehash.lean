import BlincsRef.Proofs.MerkleLevels
import BlincsRef.Proofs.Merkle

/-! # `merkle::treehash_step` and `merkle::copy_auth`

The Rust functions are in `src/merkle.rs`. A treehash pass calls `treehash_step` and then
`copy_auth` for each leaf of a subtree, from left to right. This file gives a specification of
each function, the invariant `PassInv` of the pass and the result of a full pass. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

variable {p : Blincs.Prims}

/-! ## Arithmetic of the leaf index -/

/-- If the low `t` bits of `g` are ones, the low `h` bits are ones for `h ≤ t`. -/
theorem ones_mono {g t h : Nat} (hle : h ≤ t) (ht : g % 2 ^ t = 2 ^ t - 1) :
    g % 2 ^ h = 2 ^ h - 1 := by
  have hd : 2 ^ h ∣ 2 ^ t := Nat.pow_dvd_pow 2 hle
  rw [← Nat.mod_mod_of_dvd g hd, ht]
  obtain ⟨c, hc⟩ := hd
  have hP : 0 < 2 ^ h := Nat.two_pow_pos h
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0] at hc
      have := Nat.two_pow_pos t
      omega
    · exact h0
  have : 2 ^ t - 1 = 2 ^ h * (c - 1) + (2 ^ h - 1) := by
    rw [hc, Nat.mul_sub, Nat.mul_one]
    have : 2 ^ h ≤ 2 ^ h * c := Nat.le_mul_of_pos_right _ hc0
    omega
  rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- One more low bit of `g` is a one. -/
theorem ones_succ {g t : Nat} (ht : g % 2 ^ t = 2 ^ t - 1) (hb : (g >>> t) % 2 = 1) :
    g % 2 ^ (t + 1) = 2 ^ (t + 1) - 1 := by
  rw [Nat.shiftRight_eq_div_pow] at hb
  rw [Nat.mod_pow_succ, ht, hb, Nat.pow_succ]
  have := Nat.two_pow_pos t
  omega

/-- A bit below a run of low ones is a one. -/
theorem ones_bit {g t h : Nat} (hlt : t < h) (hh : g % 2 ^ h = 2 ^ h - 1) : (g >>> t) % 2 = 1 := by
  have h1 := ones_mono (show t + 1 ≤ h by omega) hh
  have h0 := ones_mono (show t ≤ h by omega) hh
  rw [Nat.mod_pow_succ, h0, Nat.pow_succ] at h1
  rw [Nat.shiftRight_eq_div_pow]
  have := Nat.two_pow_pos t
  rcases Nat.mod_two_eq_zero_or_one (g / 2 ^ t) with h2 | h2
  · rw [h2] at h1
    omega
  · exact h2

theorem div_succ_of_ones {g h : Nat} (hh : g % 2 ^ h = 2 ^ h - 1) :
    (g + 1) / 2 ^ h = g / 2 ^ h + 1 := by
  have hP := Nat.two_pow_pos h
  have h1 := Nat.div_add_mod g (2 ^ h)
  have : g + 1 = 2 ^ h * (g / 2 ^ h + 1) := by
    rw [Nat.mul_add]
    omega
  rw [this, Nat.mul_div_cancel_left _ hP]

theorem div_succ_of_not_ones {g h : Nat} (hh : g % 2 ^ h ≠ 2 ^ h - 1) :
    (g + 1) / 2 ^ h = g / 2 ^ h := by
  have hP := Nat.two_pow_pos h
  have h1 := Nat.div_add_mod g (2 ^ h)
  have h2 := Nat.mod_lt g hP
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm]
    omega
  · rw [Nat.add_mul, Nat.mul_comm]
    omega

/-! ## `treehash_step` -/

/-- The result of `treehash_step` for the leaf `g`. `T` gives the nodes of the tree. `top` is
the number of low one bits of `g`, at most `H`. The step stores the nodes `(j, g >>> j)` for
`j ≤ top`. The other entries of `pending` do not change. -/
structure TreehashStepPost (T : Nat → Nat → ByteArray) (H g : Nat)
    (pending pending' : Array (Array U8 16#usize) 15#usize) (top : Nat) : Prop where
  top_le : top ≤ H
  ones : g % 2 ^ top = 2 ^ top - 1
  stop : top = H ∨ (g >>> top) % 2 = 0
  nodes : ∀ j ≤ top, bytesOf pending'.val[j]! = T j (g >>> j)
  rest : ∀ j, top < j → pending'.val[j]! = pending.val[j]!

/-- The loop of `treehash_step`. -/
theorem merkle.treehash_step_loop.spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (U32 × U32) tweak.Tweak) (hr : HashRefines p)
    (tw : Nat → Nat → Nat) (lf : Nat → ByteArray)
    (public_seed : Array U8 32#usize) (pending : Array (Array U8 16#usize) 15#usize)
    (height : U32) (tweak : T0) (leaf : U32) (leaf_node : Array U8 16#usize)
    (hH : height.val ≤ 14)
    (hleaf : bytesOf leaf_node = lf leaf.val)
    (hpend : ∀ h < height.val, leaf.val % 2 ^ (h + 1) = 2 ^ (h + 1) - 1 →
      bytesOf pending.val[h]! =
        treeNode (fun h u blk => p.xof16 (bytesOf public_seed) blk (tw h u)) lf h
          (leaf.val >>> h - 1))
    (htw : ∀ h u : U32, 1 ≤ h.val → h.val ≤ height.val → u.val = leaf.val >>> h.val →
      inst.call tweak (h, u) ⦃ t => t.val = tw h.val u.val ∧ t.val < 2 ^ 58 ⦄) :
    merkle.treehash_step_loop inst public_seed pending height tweak 0#u32 leaf leaf_node
      ⦃ pending1 top node =>
        top.val ≤ height.val ∧ leaf.val % 2 ^ top.val = 2 ^ top.val - 1 ∧
        (top.val = height.val ∨ (leaf.val >>> top.val) % 2 = 0) ∧
        bytesOf node = treeNode (fun h u blk => p.xof16 (bytesOf public_seed) blk (tw h u)) lf
          top.val (leaf.val >>> top.val) ∧
        (∀ j < top.val, bytesOf pending1.val[j]! =
          treeNode (fun h u blk => p.xof16 (bytesOf public_seed) blk (tw h u)) lf j
            (leaf.val >>> j)) ∧
        (∀ j, top.val ≤ j → pending1.val[j]! = pending.val[j]!) ⦄ := by
  unfold merkle.treehash_step_loop
  apply loop.spec_decr_nat
    (measure := fun (x : Array (Array U8 16#usize) 15#usize × U32 × U32 × Array U8 16#usize) =>
      height.val - x.2.1.val)
    (inv := fun (pc, h, u, nd) =>
      h.val ≤ height.val ∧ u.val = leaf.val >>> h.val ∧ leaf.val % 2 ^ h.val = 2 ^ h.val - 1 ∧
      bytesOf nd = treeNode (fun h u blk => p.xof16 (bytesOf public_seed) blk (tw h u)) lf
        h.val (leaf.val >>> h.val) ∧
      (∀ j < h.val, bytesOf pc.val[j]! =
        treeNode (fun h u blk => p.xof16 (bytesOf public_seed) blk (tw h u)) lf j
          (leaf.val >>> j)) ∧
      (∀ j, h.val ≤ j → pc.val[j]! = pending.val[j]!))
  · rintro ⟨pc, h, u, nd⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    simp only
    unfold merkle.treehash_step_loop.body
    by_cases hlt : h < height
    · simp only [hlt, ↓reduceIte]
      step as ⟨i, hi⟩
      have hiv : i.val = (leaf.val >>> h.val) % 2 := by
        rw [hi, UScalar.val_and, h2]
        simp [Nat.and_one_is_mod]
      by_cases hodd : i = 1#u32
      · simp only [hodd, ↓reduceIte]
        have hbit : (leaf.val >>> h.val) % 2 = 1 := by
          rw [← hiv, hodd]
          rfl
        have hones := ones_succ h3 hbit
        step*
        step with as_flattened_spec as ⟨s1, hs1⟩
        have hu1 : u1.val = leaf.val >>> h1.val := by
          rw [u1_post, h2, h1_post, ← Nat.shiftRight_add]
        have hs1v : s1.val = a.val ++ nd.val := by
          rw [hs1, s_post]
          simp [Array.to_slice]
        have hih : i1.val = h.val := by
          rw [i1_post]
          scalar_tac
        have hih2 : i2.val = h.val := by
          rw [i2_post]
          scalar_tac
        have hhl : h.val < pc.val.length := by scalar_tac
        have ha : bytesOf a = treeNode (fun h u blk => p.xof16 (bytesOf public_seed) blk (tw h u))
            lf h.val (leaf.val >>> h.val - 1) := by
          rw [← hpend h.val (by scalar_tac) hones, ← h6 h.val (Nat.le_refl _), a_post]
          simp only [hih, getElem!_pos pc.val h.val hhl]
        step*
        step with hash.thf16.spec hr as ⟨node1, hnode1⟩
        · simp [Slice.length, hs1v]
        refine ⟨by scalar_tac, hu1, by rw [h1_post]; exact hones, ?_, ?_, ?_, by scalar_tac⟩
        · rw [hnode1, bytesOfSlice_eq, hs1v, bytesOfList_append, ← bytesOf_eq, ← bytesOf_eq, ha, h4,
            t_post, hu1, h1_post, treeNode]
          have h2u : 2 * (leaf.val >>> (h.val + 1)) = leaf.val >>> h.val - 1 := by
            rw [Nat.shiftRight_succ]
            omega
          have h2u1 : 2 * (leaf.val >>> (h.val + 1)) + 1 = leaf.val >>> h.val := by
            rw [Nat.shiftRight_succ]
            omega
          rw [h2u1, h2u]
        · intro j hj
          rw [a1_post, Array.set_val_eq, hih2]
          by_cases hjh : j = h.val
          · subst hjh
            simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hhl, Option.getD_some]
            exact h4
          · simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjh)]
            simpa [List.getElem!_eq_getElem?_getD] using h5 j (by omega)
        · intro j hj
          rw [a1_post, Array.set_val_eq, hih2]
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show h.val ≠ j by omega)]
          simpa [List.getElem!_eq_getElem?_getD] using h6 j (by omega)
      · simp only [hodd, ↓reduceIte, WP.spec_ok]
        refine ⟨h1, h3, Or.inr ?_, h4, h5, h6⟩
        rcases Nat.mod_two_eq_zero_or_one (leaf.val >>> h.val) with h0 | h0
        · exact h0
        · exfalso
          apply hodd
          apply UScalar.eq_of_val_eq
          rw [hiv, h0]
          rfl
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      exact ⟨h1, h3, Or.inl (by scalar_tac), h4, h5, h6⟩
  · simp [treeNode, hleaf, Nat.mod_one]

/-- `treehash_step` for the leaf `leaf` of a tree with the nodes
`T = treeNode (fun h u blk => p.xof16 P blk (tw h u)) lf`.

- `hr`: the Rust hash functions compute the primitives `p`.
- `tw h u` is the tweak of the node `(h, u)`. `lf g` is the leaf node `g`.
- `hH`: the condition of the `debug_assert!`.
- `hleaf`: `leaf_node` is the leaf node `leaf`.
- `hpend`: for each height `h` below `height`, if the low `h + 1` bits of `leaf` are ones, then
  `pending[h]` holds the left sibling `(h, (leaf >>> h) - 1)`. `PassInv.pending_pre` gives this
  condition in a treehash pass.
- `htw`: the closure `tweak` returns `tw h u` for each node `(h, leaf >>> h)`, `1 ≤ h ≤ height`.
  Each of these tweaks is below `2^58`.

Use it with `step with merkle.treehash_step.spec inst hr tw lf`. -/
theorem merkle.treehash_step.spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (U32 × U32) tweak.Tweak) (hr : HashRefines p)
    (tw : Nat → Nat → Nat) (lf : Nat → ByteArray)
    (public_seed : Array U8 32#usize) (pending : Array (Array U8 16#usize) 15#usize)
    (height : U32) (leaf : U32) (leaf_node : Array U8 16#usize) (tweak : T0)
    (hH : height.val ≤ 14)
    (hleaf : bytesOf leaf_node = lf leaf.val)
    (hpend : ∀ h < height.val, leaf.val % 2 ^ (h + 1) = 2 ^ (h + 1) - 1 →
      bytesOf pending.val[h]! =
        treeNode (fun h u blk => p.xof16 (bytesOf public_seed) blk (tw h u)) lf h
          (leaf.val >>> h - 1))
    (htw : ∀ h u : U32, 1 ≤ h.val → h.val ≤ height.val → u.val = leaf.val >>> h.val →
      inst.call tweak (h, u) ⦃ t => t.val = tw h.val u.val ∧ t.val < 2 ^ 58 ⦄) :
    merkle.treehash_step inst public_seed pending height leaf leaf_node tweak
      ⦃ top pending' =>
        TreehashStepPost (treeNode (fun h u blk => p.xof16 (bytesOf public_seed) blk (tw h u)) lf)
          height.val leaf.val pending pending' top.val ⦄ := by
  unfold merkle.treehash_step
  simp only [params.TOP_HEIGHT_eq]
  step
  step with merkle.treehash_step_loop.spec inst hr tw lf as ⟨pending1, top, node, h1, h2, h3, h4, h5, h6⟩
  step*
  have hit : i1.val = top.val := by
    rw [i1_post]
    scalar_tac
  have htl : top.val < pending1.val.length := by scalar_tac
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · intro j hj
    rw [pending2_post, Array.set_val_eq, hit]
    by_cases hjt : j = top.val
    · subst hjt
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_self htl, Option.getD_some]
      exact h4
    · simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjt)]
      simpa [List.getElem!_eq_getElem?_getD] using h5 j (by omega)
  · intro j hj
    rw [pending2_post, Array.set_val_eq, hit]
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show top.val ≠ j by omega)]
    simpa [List.getElem!_eq_getElem?_getD] using h6 j (by omega)

/-! ## `copy_auth` -/

/-- Node `h` of a list of bytes that holds consecutive 16-byte nodes. -/
def chunk16 (l : List U8) (h : Nat) : List U8 := (l.drop (16 * h)).take 16

theorem bytesOfList_chunk16 (l : List U8) (h : Nat) :
    bytesOfList (chunk16 l h) = Blincs.node16 (bytesOfList l) h := by
  simp only [chunk16, Blincs.node16, bytesOfList_extract]
  congr 2
  omega

theorem chunk16_getElem? (l : List U8) (h k : Nat) :
    (chunk16 l h)[k]? = if k < 16 then l[16 * h + k]? else none := by
  simp only [chunk16, List.getElem?_take, List.getElem?_drop]

/-- A write of one node changes this node only. -/
theorem chunk16_setSlice (l x : List U8) (h h' : Nat) (hx : x.length = 16)
    (hl : 16 * (h + 1) ≤ l.length) :
    chunk16 (l.setSlice! (16 * h) x) h' = if h' = h then x else chunk16 l h' := by
  apply List.ext_getElem?
  intro k
  rw [chunk16_getElem?]
  by_cases hk : k < 16
  · simp only [hk, ↓reduceIte]
    by_cases hh : h' = h
    · subst hh
      rw [List.setSlice!_getElem?_middle _ _ _ _ (by omega)]
      simp
    · simp only [hh, ↓reduceIte, chunk16_getElem?, hk]
      apply List.setSlice!_getElem?_same
      omega
  · simp only [hk, ↓reduceIte]
    by_cases hh : h' = h
    · simp only [hh, ↓reduceIte]
      rw [List.getElem?_eq_none (by omega)]
    · simp only [hh, ↓reduceIte, chunk16_getElem?, hk]

/-- The result of `copy_auth` after `treehash_step` for the leaf `g` returned `top`. The node
`h` of `auth` is `pending[h]` when `h ≤ top` and `(h, g >>> h)` is the sibling of the path of
`target`. The other nodes do not change. -/
structure CopyAuthPost (pending : Array (Array U8 16#usize) 15#usize) (top g target : Nat)
    (auth auth' : Slice U8) : Prop where
  length : auth'.length = auth.length
  chunks : ∀ h, 16 * (h + 1) ≤ auth.length →
    chunk16 auth'.val h =
      if h ≤ top ∧ g >>> h = (target >>> h) ^^^ 1 then pending.val[h]!.val else chunk16 auth.val h

/-- The number of heights that the loop of `copy_auth` has passed. -/
def copyAuthPassed (top : Nat) (it : core.ops.range.RangeInclusive U32) : Nat :=
  if it.exhausted then top + 1 else it.start.val

/-- `copy_auth` for the leaf `leaf` and the result `top` of `treehash_step`.

- `htop`: `top ≤ 14`. `treehash_step` gives this.
- `hlen`: `auth` has space for each node that the function writes. In a treehash pass over a
  subtree of height `H` with `auth.len() = 16 * H`, the function writes no node at `H`. -/
@[step]
theorem merkle.copy_auth.spec (pending : Array (Array U8 16#usize) 15#usize)
    (top leaf target : U32) (auth : Slice U8)
    (htop : top.val ≤ 14)
    (hlen : ∀ h ≤ top.val, leaf.val >>> h = (target.val >>> h) ^^^ 1 →
      16 * (h + 1) ≤ auth.length) :
    merkle.copy_auth pending top leaf target auth
      ⦃ auth' => CopyAuthPost pending top.val leaf.val target.val auth auth' ⦄ := by
  unfold merkle.copy_auth
  step as ⟨iter, hi1, hi2, hi3⟩
  unfold merkle.copy_auth_loop
  apply loop.spec_decr_nat
    (measure := fun (x : core.ops.range.RangeInclusive U32 × Slice U8) =>
      top.val + 1 - copyAuthPassed top.val x.1)
    (inv := fun (it, cur) =>
      it.end = top ∧ (it.exhausted = false → it.start.val ≤ top.val) ∧
      cur.length = auth.length ∧
      ∀ h, 16 * (h + 1) ≤ auth.length → chunk16 cur.val h =
        if h < copyAuthPassed top.val it ∧ leaf.val >>> h = (target.val >>> h) ^^^ 1
        then pending.val[h]!.val else chunk16 auth.val h)
  · rintro ⟨it, cur⟩ ⟨h1, h2, h3, h4⟩
    simp only
    unfold merkle.copy_auth_loop.body
    step as ⟨o, it1, hpost⟩
    by_cases hdone : it.exhausted = true ∨ it.end.val < it.start.val
    · simp only [hdone, ↓reduceIte] at hpost
      obtain ⟨rfl, -⟩ := hpost
      simp only [WP.spec_ok]
      have hex : it.exhausted = true := by
        rcases hdone with h | h
        · exact h
        · by_contra hc
          have := h2 (by simpa using hc)
          rw [h1] at h
          omega
      refine ⟨h3, ?_⟩
      intro h hh
      rw [h4 h hh]
      simp only [copyAuthPassed, hex, ↓reduceIte, Nat.lt_succ_iff]
    · simp only [hdone, ↓reduceIte] at hpost
      have hnex : it.exhausted = false := by
        by_contra hc
        exact hdone (Or.inl (by simpa using hc))
      have hcom : o = some it.start ∧ copyAuthPassed top.val it1 = it.start.val + 1 ∧
          it1.end = top ∧ (it1.exhausted = false → it1.start.val ≤ top.val) := by
        split at hpost
        · obtain ⟨ho, hs, he, hx⟩ := hpost
          refine ⟨ho, by simp [copyAuthPassed, hx, hs], by rw [he, h1], ?_⟩
          intro _
          rw [h1] at *
          omega
        · obtain ⟨ho, hs, he, hx⟩ := hpost
          refine ⟨ho, ?_, by rw [he, h1], by simp [hx]⟩
          simp only [copyAuthPassed, hx, ↓reduceIte]
          rw [h1] at *
          omega
      obtain ⟨rfl, hn1, he1, hs1⟩ := hcom
      have hpassed : copyAuthPassed top.val it = it.start.val := by simp [copyAuthPassed, hnex]
      have hst : it.start.val ≤ top.val := h2 hnex
      simp only [params.N_eq]
      step as ⟨i, hi⟩
      step as ⟨b, hb⟩
      have hbv : b = true ↔ leaf.val >>> it.start.val = (target.val >>> it.start.val) ^^^ 1 := by
        rw [hb, hi]
        simp
      have hmeas : top.val + 1 - copyAuthPassed top.val it1 <
          top.val + 1 - copyAuthPassed top.val it := by
        rw [hn1, hpassed]
        omega
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        have hsp := hlen it.start.val hst (hbv.mp hbt)
        have hcl : cur.val.length = auth.val.length := h3
        have hsp' : 16 * (it.start.val + 1) ≤ auth.val.length := hsp
        step*
        · have h1v : i1.val = it.start.val := by
            rw [i1_post]
            scalar_tac
          have h3v : i3.val = it.start.val := by
            rw [i3_post]
            scalar_tac
          rw [s_post1, s1_post]
          simp [Array.to_slice]
          omega
        have h1v : i1.val = it.start.val := by
          rw [i1_post]
          scalar_tac
        have h6v : i6.val = it.start.val := by
          rw [i6_post]
          scalar_tac
        have hpl : it.start.val < pending.val.length := by scalar_tac
        have hs2l : s2.val.length = 16 := by
          rw [s2_post, s1_post]
          simp [Array.to_slice]
        refine ⟨he1, hs1, by rw [s_post2]; simpa using h3, ?_, hmeas⟩
        intro h hh
        rw [s_post2, Slice.setSlice!_val, i2_post, h1v,
          chunk16_setSlice _ _ _ _ hs2l (by omega), hn1]
        by_cases hhe : h = it.start.val
        · subst hhe
          simp only [↓reduceIte, hbv.mp hbt, Nat.lt_succ_self, and_self]
          rw [s2_post, s1_post, a_post]
          rw [getElem!_pos pending.val it.start.val hpl]
          simp [h6v, Array.to_slice]
        · simp only [hhe, ↓reduceIte]
          rw [h4 h hh, hpassed]
          simp only [show h < it.start.val + 1 ↔ h < it.start.val by omega]
      · simp only [hbt, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        refine ⟨he1, hs1, h3, ?_, hmeas⟩
        intro h hh
        rw [h4 h hh, hn1, hpassed]
        by_cases hhe : h = it.start.val
        · subst hhe
          simp [mt hbv.mpr hbt]
        · simp only [show h < it.start.val + 1 ↔ h < it.start.val by omega]
  · dsimp only
    refine ⟨hi2, by intro _; simp [hi1], rfl, ?_⟩
    intro h hh
    simp [copyAuthPassed, hi3, hi1]

/-! ## The invariant of a treehash pass

A pass computes the subtree of height `H` that starts at the leaf `first`. `first` is a multiple
of `2^H`. The pass calls `treehash_step` and `copy_auth` for the leaves
`first .. first + 2^H - 1`. `off` is the number of leaves that the pass has consumed.
`target` is the leaf whose authentication path the pass copies. -/

/-- The invariant of a treehash pass after `off` leaves.

- `pend`: `pending[h]` is the newest complete node of height `h`.
- `auth_len`: `auth` holds `H` nodes.
- `auth`: node `h` of `auth` is the sibling `(h, (target >>> h) ^^^ 1)` when the pass has
  consumed all leaves below this sibling. -/
structure PassInv (T : Nat → Nat → ByteArray) (H first target off : Nat)
    (pending : Array (Array U8 16#usize) 15#usize) (auth : Slice U8) : Prop where
  pend : ∀ h ≤ H, 2 ^ h ≤ off → bytesOf pending.val[h]! = T h ((first + off) / 2 ^ h - 1)
  auth_len : auth.length = 16 * H
  auth : ∀ h < H, ((target >>> h ^^^ 1) + 1) * 2 ^ h ≤ first + off →
    bytesOfList (chunk16 auth.val h) = T h (target >>> h ^^^ 1)

theorem add_mod_of_dvd {first off h H : Nat} (hfirst : 2 ^ H ∣ first) (hh : h ≤ H) :
    (first + off) % 2 ^ h = off % 2 ^ h := by
  obtain ⟨c, hc⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 hh) hfirst
  rw [hc, Nat.mul_add_mod]

/-- The sibling index at height `h < H` is inside the subtree. -/
theorem sibling_bounds {H first target h : Nat} (hfirst : 2 ^ H ∣ first) (ht1 : first ≤ target)
    (ht2 : target < first + 2 ^ H) (hh : h < H) :
    first < ((target >>> h ^^^ 1) + 1) * 2 ^ h ∧
    ((target >>> h ^^^ 1) + 1) * 2 ^ h ≤ first + 2 ^ H := by
  obtain ⟨c, hc⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show h + 1 ≤ H by omega)) hfirst
  obtain ⟨d, hd⟩ : 2 ^ (h + 1) ∣ 2 ^ H := Nat.pow_dvd_pow 2 (by omega)
  have hP := Nat.two_pow_pos h
  rw [Nat.pow_succ] at hc hd
  rw [Nat.shiftRight_eq_div_pow, xor_one_eq]
  have h1 := Nat.div_add_mod target (2 ^ h)
  have h2 := Nat.mod_lt target hP
  -- `target / 2^h` is in `[2c, 2(c + d))`
  have hlo : 2 * c ≤ target / 2 ^ h := by
    rw [Nat.le_div_iff_mul_le hP]
    calc 2 * c * 2 ^ h = 2 ^ h * 2 * c := by ring
      _ = first := hc.symm
      _ ≤ target := ht1
  have hhi : target / 2 ^ h < 2 * (c + d) := by
    rw [Nat.div_lt_iff_lt_mul hP]
    calc target < first + 2 ^ H := ht2
      _ = 2 * (c + d) * 2 ^ h := by rw [hc, hd]; ring
  have e1 : first = 2 * c * 2 ^ h := by rw [hc]; ring
  have e2 : first + 2 ^ H = 2 * (c + d) * 2 ^ h := by rw [hc, hd]; ring
  rw [e2, e1]
  constructor
  · apply Nat.mul_lt_mul_of_pos_right _ hP
    split <;> omega
  · apply Nat.mul_le_mul_right
    split <;> omega

/-- The invariant holds before the first leaf, for each `pending` array and each `auth` buffer
of `16 * H` bytes. -/
theorem PassInv.init (T : Nat → Nat → ByteArray) {H first target : Nat}
    (pending : Array (Array U8 16#usize) 15#usize) (auth : Slice U8)
    (hlen : auth.length = 16 * H) (hfirst : 2 ^ H ∣ first) (ht1 : first ≤ target)
    (ht2 : target < first + 2 ^ H) :
    PassInv T H first target 0 pending auth := by
  refine ⟨?_, hlen, ?_⟩
  · intro h _ hc
    have := Nat.two_pow_pos h
    omega
  · intro h hh hc
    have := (sibling_bounds hfirst ht1 ht2 hh).1
    omega

/-- The invariant gives the condition `hpend` of `merkle.treehash_step.spec` for the leaf
`first + off`. -/
theorem PassInv.pending_pre {T : Nat → Nat → ByteArray} {H first target off : Nat}
    {pending : Array (Array U8 16#usize) 15#usize} {auth : Slice U8}
    (inv : PassInv T H first target off pending auth) (hfirst : 2 ^ H ∣ first) :
    ∀ h < H, (first + off) % 2 ^ (h + 1) = 2 ^ (h + 1) - 1 →
      bytesOf pending.val[h]! = T h ((first + off) >>> h - 1) := by
  intro h hh hones
  rw [add_mod_of_dvd hfirst (by omega)] at hones
  have h1 := Nat.mod_le off (2 ^ (h + 1))
  have hP := Nat.two_pow_pos h
  rw [Nat.pow_succ] at hones h1
  rw [inv.pend h (by omega) (by omega), Nat.shiftRight_eq_div_pow]

/-- The invariant gives the condition `hlen` of `merkle.copy_auth.spec`. -/
theorem PassInv.copy_pre {T : Nat → Nat → ByteArray} {H first target off top : Nat}
    {pending : Array (Array U8 16#usize) 15#usize} {auth : Slice U8}
    (inv : PassInv T H first target off pending auth) (hfirst : 2 ^ H ∣ first)
    (ht1 : first ≤ target) (ht2 : target < first + 2 ^ H) (hoff : off < 2 ^ H) (htop : top ≤ H) :
    ∀ h ≤ top, (first + off) >>> h = (target >>> h) ^^^ 1 → 16 * (h + 1) ≤ auth.length := by
  intro h hh hsib
  rw [inv.auth_len]
  by_contra hc
  have hH : h = H := by omega
  subst hH
  obtain ⟨c, hc'⟩ := hfirst
  have hP := Nat.two_pow_pos h
  have e1 : (first + off) >>> h = c := by
    rw [Nat.shiftRight_eq_div_pow, hc', Nat.mul_add_div hP, Nat.div_eq_of_lt hoff, Nat.add_zero]
  have e2 : target >>> h = c := by
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm, ← hc']
      exact ht1
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm, ← hc']
      exact ht2
  rw [e1, e2, xor_one_eq] at hsib
  split at hsib <;> omega

/-- One leaf of the pass: `treehash_step` and then `copy_auth` for the leaf `first + off` keep
the invariant. -/
theorem PassInv.step {T : Nat → Nat → ByteArray} {H first target off top : Nat}
    {pending pending' : Array (Array U8 16#usize) 15#usize} {auth auth' : Slice U8}
    (inv : PassInv T H first target off pending auth) (hfirst : 2 ^ H ∣ first)
    (hs : TreehashStepPost T H (first + off) pending pending' top)
    (hc : CopyAuthPost pending' top (first + off) target auth auth') :
    PassInv T H first target (off + 1) pending' auth' := by
  refine ⟨?_, by rw [hc.length, inv.auth_len], ?_⟩
  · intro h hh hle
    rw [← Nat.add_assoc]
    by_cases hht : h ≤ top
    · rw [hs.nodes h hht, Nat.shiftRight_eq_div_pow, div_succ_of_ones (ones_mono hht hs.ones),
        Nat.add_sub_cancel]
    · have hbit0 : ((first + off) >>> top) % 2 = 0 := hs.stop.resolve_left (by omega)
      have hnot : (first + off) % 2 ^ h ≠ 2 ^ h - 1 := by
        intro hc
        have := ones_bit (show top < h by omega) hc
        omega
      rw [hs.rest h (by omega), div_succ_of_not_ones hnot]
      apply inv.pend h hh
      by_contra hlt
      apply hnot
      have hP := Nat.two_pow_pos h
      rw [add_mod_of_dvd hfirst hh, show off = 2 ^ h - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  · intro h hh hle
    rw [hc.chunks h (by rw [inv.auth_len]; omega)]
    by_cases hw : h ≤ top ∧ (first + off) >>> h = (target >>> h) ^^^ 1
    · simp only [hw, and_self, ↓reduceIte]
      rw [← bytesOf_eq, hs.nodes h hw.1, hw.2]
    · simp only [hw, ↓reduceIte]
      apply inv.auth h hh
      by_contra hlt
      apply hw
      have hP := Nat.two_pow_pos h
      generalize target >>> h ^^^ 1 = sib at *
      have e : (sib + 1) * 2 ^ h = sib * 2 ^ h + 2 ^ h := by ring
      have hdiv : (first + off) / 2 ^ h = sib := by
        apply Nat.div_eq_of_lt_le <;> omega
      have hmod : (first + off) % 2 ^ h = 2 ^ h - 1 := by
        have h1 := Nat.div_add_mod (first + off) (2 ^ h)
        rw [hdiv, Nat.mul_comm] at h1
        omega
      refine ⟨?_, by rw [Nat.shiftRight_eq_div_pow, hdiv]⟩
      by_contra hht
      have hbit0 : ((first + off) >>> top) % 2 = 0 := hs.stop.resolve_left (by have := hs.top_le; omega)
      have := ones_bit (show top < h by omega) hmod
      omega

/-- A byte string of `16 * H` bytes is the concatenation of its `H` nodes. -/
theorem bytesOfList_eq_concat_chunks (H : Nat) (l : List U8) (hl : l.length = 16 * H) :
    bytesOfList l = Blincs.concat ((List.range H).map fun j => bytesOfList (chunk16 l j)) := by
  induction H generalizing l with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    rw [this]
    rfl
  | succ H ih =>
    have hc : chunk16 l H = l.drop (16 * H) := by
      rw [chunk16]
      exact List.take_of_length_le (by simp; omega)
    have hpre : ∀ j ∈ List.range H, bytesOfList (chunk16 (l.take (16 * H)) j) =
        bytesOfList (chunk16 l j) := by
      intro j hj
      have hj : j < H := by simpa using hj
      congr 1
      apply List.ext_getElem?
      intro k
      rw [chunk16_getElem?, chunk16_getElem?]
      split
      · rw [List.getElem?_take]
        simp only [show 16 * j + k < 16 * H by omega, ↓reduceIte]
      · rfl
    rw [List.range_succ, List.map_append, List.map_singleton, Blincs.concat, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ← Blincs.concat, ← List.map_congr_left hpre,
      ← ih (l.take (16 * H)) (by simp; omega), hc, ← bytesOfList_append, List.take_append_drop]

/-- The result of a full pass in terms of `T`: `pending[H]` is the root of the subtree and
`auth` is the list of the siblings of `target`. -/
theorem PassInv.final {T : Nat → Nat → ByteArray} {H first target : Nat}
    {pending : Array (Array U8 16#usize) 15#usize} {auth : Slice U8}
    (inv : PassInv T H first target (2 ^ H) pending auth) (hfirst : 2 ^ H ∣ first)
    (ht1 : first ≤ target) (ht2 : target < first + 2 ^ H) :
    bytesOf pending.val[H]! = T H (first >>> H) ∧
    bytesOfSlice auth =
      Blincs.concat ((List.range H).map fun j => T j ((target >>> j) ^^^ 1)) := by
  constructor
  · rw [inv.pend H (Nat.le_refl H) (Nat.le_refl _), Nat.shiftRight_eq_div_pow]
    obtain ⟨c, hc⟩ := hfirst
    have hP := Nat.two_pow_pos H
    rw [hc, show 2 ^ H * c + 2 ^ H = 2 ^ H * (c + 1) by ring, Nat.mul_div_cancel_left _ hP,
      Nat.mul_div_cancel_left _ hP, Nat.add_sub_cancel]
  · rw [bytesOfSlice_eq, bytesOfList_eq_concat_chunks H auth.val inv.auth_len]
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj : j < H := by simpa using hj
    exact inv.auth j hj (sibling_bounds hfirst ht1 ht2 hj).2

/-- The result of a full pass in terms of the specification. The pass is over the `2^H` leaf
nodes `leaves` of the subtree that starts at the leaf `first` of a larger tree. The node hash
`node` and the tweaks use the indices of the larger tree, as the Rust code does.
`pending[H]` is the root of `Blincs.merkleLevels` and `auth` is `Blincs.authPath` of the leaf
`target - first` of the subtree. -/
theorem PassInv.final_levels (node : Nat → Nat → ByteArray → ByteArray)
    (leaves : _root_.Array ByteArray) {H first target : Nat}
    {pending : Array (Array U8 16#usize) 15#usize} {auth : Slice U8}
    (hsize : leaves.size = 2 ^ H) (hfirst : 2 ^ H ∣ first)
    (ht1 : first ≤ target) (ht2 : target < first + 2 ^ H)
    (inv : PassInv (treeNode node (fun g => leaves[g - first]!)) H first target (2 ^ H)
      pending auth) :
    bytesOf pending.val[H]! =
      ((Blincs.merkleLevels (fun h u => node h ((first >>> h) + u)) leaves H)[H]!)[0]! ∧
    bytesOfSlice auth = Blincs.concat (Blincs.authPath
      (Blincs.merkleLevels (fun h u => node h ((first >>> h) + u)) leaves H) (target - first) H) := by
  obtain ⟨h1, h2⟩ := inv.final hfirst ht1 ht2
  rw [merkleLevels_root node leaves H first hsize hfirst,
    authPath_treeNode node leaves H first target hsize hfirst ht1 ht2]
  exact ⟨h1, h2⟩

/-- The result of a full pass over a whole tree (`first = 0`) in terms of the specification. -/
theorem PassInv.final_levels_zero (node : Nat → Nat → ByteArray → ByteArray)
    (leaves : _root_.Array ByteArray) {H target : Nat}
    {pending : Array (Array U8 16#usize) 15#usize} {auth : Slice U8}
    (hsize : leaves.size = 2 ^ H) (ht : target < 2 ^ H)
    (inv : PassInv (treeNode node (fun g => leaves[g]!)) H 0 target (2 ^ H) pending auth) :
    bytesOf pending.val[H]! = ((Blincs.merkleLevels node leaves H)[H]!)[0]! ∧
    bytesOfSlice auth =
      Blincs.concat (Blincs.authPath (Blincs.merkleLevels node leaves H) target H) := by
  obtain ⟨h1, h2⟩ := inv.final (Nat.dvd_zero _) (Nat.zero_le _) (by omega)
  rw [merkleLevels_root_zero node leaves H hsize,
    authPath_treeNode_zero node leaves H target hsize ht]
  exact ⟨by simpa using h1, h2⟩

end blincs_ref
