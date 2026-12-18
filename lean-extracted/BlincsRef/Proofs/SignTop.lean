import BlincsRef.Proofs.HypertreeSign
import BlincsRef.Proofs.Keygen
import BlincsRef.Proofs.WotsSign
import BlincsRef.Proofs.Verify

/-! # `hazmat::sign_top_layer` agrees with `Blincs.signLayer2`

The Rust function is `sign_top_layer` in `src/hazmat.rs`. The specification function is
`Blincs.signLayer2` in `lean/Blincs/Hypertree.lean`. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

variable {p : Blincs.Prims}

/-! ## The loop that copies the upper path -/

/-- The sibling index at a height below 14 is inside the level. -/
theorem sibling_lt {g j : Nat} (hg : g < 2 ^ 14) (hj : j < 14) :
    (g >>> j) ^^^ 1 < 2 ^ (14 - j) := by
  have h1 := shr_lt_pow14 hg (show j ≤ 14 by omega)
  have h2 : 2 ^ (14 - j) = 2 * 2 ^ (13 - j) := by
    rw [show 14 - j = 13 - j + 1 by omega, Nat.pow_succ']
  have h3 := Nat.two_pow_pos (13 - j)
  rw [xor_one_eq]
  split <;> omega

/-- A write through two nested mutable borrows, `l[i..][..n]`, is a write at the offset `i`. -/
theorem setSlice!_drop (l x : List U8) (i : Nat) (hx : i + x.length ≤ l.length) :
    l.setSlice! i ((l.drop i).setSlice! 0 x) = l.setSlice! i x := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < i
  · rw [List.setSlice!_getElem?_prefix _ _ _ _ hk, List.setSlice!_getElem?_prefix _ _ _ _ hk]
  · by_cases hk2 : k < l.length
    · rw [List.setSlice!_getElem?_middle _ _ _ _
        ⟨by omega, by simp [List.length_setSlice!]; omega, hk2⟩]
      by_cases hk3 : k - i < x.length
      · rw [List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, by omega, by simp; omega⟩,
          List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, hk3, hk2⟩]
        rfl
      · rw [List.setSlice!_getElem?_suffix _ _ _ _ (by omega),
          List.setSlice!_getElem?_suffix _ _ _ _ (by omega), List.getElem?_drop]
        congr 1
        omega
    · rw [List.getElem?_eq_none (by simp [List.length_setSlice!]; omega),
        List.getElem?_eq_none (by simp [List.length_setSlice!]; omega)]

/-- The loop of `sign_top_layer` writes the cached sibling `(j, (leaf >>> j) ^^^ 1)` to node `j`
of `auth_out`, for each `j` in `hmin .. 13`. The other nodes do not change. -/
theorem hazmat.sign_top_layer_loop1.spec (layer2 : hazmat.Layer2) (hmin : Nat) (leaf : U32)
    (iter : core.ops.range.RangeInclusive U32) (auth_out : Slice U8)
    (hv : Layer2Valid layer2 hmin) (hleaf : leaf.val < 2 ^ 14)
    (hs : iter.start.val = hmin + 1) (he : iter.end.val = 14) (hx : iter.exhausted = false)
    (hlen : auth_out.length = 224) :
    hazmat.sign_top_layer_loop1 iter layer2 leaf auth_out ⦃ auth' =>
      auth'.length = 224 ∧
      ∀ j < 14, chunk16 auth'.val j =
        if hmin ≤ j then
          (layer2.val[Blincs.topHeapSlot j ((leaf.val >>> j) ^^^ 1) - 1]!).val
        else chunk16 auth_out.val j ⦄ := by
  have hm14 := hv.1
  unfold hazmat.sign_top_layer_loop1
  apply loop.spec_decr_nat
    (measure := fun (x : core.ops.range.RangeInclusive U32 × Slice U8) =>
      15 - copyAuthPassed 14 x.1)
    (inv := fun (it, cur) =>
      it.end.val = 14 ∧ hmin + 1 ≤ copyAuthPassed 14 it ∧ copyAuthPassed 14 it ≤ 15 ∧
      cur.length = 224 ∧
      ∀ j < 14, chunk16 cur.val j =
        if hmin ≤ j ∧ j + 1 < copyAuthPassed 14 it then
          (layer2.val[Blincs.topHeapSlot j ((leaf.val >>> j) ^^^ 1) - 1]!).val
        else chunk16 auth_out.val j)
  · rintro ⟨it, cur⟩ ⟨h1, h2, h2', h3, h4⟩
    simp only
    unfold hazmat.sign_top_layer_loop1.body
    step as ⟨o, it1, hpost⟩
    by_cases hdone : it.exhausted = true ∨ it.end.val < it.start.val
    · simp only [hdone, ↓reduceIte] at hpost
      obtain ⟨rfl, -⟩ := hpost
      simp only [WP.spec_ok]
      have hpass : copyAuthPassed 14 it = 15 := by
        by_cases hex : it.exhausted = true
        · simp [copyAuthPassed, hex]
        · have hs' : copyAuthPassed 14 it = it.start.val := by simp [copyAuthPassed, hex]
          rw [hs'] at h2 h2' ⊢
          rcases hdone with hd | hd
          · exact absurd hd hex
          · omega
      refine ⟨h3, ?_⟩
      intro j hj
      rw [h4 j hj, hpass]
      simp only [show j + 1 < 15 by omega, and_true]
    · simp only [hdone, ↓reduceIte] at hpost
      have hnex : it.exhausted = false := by
        by_contra hc
        exact hdone (Or.inl (by simpa using hc))
      have hpassed : copyAuthPassed 14 it = it.start.val := by simp [copyAuthPassed, hnex]
      rw [hpassed] at h2 h2'
      have hst : it.start.val ≤ 14 := by omega
      have hcom : o = some it.start ∧ copyAuthPassed 14 it1 = it.start.val + 1 ∧
          it1.end.val = 14 := by
        split at hpost
        · obtain ⟨ho, hs, he, hx⟩ := hpost
          exact ⟨ho, by simp [copyAuthPassed, hx, hs], by rw [he, h1]⟩
        · obtain ⟨ho, hs, he, hx⟩ := hpost
          refine ⟨ho, ?_, by rw [he, h1]⟩
          simp only [copyAuthPassed, hx, ↓reduceIte]
          omega
      obtain ⟨rfl, hn1, he1⟩ := hcom
      simp only [params.N_eq]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have hi2v : i2.val = (leaf.val >>> (it.start.val - 1)) ^^^ 1 := by
        rw [hi2, UScalar.val_xor, hi1, hi]
        rfl
      step with hazmat.Layer2.node.spec layer2 hmin i i2 hv (by omega) (by omega)
        (by rw [hi2v, hi]; exact sibling_lt hleaf (by omega)) as ⟨sibling, hsib⟩
      have hcl : cur.val.length = 224 := h3
      step*
      · rw [s1_post1, h3, i5_post, i4_post, i3_post]
        simp
        omega
      have hi5 : i5.val = 16 * (it.start.val - 1) := by
        rw [i5_post, i4_post, i3_post]
        simp
      have hsl : sibling.val.length = 16 := by simp
      have hval : (index_mut_back (index_mut_back1 s4)).val =
          cur.val.setSlice! (16 * (it.start.val - 1)) sibling.val := by
        have hs3 : s3.val = sibling.val := by
          rw [s3_post]
          simp [Array.to_slice]
        rw [s1_post2, s2_post2, s1_post, hi5, s4_post, hs3]
        exact setSlice!_drop _ _ _ (by omega)
      have hlen' : (index_mut_back (index_mut_back1 s4)).length = 224 := by
        show (index_mut_back (index_mut_back1 s4)).val.length = 224
        rw [hval, List.length_setSlice!, hcl]
      refine ⟨he1, by omega, by omega, hlen', ?_, by rw [hn1, hpassed]; omega⟩
      intro j hj
      rw [hval, chunk16_setSlice _ _ _ _ hsl (by omega), hn1]
      by_cases hje : j = it.start.val - 1
      · subst hje
        simp only [↓reduceIte, show hmin ≤ it.start.val - 1 ∧
          it.start.val - 1 + 1 < it.start.val + 1 from ⟨by omega, by omega⟩, and_self]
        rw [hsib, hi2v, hi]
      · simp only [hje, ↓reduceIte]
        rw [h4 j hj, hpassed]
        simp only [show j + 1 < it.start.val + 1 ↔ j + 1 < it.start.val by omega]
  · dsimp only
    have hp : copyAuthPassed 14 iter = hmin + 1 := by simp [copyAuthPassed, hx, hs]
    refine ⟨he, by omega, by omega, hlen, ?_⟩
    intro j _
    rw [hp]
    simp only [show ¬ (hmin ≤ j ∧ j + 1 < hmin + 1) by omega, ↓reduceIte]

theorem hazmat.sign_top_layer_loop0_eq :
    @hazmat.sign_top_layer_loop0 = @hazmat.sign_top_layer_loop1 := by
  funext iter s leaf auth_out
  unfold hazmat.sign_top_layer_loop0 hazmat.sign_top_layer_loop1
  unfold hazmat.sign_top_layer_loop0.body hazmat.sign_top_layer_loop1.body
  rfl

/-! ## The parts of `Blincs.signLayer2` for a cache -/

/-- The upper authentication path: the cached siblings of the heights `hmin .. 13`. -/
def topUpper (c : Blincs.Cache) (leaf2 : Nat) : List ByteArray :=
  (List.range' c.hmin (14 - c.hmin)).map fun j => c.node j ((leaf2 >>> j) ^^^ 1)

/-- The bytes `σ^(2) ∥ auth^(2)_{1..14}` that the signer computes with the cache `c`. -/
def topSection (p : Blincs.Prims) (skSeed P cur : ByteArray) (leaf2 : Nat) (c : Blincs.Cache) :
    ByteArray :=
  if c.hmin = 0 then
    Blincs.wotsSign p skSeed P cur 2 0 leaf2 ++ Blincs.concat (topUpper c leaf2)
  else
    (subtreeSign p skSeed P cur 2 0 leaf2 c.hmin).2.1 ++
      ((subtreeSign p skSeed P cur 2 0 leaf2 c.hmin).2.2 ++ Blincs.concat (topUpper c leaf2))

/-- Rule C2: the rebuilt node `(hmin, leaf2 >>> hmin)` equals the cached node. The rule has no
condition for `hmin = 0`. -/
abbrev topC2 (p : Blincs.Prims) (skSeed P cur : ByteArray) (leaf2 : Nat) (c : Blincs.Cache) :
    Prop :=
  c.hmin = 0 ∨
    (subtreeSign p skSeed P cur 2 0 leaf2 c.hmin).1 = c.node c.hmin (leaf2 >>> c.hmin)

/-- `Blincs.signLayer2` with a cache gives the section `topSection` when rule C2 holds. In the
other case it gives `none`. -/
theorem signLayer2_some (skSeed P root cur : ByteArray) (leaf2 : Nat) (c : Blincs.Cache) :
    Blincs.signLayer2 p skSeed P root cur leaf2 (some c) =
      if topC2 p skSeed P cur leaf2 c then some (topSection p skSeed P cur leaf2 c) else none := by
  by_cases h0 : c.hmin = 0
  · simp [Blincs.signLayer2, topC2, topSection, topUpper, h0]
  · simp only [Blincs.signLayer2, topC2, topSection, topUpper, h0, ↓reduceIte, false_or,
      subtreeSign, concat_append]

/-- `Blincs.signLayer2` with no cache rebuilds the whole tree and compares the root. -/
theorem signLayer2_none (skSeed P root cur : ByteArray) (leaf2 : Nat) (hl : leaf2 < 2 ^ 14) :
    Blincs.signLayer2 p skSeed P root cur leaf2 none =
      if (subtreeSign p skSeed P cur 2 0 leaf2 14).1 = root then
        some ((subtreeSign p skSeed P cur 2 0 leaf2 14).2.1 ++
          (subtreeSign p skSeed P cur 2 0 leaf2 14).2.2)
      else none := by
  rw [subtreeSign_whole _ _ _ _ _ _ 14 hl]
  simp only [Blincs.signLayer2]

/-- A cache of one node, the root, gives the same result as no cache: rule C2 is then the
comparison of the rebuilt root with `root`. -/
theorem signLayer2_one_node (skSeed P root cur : ByteArray) (leaf2 : Nat) (c : Blincs.Cache)
    (hl : leaf2 < 2 ^ 14) (hc : c.hmin = 14) (hroot : c.node 14 0 = root) :
    Blincs.signLayer2 p skSeed P root cur leaf2 (some c) =
      Blincs.signLayer2 p skSeed P root cur leaf2 none := by
  have hsh : leaf2 >>> 14 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hl
  have h2 : topC2 p skSeed P cur leaf2 c ↔
      (subtreeSign p skSeed P cur 2 0 leaf2 14).1 = root := by
    simp [topC2, hc, hsh, hroot]
  rw [signLayer2_some, signLayer2_none _ _ _ _ _ hl]
  by_cases hr : (subtreeSign p skSeed P cur 2 0 leaf2 14).1 = root
  · rw [ite_eq_left (h2.mpr hr), ite_eq_left hr]
    simp [topSection, topUpper, hc, Blincs.concat]
  · rw [ite_eq_right (fun h => hr (h2.mp h)), ite_eq_right hr]

/-! ## `sign_top_layer` -/

theorem u32_add_one (x : U32) (hx : x.val ≤ 14) : (x + 1#u32) ⦃ r => r.val = x.val + 1 ⦄ := by
  step as ⟨r, hr⟩
  exact hr

/-- The bytes of the authentication path buffer of layer 2: the lower part from the subtree
pass, then the cached siblings. -/
theorem auth_bytes (auth' lower : List U8) (hmin : Nat) (f : Nat → ByteArray)
    (hl : auth'.length = 224) (hlow : lower.length = 16 * hmin) (hm : hmin ≤ 14)
    (h1 : ∀ j < hmin, chunk16 auth' j = chunk16 lower j)
    (h2 : ∀ j, hmin ≤ j → j < 14 → bytesOfList (chunk16 auth' j) = f j) :
    bytesOfList auth' =
      bytesOfList lower ++ Blincs.concat ((List.range' hmin (14 - hmin)).map f) := by
  have e1 : (List.range' 0 hmin).map (fun j => bytesOfList (chunk16 auth' j)) =
      (List.range' 0 hmin).map (fun j => bytesOfList (chunk16 lower j)) := by
    apply List.map_congr_left
    intro j hj
    rw [h1 j (by simpa using hj)]
  have e2 : (List.range' hmin (14 - hmin)).map (fun j => bytesOfList (chunk16 auth' j)) =
      (List.range' hmin (14 - hmin)).map f := by
    apply List.map_congr_left
    intro j hj
    simp only [List.mem_range'_1] at hj
    exact h2 j hj.1 (by omega)
  have e3 : List.range' 0 14 = List.range' 0 hmin ++ List.range' hmin (14 - hmin) := by
    have := List.range'_append_1 (s := 0) (m := hmin) (n := 14 - hmin)
    rw [Nat.zero_add, show hmin + (14 - hmin) = 14 by omega] at this
    exact this.symm
  rw [bytesOfList_eq_concat_chunks 14 auth' hl, bytesOfList_eq_concat_chunks hmin lower hlow,
    ← concat_append, List.range_eq_range', List.range_eq_range', e3, List.map_append, e1, e2]

/-- A write at the offset 0 gives the written nodes. -/
theorem chunk16_setSlice_zero (l x : List U8) (j : Nat) (hj : 16 * (j + 1) ≤ x.length)
    (hx : x.length ≤ l.length) : chunk16 (l.setSlice! 0 x) j = chunk16 x j := by
  apply List.ext_getElem?
  intro k
  rw [chunk16_getElem?, chunk16_getElem?]
  split
  · rw [List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, by omega, by omega⟩]
    rfl
  · rfl

/-- A write of `n` nodes at the offset 0 keeps the nodes from `n`. -/
theorem chunk16_setSlice_zero_ge (l x : List U8) (j : Nat) (hj : x.length ≤ 16 * j) :
    chunk16 (l.setSlice! 0 x) j = chunk16 l j := by
  apply List.ext_getElem?
  intro k
  rw [chunk16_getElem?, chunk16_getElem?]
  split
  · rw [List.setSlice!_getElem?_suffix _ _ _ _ (by omega)]
  · rfl

/-- `sign_top_layer` computes the layer-2 section of the specification for the cache that
`layer2` holds.

When rule C2 holds, the function returns `Ok` and `out` holds `topSection`. In the other case
it returns the error of rule C2. `signLayer2_some` gives the same two cases for
`Blincs.signLayer2`.

- `hr`: the Rust hash functions compute the primitives `p`.
- `hv`: `layer2` is a valid slice for `hmin`. A slice of one node has `hmin = 14`.
- `hleaf`: the leaf index is below `2^14`. `hout`: `out` has 1,248 bytes. -/
theorem hazmat.sign_top_layer.spec (hr : HashRefines p)
    (sk_seed public_seed : Array U8 32#usize) (layer2 : hazmat.Layer2) (hmin : Nat)
    (leaf : U32) (digest : Array U8 16#usize) (out : Slice U8)
    (hv : Layer2Valid layer2 hmin) (hleaf : leaf.val < 2 ^ 14) (hout : out.length = 1248) :
    hazmat.sign_top_layer sk_seed public_seed layer2 leaf digest out ⦃ r out' =>
      out'.length = 1248 ∧
      if topC2 p (bytesOf sk_seed) (bytesOf public_seed) (bytesOf digest) leaf.val
          (layer2Cache layer2 hmin) then
        r = core.result.Result.Ok () ∧
        bytesOfSlice out' = topSection p (bytesOf sk_seed) (bytesOf public_seed) (bytesOf digest)
          leaf.val (layer2Cache layer2 hmin)
      else r = core.result.Result.Err hazmat.SignError.Layer2Mismatch ⦄ := by
  have hm14 := hv.1
  have hol : (1024#usize).val ≤ out.length := by
    rw [hout]
    decide
  have hupper : ∀ j, hmin ≤ j → j < 14 →
      bytesOfList (layer2.val[Blincs.topHeapSlot j ((leaf.val >>> j) ^^^ 1) - 1]!).val =
        (layer2Cache layer2 hmin).node j ((leaf.val >>> j) ^^^ 1) := by
    intro j hj1 hj2
    rw [layer2Cache_node layer2 hmin j _ hv hj1 (by omega) (sibling_lt hleaf hj2), bytesOf_eq]
  unfold hazmat.sign_top_layer
  simp only [params.WOTS_SIG_LEN_eq, params.TOP_HEIGHT_eq, params.N_eq]
  step with core.slice.Slice.split_at_mut.spec out 1024#usize hol
    as ⟨wots_out, auth_out, back, hwl, hal, hwv, hav, hback⟩
  have hal' : auth_out.length = 224 := by rw [hal, hout]
  -- `hback` goes in a `PLift`: with `hback` as a hypothesis, the automation of `step` runs with
  -- no end.
  have hbk := PLift.up hback
  clear hwv hav hback
  step with hazmat.Layer2.h_min.spec layer2 hmin hv as ⟨h, hh⟩
  have hlift : lift (core.convert.num.FromU32U8.from h) ⦃ r => r.val = hmin ⦄ := by
    simp [lift, hh]
  step with hlift as ⟨h_min, hhv⟩
  by_cases h0 : hmin = 0
  · have hz : h_min = 0#u32 := by
      apply UScalar.eq_of_val_eq
      simp [hhv, h0]
    rw [hz, ite_eq_left rfl]
    clear hz hhv hlift h_min
    step as ⟨d, hd, hdr⟩
    step with wots.sign.spec_len hr sk_seed public_seed
      { layer := 2#u32, tree := 0#u32, leaf := leaf } d wots_out (bytesOf digest)
      (by show (2 : Nat) < 3; omega) (by show (0 : Nat) < 2 ^ 22; omega) hleaf hwl hd hdr
      as ⟨w1, hw1l, hw1⟩
    step with u32_add_one 0#u32 (by decide) as ⟨i1, hi1⟩
    step as ⟨iter, his, hie, hix⟩
    rw [hazmat.sign_top_layer_loop0_eq]
    step with hazmat.sign_top_layer_loop1.spec layer2 hmin leaf iter auth_out hv hleaf
      (by rw [his, hi1, h0]) (by rw [hie]; rfl) hix hal' as ⟨a1, ha1l, ha1⟩
    obtain ⟨hb1, hb2⟩ := hbk.down w1 a1 hw1l (by rw [ha1l, hout])
    have hc2 : topC2 p (bytesOf sk_seed) (bytesOf public_seed) (bytesOf digest) leaf.val
        (layer2Cache layer2 hmin) := Or.inl h0
    refine ⟨by rw [hb2, hout], ?_⟩
    rw [ite_eq_left hc2]
    have hauth := auth_bytes a1.val [] hmin
      (fun j => (layer2Cache layer2 hmin).node j ((leaf.val >>> j) ^^^ 1)) ha1l
      (by rw [h0]; rfl) hm14 (fun j hj => by omega)
      (fun j hj1 hj2 => by rw [ha1 j hj2, ite_eq_left hj1]; exact hupper j hj1 hj2)
    rw [bytesOfSlice_eq, hb1, bytesOfList_append, ← bytesOfSlice_eq, hw1, hauth]
    simp only [topSection, topUpper, layer2Cache, h0, bytesOfList, ↓reduceIte, List.map_nil]
    exact congrArg _ ByteArray.empty_append
  · have hnz : ¬ h_min = 0#u32 := by
      intro hc
      apply h0
      rw [← hhv, hc]
      rfl
    rw [ite_eq_right hnz]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = 16 * hmin := by
      rw [hi2, hi1, ← hhv]
      simp
    step as ⟨lower, lower_back, hl1, hl2, hl3⟩
    step with hypertree.sign_subtree.spec hr sk_seed public_seed
      { layer := 2#u32, tree := 0#u32, leaf := leaf } h_min digest wots_out lower
      (by show (2 : Nat) < 3; omega) (by show (0 : Nat) < 2 ^ 22; omega) hleaf
      (by rw [hhv]; exact hm14) hwl (by rw [hl2, hi2v, hhv]) as ⟨node, w1, lower1, hw1l, hl1l, heq⟩
    rw [hhv] at hl1l heq
    have e1 := congrArg Prod.fst heq
    have e2 := congrArg (fun x => x.2.1) heq
    have e3 := congrArg (fun x => x.2.2) heq
    simp only at e1 e2 e3
    clear heq
    step as ⟨s, hs⟩
    step as ⟨i3, hi3⟩
    step with hazmat.Layer2.node.spec layer2 hmin h_min i3 hv (by omega) (by omega)
      (by rw [hi3, hhv]; exact shr_lt_pow14 hleaf hm14) as ⟨a, ha⟩
    step as ⟨s1, hs1⟩
    step with ct_eq_step as ⟨c, hc⟩
    have hfrom : Bool.Insts.CoreConvertFromChoice.from c ⦃ b => b = c ⦄ := by
      simp [Bool.Insts.CoreConvertFromChoice.from]
    step with hfrom as ⟨b, hb⟩
    have hlbv : (lower_back lower1).val = auth_out.val.setSlice! 0 lower1.val := hl3 lower1
    have hlbl : (lower_back lower1).length = 224 := by
      show (lower_back lower1).val.length = 224
      rw [hlbv, List.length_setSlice!]
      exact hal'
    have hc2 : topC2 p (bytesOf sk_seed) (bytesOf public_seed) (bytesOf digest) leaf.val
        (layer2Cache layer2 hmin) ↔ b = true := by
      have hcn : (layer2Cache layer2 hmin).node hmin (leaf.val >>> hmin) = bytesOf a := by
        rw [layer2Cache_node layer2 hmin hmin _ hv (Nat.le_refl _) hm14
          (shr_lt_pow14 hleaf hm14), ha, hi3, hhv]
      simp only [topC2, layer2Cache, h0, false_or]
      rw [← e1, show (⟨hmin, nodesBytes layer2.val⟩ : Blincs.Cache) = layer2Cache layer2 hmin from rfl,
        hcn, hb, hc, hs, hs1, decide_eq_true_eq]
      have hns : node.to_slice.val = node.val := by simp [Array.to_slice]
      have has : a.to_slice.val = a.val := by simp [Array.to_slice]
      rw [hns, has, bytesOf_eq, bytesOf_eq]
      exact ⟨fun he => bytesOfList_inj he, fun he => congrArg bytesOfList he⟩
    by_cases hbt : b = true
    · rw [ite_eq_left hbt]
      step with u32_add_one h_min (by omega) as ⟨i4, hi4⟩
      step as ⟨iter, his, hie, hix⟩
      step with hazmat.sign_top_layer_loop1.spec layer2 hmin leaf iter (lower_back lower1) hv hleaf
        (by rw [his, hi4, hhv]) (by rw [hie]; rfl) hix hlbl as ⟨a2, ha2l, ha2⟩
      obtain ⟨hb1, hb2⟩ := hbk.down w1 a2 hw1l (by rw [ha2l, hout])
      refine ⟨by rw [hb2, hout], ?_⟩
      rw [ite_eq_left (hc2.mpr hbt)]
      have hauth := auth_bytes a2.val lower1.val hmin
        (fun j => (layer2Cache layer2 hmin).node j ((leaf.val >>> j) ^^^ 1)) ha2l hl1l hm14
        (fun j hj => by
          rw [ha2 j (by omega), ite_eq_right (by omega), hlbv]
          exact chunk16_setSlice_zero _ _ _ (by rw [show lower1.val.length = 16 * hmin from hl1l]; omega)
            (by rw [show lower1.val.length = 16 * hmin from hl1l,
              show auth_out.val.length = 224 from hal']; omega))
        (fun j hj1 hj2 => by rw [ha2 j hj2, ite_eq_left hj1]; exact hupper j hj1 hj2)
      rw [bytesOfSlice_eq, hb1, bytesOfList_append, ← bytesOfSlice_eq, e2, hauth,
        ← bytesOfSlice_eq, e3]
      simp only [topSection, topUpper, layer2Cache, h0, ↓reduceIte]
    · rw [ite_eq_right hbt]
      obtain ⟨hb1, hb2⟩ := hbk.down w1 (lower_back lower1) hw1l (by rw [hlbl, hout])
      simp only [WP.spec_ok]
      refine ⟨by rw [hb2, hout], ?_⟩
      rw [ite_eq_right (fun hc => hbt (hc2.mp hc))]

end blincs_ref
