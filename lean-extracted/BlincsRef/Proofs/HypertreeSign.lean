import BlincsRef.Proofs.Layer2
import BlincsRef.Proofs.SignLen
import BlincsRef.Proofs.WotsCapture
import BlincsRef.Proofs.WotsUnrank
import BlincsRef.Proofs.QuadFold
import Blincs.Scheme

/-! # `hypertree::sign_subtree` and `hazmat::sign_lower_layer`

The Rust functions are `sign_subtree` in `src/hypertree.rs` and `sign_lower_layer` in
`src/hazmat.rs`. The specification functions are `Blincs.htSignLayer` and the subtree form inside
`Blincs.signLayer2` in `lean/Blincs/Hypertree.lean`. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

variable {p : Blincs.Prims}

theorem params.WOTS_SIG_LEN_eq : params.WOTS_SIG_LEN = ok 1024#usize := by
  apply eq_ok_of_spec
  simp only [params.WOTS_SIG_LEN, wotsN, wotsChains]
  step*

/-! ## The specification of a subtree pass -/

/-- The result of the subtree pass of the specification. The pass rebuilds the subtree of height
`H` of the tree `(l, tree)` that contains `leaf`. The result is the root of the subtree, the
WOTS-MT signature of `cur` at `leaf` and the authentication path of the heights `1 ..= H`.
`Blincs.signLayer2` and `Blincs.htSignLayer` use these three values. -/
def subtreeSign (p : Blincs.Prims) (skSeed P cur : ByteArray) (l tree leaf H : Nat) :
    ByteArray × ByteArray × ByteArray :=
  let base := (leaf >>> H) <<< H
  let lv := Blincs.htLeaves p skSeed P cur l tree base (2 ^ H) leaf
  let levels := Blincs.merkleLevels (fun h u => Blincs.htNode p P l tree h ((base >>> h) + u)) lv.1 H
  ((levels[H]!)[0]!, lv.2, Blincs.concat (Blincs.authPath levels (leaf - base) H))

theorem htLeaves_size (skSeed P cur : ByteArray) (l tree base count leaf : Nat) :
    (Blincs.htLeaves p skSeed P cur l tree base count leaf).1.size = count := by
  simp [Blincs.htLeaves]

theorem htLeaves_get (skSeed P cur : ByteArray) (l tree base count leaf i : Nat) (hi : i < count) :
    (Blincs.htLeaves p skSeed P cur l tree base count leaf).1[i]! =
      if base + i = leaf then (Blincs.wotsSignCapture p skSeed P cur l tree leaf).1
      else Blincs.wotsPk p skSeed P l tree (base + i) := by
  rw [getElem!_pos _ i (by simpa [Blincs.htLeaves] using hi)]
  simp [Blincs.htLeaves]

theorem htLeaves_snd (skSeed P cur : ByteArray) (l tree base count leaf : Nat) :
    (Blincs.htLeaves p skSeed P cur l tree base count leaf).2 =
      (Blincs.wotsSignCapture p skSeed P cur l tree leaf).2 := by
  simp [Blincs.htLeaves]

/-- The first leaf of the subtree of height `H` that contains `leaf`. -/
theorem subtree_base (leaf H : Nat) :
    2 ^ H ∣ (leaf >>> H) <<< H ∧ (leaf >>> H) <<< H ≤ leaf ∧ leaf < (leaf >>> H) <<< H + 2 ^ H := by
  have hP := Nat.two_pow_pos H
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h1 := Nat.div_add_mod leaf (2 ^ H)
  have h2 := Nat.mod_lt leaf hP
  rw [Nat.mul_comm] at h1
  exact ⟨Nat.dvd_mul_left _ _, by omega, by omega⟩

/-- The subtree of height `H ≤ 14` that contains a leaf below `2^14` ends at or before `2^14`. -/
theorem subtree_end (leaf H : Nat) (hl : leaf < 2 ^ 14) (hH : H ≤ 14) :
    (leaf >>> H) <<< H + 2 ^ H ≤ 2 ^ 14 := by
  have hP := Nat.two_pow_pos H
  rw [Nat.shiftLeft_eq]
  have hc := shr_lt_pow14 hl hH
  have e14 : 2 ^ (14 - H) * 2 ^ H = 2 ^ 14 := by
    rw [← Nat.pow_add, show 14 - H + H = 14 by omega]
  have := Nat.mul_le_mul_right (2 ^ H) (show leaf >>> H + 1 ≤ 2 ^ (14 - H) by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-! ## The loop of `sign_subtree` -/

/-- The loop of `sign_subtree` is a treehash pass over the leaves of the subtree. The leaf
`target` comes from `WOTS_SignCapture`, and the loop writes its signature to `wots_signature`. -/
theorem hypertree.sign_subtree_loop.spec (hr : HashRefines p)
    (sk_seed public_seed : Array U8 32#usize) (layer tree target height : U32)
    (digits : wots.Digits) (d : ByteArray) (first_leaf : U32)
    (iter : core.ops.range.Range U32) (wots_signature auth : Slice U8)
    (pending : Array (Array U8 16#usize) 15#usize)
    (h1 : layer.val < 3) (h2 : tree.val < 2 ^ 22) (hH : height.val ≤ 14)
    (hd : digits.val.map (·.val) = (Blincs.wotsMtUnrank d).toList)
    (hrange : ∀ u ∈ digits.val, u.val ≤ 4)
    (hs : iter.start.val = 0) (he : iter.end.val = 2 ^ height.val)
    (hws : wots_signature.length = 1024) (hauth : auth.length = 16 * height.val)
    (hfirst : 2 ^ height.val ∣ first_leaf.val) (ht1 : first_leaf.val ≤ target.val)
    (ht2 : target.val < first_leaf.val + 2 ^ height.val)
    (hend : first_leaf.val + 2 ^ height.val ≤ 2 ^ 14) :
    hypertree.sign_subtree_loop iter sk_seed public_seed layer tree target height wots_signature
      auth digits pending first_leaf ⦃ ws auth' pending' =>
      ws.length = 1024 ∧
      bytesOfSlice ws = (Blincs.htLeaves p (bytesOf sk_seed) (bytesOf public_seed) d layer.val
        tree.val first_leaf.val (2 ^ height.val) target.val).2 ∧
      PassInv (treeNode (fun h u blk => p.xof16 (bytesOf public_seed) blk
          (Blincs.tHt layer.val tree.val h u))
        (fun g => (Blincs.htLeaves p (bytesOf sk_seed) (bytesOf public_seed) d layer.val
          tree.val first_leaf.val (2 ^ height.val) target.val).1[g - first_leaf.val]!))
        height.val first_leaf.val target.val (2 ^ height.val) pending' auth' ⦄ := by
  unfold hypertree.sign_subtree_loop
  apply loop.spec_decr_nat
    (measure := fun (x : core.ops.range.Range U32 × Slice U8 × Slice U8 ×
      Array (Array U8 16#usize) 15#usize) => 2 ^ height.val - x.1.start.val)
    (inv := fun (it, ws, au, pend) =>
      it.end.val = 2 ^ height.val ∧ it.start.val ≤ 2 ^ height.val ∧ ws.length = 1024 ∧
      (target.val < first_leaf.val + it.start.val →
        bytesOfSlice ws = (Blincs.htLeaves p (bytesOf sk_seed) (bytesOf public_seed) d layer.val
          tree.val first_leaf.val (2 ^ height.val) target.val).2) ∧
      PassInv (treeNode (fun h u blk => p.xof16 (bytesOf public_seed) blk
          (Blincs.tHt layer.val tree.val h u))
        (fun g => (Blincs.htLeaves p (bytesOf sk_seed) (bytesOf public_seed) d layer.val
          tree.val first_leaf.val (2 ^ height.val) target.val).1[g - first_leaf.val]!))
        height.val first_leaf.val target.val it.start.val pend au)
  · rintro ⟨it, ws, au, pend⟩ ⟨i1, i2, i3, i4, inv⟩
    simp only
    unfold hypertree.sign_subtree_loop.body
    step as ⟨o, it1, hcase, hend1⟩
    split at hcase
    · obtain ⟨rfl, hs1⟩ := hcase
      have hlt : it.start.val < 2 ^ height.val := by omega
      simp only
      step as ⟨leaf, hleaf⟩
      have hleaf14 : leaf.val < 2 ^ 14 := by omega
      have hget := htLeaves_get (p := p) (bytesOf sk_seed) (bytesOf public_seed) d layer.val
        tree.val first_leaf.val (2 ^ height.val) target.val it.start.val hlt
      -- The two branches give the leaf node and the signature buffer.
      have hbranch : (if leaf = target then do
            let (leaf_node1, wots_signature2) ←
              wots.public_key_capture sk_seed public_seed
                { layer := layer, tree := tree, leaf := leaf } (some digits) ws
            ok (wots_signature2, leaf_node1)
          else do
            let leaf_node1 ←
              wots.public_key sk_seed public_seed { layer := layer, tree := tree, leaf := leaf }
            ok (ws, leaf_node1)) ⦃ ws1 leaf_node =>
          ws1.length = 1024 ∧
          bytesOf leaf_node = (Blincs.htLeaves p (bytesOf sk_seed) (bytesOf public_seed) d
            layer.val tree.val first_leaf.val (2 ^ height.val) target.val).1[it.start.val]! ∧
          (target.val < first_leaf.val + it.start.val + 1 →
            bytesOfSlice ws1 = (Blincs.htLeaves p (bytesOf sk_seed) (bytesOf public_seed) d
              layer.val tree.val first_leaf.val (2 ^ height.val) target.val).2) ⦄ := by
        by_cases hlt' : leaf = target
        · rw [ite_eq_left hlt']
          have hv : first_leaf.val + it.start.val = target.val := by rw [← hleaf, hlt']
          step with wots.public_key_capture.spec_some_len hr sk_seed public_seed
            _ digits ws d as ⟨pk, sg, hsgl, hcap⟩
          have hc1 := congrArg Prod.fst hcap
          have hc2 := congrArg Prod.snd hcap
          simp only [hlt'] at hc1 hc2
          refine ⟨hsgl, ?_, ?_⟩
          · rw [hget, ite_eq_left hv, hc1]
          · intro _
            rw [htLeaves_snd, hc2]
        · rw [ite_eq_right hlt']
          have hv : first_leaf.val + it.start.val ≠ target.val := by
            intro hc
            apply hlt'
            apply UScalar.eq_of_val_eq
            rw [hleaf, hc]
          step with wots.public_key.spec hr (wots.fold.spec hr) as ⟨pk, hpk⟩
          refine ⟨i3, ?_, ?_⟩
          · rw [hget, ite_eq_right hv, hpk, hleaf]
          · intro hc
            exact i4 (by omega)
      step with hbranch as ⟨ws1, leaf_node, hws1, hln, hsig⟩
      step with merkle.treehash_step.spec (T0 := hypertree.sign_subtree.closure)
        hypertree.sign_subtree.closure.Insts.CoreOpsFunctionFnPairU32U32Tweak hr
        (Blincs.tHt layer.val tree.val)
        (fun g => (Blincs.htLeaves p (bytesOf sk_seed) (bytesOf public_seed) d layer.val
          tree.val first_leaf.val (2 ^ height.val) target.val).1[g - first_leaf.val]!)
        public_seed pend height leaf leaf_node (layer, tree) as ⟨top, pending1, hstep⟩
      · rw [hln, hleaf]
        simp
      · rw [hleaf]
        exact inv.pending_pre hfirst
      · intro h u hh1 hh2 hu
        simp only [hypertree.sign_subtree.closure.Insts.CoreOpsFunctionFnPairU32U32Tweak.call]
        step with tweak.ht_node.spec as ⟨t, ht, htb⟩
        · rw [hu]
          exact shr_lt_pow14 hleaf14 (by omega)
        exact ⟨ht, htb⟩
      rw [hleaf] at hstep
      step as ⟨auth1, hcopy⟩
      · exact hstep.top_le.trans hH
      · rw [hleaf]
        exact inv.copy_pre hfirst ht1 ht2 hlt hstep.top_le
      rw [hleaf] at hcopy
      refine ⟨by rw [hend1]; exact i1, by omega, hws1, ?_, ?_, by omega⟩
      · rw [hs1]
        intro hc
        exact hsig (by omega)
      · rw [hs1]
        exact inv.step hfirst hstep hcopy
    · obtain ⟨rfl, hs1⟩ := hcase
      simp only [WP.spec_ok]
      have hfull : it.start.val = 2 ^ height.val := by omega
      rw [hfull] at i4 inv
      exact ⟨i3, i4 ht2, inv⟩
  · dsimp only
    refine ⟨he, by omega, hws, ?_, ?_⟩
    · intro hc
      omega
    · rw [hs]
      exact PassInv.init _ pending auth hauth hfirst ht1 ht2

/-! ## `sign_subtree` -/

/-- `sign_subtree` computes the subtree pass of the specification: the node
`(height, address.leaf >>> height)`, the WOTS-MT signature of `digest` and the authentication
path of the heights `1 ..= height`.

- `hr`: the Rust hash functions compute the primitives `p`.
- `h1`, `h2`, `h3`: the field ranges of the hypertree address.
- `hH`: the height is at most 14.
- `hws`, `hauth`: the buffer lengths. These are the conditions of the `debug_assert!`. -/
theorem hypertree.sign_subtree.spec (hr : HashRefines p)
    (sk_seed public_seed : Array U8 32#usize) (address : tweak.HtAddress) (height : U32)
    (digest : Array U8 16#usize) (wots_signature auth : Slice U8)
    (h1 : address.layer.val < 3) (h2 : address.tree.val < 2 ^ 22) (h3 : address.leaf.val < 2 ^ 14)
    (hH : height.val ≤ 14) (hws : wots_signature.length = 1024)
    (hauth : auth.length = 16 * height.val) :
    hypertree.sign_subtree sk_seed public_seed address height digest wots_signature auth
      ⦃ node ws auth' =>
        ws.length = 1024 ∧ auth'.length = 16 * height.val ∧
        (bytesOf node, bytesOfSlice ws, bytesOfSlice auth') =
          subtreeSign p (bytesOf sk_seed) (bytesOf public_seed) (bytesOf digest)
            address.layer.val address.tree.val address.leaf.val height.val ⦄ := by
  obtain ⟨hb1, hb2, hb3⟩ := subtree_base address.leaf.val height.val
  have hb4 := subtree_end address.leaf.val height.val h3 hH
  have hP14 : 2 ^ height.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hH
  have hwl : (Slice.len wots_signature).val = wots_signature.length := by simp
  have hal : (Slice.len auth).val = auth.length := by simp
  unfold hypertree.sign_subtree
  simp only [params.WOTS_SIG_LEN_eq, params.N_eq]
  step*
  have hfl : first_leaf.val = (address.leaf.val >>> height.val) <<< height.val := by
    rw [first_leaf_post, i5_post]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  have hi6 : i6.val = 2 ^ height.val := by rw [i6_post, one_shl_mod _ (by omega)]
  step with hypertree.sign_subtree_loop.spec hr sk_seed public_seed address.layer address.tree
    address.leaf height digits (bytesOf digest) first_leaf { start := 0#u32, «end» := i6 }
    wots_signature auth _ h1 h2 hH
    digits_post digits_post1 rfl hi6 hws hauth (by rw [hfl]; exact hb1) (by rw [hfl]; exact hb2)
    (by rw [hfl]; exact hb3) (by rw [hfl]; exact hb4) as ⟨ws1, auth1, pending1, hw1, hw2, inv⟩
  rw [hfl] at hw2 inv
  step as ⟨i7, i7_post⟩
  step as ⟨a1, a1_post⟩
  obtain ⟨hroot, hpath⟩ := PassInv.final_levels
    (fun h u blk => p.xof16 (bytesOf public_seed) blk (Blincs.tHt address.layer.val
      address.tree.val h u)) _ (htLeaves_size _ _ _ _ _ _ _ _) hb1 hb2 hb3 inv
  have hi7 : i7.val = height.val := by
    rw [i7_post]
    scalar_tac
  refine ⟨hw1, inv.auth_len, ?_⟩
  have hpl : height.val < pending1.val.length := by
    have hl15 : pending1.val.length = 15 := by simp
    omega
  rw [getElem!_pos pending1.val height.val hpl] at hroot
  simp only [subtreeSign, a1_post, hi7, hroot, hw2, hpath]
  rfl

/-- The subtree pass over a whole tree of height `H`, for a leaf below `2^H`. -/
theorem subtreeSign_whole (skSeed P cur : ByteArray) (l tree leaf H : Nat) (hl : leaf < 2 ^ H) :
    subtreeSign p skSeed P cur l tree leaf H =
      (let lv := Blincs.htLeaves p skSeed P cur l tree 0 (2 ^ H) leaf
       let levels := Blincs.merkleLevels (Blincs.htNode p P l tree) lv.1 H
       ((levels[H]!)[0]!, lv.2, Blincs.concat (Blincs.authPath levels leaf H))) := by
  have hb : (leaf >>> H) <<< H = 0 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hl]
    simp
  simp only [subtreeSign, hb, Nat.zero_shiftRight, Nat.zero_add, Nat.sub_zero]

/-- `Blincs.htSignLayer` is the subtree pass over a whole tree of height 8. -/
theorem htSignLayer_eq (skSeed P cur : ByteArray) (l tree leaf : Nat) (hl : leaf < 256) :
    Blincs.htSignLayer p skSeed P cur l tree leaf =
      ((subtreeSign p skSeed P cur l tree leaf 8).2.1 ++ (subtreeSign p skSeed P cur l tree leaf 8).2.2,
        (subtreeSign p skSeed P cur l tree leaf 8).1) := by
  rw [subtreeSign_whole _ _ _ _ _ _ 8 (by simpa using hl)]
  simp [Blincs.htSignLayer]

/-! ## `sign_lower_layer` -/

theorem hazmat.LOWER_HEIGHT_eq : hazmat.LOWER_HEIGHT = ok 8#u32 := by
  apply eq_ok_of_spec
  unfold hazmat.LOWER_HEIGHT params.HT_HEIGHTS
  step*

/-- `sign_lower_layer` writes the section `σ ∥ auth_{1..8}` of `Blincs.htSignLayer` to `out` and
returns the root of the tree, for the layer `layer` in `{0, 1}` and the slot remainder `rem`.

- `hr`: the Rust hash functions compute the primitives `p`.
- `hl`: the layer is 0 or 1. `hrem`: the remainder is below `2^30`.
- `hout`: `out` has `LOWER_LAYER_LEN = 1152` bytes. -/
theorem hazmat.sign_lower_layer.spec (hr : HashRefines p)
    (sk_seed public_seed : Array U8 32#usize) (layer rem : U32) (digest : Array U8 16#usize)
    (out : Slice U8) (hl : layer.val < 2) (hrem : rem.val < 2 ^ 30) (hout : out.length = 1152) :
    hazmat.sign_lower_layer sk_seed public_seed layer rem digest out ⦃ node out' =>
      out'.length = 1152 ∧
      (bytesOfSlice out', bytesOf node) =
        Blincs.htSignLayer p (bytesOf sk_seed) (bytesOf public_seed) (bytesOf digest) layer.val
          (rem.val / 256) (rem.val % 256) ⦄ := by
  unfold hazmat.sign_lower_layer
  simp only [hazmat.LOWER_HEIGHT_eq, params.WOTS_SIG_LEN_eq]
  step as ⟨i1, i1_post⟩
  step as ⟨i2, i2_post⟩
  step as ⟨i3, i3_post⟩
  step as ⟨i4, i4_post⟩
  have hi2 : i2.val = 256 := by
    rw [i2_post, one_shl_mod 8 (by omega)]
    rfl
  have hi4 : i4.val = rem.val % 256 := by
    rw [i4_post, UScalar.val_and, i3_post, hi2]
    exact Nat.and_two_pow_sub_one_eq_mod rem.val 8
  have hi1 : i1.val = rem.val / 256 := by rw [i1_post, Nat.shiftRight_eq_div_pow]
  have hi4lt : i4.val < 256 := by
    rw [hi4]
    exact Nat.mod_lt _ (by decide)
  clear i2_post
  have hol : (1024#usize).val ≤ out.length := by
    rw [hout]
    decide
  step with core.slice.Slice.split_at_mut.spec out 1024#usize hol
    as ⟨wots_out, auth_out, back, hwl, hal, hwv, hav, hback⟩
  step with hypertree.sign_subtree.spec hr sk_seed public_seed
    { layer := layer, tree := i1, leaf := i4 } 8#u32 digest wots_out auth_out
    (by show layer.val < 3; omega) (by show i1.val < 2 ^ 22; omega)
    (by show i4.val < 2 ^ 14; omega) (by decide) hwl (by rw [hal, hout]; rfl)
    as ⟨a, ws, au, hwsl, haul, heq⟩
  obtain ⟨hb1, hb2⟩ := hback ws au hwsl (by rw [haul, hout])
  have e1 := congrArg Prod.fst heq
  have e2 := congrArg (fun x => x.2.1) heq
  have e3 := congrArg (fun x => x.2.2) heq
  simp only at e1 e2 e3
  refine ⟨by rw [hb2, hout], ?_⟩
  rw [← hi1, ← hi4, htSignLayer_eq _ _ _ _ _ _ hi4lt, bytesOfSlice_eq, hb1, bytesOfList_append,
    ← bytesOfSlice_eq, ← bytesOfSlice_eq]
  rw [← e1, ← e2, ← e3]

end blincs_ref
