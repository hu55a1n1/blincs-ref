import BlincsRef.Funs
import Blincs.Tweak

/-! # The tweak functions agree with Table 2 of the specification

The Rust functions are in `src/tweak.rs`. The specification functions are in
`lean/Blincs/Tweak.lean`. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

theorem tFprf_eq (J i pair : Nat) :
    Blincs.tFprf J i pair = Blincs.tDom 4 ||| (J <<< 14) ||| (i <<< 10) ||| pair := rfl

theorem tLeaf_eq (J i g : Nat) :
    Blincs.tLeaf J i g = Blincs.tDom 5 ||| (J <<< 15) ||| (i <<< 11) ||| g := rfl

theorem tFnode_eq (J i h u : Nat) :
    Blincs.tFnode J i h u = Blincs.tDom 6 ||| (J <<< 19) ||| (i <<< 15) ||| (h <<< 11) ||| u := rfl

theorem tFq_eq (J lvl q : Nat) :
    Blincs.tFq J lvl q = Blincs.tDom 7 ||| (J <<< 4) ||| (lvl <<< 2) ||| q := rfl

theorem tWprf_eq (l tree leaf pair : Nat) :
    Blincs.tWprf l tree leaf pair =
      Blincs.tDom 8 ||| (l <<< 41) ||| (tree <<< 19) ||| (leaf <<< 5) ||| pair := rfl

theorem tWch_eq (l tree leaf c step : Nat) :
    Blincs.tWch l tree leaf c step =
      Blincs.tDom 9 ||| (l <<< 44) ||| (tree <<< 22) ||| (leaf <<< 8) ||| (c <<< 2) ||| step := rfl

theorem tWq_eq (l tree leaf lvl q : Nat) :
    Blincs.tWq l tree leaf lvl q =
      Blincs.tDom 10 ||| (l <<< 42) ||| (tree <<< 20) ||| (leaf <<< 6) ||| (lvl <<< 4) ||| q := rfl

theorem tHt_eq (l tree h u : Nat) :
    Blincs.tHt l tree h u = Blincs.tDom 11 ||| (l <<< 40) ||| (tree <<< 18) ||| (h <<< 14) ||| u := rfl

/-- A left shift in `u64` loses no bits when the result is below `2^64`. -/
theorem shl_mod (x s : Nat) (h : x * 2 ^ s < 2 ^ 64) : x <<< s % U64.size = x <<< s := by
  rw [Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by scalar_tac)

/-- `1 ≪ k` in `u32` is `2^k` for `k ≤ 31`. -/
theorem one_shl_mod (k : Nat) (hk : k ≤ 31) : 1 <<< k % U32.size = 2 ^ k := by
  have h : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (by scalar_tac)

/-- Rewrites the value of a chain of shifts and ORs in `u64` to the same chain on `Nat`. -/
macro "tweak_simp" : tactic =>
  `(tactic| simp (disch := omega) only [*, UScalar.val_or, U32.cast_U64_val_eq, shl_mod,
      Nat.or_assoc])

/-- Proves that a chain of shifts and ORs is below a power of 2. -/
macro "tweak_bound" : tactic =>
  `(tactic| ((try simp only [Nat.shiftLeft_eq, Nat.reduceAdd]); (repeat' apply Nat.or_lt_two_pow) <;> omega))

/-- `Tweak::new(domain, payload)` is `domain ≪ 54 | payload`. The result is below `2^58`. -/
@[step]
theorem tweak.Tweak.new.spec (domain payload : U64)
    (h1 : 1 ≤ domain.val) (h2 : domain.val ≤ 12) (h3 : payload.val < 2 ^ 54) :
    tweak.Tweak.new domain payload ⦃ t => t.val = Blincs.tDom domain.val ||| payload.val ∧ t.val < 2 ^ 58 ⦄ := by
  unfold tweak.Tweak.new
  step*
  tweak_simp
  exact ⟨rfl, by tweak_bound⟩

@[step]
theorem tweak.fors_prf.spec (slot tree pair : U32)
    (h1 : slot.val < 2 ^ 30) (h2 : tree.val < 16) (h3 : pair.val < 2 ^ 10) :
    tweak.fors_prf slot tree pair
      ⦃ t => t.val = Blincs.tFprf slot.val tree.val pair.val ∧ t.val < 2 ^ 58 ⦄ := by
  unfold tweak.fors_prf
  step*
  · tweak_simp
    tweak_bound
  · refine ⟨?_, t_post1⟩
    tweak_simp
    simp only [tFprf_eq, Nat.or_assoc]

@[step]
theorem tweak.fors_leaf.spec (slot tree leaf : U32)
    (h1 : slot.val < 2 ^ 30) (h2 : tree.val < 16) (h3 : leaf.val < 2 ^ 11) :
    tweak.fors_leaf slot tree leaf
      ⦃ t => t.val = Blincs.tLeaf slot.val tree.val leaf.val ∧ t.val < 2 ^ 58 ⦄ := by
  unfold tweak.fors_leaf
  step*
  · tweak_simp
    tweak_bound
  · refine ⟨?_, t_post1⟩
    tweak_simp
    simp only [tLeaf_eq, Nat.or_assoc]

@[step]
theorem tweak.fors_node.spec (slot tree height index : U32)
    (h1 : slot.val < 2 ^ 30) (h2 : tree.val < 16) (h3 : 1 ≤ height.val) (h4 : height.val ≤ 11)
    (h5 : index.val < 2 ^ (11 - height.val)) :
    tweak.fors_node slot tree height index
      ⦃ t => t.val = Blincs.tFnode slot.val tree.val height.val index.val ∧ t.val < 2 ^ 58 ⦄ := by
  have h6 : index.val < 2 ^ 11 :=
    Nat.lt_of_lt_of_le h5 (Nat.pow_le_pow_right (by decide) (by omega))
  unfold tweak.fors_node
  step*
  · have : i2.val = 2 ^ (11 - height.val) := by rw [i2_post, i1_post, one_shl_mod _ (by omega)]
    scalar_tac
  · clear h5
    tweak_simp
    tweak_bound
  · refine ⟨?_, t_post1⟩
    clear h5
    tweak_simp
    simp only [tFnode_eq, Nat.or_assoc]

@[step]
theorem tweak.fors_quad.spec (slot level index : U32)
    (h1 : slot.val < 2 ^ 30) (h2 : level.val < 2) (h3 : index.val < 4 >>> (2 * level.val)) :
    tweak.fors_quad slot level index
      ⦃ t => t.val = Blincs.tFq slot.val level.val index.val ∧ t.val < 2 ^ 58 ⦄ := by
  have h4 : index.val < 2 ^ 3 := Nat.lt_of_lt_of_le h3 (Nat.le_trans (Nat.shiftRight_le _ _) (by decide))
  unfold tweak.fors_quad
  step*
  · tweak_simp
    tweak_bound
  · refine ⟨?_, t_post1⟩
    tweak_simp
    simp only [tFq_eq, Nat.or_assoc]

/-- `HtAddress::pack(leaf_shift)` puts `leaf` at bit `leaf_shift`, `tree` 14 bits above it and
`layer` 36 bits above it. -/
@[step]
theorem tweak.HtAddress.pack.spec (a : tweak.HtAddress) (leaf_shift : U32)
    (h1 : a.layer.val < 3) (h2 : a.tree.val < 2 ^ 22) (h3 : a.leaf.val < 2 ^ 14)
    (h4 : leaf_shift.val ≤ 8) :
    tweak.HtAddress.pack a leaf_shift
      ⦃ r => r.val = (a.layer.val <<< (leaf_shift.val + 36)) |||
        (a.tree.val <<< (leaf_shift.val + 14)) ||| (a.leaf.val <<< leaf_shift.val) ⦄ := by
  unfold tweak.HtAddress.pack
  step*
  have hs : leaf_shift.val = 0 ∨ leaf_shift.val = 1 ∨ leaf_shift.val = 2 ∨ leaf_shift.val = 3 ∨
      leaf_shift.val = 4 ∨ leaf_shift.val = 5 ∨ leaf_shift.val = 6 ∨ leaf_shift.val = 7 ∨
      leaf_shift.val = 8 := by omega
  simp only [UScalar.val_or, i8_post, i4_post, i7_post, i10_post, i3_post, i6_post, i2_post, i5_post,
    i9_post, U32.cast_U64_val_eq]
  rcases hs with hs | hs | hs | hs | hs | hs | hs | hs | hs <;>
    simp (disch := omega) only [hs, Nat.reduceAdd, shl_mod]

@[step]
theorem tweak.wots_prf.spec (a : tweak.HtAddress) (pair : U32)
    (h1 : a.layer.val < 3) (h2 : a.tree.val < 2 ^ 22) (h3 : a.leaf.val < 2 ^ 14)
    (h4 : pair.val < 32) :
    tweak.wots_prf a pair
      ⦃ t => t.val = Blincs.tWprf a.layer.val a.tree.val a.leaf.val pair.val ∧ t.val < 2 ^ 58 ⦄ := by
  unfold tweak.wots_prf
  step*
  · tweak_simp
    tweak_bound
  · refine ⟨?_, t_post1⟩
    tweak_simp
    simp only [tWprf_eq, Nat.or_assoc]

@[step]
theorem tweak.wots_chain.spec (a : tweak.HtAddress) (chain step : U32)
    (h1 : a.layer.val < 3) (h2 : a.tree.val < 2 ^ 22) (h3 : a.leaf.val < 2 ^ 14)
    (h4 : chain.val < 64) (h5 : step.val < 4) :
    tweak.wots_chain a chain step
      ⦃ t => t.val = Blincs.tWch a.layer.val a.tree.val a.leaf.val chain.val step.val ∧ t.val < 2 ^ 58 ⦄ := by
  unfold tweak.wots_chain
  step*
  · tweak_simp
    tweak_bound
  · refine ⟨?_, t_post1⟩
    tweak_simp
    simp only [tWch_eq, Nat.or_assoc]

@[step]
theorem tweak.wots_quad.spec (a : tweak.HtAddress) (level index : U32)
    (h1 : a.layer.val < 3) (h2 : a.tree.val < 2 ^ 22) (h3 : a.leaf.val < 2 ^ 14)
    (h4 : level.val < 3) (h5 : index.val < 16 >>> (2 * level.val)) :
    tweak.wots_quad a level index
      ⦃ t => t.val = Blincs.tWq a.layer.val a.tree.val a.leaf.val level.val index.val ∧ t.val < 2 ^ 58 ⦄ := by
  have h6 : index.val < 2 ^ 4 :=
    Nat.lt_of_lt_of_le h5 (Nat.le_trans (Nat.shiftRight_le _ _) (by decide))
  unfold tweak.wots_quad
  step*
  · tweak_simp
    tweak_bound
  · refine ⟨?_, t_post1⟩
    tweak_simp
    simp only [tWq_eq, Nat.or_assoc]

@[step]
theorem tweak.ht_node.spec (layer tree height index : U32)
    (h1 : layer.val < 3) (h2 : tree.val < 2 ^ 22) (h3 : 1 ≤ height.val) (h4 : height.val ≤ 14)
    (h5 : index.val < 2 ^ (14 - height.val)) :
    tweak.ht_node layer tree height index
      ⦃ t => t.val = Blincs.tHt layer.val tree.val height.val index.val ∧ t.val < 2 ^ 58 ⦄ := by
  have h6 : index.val < 2 ^ 14 :=
    Nat.lt_of_lt_of_le h5 (Nat.pow_le_pow_right (by decide) (by omega))
  unfold tweak.ht_node
  step*
  · have : i2.val = 2 ^ (14 - height.val) := by rw [i2_post, i1_post, one_shl_mod _ (by omega)]
    scalar_tac
  · clear h5
    tweak_simp
    tweak_bound
  · refine ⟨?_, t_post1⟩
    clear h5
    tweak_simp
    simp only [tHt_eq, Nat.or_assoc]

/-! ## The four constants -/

theorem tweak.K_MSG.spec : tweak.K_MSG ⦃ t => t.val = Blincs.tKMsg ∧ t.val < 2 ^ 58 ⦄ := by
  unfold tweak.K_MSG
  step*
  exact ⟨by rw [t_post]; rfl, t_post1⟩

theorem tweak.H_MSG_FIN.spec : tweak.H_MSG_FIN ⦃ t => t.val = Blincs.tHMsgFin ∧ t.val < 2 ^ 58 ⦄ := by
  unfold tweak.H_MSG_FIN
  step*
  exact ⟨by rw [t_post]; rfl, t_post1⟩

theorem tweak.KDF_SALT.spec : tweak.KDF_SALT ⦃ t => t.val = Blincs.tKdfSalt ∧ t.val < 2 ^ 58 ⦄ := by
  unfold tweak.KDF_SALT
  step*
  exact ⟨by rw [t_post]; rfl, t_post1⟩

theorem tweak.SK_PRF.spec : tweak.SK_PRF ⦃ t => t.val = Blincs.tSkPrf ∧ t.val < 2 ^ 58 ⦄ := by
  unfold tweak.SK_PRF
  step*
  exact ⟨by rw [t_post]; rfl, t_post1⟩

end blincs_ref
