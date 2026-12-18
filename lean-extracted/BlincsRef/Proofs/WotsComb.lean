import BlincsRef.Funs
import Blincs.WotsMT

/-! # `wots::comb` agrees with `Comb` of the specification

The Rust function is `comb` in `src/wots.rs`. The specification function is `Blincs.comb` in
`lean/Blincs/WotsMT.lean`. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

/-- The value of `result` in `Comb(x, m)` after `i` rounds. `s` is the short side
`min m (x - m)`. -/
def combPartial (x s i : Nat) : Nat :=
  (List.range i).foldl (fun res j => res * (x - s + (j + 1)) / (j + 1)) 1

theorem combPartial_succ (x s i : Nat) :
    combPartial x s (i + 1) = combPartial x s i * (x - s + (i + 1)) / (i + 1) := by
  simp [combPartial, List.range_succ]

theorem comb_eq (x m : Nat) (h : m ≤ x) :
    Blincs.comb x m = combPartial x (min m (x - m)) (min m (x - m)) := by
  simp [Blincs.comb, combPartial, Nat.not_lt.mpr h]

/-- The check of `combPartial_bound` as one closed term. -/
def combBoundCheck : Bool :=
  (List.range 64).all fun x => (List.range 24).all fun m =>
    (List.range (min m (x - m))).all fun i =>
      decide (combPartial x (min m (x - m)) i * (x - min m (x - m) + (i + 1)) < 2 ^ 62)

theorem combBoundCheck_true : combBoundCheck = true := by decide +kernel

/-- Each product of `Comb(x, m)` is below `2^62`, for `x < 64` and `m ≤ 23`. -/
theorem combPartial_bound (x m i : Nat) (hx : x < 64) (hm : m ≤ 23) (hi : i < min m (x - m)) :
    combPartial x (min m (x - m)) i * (x - min m (x - m) + (i + 1)) < 2 ^ 62 := by
  have h := combBoundCheck_true
  simp only [combBoundCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h x hx m (by omega) i hi

theorem wots.comb_loop.spec (x s : U64) (iter : core.ops.range.RangeInclusive U64) (result : U64)
    (hs : s.val ≤ x.val) (hend : iter.end = s)
    (hstart : 1 ≤ iter.start.val)
    (hbound : ∀ i < s.val, combPartial x.val s.val i * (x.val - s.val + (i + 1)) < 2 ^ 62)
    (hinv : if iter.exhausted then result.val = combPartial x.val s.val s.val
      else iter.start.val ≤ s.val + 1 ∧ result.val = combPartial x.val s.val (iter.start.val - 1)) :
    wots.comb_loop iter x s result ⦃ r => r.val = combPartial x.val s.val s.val ⦄ := by
  unfold wots.comb_loop
  apply loop.spec_decr_nat
    (fun (p : core.ops.range.RangeInclusive U64 × U64) =>
      if p.1.exhausted then 0 else s.val + 2 - p.1.start.val)
    (fun p => p.1.end = s ∧ 1 ≤ p.1.start.val ∧
      if p.1.exhausted then p.2.val = combPartial x.val s.val s.val
      else p.1.start.val ≤ s.val + 1 ∧ p.2.val = combPartial x.val s.val (p.1.start.val - 1))
  · rintro ⟨⟨st, en, ex⟩, res⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3 ⊢
    subst h1
    have hb : ex = false → st.val ≤ en.val →
        res.val * (x.val - en.val + st.val) < 2 ^ 62 ∧
        res.val * (x.val - en.val + st.val) / st.val = combPartial x.val en.val st.val := by
      intro he hle
      simp only [he, Bool.false_eq_true, ↓reduceIte] at h3
      have h4 := hbound (st.val - 1) (by omega)
      have h5 := combPartial_succ x.val en.val (st.val - 1)
      have e : st.val - 1 + 1 = st.val := by omega
      rw [e] at h4 h5
      rw [h5, h3.2]
      exact ⟨h4, rfl⟩
    unfold wots.comb_loop.body
    cases ex
    · by_cases hlt : en.val < st.val
      · step*
      · obtain ⟨hb1, hb2⟩ := hb rfl (by omega)
        step as ⟨o, iter1, o_post⟩
        simp only [Bool.false_eq_true, false_or, hlt, ↓reduceIte] at o_post
        have ho : o = some st := by split at o_post <;> exact o_post.1
        subst ho
        simp only
        step*
        · rw [result1_post, i3_post, i2_post, i1_post, hb2]
          split at o_post
          · obtain ⟨-, q1, q2, q3⟩ := o_post
            simp only [q2, q3, q1, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
            scalar_tac
          · obtain ⟨-, q1, q2, q3⟩ := o_post
            have : st.val = en.val := by omega
            simp only [q2, q3, q1, ↓reduceIte, this]
            scalar_tac
    · step*
  · exact ⟨hend, hstart, hinv⟩

/-- `comb(x, m)` returns `Comb(x, m)` of the specification, for `x < 64` and `m ≤ 23`.
`unrank_comb` calls `comb` in this range only. -/
@[step]
theorem wots.comb.spec (x m : U64) (hx : x.val < 64) (hm : m.val ≤ 23) :
    wots.comb x m ⦃ r => r.val = Blincs.comb x.val m.val ⦄ := by
  unfold wots.comb
  split
  · have : x.val < m.val := by scalar_tac
    simp [Blincs.comb, this]
  · have hle : m.val ≤ x.val := by scalar_tac
    step*
    have hm1 : m1.val = min m.val (x.val - m.val) := by
      rw [‹m1 = core.cmp.impls.OrdU64.min m i›, core.cmp.impls.OrdU64.min_val, i_post]
    rw [comb_eq _ _ hle, ← hm1]
    apply wots.comb_loop.spec
    · scalar_tac
    · exact m1_post
    · simp [iter_post]
    · intro i hi
      rw [hm1] at hi ⊢
      exact combPartial_bound x.val m.val i hx hm hi
    · simp [«Bool.false_post», iter_post, combPartial]

end blincs_ref
