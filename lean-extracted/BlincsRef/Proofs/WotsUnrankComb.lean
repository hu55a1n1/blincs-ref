import BlincsRef.Proofs.WotsComb

/-! # `wots::unrank_comb` agrees with `UnrankComb` of the specification

The Rust function is `unrank_comb` in `src/wots.rs`. The specification function is
`Blincs.unrankComb` in `lean/Blincs/WotsMT.lean`. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

/-! ## Facts about the specification -/

/-- The check of `comb_descend` as one closed term. -/
def combDescendCheck : Bool :=
  (List.range 63).all fun x => (List.range 24).all fun m =>
    decide (1 ≤ m → m ≤ x + 1 →
      Blincs.comb (x + 1) m * (x + 1 - m) < 2 ^ 62 ∧
      Blincs.comb (x + 1) m * (x + 1 - m) / (x + 1) = Blincs.comb x m)

theorem combDescendCheck_true : combDescendCheck = true := by decide +kernel

/-- One step of the descent of Algorithm 1 goes from `Comb(x + 1, m)` to `Comb(x, m)`, and the
product is below `2^62`. -/
theorem comb_descend (x m : Nat) (hx : x + 1 < 64) (hm1 : 1 ≤ m) (hm : m ≤ 23) (hmx : m ≤ x + 1) :
    Blincs.comb (x + 1) m * (x + 1 - m) < 2 ^ 62 ∧
    Blincs.comb (x + 1) m * (x + 1 - m) / (x + 1) = Blincs.comb x m := by
  have h := combDescendCheck_true
  simp only [combDescendCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h x (by omega) m (by omega) hm1 hmx

theorem comb_zero_of_lt (x m : Nat) (h : x < m) : Blincs.comb x m = 0 := by
  simp [Blincs.comb, h]

/-- The result `(x', c')` of the descent from `(x, Comb(x, m))`. -/
theorem unrankDescend_props (m r : Nat) (hm1 : 1 ≤ m) (hm : m ≤ 23) :
    ∀ x, x < 64 → m ≤ x + 1 →
      (Blincs.unrankDescend m r x (Blincs.comb x m)).1 ≤ x ∧
      m ≤ (Blincs.unrankDescend m r x (Blincs.comb x m)).1 + 1 ∧
      (Blincs.unrankDescend m r x (Blincs.comb x m)).2 ≤ r ∧
      (Blincs.unrankDescend m r x (Blincs.comb x m)).2 =
        Blincs.comb (Blincs.unrankDescend m r x (Blincs.comb x m)).1 m := by
  intro x
  induction x with
  | zero =>
    intro _ h
    have : Blincs.comb 0 m = 0 := comb_zero_of_lt 0 m (by omega)
    simp [Blincs.unrankDescend, this]
    omega
  | succ x ih =>
    intro hx hmx
    unfold Blincs.unrankDescend
    split
    · rename_i hc
      have hmx' : m ≤ x + 1 := by
        by_contra hn
        rw [comb_zero_of_lt (x + 1) m (by omega)] at hc
        omega
      rw [(comb_descend x m hx hm1 hm hmx').2]
      have := ih (by omega) hmx'
      omega
    · simp
      omega

/-- The positions that `unrankCombDesc` gives are at most `top` and strictly decreasing. -/
theorem unrankCombDesc_props : ∀ (k top r : Nat), k ≤ 23 → top < 64 → k ≤ top + 1 →
    (∀ y ∈ Blincs.unrankCombDesc k top r, y ≤ top) ∧
    (Blincs.unrankCombDesc k top r).Pairwise (· > ·) := by
  intro k
  induction k with
  | zero => intros; simp [Blincs.unrankCombDesc]
  | succ j ih =>
    intro top r hk htop hle
    have hd := unrankDescend_props (j + 1) r (by omega) hk top htop hle
    simp only [Blincs.unrankCombDesc]
    generalize Blincs.unrankDescend (j + 1) r top (Blincs.comb top (j + 1)) = res at hd
    obtain ⟨x, c⟩ := res
    simp only at hd ⊢
    cases j with
    | zero => simp [Blincs.unrankCombDesc]; omega
    | succ j =>
      have := ih (x - 1) (r - c) (by omega) (by omega) (by omega)
      simp only [List.mem_cons, forall_eq_or_imp, List.pairwise_cons]
      refine ⟨⟨hd.1, fun y hy => ?_⟩, fun y hy => ?_, this.2⟩
      · have := this.1 y hy; omega
      · have := this.1 y hy; omega

theorem unrankCombDesc_length (k top r : Nat) : (Blincs.unrankCombDesc k top r).length = k := by
  induction k generalizing top r with
  | zero => rfl
  | succ j ih => simp [Blincs.unrankCombDesc, ih]

theorem unrankComb_length (n k r : Nat) : (Blincs.unrankComb n k r).length = k := by
  simp [Blincs.unrankComb, unrankCombDesc_length]

/-- The positions of `UnrankComb(n, k, r)` are below `n` and strictly increasing. -/
theorem unrankComb_props (n k r : Nat) (hk : k ≤ 23) (hn : n ≤ 64) (hkn : k ≤ n) (hn1 : 1 ≤ n) :
    (∀ y ∈ Blincs.unrankComb n k r, y < n) ∧ (Blincs.unrankComb n k r).Pairwise (· < ·) := by
  have h := unrankCombDesc_props k (n - 1) r hk (by omega) (by omega)
  simp only [Blincs.unrankComb, List.mem_reverse, List.pairwise_reverse]
  exact ⟨fun y hy => by have := h.1 y hy; omega, h.2⟩

/-! ## The descent loop -/

theorem unrankDescend_done (m r x c : Nat) (h : ¬ c > r) :
    Blincs.unrankDescend m r x c = (x, c) := by
  cases x <;> simp [Blincs.unrankDescend, h]

/-- The `while` loop of `unrank_comb` is `unrankDescend`. The loop starts at `c = Comb(x, m)`. -/
@[step]
theorem wots.unrank_comb_loop0_loop0.spec (r m x c : U64)
    (hm1 : 1 ≤ m.val) (hm : m.val ≤ 23) (hx : x.val < 64) (hmx : m.val ≤ x.val + 1)
    (hc : c.val = Blincs.comb x.val m.val) :
    wots.unrank_comb_loop0_loop0 r m x c ⦃ x' c' =>
      (x'.val, c'.val) = Blincs.unrankDescend m.val r.val x.val c.val ⦄ := by
  unfold wots.unrank_comb_loop0_loop0
  apply loop.spec_decr_nat (fun (p : U64 × U64) => p.1.val)
    (fun p => p.1.val ≤ x.val ∧ m.val ≤ p.1.val + 1 ∧ p.2.val = Blincs.comb p.1.val m.val ∧
      Blincs.unrankDescend m.val r.val p.1.val p.2.val =
        Blincs.unrankDescend m.val r.val x.val c.val)
  · rintro ⟨xa, ca⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4 ⊢
    unfold wots.unrank_comb_loop0_loop0.body
    split
    · rename_i hgt
      have hgt' : ca.val > r.val := by scalar_tac
      have hpos : m.val ≤ xa.val := by
        by_contra hn
        rw [comb_zero_of_lt _ _ (by omega)] at h3
        omega
      obtain ⟨y, hy⟩ : ∃ y, xa.val = y + 1 := ⟨xa.val - 1, by omega⟩
      have hd := comb_descend y m.val (by omega) hm1 hm (by omega)
      have hstep : Blincs.unrankDescend m.val r.val xa.val ca.val =
          Blincs.unrankDescend m.val r.val y (Blincs.comb y m.val) := by
        rw [← hd.2, hy, ← hy, ← h3, hy]
        simp [Blincs.unrankDescend, hgt']
      rw [← hy, ← h3] at hd
      step*
    · rename_i hgt
      simp only [WP.spec_ok]
      rw [← h4, unrankDescend_done _ _ _ _ (by scalar_tac)]
      rfl
  · exact ⟨Nat.le_refl _, hmx, hc, rfl⟩

/-! ## The loop over the positions -/

/-- A cast from `u64` to `usize` keeps a value below `2^32`. -/
theorem cast_usize_val (x : U64) (h : x.val < 2 ^ 32) : (UScalar.cast .Usize x).val = x.val := by
  have h1 : (2 : Nat) ^ 32 ≤ 2 ^ System.Platform.numBits :=
    Nat.pow_le_pow_right (by decide) (by rcases System.Platform.numBits_eq with h | h <;> omega)
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h h1)

theorem drop_set_self {α : Type _} (l : List α) (j : Nat) (v : α) (h : j < l.length) :
    (l.set j v).drop j = v :: l.drop (j + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h), List.getElem_set_self,
    List.drop_set_of_lt (by omega)]

/-- `next` of a reversed range of `usize` gives `end - 1` and moves `end` down. -/
@[step]
theorem rev_range_usize_next_spec (it : core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) it
    ⦃ o it' => it'.iter.start = it.iter.start ∧
      if it.iter.start.val < it.iter.end.val then
        o = some it'.iter.end ∧ it'.iter.end.val = it.iter.end.val - 1
      else o = none ∧ it'.iter.end = it.iter.end ⦄ := by
  have hlt : core.cmp.PartialOrdUsize.lt it.iter.start it.iter.end =
      ok (decide (it.iter.start.val < it.iter.end.val)) := rfl
  simp only [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.backward_checked, hlt, bind_ok]
  by_cases h : it.iter.start.val < it.iter.end.val
  · have h1 : 1 ≤ it.iter.end.val := by omega
    simp [h, h1, WP.spec_ok, WP.uncurry']
  · simp [h, WP.spec_ok, WP.uncurry']

theorem wots.unrank_comb_loop0.spec
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
    (r : U64) (positions : Slice Usize) (top : U64)
    (hstart : iter.iter.start.val = 0) (he : iter.iter.end.val ≤ positions.length)
    (hk : iter.iter.end.val ≤ 23) (htop : top.val ≤ 64) (hle : iter.iter.end.val ≤ top.val) :
    wots.unrank_comb_loop0 iter r positions top ⦃ ps =>
      ps.val.map (·.val) =
        (Blincs.unrankCombDesc iter.iter.end.val (top.val - 1) r.val).reverse ++
          (positions.val.drop iter.iter.end.val).map (·.val) ⦄ := by
  unfold wots.unrank_comb_loop0
  apply loop.spec_decr_nat
    (fun (p : core.iter.adapters.rev.Rev (core.ops.range.Range Usize) × U64 × Slice Usize × U64) =>
      p.1.iter.end.val)
    (fun p => p.1.iter.start.val = 0 ∧ p.1.iter.end.val ≤ p.2.2.1.length ∧
      p.1.iter.end.val ≤ 23 ∧ p.2.2.2.val ≤ 64 ∧ p.1.iter.end.val ≤ p.2.2.2.val ∧
      (Blincs.unrankCombDesc p.1.iter.end.val (p.2.2.2.val - 1) p.2.1.val).reverse ++
          (p.2.2.1.val.drop p.1.iter.end.val).map (·.val) =
        (Blincs.unrankCombDesc iter.iter.end.val (top.val - 1) r.val).reverse ++
          (positions.val.drop iter.iter.end.val).map (·.val))
  · rintro ⟨it, ra, ps, ta⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    simp only at h1 h2 h3 h4 h5 h6 ⊢
    unfold wots.unrank_comb_loop0.body
    step as ⟨o, it1, hs, ho⟩
    split at ho
    · obtain ⟨rfl, hend⟩ := ho
      simp only
      step as ⟨i, hi⟩
      step as ⟨m, hm⟩
      step as ⟨x, hx⟩
      step as ⟨c, hc⟩
      step as ⟨x1, c1, hd⟩
      have hmv : m.val = it.iter.end.val := by
        rw [hm, hi]
        scalar_tac
      have hp := unrankDescend_props m.val ra.val (by omega) (by omega) x.val (by omega) (by omega)
      rw [← hc, ← hd] at hp
      simp only at hp
      have hdesc : Blincs.unrankCombDesc it.iter.end.val (ta.val - 1) ra.val =
          x1.val :: Blincs.unrankCombDesc it1.iter.end.val (x1.val - 1) (ra.val - c1.val) := by
        have e : it.iter.end.val = it1.iter.end.val + 1 := by omega
        rw [e]
        simp only [Blincs.unrankCombDesc]
        rw [← e, ← hmv, ← hx, ← hc, ← hd]
      step*
      have hsl : s.length = ps.length := by rw [s_post, Slice.set_length]
      have hx1 : x1.val ≤ 63 := by omega
      have hi1 : i1.val = x1.val := by rw [i1_post, cast_usize_val _ (by omega)]
      have hdrop : (s.val.drop it1.iter.end.val).map (·.val) =
          x1.val :: (ps.val.drop it.iter.end.val).map (·.val) := by
        have e : it.iter.end.val = it1.iter.end.val + 1 := by omega
        have hj : it1.iter.end.val < ps.val.length := by
          have : ps.length = ps.val.length := rfl
          omega
        rw [s_post, e, Slice.set_val_eq, drop_set_self _ _ _ hj]
        rw [List.map_cons, hi1]
      rw [r1_post, hdrop, ← h6, hdesc]
      refine ⟨by rw [hs]; exact h1, by omega, by omega, by omega, by omega, by simp, by omega⟩
    · obtain ⟨rfl, hend⟩ := ho
      simp only [WP.spec_ok]
      have : it.iter.end.val = 0 := by omega
      simpa [this, Blincs.unrankCombDesc] using h6
  · exact ⟨hstart, he, hk, htop, hle, rfl⟩

/-- `unrank_comb(n, r, positions)` writes `UnrankComb(n, k, r)` to `positions`, with
`k = positions.len()`, for `k ≤ 23`, `k ≤ n` and `n ≤ 64`. The four calls of `unrank` have
`(n, k)` = `(64, 23)`, `(41, 14)`, `(27, 12)` and `(15, 9)`. The theorem holds for each rank `r`. -/
@[step]
theorem wots.unrank_comb.spec (n r : U64) (positions : Slice Usize)
    (hk : positions.length ≤ 23) (hn : n.val ≤ 64) (hkn : positions.length ≤ n.val) :
    wots.unrank_comb n r positions ⦃ ps =>
      ps.val.map (·.val) = Blincs.unrankComb n.val positions.length r.val ⦄ := by
  unfold wots.unrank_comb
  step as ⟨iter, hiter⟩
  have h1 : iter.iter.start.val = 0 := by rw [hiter]; rfl
  have h2 : iter.iter.end.val = positions.length := by rw [hiter]; rfl
  apply WP.spec_mono (wots.unrank_comb_loop0.spec iter r positions n h1 (by omega) (by omega) hn
    (by omega))
  intro ps hps
  have : positions.length = positions.val.length := rfl
  rw [hps, h2, Blincs.unrankComb, this, List.drop_length]
  simp

end blincs_ref

