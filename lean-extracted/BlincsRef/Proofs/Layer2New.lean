import BlincsRef.Proofs.Layer2

/-! # `Layer2::new` and the conversions of `HMin`

The Rust functions are `Layer2::new`, `HMin::try_from` and `u8::from(HMin)` in `src/hazmat.rs`. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

/-- The condition of `Layer2::new` on the number of slots `n = nodes.len() + 1`. -/
theorem slots_valid_iff (n : Nat) :
    (∃ hmin, hmin ≤ 14 ∧ n = 2 ^ (15 - hmin)) ↔ n.isPowerOfTwo ∧ 2 ≤ n ∧ n ≤ 2 ^ 15 := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨⟨15 - h, rfl⟩, ?_, Nat.pow_le_pow_right (by decide) (by omega)⟩
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (15 - h) := Nat.pow_le_pow_right (by decide) (by omega)
  · rintro ⟨⟨k, rfl⟩, h2, h15⟩
    have hk15 : k ≤ 15 := (Nat.pow_le_pow_iff_right (by decide)).mp h15
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at h2
      · exact h
    exact ⟨15 - k, by omega, by congr 1; omega⟩

/-- `Layer2::new` returns the view of `nodes` exactly when the slice holds `2^(15 - h_min) - 1`
nodes for one `h_min ≤ 14`. This is the condition `Layer2Valid`. In all other cases the result
is `None`.

- `hlen`: the slice has less than `usize::MAX` nodes. A Rust slice of 16-byte nodes has at most
  `isize::MAX / 16` nodes. -/
theorem hazmat.Layer2.new.spec (nodes : Slice (Array U8 16#usize))
    (hlen : nodes.length < Usize.max) :
    hazmat.Layer2.new nodes ⦃ r =>
      ((∃ hmin, Layer2Valid nodes hmin) → r = some nodes) ∧
      ((¬ ∃ hmin, Layer2Valid nodes hmin) → r = none) ⦄ := by
  have hiff : (∃ hmin, Layer2Valid nodes hmin) ↔
      (nodes.length + 1).isPowerOfTwo ∧ 2 ≤ nodes.length + 1 ∧ nodes.length + 1 ≤ 2 ^ 15 := by
    rw [← slots_valid_iff]
    rfl
  unfold hazmat.Layer2.new
  simp only [params.TOP_HEIGHT_eq, core.num.Usize.is_power_of_two, UScalar.is_power_of_two,
    core.bool.Bool.then_some, core.ops.range.RangeInclusive.contains,
    core.ops.range.RangeInclusive.new]
  step*
  have hs : slots.val = nodes.length + 1 := by scalar_tac
  rw [hiff, ← hs]
  have hi4 : (Usize.wrapping_shl 1#usize (U32.wrapping_add 14#u32 1#u32)).val = 2 ^ 15 := by
    have h15 : (U32.wrapping_add 14#u32 1#u32).val = 15 := by
      rw [U32.wrapping_add_val_eq]
      scalar_tac
    have hmod : 15 % System.Platform.numBits = 15 := Nat.mod_eq_of_lt (lt_numBits (by decide))
    unfold Usize.wrapping_shl UScalar.wrapping_shl
    rw [h15]
    simp only [UScalar.val, UScalarTy.Usize_numBits_eq, hmod]
    have h := one_shl_usize 15 (by decide)
    rw [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft]
    simpa [Usize.size, UScalar.size, Usize.numBits] using h
  split
  · rename_i hp
    simp only [decide_eq_true_eq] at hp
    step*
    subst_vars
    simp only [liftFun2, core.cmp.impls.PartialOrdUsize.le, hi4]
    have hv : ∀ hmin, Layer2Valid nodes hmin → 2 ≤ slots.val ∧ slots.val ≤ 2 ^ 15 := by
      intro hmin hv
      rw [hs]
      exact (hiff.mp ⟨hmin, hv⟩).2
    by_cases h2 : 2 ≤ slots.val <;> simp [h2, hp]
    all_goals
      intro hmin hv'
      have := hv hmin hv'
      omega
  · rename_i hp
    simp only [decide_eq_true_eq] at hp
    simp [hp]
    intro hmin hv
    exact hp (by rw [hs]; exact (hiff.mp ⟨hmin, hv⟩).1)

/-- `HMin::try_from(h)` returns `Ok(h)` for `h ≤ 14`, and `Err(InvalidCache)` for a larger
value. -/
theorem hazmat.HMin.try_from.spec (h_min : U8) :
    hazmat.HMin.Insts.CoreConvertTryFromU8Error.try_from h_min ⦃ r =>
      r = if h_min.val ≤ 14 then .Ok h_min else .Err error.Error.InvalidCache ⦄ := by
  unfold hazmat.HMin.Insts.CoreConvertTryFromU8Error.try_from
  simp only [hazmat.HMin.MAX]
  by_cases h : h_min.val ≤ 14
  · have : h_min ≤ 14#u8 := by scalar_tac
    simp [h, this]
  · have : ¬ h_min ≤ 14#u8 := by scalar_tac
    simp [h, this]

/-- `u8::from(h_min)` returns the value of `h_min`. -/
theorem hazmat.HMin.into_u8.spec (h_min : hazmat.HMin) :
    U8.Insts.CoreConvertFromHMin.from h_min ⦃ r => r = h_min ⦄ := by
  simp [U8.Insts.CoreConvertFromHMin.from]

end blincs_ref
