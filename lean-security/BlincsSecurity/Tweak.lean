import Blincs.Tweak
import S1_Formal

/-! # Counter tweaks

The Level 2 tweaks use shifts and bitwise OR. The Level 1 tweaks use products and sums. The two
are equal when each field is in its range. -/

namespace BlincsSecurity

theorem or_eq_add {a b : Nat} (k : Nat) (ha : 2 ^ k ∣ a) (hb : b < 2 ^ k) : a ||| b = a + b := by
  obtain ⟨c, rfl⟩ := ha
  rw [Nat.mul_comm, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hb]

theorem tKMsg_eq : Blincs.tKMsg = SlincsV2S1.tKMsg := by decide
theorem tHMsgFin_eq : Blincs.tHMsgFin = SlincsV2S1.tHMsgFin := by decide
theorem tKdfSalt_eq : Blincs.tKdfSalt = SlincsV2S1.tKdfSalt := by decide
theorem tSkPrf_eq : Blincs.tSkPrf = SlincsV2S1.tSkPrf := by decide

theorem tFprf_eq {J i pair : Nat} (hJ : J < 2 ^ 30) (hi : i < 16) (hp : pair < 2 ^ 10) :
    Blincs.tFprf J i pair = SlincsV2S1.tForsPrf J i pair := by
  unfold Blincs.tFprf Blincs.tDom SlincsV2S1.tForsPrf SlincsV2S1.payForsPrf
  simp only [Nat.shiftLeft_eq]
  rw [or_eq_add (a := 4 * 2 ^ 54) (b := J * 2 ^ 14) 54 (by omega) (by omega),
    or_eq_add (a := 4 * 2 ^ 54 + J * 2 ^ 14) (b := i * 2 ^ 10) 14 (by omega) (by omega),
    or_eq_add (a := 4 * 2 ^ 54 + J * 2 ^ 14 + i * 2 ^ 10) (b := pair) 10 (by omega) (by omega)]
  omega

theorem tLeaf_eq {J i g : Nat} (hJ : J < 2 ^ 30) (hi : i < 16) (hg : g < 2 ^ 11) :
    Blincs.tLeaf J i g = SlincsV2S1.tForsLeaf J i g := by
  unfold Blincs.tLeaf Blincs.tDom SlincsV2S1.tForsLeaf SlincsV2S1.payForsLeaf
  simp only [Nat.shiftLeft_eq]
  rw [or_eq_add (a := 5 * 2 ^ 54) (b := J * 2 ^ 15) 54 (by omega) (by omega),
    or_eq_add (a := 5 * 2 ^ 54 + J * 2 ^ 15) (b := i * 2 ^ 11) 15 (by omega) (by omega),
    or_eq_add (a := 5 * 2 ^ 54 + J * 2 ^ 15 + i * 2 ^ 11) (b := g) 11 (by omega) (by omega)]
  omega

theorem tFnode_eq {J i h u : Nat} (hJ : J < 2 ^ 30) (hi : i < 16) (hh : h < 16) (hu : u < 2 ^ 11) :
    Blincs.tFnode J i h u = SlincsV2S1.tForsNode J i h u := by
  unfold Blincs.tFnode Blincs.tDom SlincsV2S1.tForsNode SlincsV2S1.payForsNode
  simp only [Nat.shiftLeft_eq]
  rw [or_eq_add (a := 6 * 2 ^ 54) (b := J * 2 ^ 19) 54 (by omega) (by omega),
    or_eq_add (a := 6 * 2 ^ 54 + J * 2 ^ 19) (b := i * 2 ^ 15) 19 (by omega) (by omega),
    or_eq_add (a := 6 * 2 ^ 54 + J * 2 ^ 19 + i * 2 ^ 15) (b := h * 2 ^ 11) 15 (by omega) (by omega),
    or_eq_add (a := 6 * 2 ^ 54 + J * 2 ^ 19 + i * 2 ^ 15 + h * 2 ^ 11) (b := u) 11 (by omega) (by omega)]
  omega

theorem tFq_eq {J lvl q : Nat} (hJ : J < 2 ^ 30) (hl : lvl < 4) (hq : q < 4) :
    Blincs.tFq J lvl q = SlincsV2S1.tForsQuad J lvl q := by
  unfold Blincs.tFq Blincs.tDom SlincsV2S1.tForsQuad SlincsV2S1.payForsQuad
  simp only [Nat.shiftLeft_eq]
  rw [or_eq_add (a := 7 * 2 ^ 54) (b := J * 2 ^ 4) 54 (by omega) (by omega),
    or_eq_add (a := 7 * 2 ^ 54 + J * 2 ^ 4) (b := lvl * 2 ^ 2) 4 (by omega) (by omega),
    or_eq_add (a := 7 * 2 ^ 54 + J * 2 ^ 4 + lvl * 2 ^ 2) (b := q) 2 (by omega) (by omega)]
  omega

theorem tWprf_eq {l tree leaf pair : Nat} (hl : l < 4) (ht : tree < 2 ^ 22) (hf : leaf < 2 ^ 14) (hp : pair < 2 ^ 5) :
    Blincs.tWprf l tree leaf pair = SlincsV2S1.tWotsPrf l tree leaf pair := by
  unfold Blincs.tWprf Blincs.tDom SlincsV2S1.tWotsPrf SlincsV2S1.payWotsPrf
  simp only [Nat.shiftLeft_eq]
  rw [or_eq_add (a := 8 * 2 ^ 54) (b := l * 2 ^ 41) 54 (by omega) (by omega),
    or_eq_add (a := 8 * 2 ^ 54 + l * 2 ^ 41) (b := tree * 2 ^ 19) 41 (by omega) (by omega),
    or_eq_add (a := 8 * 2 ^ 54 + l * 2 ^ 41 + tree * 2 ^ 19) (b := leaf * 2 ^ 5) 19 (by omega) (by omega),
    or_eq_add (a := 8 * 2 ^ 54 + l * 2 ^ 41 + tree * 2 ^ 19 + leaf * 2 ^ 5) (b := pair) 5 (by omega) (by omega)]
  omega

theorem tWch_eq {l tree leaf c step : Nat} (hl : l < 4) (ht : tree < 2 ^ 22) (hf : leaf < 2 ^ 14) (hc : c < 64) (hs : step < 4) :
    Blincs.tWch l tree leaf c step = SlincsV2S1.tWotsCh l tree leaf c step := by
  unfold Blincs.tWch Blincs.tDom SlincsV2S1.tWotsCh SlincsV2S1.payWotsCh
  simp only [Nat.shiftLeft_eq]
  rw [or_eq_add (a := 9 * 2 ^ 54) (b := l * 2 ^ 44) 54 (by omega) (by omega),
    or_eq_add (a := 9 * 2 ^ 54 + l * 2 ^ 44) (b := tree * 2 ^ 22) 44 (by omega) (by omega),
    or_eq_add (a := 9 * 2 ^ 54 + l * 2 ^ 44 + tree * 2 ^ 22) (b := leaf * 2 ^ 8) 22 (by omega) (by omega),
    or_eq_add (a := 9 * 2 ^ 54 + l * 2 ^ 44 + tree * 2 ^ 22 + leaf * 2 ^ 8) (b := c * 2 ^ 2) 8 (by omega) (by omega),
    or_eq_add (a := 9 * 2 ^ 54 + l * 2 ^ 44 + tree * 2 ^ 22 + leaf * 2 ^ 8 + c * 2 ^ 2) (b := step) 2 (by omega) (by omega)]
  omega

theorem tWq_eq {l tree leaf lvl q : Nat} (hl : l < 4) (ht : tree < 2 ^ 22) (hf : leaf < 2 ^ 14) (hv : lvl < 4) (hq : q < 16) :
    Blincs.tWq l tree leaf lvl q = SlincsV2S1.tWotsQuad l tree leaf lvl q := by
  unfold Blincs.tWq Blincs.tDom SlincsV2S1.tWotsQuad SlincsV2S1.payWotsQuad
  simp only [Nat.shiftLeft_eq]
  rw [or_eq_add (a := 10 * 2 ^ 54) (b := l * 2 ^ 42) 54 (by omega) (by omega),
    or_eq_add (a := 10 * 2 ^ 54 + l * 2 ^ 42) (b := tree * 2 ^ 20) 42 (by omega) (by omega),
    or_eq_add (a := 10 * 2 ^ 54 + l * 2 ^ 42 + tree * 2 ^ 20) (b := leaf * 2 ^ 6) 20 (by omega) (by omega),
    or_eq_add (a := 10 * 2 ^ 54 + l * 2 ^ 42 + tree * 2 ^ 20 + leaf * 2 ^ 6) (b := lvl * 2 ^ 4) 6 (by omega) (by omega),
    or_eq_add (a := 10 * 2 ^ 54 + l * 2 ^ 42 + tree * 2 ^ 20 + leaf * 2 ^ 6 + lvl * 2 ^ 4) (b := q) 4 (by omega) (by omega)]
  omega

theorem tHt_eq {l tree h u : Nat} (hl : l < 4) (ht : tree < 2 ^ 22) (hh : h < 16) (hu : u < 2 ^ 14) :
    Blincs.tHt l tree h u = SlincsV2S1.tHtNode l tree h u := by
  unfold Blincs.tHt Blincs.tDom SlincsV2S1.tHtNode SlincsV2S1.payHtNode
  simp only [Nat.shiftLeft_eq]
  rw [or_eq_add (a := 11 * 2 ^ 54) (b := l * 2 ^ 40) 54 (by omega) (by omega),
    or_eq_add (a := 11 * 2 ^ 54 + l * 2 ^ 40) (b := tree * 2 ^ 18) 40 (by omega) (by omega),
    or_eq_add (a := 11 * 2 ^ 54 + l * 2 ^ 40 + tree * 2 ^ 18) (b := h * 2 ^ 14) 18 (by omega) (by omega),
    or_eq_add (a := 11 * 2 ^ 54 + l * 2 ^ 40 + tree * 2 ^ 18 + h * 2 ^ 14) (b := u) 14 (by omega) (by omega)]
  omega

end BlincsSecurity
