import BlincsRef.Proofs.MerkleBytes
import Blincs.Merkle

/-! # The nodes of a binary Merkle tree as a function of the position

`Blincs.merkleLevels` gives the tree as an array of levels. `treeNode` gives the node at height
`h` and index `u` directly. The index is absolute: the node `(h, u)` covers the leaves
`u * 2^h .. (u + 1) * 2^h - 1`. The treehash theorems use `treeNode`. The theorems of this file
connect `treeNode` to `Blincs.merkleLevels` and `Blincs.authPath`. -/

namespace blincs_ref

/-- The node at height `h` and index `u` of the tree with the leaf nodes `lf` and the node hash
`node`. -/
def treeNode (node : Nat → Nat → ByteArray → ByteArray) (lf : Nat → ByteArray) :
    Nat → Nat → ByteArray
  | 0, u => lf u
  | h + 1, u => node (h + 1) u (treeNode node lf h (2 * u) ++ treeNode node lf h (2 * u + 1))

theorem xor_one_eq (x : Nat) : x ^^^ 1 = if x % 2 = 0 then x + 1 else x - 1 := by
  split
  · exact Nat.xor_one_of_even (Nat.even_iff.mpr (by assumption))
  · exact Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega))

/-- Half of the index of a block that starts at a multiple of `2^(h+1)`. -/
theorem two_mul_shr_succ (b h : Nat) (hd : 2 ^ (h + 1) ∣ b) : 2 * (b >>> (h + 1)) = b >>> h := by
  obtain ⟨c, rfl⟩ := hd
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.pow_succ, Nat.mul_assoc,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

variable (node : Nat → Nat → ByteArray → ByteArray) (leaves : Array ByteArray)

theorem merkleLevels_size (H : Nat) : (Blincs.merkleLevels node leaves H).size = H + 1 := by
  induction H with
  | zero => simp [Blincs.merkleLevels]
  | succ H ih => simp [Blincs.merkleLevels, ih]

/-- Level `h` of a tree does not change when the tree grows. -/
theorem merkleLevels_getElem_le (H h : Nat) (hh : h ≤ H) :
    (Blincs.merkleLevels node leaves H)[h]! = (Blincs.merkleLevels node leaves h)[h]! := by
  induction H with
  | zero =>
    have : h = 0 := by omega
    rw [this]
  | succ H ih =>
    by_cases hc : h = H + 1
    · rw [hc]
    · rw [← ih (by omega)]
      simp only [Blincs.merkleLevels]
      have := merkleLevels_size node leaves H
      simp [Array.getElem!_eq_getD, Array.getElem?_push, this, hc]

theorem merkleLevels_succ (h : Nat) :
    (Blincs.merkleLevels node leaves (h + 1))[h + 1]! =
      Blincs.merkleNext node (h + 1) (Blincs.merkleLevels node leaves h)[h]! := by
  have := merkleLevels_size node leaves h
  simp [Blincs.merkleLevels, Array.getElem_push, this]

/-- Level `h` of the tree over `2^H` leaves has `2^(H - h)` nodes. Node `u` of this level is
`treeNode` at the absolute index `(base >>> h) + u`, when the tree is the subtree that starts at
the leaf `base` of a larger tree. `base` is a multiple of `2^H`. For a whole tree, `base = 0`. -/
theorem merkleLevels_treeNode (H base : Nat) (hsize : leaves.size = 2 ^ H) (hbase : 2 ^ H ∣ base)
    (h : Nat) (hh : h ≤ H) :
    ((Blincs.merkleLevels (fun h u => node h ((base >>> h) + u)) leaves H)[h]!).size = 2 ^ (H - h) ∧
    ∀ u < 2 ^ (H - h),
      ((Blincs.merkleLevels (fun h u => node h ((base >>> h) + u)) leaves H)[h]!)[u]! =
        treeNode node (fun g => leaves[g - base]!) h ((base >>> h) + u) := by
  rw [merkleLevels_getElem_le _ _ H h hh]
  induction h with
  | zero =>
    simp [Blincs.merkleLevels, hsize, treeNode]
  | succ h ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [merkleLevels_succ]
    have hp : 2 ^ (H - h) = 2 * 2 ^ (H - (h + 1)) := by
      rw [show H - h = (H - (h + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hd : 2 ^ (h + 1) ∣ base := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hbase
    refine ⟨by simp [Blincs.merkleNext, ih1, hp], ?_⟩
    intro u hu
    simp only [Blincs.merkleNext]
    have hu' : u < (Blincs.merkleLevels (fun h u => node h ((base >>> h) + u)) leaves h)[h]!.size / 2 := by
      rw [ih1, hp]
      omega
    rw [getElem!_pos (Array.ofFn _) u (by simpa using hu'), Array.getElem_ofFn]
    simp only
    rw [ih2 _ (by omega), ih2 _ (by omega), treeNode, Nat.mul_add, two_mul_shr_succ base h hd]
    rfl

/-- The root of the subtree that starts at the leaf `base`. -/
theorem merkleLevels_root (H base : Nat) (hsize : leaves.size = 2 ^ H) (hbase : 2 ^ H ∣ base) :
    ((Blincs.merkleLevels (fun h u => node h ((base >>> h) + u)) leaves H)[H]!)[0]! =
      treeNode node (fun g => leaves[g - base]!) H (base >>> H) := by
  have := (merkleLevels_treeNode node leaves H base hsize hbase H (Nat.le_refl H)).2 0 (by simp)
  simpa using this

/-- The authentication path of the leaf `target` in the subtree that starts at the leaf `base`.
The specification gives the path of the leaf `target - base` of the subtree. The entry for the
height `j` is the node `(j, (target >>> j) ^^^ 1)` of the larger tree. -/
theorem authPath_treeNode (H base target : Nat) (hsize : leaves.size = 2 ^ H)
    (hbase : 2 ^ H ∣ base) (ht1 : base ≤ target) (ht2 : target < base + 2 ^ H) :
    Blincs.authPath (Blincs.merkleLevels (fun h u => node h ((base >>> h) + u)) leaves H)
        (target - base) H =
      (List.range H).map fun j =>
        treeNode node (fun g => leaves[g - base]!) j ((target >>> j) ^^^ 1) := by
  unfold Blincs.authPath
  apply List.map_congr_left
  intro j hj
  have hj : j < H := by simpa using hj
  have hp : 2 ^ (H - j) = 2 * 2 ^ (H - (j + 1)) := by
    rw [show H - j = (H - (j + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hpos : 0 < 2 ^ (H - (j + 1)) := Nat.two_pow_pos _
  have hx : (target - base) >>> j < 2 ^ (H - j) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      show H - j + j = H by omega]
    omega
  have hd : 2 ^ (j + 1) ∣ base := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hbase
  have heven := two_mul_shr_succ base j hd
  have hsplit : target >>> j = base >>> j + (target - base) >>> j := by
    have hd' : 2 ^ j ∣ base := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hbase
    obtain ⟨c, hc⟩ := hd'
    have : target = 2 ^ j * c + (target - base) := by omega
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    conv_lhs => rw [this]
    rw [Nat.mul_add_div (Nat.two_pow_pos _), hc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  have hxor : base >>> j + ((target - base) >>> j ^^^ 1) = (target >>> j) ^^^ 1 := by
    rw [hsplit, xor_one_eq, xor_one_eq]
    generalize base >>> j = a at heven ⊢
    generalize (target - base) >>> j = x
    by_cases hx2 : x % 2 = 0
    · simp only [hx2, show (a + x) % 2 = 0 by omega, ↓reduceIte]
      omega
    · simp only [hx2, show ¬ (a + x) % 2 = 0 by omega, ↓reduceIte]
      omega
  have hlt : (target - base) >>> j ^^^ 1 < 2 ^ (H - j) := by
    rw [xor_one_eq]
    split <;> omega
  rw [(merkleLevels_treeNode node leaves H base hsize hbase j (by omega)).2 _ hlt, hxor]

/-! ## A whole tree: `base = 0` -/

theorem merkleLevels_treeNode_zero (H : Nat) (hsize : leaves.size = 2 ^ H) (h u : Nat)
    (hh : h ≤ H) (hu : u < 2 ^ (H - h)) :
    ((Blincs.merkleLevels node leaves H)[h]!)[u]! = treeNode node (fun g => leaves[g]!) h u := by
  have := (merkleLevels_treeNode node leaves H 0 hsize (Nat.dvd_zero _) h hh).2 u hu
  simpa using this

theorem merkleLevels_root_zero (H : Nat) (hsize : leaves.size = 2 ^ H) :
    ((Blincs.merkleLevels node leaves H)[H]!)[0]! = treeNode node (fun g => leaves[g]!) H 0 :=
  merkleLevels_treeNode_zero node leaves H hsize H 0 (Nat.le_refl H) (by simp)

theorem authPath_treeNode_zero (H target : Nat) (hsize : leaves.size = 2 ^ H)
    (ht : target < 2 ^ H) :
    Blincs.authPath (Blincs.merkleLevels node leaves H) target H =
      (List.range H).map fun j => treeNode node (fun g => leaves[g]!) j ((target >>> j) ^^^ 1) := by
  have := authPath_treeNode node leaves H 0 target hsize (Nat.dvd_zero _) (Nat.zero_le _)
    (by omega)
  simpa using this

/-- `treeNode` reads the leaves below the node only. -/
theorem treeNode_congr (lf lf' : Nat → ByteArray) (h u : Nat)
    (heq : ∀ g, u * 2 ^ h ≤ g → g < (u + 1) * 2 ^ h → lf g = lf' g) :
    treeNode node lf h u = treeNode node lf' h u := by
  induction h generalizing u with
  | zero => exact heq u (by simp) (by simp)
  | succ h ih =>
    simp only [treeNode]
    rw [ih (2 * u) (fun g h1 h2 => heq g (by rw [Nat.pow_succ]; nlinarith) (by rw [Nat.pow_succ]; nlinarith)),
      ih (2 * u + 1) (fun g h1 h2 => heq g (by rw [Nat.pow_succ]; nlinarith) (by rw [Nat.pow_succ]; nlinarith))]

end blincs_ref
