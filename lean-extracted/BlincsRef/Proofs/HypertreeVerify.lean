import BlincsRef.Proofs.MerkleTree
import BlincsRef.Proofs.QuadFold
import BlincsRef.Proofs.WotsChains
import BlincsRef.Proofs.WotsUnrank
import Blincs.Hypertree

/-! # `hypertree::roots_from_signature` agrees with `htVerifyLayer` of the specification

The Rust function is `roots_from_signature` in `src/hypertree.rs`. The specification function is
`Blincs.htVerifyLayer` in `lean/Blincs/Hypertree.lean`. `Blincs.verifyCore` applies it to the
layers 0, 1 and 2. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

variable {p : Blincs.Prims}

/-- One layer of Algorithm 4 step 4. The state is `(cur, rem, pos)`: the current node, the
remaining slot bits and the byte offset of the layer in `sig`. This is the function that
`Blincs.verifyCore` folds over the layers `[0, 1, 2]`. -/
def htStep (p : Blincs.Prims) (P sig : ByteArray) :
    ByteArray × Nat × Nat → Nat → ByteArray × Nat × Nat :=
  fun (cur, rem, pos) l =>
    let h := Blincs.layerHeight l
    let leaf := rem % 2 ^ h
    let tree := rem / 2 ^ h
    let sigma := sig.extract pos (pos + 1024)
    let auth := (List.range h).map fun j =>
      Blincs.node16 (sig.extract (pos + 1024) (pos + 1024 + 16 * h)) j
    (Blincs.htVerifyLayer p P cur l tree leaf sigma auth, tree, pos + 1024 + 16 * h)

/-- The state after the layers `0 .. l - 1`, from the FORS value `val0`, the slot `J` and the
offset 0. -/
def htState (p : Blincs.Prims) (P sig val0 : ByteArray) (J l : Nat) : ByteArray × Nat × Nat :=
  (List.range l).foldl (htStep p P sig) (val0, J, 0)

theorem htState_succ (P sig val0 : ByteArray) (J l : Nat) :
    htState p P sig val0 J (l + 1) = htStep p P sig (htState p P sig val0 J l) l := by
  simp [htState, List.range_succ]

/-- The byte offset of layer `l` in the hypertree section. -/
def htOffset (l : Nat) : Nat := if l = 0 then 0 else if l = 1 then 1152 else if l = 2 then 2304 else 3552

theorem htOffset_succ (l : Nat) (hl : l < 3) :
    htOffset (l + 1) = htOffset l + 1024 + 16 * Blincs.layerHeight l := by
  obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  all_goals rfl

theorem HT_HEIGHTS_val : params.HT_HEIGHTS.val = [8#u32, 8#u32, 14#u32] := by
  unfold params.HT_HEIGHTS
  rfl

/-- The loop of `roots_from_signature`. -/
theorem hypertree.roots_from_signature_loop.spec (hr : HashRefines p)
    (public_seed : Array U8 32#usize) («section» : Slice U8)
    (roots : Array (Array U8 16#usize) 3#usize) (node : Array U8 16#usize) (slot : U32)
    (hlen : «section».length = 3552) (hslot : slot.val < 2 ^ 30) :
    hypertree.roots_from_signature_loop { start := 0#usize, «end» := 3#usize } public_seed
      «section» roots node slot 0#usize
      ⦃ roots' offset => offset.val = 3552 ∧ ∀ j < 3, bytesOf roots'.val[j]! =
        (htState p (bytesOf public_seed) (bytesOfSlice «section») (bytesOf node) slot.val
          (j + 1)).1 ⦄ := by
  unfold hypertree.roots_from_signature_loop
  apply loop.spec_decr_nat
    (measure := fun (x : core.ops.range.Range Usize × Array (Array U8 16#usize) 3#usize ×
      Array U8 16#usize × U32 × Usize) => 3 - x.1.start.val)
    (inv := fun (it, cur, nd, rem, off) =>
      it.end.val = 3 ∧ it.start.val ≤ 3 ∧ rem.val < 2 ^ 30 ∧ off.val = htOffset it.start.val ∧
      (bytesOf nd, rem.val, off.val) =
        htState p (bytesOf public_seed) (bytesOfSlice «section») (bytesOf node) slot.val
          it.start.val ∧
      ∀ j < it.start.val, bytesOf cur.val[j]! =
        (htState p (bytesOf public_seed) (bytesOfSlice «section») (bytesOf node) slot.val
          (j + 1)).1)
  · rintro ⟨it, cur, nd, rem, off⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    simp only
    unfold hypertree.roots_from_signature_loop.body
    step as ⟨o, it1, hcase, hend1⟩
    split at hcase
    · obtain ⟨rfl, hs1⟩ := hcase
      have hlt : it.start.val < 3 := by omega
      simp only [params.WOTS_SIG_LEN, wotsN, wotsChains]
      step as ⟨height, height_post⟩
      have hh : height.val = Blincs.layerHeight it.start.val ∧ 8 ≤ height.val ∧ height.val ≤ 14 := by
        obtain e | e | e : it.start.val = 0 ∨ it.start.val = 1 ∨ it.start.val = 2 := by omega
        all_goals simp [height_post, HT_HEIGHTS_val, e, Blincs.layerHeight]
      obtain ⟨hh, hh8, hh14⟩ := hh
      have hoff := htOffset_succ it.start.val hlt
      have hoffle : htOffset (it.start.val + 1) ≤ 3552 := by
        obtain e | e | e : it.start.val = 0 ∨ it.start.val = 1 ∨ it.start.val = 2 := by omega
        all_goals simp [e, htOffset]
      rw [← hh] at hoff
      have hsl : «section».val.length = 3552 := hlen
      step as ⟨layer1, layer1_post⟩
      step as ⟨rem1, rem1_post⟩
      step as ⟨i, i_post⟩
      have hi : i.val = 2 ^ height.val := by rw [i_post, one_shl_mod _ (by omega)]
      have hipos : 1 ≤ i.val := by rw [hi]; exact Nat.one_le_two_pow
      step as ⟨i1, i1_post⟩
      step as ⟨i2, i2_post⟩
      step as ⟨i3, i3_post⟩
      step as ⟨auth_offset, auth_offset_post⟩
      step as ⟨i4, i4_post⟩
      step as ⟨i5, i5_post⟩
      step as ⟨end', end_post⟩
      step as ⟨wots_signature, ws_post, ws_len⟩
      step as ⟨auth, auth_post, auth_len⟩
      step as ⟨digits, hdig, hdrange⟩
      have hl1 : layer1.val = it.start.val := by
        rw [layer1_post]
        scalar_tac
      have hi4 : i4.val = height.val := by
        rw [i4_post]
        scalar_tac
      have hi2 : i2.val = rem.val % 2 ^ height.val := by
        rw [i2_post, UScalar.val_and, i1_post, hi, Nat.and_two_pow_sub_one_eq_mod]
      have hrem1 : rem1.val = rem.val / 2 ^ height.val := by
        rw [rem1_post, Nat.shiftRight_eq_div_pow]
      have hpow8 : 2 ^ 8 ≤ 2 ^ height.val := Nat.pow_le_pow_right (by decide) hh8
      have hpow14 : 2 ^ height.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hh14
      have hrem1lt : rem1.val < 2 ^ 22 := by
        rw [hrem1, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
        calc rem.val < 2 ^ 30 := h3
          _ = 2 ^ 22 * 2 ^ 8 := by decide
          _ ≤ 2 ^ 22 * 2 ^ height.val := Nat.mul_le_mul_left _ hpow8
      have hi2lt : i2.val < 2 ^ height.val := by
        rw [hi2]
        exact Nat.mod_lt _ (Nat.two_pow_pos _)
      have e2 : auth_offset.val = off.val + 1024 := by omega
      have e1 : end'.val = off.val + 1024 + 16 * height.val := by omega
      have hsig : bytesOfSlice wots_signature =
          (bytesOfSlice «section»).extract off.val (off.val + 1024) := by
        rw [bytesOfSlice_eq, bytesOfSlice_eq, ws_post, List.slice, bytesOfList_extract]
        congr 2
        omega
      have hauth : bytesOfSlice auth = (bytesOfSlice «section»).extract (off.val + 1024)
          (off.val + 1024 + 16 * height.val) := by
        rw [bytesOfSlice_eq, bytesOfSlice_eq, auth_post, List.slice, bytesOfList_extract]
        rw [e1, e2]
      step with wots.public_key_from_signature.spec hr (wots.fold.spec hr) public_seed _ digits
        wots_signature (bytesOf nd) as ⟨leaf, hleaf⟩
      step with merkle.root_from_path.spec (T0 := hypertree.roots_from_signature.closure)
        hypertree.roots_from_signature.closure.Insts.CoreOpsFunctionFnPairU32U32Tweak hr
        (Blincs.tHt layer1.val rem1.val) height.val public_seed leaf i2 auth (layer1, rem1)
        as ⟨node1, hnode1⟩
      · have : auth.length = auth.val.length := rfl
        scalar_tac
      · intro h u hh1 hh2 hu
        simp only [hypertree.roots_from_signature.closure.Insts.CoreOpsFunctionFnPairU32U32Tweak.call]
        have hult : u.val < 2 ^ (14 - h.val) := by
          rw [hu, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
            ← Nat.pow_add, show 14 - h.val + h.val = 14 by omega]
          omega
        step*
      step as ⟨i6, i6_post⟩
      step as ⟨a, ha⟩
      have hi6 : i6.val = it.start.val := by
        rw [i6_post, ← hl1]
        scalar_tac
      have hstate : (bytesOf node1, rem1.val, end'.val) =
          htState p (bytesOf public_seed) (bytesOfSlice «section») (bytesOf node) slot.val
            (it.start.val + 1) := by
        rw [htState_succ, ← h5]
        simp only [htStep, ← hh]
        rw [hnode1, hleaf, hsig, hauth, hl1, hrem1, hi2, e1, Blincs.htVerifyLayer]
        rfl
      have hcl : it.start.val < cur.val.length := by scalar_tac
      refine ⟨by rw [hend1]; exact h1, by omega, by omega, by rw [hs1, hoff]; omega,
        by rw [hs1]; exact hstate,
        ?_, by omega⟩
      intro j hj
      rw [ha, Array.set_val_eq, hi6]
      by_cases hjq : it.start.val = j
      · subst hjq
        rw [getElem!_set_self _ _ _ hcl, ← hstate]
      · rw [getElem!_set_ne _ _ _ _ hjq]
        exact h6 j (by omega)
    · obtain ⟨rfl, hs1⟩ := hcase
      simp only [WP.spec_ok]
      have h3' : it.start.val = 3 := by omega
      refine ⟨by rw [h4, h3']; rfl, fun j hj => h6 j (by omega)⟩
  · simp [htState, htOffset]
    exact hslot

/-- `roots_from_signature` returns `[val_1, val_2, root]`: entry `j` is the node after the layers
`0 .. j` of Algorithm 4 step 4, on the hypertree section of the signature.

- `hr`: the Rust hash functions compute the primitives `p`.
- `hlen`: the section has 3,552 bytes. The `debug_assert_eq!` checks that the loop reads all
  bytes of the section.
- `hslot`: the slot is below `2^30`. `digest.parse.spec` gives a slot in this range. -/
theorem hypertree.roots_from_signature.spec (hr : HashRefines p)
    (public_seed : Array U8 32#usize) (slot : U32) (fors_root : Array U8 16#usize)
    («section» : Slice U8) (hlen : «section».length = 3552) (hslot : slot.val < 2 ^ 30) :
    hypertree.roots_from_signature public_seed slot fors_root «section»
      ⦃ roots => ∀ j < 3, bytesOf roots.val[j]! =
        (htState p (bytesOf public_seed) (bytesOfSlice «section») (bytesOf fors_root) slot.val
          (j + 1)).1 ⦄ := by
  unfold hypertree.roots_from_signature
  step with hypertree.roots_from_signature_loop.spec hr as ⟨roots1, offset, hoff, hroots⟩
  step*

/-- The three results of `roots_from_signature` are three applications of `htVerifyLayer`, with
the heights `(8, 8, 14)` and the slot split of the specification. `sec` is the hypertree
section. -/
theorem htState_layers (P sec val0 : ByteArray) (J : Nat) :
    let auth := fun (a h : Nat) =>
      (List.range h).map fun j => Blincs.node16 (sec.extract a (a + 16 * h)) j
    let val1 := Blincs.htVerifyLayer p P val0 0 (J / 2 ^ 8) (J % 2 ^ 8) (sec.extract 0 1024)
      (auth 1024 8)
    let val2 := Blincs.htVerifyLayer p P val1 1 (J / 2 ^ 8 / 2 ^ 8) (J / 2 ^ 8 % 2 ^ 8)
      (sec.extract 1152 2176) (auth 2176 8)
    let root := Blincs.htVerifyLayer p P val2 2 (J / 2 ^ 8 / 2 ^ 8 / 2 ^ 14)
      (J / 2 ^ 8 / 2 ^ 8 % 2 ^ 14) (sec.extract 2304 3328) (auth 3328 14)
    (htState p P sec val0 J 1).1 = val1 ∧ (htState p P sec val0 J 2).1 = val2 ∧
      (htState p P sec val0 J 3).1 = root := by
  refine ⟨rfl, rfl, rfl⟩

end blincs_ref
