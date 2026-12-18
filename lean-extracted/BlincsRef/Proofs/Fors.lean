import BlincsRef.Proofs.MerkleTree
import BlincsRef.Proofs.QuadFold
import BlincsRef.Proofs.Treehash
import Blincs.Fors

/-! # `fors::root_from_signature` and `fors::sign` agree with the FORS functions

The Rust functions are in `src/fors.rs`. The specification functions are `Blincs.forsVerify` and
`Blincs.forsSign` in `lean/Blincs/Fors.lean`. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

variable {p : Blincs.Prims}

/-- A shifted FORS leaf index is in the range of its height. -/
theorem shr_lt_of_lt {x h : Nat} (hx : x < 2 ^ 11) (hh : h ≤ 11) : x >>> h < 2 ^ (11 - h) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
    show 11 - h + h = 11 by omega]
  exact hx

/-- `FORS_TREES.wrapping_mul(FORS_RECORD_LEN)` is 3,072. -/
theorem wrapping_mul_16_192 : (Usize.wrapping_mul 16#usize 192#usize).val = 3072 := by
  show (Usize.wrapping_mul 16#usize 192#usize).bv.toNat = 3072
  rw [Usize.wrapping_mul_bv_eq, BitVec.toNat_mul]
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

/-- Record `i` of the FORS section, as a list of bytes. -/
def forsRecord (records : List U8) (i : Nat) : List U8 := (records.drop (192 * i)).take 192

theorem bytesOfList_forsRecord (records : List U8) (i : Nat) :
    bytesOfList (forsRecord records i) =
      (bytesOfList records).extract (192 * i) (192 * i + 192) := by
  rw [bytesOfList_extract, forsRecord]
  congr 2
  omega

/-- The loop of `root_from_signature`. -/
theorem fors.root_from_signature_loop.spec (hr : HashRefines p)
    (iter : core.ops.range.Range Usize) (public_seed : Array U8 32#usize)
    (selectors : digest.Selectors) (records : Slice U8) (slot : U32)
    (roots : Array (Array U8 16#usize) 16#usize)
    (hstart : iter.start.val = 0) (hend : iter.end.val = 16)
    (hlen : records.length = 3072) (hslot : slot.val < 2 ^ 30)
    (hleaves : ∀ j < 16, (selectors.leaves.val[j]!).val < 2 ^ 11) :
    fors.root_from_signature_loop 192#usize iter public_seed selectors records slot roots
      ⦃ roots' => ∀ j < 16, bytesOf roots'.val[j]! =
        Blincs.forsRootFromRecord p (bytesOf public_seed) slot.val j
          (selectors.leaves.val[j]!).val (bytesOfList (forsRecord records.val j)) ⦄ := by
  unfold fors.root_from_signature_loop
  apply loop.spec_decr_nat
    (measure := fun (x : core.ops.range.Range Usize × Array (Array U8 16#usize) 16#usize) =>
      16 - x.1.start.val)
    (inv := fun (it, cur) =>
      it.end.val = 16 ∧ it.start.val ≤ 16 ∧
      ∀ j < it.start.val, bytesOf cur.val[j]! =
        Blincs.forsRootFromRecord p (bytesOf public_seed) slot.val j
          (selectors.leaves.val[j]!).val (bytesOfList (forsRecord records.val j)))
  · rintro ⟨it, cur⟩ ⟨h1, h2, h3⟩
    simp only
    unfold fors.root_from_signature_loop.body
    step as ⟨o, it1, hcase, hend1⟩
    split at hcase
    · obtain ⟨rfl, hs1⟩ := hcase
      simp only [digest.Selectors.impl.leaves, params.N_eq]
      have hlt : it.start.val < 16 := by omega
      have hrl : records.val.length = 3072 := hlen
      step as ⟨i1, i1_post⟩
      step as ⟨selected, selected_post⟩
      step as ⟨i2, i2_post⟩
      step as ⟨i3, i3_post⟩
      step as ⟨i4, i4_post⟩
      step as ⟨record, record_post, record_len⟩
      have hrec : record.val = forsRecord records.val it.start.val := by
        rw [record_post, List.slice, forsRecord, i4_post, i3_post, i2_post]
        congr 2
        omega
      have hrecl : record.val.length = 192 := by
        rw [hrec, forsRecord]
        simp
        omega
      have hi1 : i1.val = it.start.val := by
        rw [i1_post]
        scalar_tac
      have hsel : selected.val < 2 ^ 11 := by
        have := hleaves it.start.val hlt
        rw [getElem!_pos selectors.leaves.val it.start.val (by scalar_tac)] at this
        rw [selected_post]
        exact this
      step as ⟨secret, auth, hsl, hal, hsv, hav⟩
      step as ⟨t, ht⟩
      step with hash.thf16.spec hr as ⟨leaf, hleaf⟩
      step with merkle.root_from_path.spec (T0 := fors.root_from_signature.closure)
        fors.root_from_signature.closure.Insts.CoreOpsFunctionFnPairU32U32Tweak hr
        (Blincs.tFnode slot.val i1.val) 11 public_seed leaf selected auth (slot, i1) as ⟨a1, ha1⟩
      · intro h u hh1 hh2 hu
        simp only [fors.root_from_signature.closure.Insts.CoreOpsFunctionFnPairU32U32Tweak.call]
        have := shr_lt_of_lt hsel hh2
        step*
      step as ⟨a2, ha2⟩
      have hcl : it.start.val < cur.val.length := by scalar_tac
      have hselv : selected.val = (selectors.leaves.val[it.start.val]!).val := by
        rw [selected_post, getElem!_pos selectors.leaves.val it.start.val (by scalar_tac)]
      have hsec : bytesOfSlice secret =
          Blincs.node16 (bytesOfList (forsRecord records.val it.start.val)) 0 := by
        rw [bytesOfSlice_eq, hsv, hrec, Blincs.node16, bytesOfList_extract]
        simp
      have hauth : ∀ j, Blincs.node16 (bytesOfSlice auth) j =
          Blincs.node16 (bytesOfList (forsRecord records.val it.start.val)) (j + 1) := by
        intro j
        rw [bytesOfSlice_eq, hav, hrec, Blincs.node16, Blincs.node16, bytesOfList_extract,
          bytesOfList_extract, List.drop_drop, show 16 * j + 16 - 16 * j = 16 by omega,
          show 16 * (j + 1) + 16 - 16 * (j + 1) = 16 by omega,
          show 16 + 16 * j = 16 * (j + 1) by omega]
      refine ⟨by rw [hend1]; exact h1, by omega, ?_, by omega⟩
      intro j hj
      rw [ha2, Array.set_val_eq]
      by_cases hjq : j = it.start.val
      · subst hjq
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hcl, Option.getD_some]
        simp only [← List.getElem!_eq_getElem?_getD]
        rw [ha1, Blincs.forsRootFromRecord, hleaf, ht, hi1, hsec, hselv]
        simp only [hauth]
        rfl
      · simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjq)]
        simpa [List.getElem!_eq_getElem?_getD] using h3 j (by omega)
    · obtain ⟨rfl, hs1⟩ := hcase
      simp only [WP.spec_ok]
      intro j hj
      exact h3 j (by omega)
  · simp [hstart, hend]

/-- `root_from_signature` returns `val_0` of `Blincs.forsVerify` for the same slot, selected
leaves and FORS section.

- `hr`: the Rust hash functions compute the primitives `p`.
- `hlen`: the FORS section has 3,072 bytes. This is the condition of the `debug_assert_eq!`.
- `hslot`, `hleaves`: the slot is below `2^30` and each selected leaf is below `2^11`.
  `digest.parse.spec` gives selectors in these ranges. -/
theorem fors.root_from_signature.spec (hr : HashRefines p) (public_seed : Array U8 32#usize)
    (selectors : digest.Selectors) (records : Slice U8)
    (hlen : records.length = 3072) (hslot : selectors.slot.val < 2 ^ 30)
    (hleaves : ∀ j < 16, (selectors.leaves.val[j]!).val < 2 ^ 11) :
    fors.root_from_signature public_seed selectors records
      ⦃ r => bytesOf r = Blincs.forsVerify p (bytesOf public_seed) selectors.slot.val
        (selectors.leaves.val.map (·.val)) (bytesOfSlice records) ⦄ := by
  unfold fors.root_from_signature
  simp only [params.FORS_RECORD_LEN_eq, params.FORS_TREES_eq, digest.Selectors.impl.slot]
  step*
  · apply UScalar.eq_of_val_eq
    rw [i1_post, wrapping_mul_16_192]
    exact hlen
  step with fors.root_from_signature_loop.spec hr as ⟨roots1, hroots⟩
  step with fors.fold.spec hr as ⟨a1, r2, ha1⟩
  rw [ha1, Blincs.forsVerify]
  congr 2
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    have hn : n < 16 := by simpa using h1
    have h := hroots n hn
    rw [getElem!_pos roots1.val n (by simpa using hn),
      getElem!_pos selectors.leaves.val n (by simpa using hn), bytesOfList_forsRecord,
      ← bytesOfSlice_eq] at h
    simp only [List.getElem_map, List.getElem_mapIdx]
    exact h

/-! ## The FORS secrets and leaves of the specification -/

/-- The 32-byte PRF output for the leaf pair `pair` of tree `i`. -/
def forsQ (p : Blincs.Prims) (sk : ByteArray) (J i pair : Nat) : ByteArray :=
  p.xof32 sk ByteArray.empty (Blincs.tFprf J i pair)

/-- The 2,048 leaf nodes of tree `i`. -/
def forsLeaves (p : Blincs.Prims) (sk P : ByteArray) (J i : Nat) : _root_.Array ByteArray :=
  (Blincs.forsSecrets p sk J i).mapIdx fun g s => Blincs.forsLeaf p P J i g s

theorem dualSecrets_list (pairs : Nat) (Q : Nat → ByteArray) :
    ((List.range pairs).flatMap fun pair => [(Q pair).extract 0 16, (Q pair).extract 16 32]).length
      = 2 * pairs ∧
    ∀ g < 2 * pairs,
      ((List.range pairs).flatMap fun pair => [(Q pair).extract 0 16, (Q pair).extract 16 32])[g]! =
        (Q (g / 2)).extract (16 * (g % 2)) (16 * (g % 2) + 16) := by
  induction pairs with
  | zero => simp
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [List.range_succ, List.flatMap_append]
    refine ⟨by simp [ih1]; omega, ?_⟩
    intro g hg
    by_cases hlt : g < 2 * n
    · rw [← ih2 g hlt]
      simp only [List.getElem!_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [ih1]; exact hlt)]
    · simp only [List.getElem!_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [ih1]; omega), ih1]
      have hc : g = 2 * n ∨ g = 2 * n + 1 := by omega
      rcases hc with rfl | rfl
      · simp
      · simp [show (2 * n + 1) / 2 = n by omega]

theorem forsSecrets_size (sk : ByteArray) (J i : Nat) :
    (Blincs.forsSecrets p sk J i).size = 2048 := by
  simp only [Blincs.forsSecrets, Blincs.dualSecrets, List.size_toArray]
  exact (dualSecrets_list 1024 _).1

theorem forsSecrets_getElem! (sk : ByteArray) (J i g : Nat) (hg : g < 2048) :
    (Blincs.forsSecrets p sk J i)[g]! =
      (forsQ p sk J i (g / 2)).extract (16 * (g % 2)) (16 * (g % 2) + 16) := by
  simp only [Blincs.forsSecrets, Blincs.dualSecrets, List.getElem!_toArray]
  exact (dualSecrets_list 1024 _).2 g (by omega)

theorem forsLeaves_size (sk P : ByteArray) (J i : Nat) : (forsLeaves p sk P J i).size = 2048 := by
  simp [forsLeaves, forsSecrets_size]

theorem forsLeaves_getElem! (sk P : ByteArray) (J i g : Nat) (hg : g < 2048) :
    (forsLeaves p sk P J i)[g]! =
      Blincs.forsLeaf p P J i g (Blincs.forsSecrets p sk J i)[g]! := by
  have h1 : g < (Blincs.forsSecrets p sk J i).size := by rw [forsSecrets_size]; exact hg
  simp [forsLeaves, h1]

/-! ## The records of the FORS section -/

theorem forsRecord_getElem? (l : List U8) (i k : Nat) :
    (forsRecord l i)[k]? = if k < 192 then l[192 * i + k]? else none := by
  simp only [forsRecord, List.getElem?_take, List.getElem?_drop]

/-- A write of one record changes this record only. -/
theorem forsRecord_setSlice (l x : List U8) (i i' : Nat) (hx : x.length = 192)
    (hl : 192 * (i + 1) ≤ l.length) :
    forsRecord (l.setSlice! (192 * i) x) i' = if i' = i then x else forsRecord l i' := by
  apply List.ext_getElem?
  intro k
  rw [forsRecord_getElem?]
  by_cases hk : k < 192
  · simp only [hk, ↓reduceIte]
    by_cases hh : i' = i
    · subst hh
      rw [List.setSlice!_getElem?_middle _ _ _ _ (by omega)]
      simp
    · simp only [hh, ↓reduceIte, forsRecord_getElem?, hk]
      apply List.setSlice!_getElem?_same
      omega
  · simp only [hk, ↓reduceIte]
    by_cases hh : i' = i
    · simp only [hh, ↓reduceIte]
      rw [List.getElem?_eq_none (by omega)]
    · simp only [hh, ↓reduceIte, forsRecord_getElem?, hk]

/-- A byte string of `192 * H` bytes is the concatenation of its `H` records. -/
theorem bytesOfList_eq_concat_records (H : Nat) (l : List U8) (hl : l.length = 192 * H) :
    bytesOfList l = Blincs.concat ((List.range H).map fun j => bytesOfList (forsRecord l j)) := by
  induction H generalizing l with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    rw [this]
    rfl
  | succ H ih =>
    have hc : forsRecord l H = l.drop (192 * H) := by
      rw [forsRecord]
      exact List.take_of_length_le (by simp; omega)
    have hpre : ∀ j ∈ List.range H, bytesOfList (forsRecord (l.take (192 * H)) j) =
        bytesOfList (forsRecord l j) := by
      intro j hj
      have hj : j < H := by simpa using hj
      congr 1
      apply List.ext_getElem?
      intro k
      rw [forsRecord_getElem?, forsRecord_getElem?]
      split
      · rw [List.getElem?_take]
        simp only [show 192 * j + k < 192 * H by omega, ↓reduceIte]
      · rfl
    rw [List.range_succ, List.map_append, List.map_singleton, Blincs.concat, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ← Blincs.concat, ← List.map_congr_left hpre,
      ← ih (l.take (192 * H)) (by simp; omega), hc, ← bytesOfList_append, List.take_append_drop]

/-! ## `fors::sign` -/

/-- The inner loop of `sign`: the treehash pass over the 2,048 leaves of one tree. -/
theorem fors.sign_loop0_loop0.spec (hr : HashRefines p)
    (iter : core.ops.range.Range U32) (sk_seed public_seed : Array U8 32#usize)
    (slot i selected : U32) (secret_out auth : Slice U8)
    (pair_secrets : Array U8 32#usize) (pending : Array (Array U8 16#usize) 15#usize)
    (hstart : iter.start.val = 0) (hend : iter.end.val = 2048)
    (hslot : slot.val < 2 ^ 30) (hi : i.val < 16) (hsel : selected.val < 2 ^ 11)
    (hso : secret_out.length = 16) (hauth : auth.length = 176)
    (hps : bytesOf pair_secrets = forsQ p (bytesOf sk_seed) slot.val i.val 0) :
    fors.sign_loop0_loop0 iter sk_seed public_seed slot i selected secret_out auth pair_secrets
        pending
      ⦃ secret_out' auth' pending' =>
        secret_out'.length = 16 ∧
        bytesOfSlice secret_out' =
          (Blincs.forsSecrets p (bytesOf sk_seed) slot.val i.val)[selected.val]! ∧
        PassInv (treeNode (fun h u blk => p.xof16 (bytesOf public_seed) blk
            (Blincs.tFnode slot.val i.val h u))
          (fun g => (forsLeaves p (bytesOf sk_seed) (bytesOf public_seed) slot.val i.val)[g]!))
          11 0 selected.val 2048 pending' auth' ⦄ := by
  unfold fors.sign_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : core.ops.range.Range U32 × Slice U8 × Slice U8 × Array U8 32#usize ×
      Array (Array U8 16#usize) 15#usize) => 2048 - x.1.start.val)
    (inv := fun (it, so, au, ps, pd) =>
      it.end.val = 2048 ∧ it.start.val ≤ 2048 ∧ so.length = 16 ∧
      (selected.val < it.start.val → bytesOfSlice so =
        (Blincs.forsSecrets p (bytesOf sk_seed) slot.val i.val)[selected.val]!) ∧
      (it.start.val % 2 = 1 ∨ it.start.val = 0 →
        bytesOf ps = forsQ p (bytesOf sk_seed) slot.val i.val (it.start.val / 2)) ∧
      PassInv (treeNode (fun h u blk => p.xof16 (bytesOf public_seed) blk
          (Blincs.tFnode slot.val i.val h u))
        (fun g => (forsLeaves p (bytesOf sk_seed) (bytesOf public_seed) slot.val i.val)[g]!))
        11 0 selected.val it.start.val pd au)
  · rintro ⟨it, so, au, ps, pd⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    simp only
    unfold fors.sign_loop0_loop0.body
    step as ⟨o, it1, hcase, hend1⟩
    split at hcase
    · obtain ⟨rfl, hs1⟩ := hcase
      have hg : it.start.val < 2048 := by omega
      simp only [params.N_eq, params.FORS_HEIGHT_eq]
      apply WP.spec_bind (Pₘ := fun (r : Array U8 32#usize × core.ops.range.Range U32) =>
        r.2 = it1 ∧ bytesOf r.1 = forsQ p (bytesOf sk_seed) slot.val i.val (it.start.val / 2))
      · by_cases hg0 : it.start > 0#u32
        · simp only [hg0, ↓reduceIte]
          step as ⟨j1, hj1⟩
          have hj1v : j1.val = it.start.val % 2 := by
            rw [hj1, UScalar.val_and]
            simp [Nat.and_one_is_mod]
          by_cases hev : j1 = 0#u32
          · simp only [hev, ↓reduceIte]
            have hlt : it.start.val >>> 1 < 2 ^ 10 := by
              rw [Nat.shiftRight_one]
              omega
            step as ⟨s0, hs0⟩
            step as ⟨g1, hg1, _⟩
            step as ⟨t, ht⟩
            step with hash.prf.spec hr as ⟨z, hz⟩
            rw [hz, ht, hg1, Nat.shiftRight_one, forsQ, hs0]
            rfl
          · have hodd : it.start.val % 2 = 1 := by
              rcases Nat.mod_two_eq_zero_or_one it.start.val with h0 | h0
              · exfalso
                apply hev
                apply UScalar.eq_of_val_eq
                rw [hj1v, h0]
                rfl
              · exact h0
            simp [hev, h5 (Or.inl hodd)]
        · simp only [hg0, ↓reduceIte, WP.spec_ok]
          have h0 : it.start.val = 0 := by scalar_tac
          exact ⟨trivial, h5 (Or.inr h0)⟩
      rintro ⟨ps1, it2⟩ ⟨rfl, hps1⟩
      simp only at hps1 hend1 hs1
      step as ⟨i1, i1_post⟩
      step as ⟨r, r_post, _⟩
      have hr2 : r.val = it.start.val % 2 := by
        rw [r_post, UScalar.val_and, i1_post]
        simp [Nat.and_one_is_mod]
      simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      step as ⟨i2, i2_post⟩
      step as ⟨i3, i3_post⟩
      step as ⟨i4, i4_post⟩
      step as ⟨secret, secret_post, secret_len⟩
      have hsecl : secret.length = 16 := by
        rw [secret_len, i4_post, i3_post, i2_post]
        omega
      have hsecb : bytesOfSlice secret =
          (Blincs.forsSecrets p (bytesOf sk_seed) slot.val i.val)[it.start.val]! := by
        rw [forsSecrets_getElem! _ _ _ _ hg, ← hps1, bytesOfSlice_eq, secret_post, bytesOf_eq,
          bytesOfList_extract, List.slice, i4_post, i3_post, i2_post, hr2]
        simp only [Array.to_slice, Slice.from_val]
        congr 2
      apply WP.spec_bind (Pₘ := fun (so1 : Slice U8) => so1.length = 16 ∧
        (selected.val < it.start.val + 1 → bytesOfSlice so1 =
          (Blincs.forsSecrets p (bytesOf sk_seed) slot.val i.val)[selected.val]!))
      · by_cases heq : it.start = selected
        · simp only [heq, ↓reduceIte]
          step as ⟨so1, hso1⟩
          refine ⟨by rw [hso1]; exact hsecl, fun _ => ?_⟩
          rw [hso1, hsecb, heq]
        · simp only [heq, ↓reduceIte, WP.spec_ok]
          refine ⟨h3, fun hlt => h4 ?_⟩
          have : it.start.val ≠ selected.val := fun hc => heq (UScalar.eq_of_val_eq hc)
          omega
      rintro so1 ⟨hso1l, hso1⟩
      step as ⟨t, ht⟩
      step with hash.thf16.spec hr as ⟨leaf, hleaf⟩
      have hleafb : bytesOf leaf =
          (forsLeaves p (bytesOf sk_seed) (bytesOf public_seed) slot.val i.val)[it.start.val]! := by
        rw [hleaf, ht, hsecb, forsLeaves_getElem! _ _ _ _ _ hg]
        rfl
      step with merkle.treehash_step.spec (T0 := fors.sign.closure)
        fors.sign.closure.Insts.CoreOpsFunctionFnPairU32U32Tweak hr
        (Blincs.tFnode slot.val i.val)
        (fun g => (forsLeaves p (bytesOf sk_seed) (bytesOf public_seed) slot.val i.val)[g]!)
        public_seed pd 11#u32 it.start leaf (slot, i) as ⟨top, pending1, hstep⟩
      · have := h6.pending_pre (Nat.dvd_zero _)
        simpa using this
      · intro h u hh1 hh2 hu
        simp only [fors.sign.closure.Insts.CoreOpsFunctionFnPairU32U32Tweak.call]
        have := shr_lt_of_lt (show it.start.val < 2 ^ 11 from hg) (show h.val ≤ 11 from hh2)
        step*
      have htop := hstep.top_le
      step as ⟨auth1, hcopy⟩
      · have := h6.copy_pre (top := top.val) (Nat.dvd_zero _) (Nat.zero_le _) (by omega) hg
          (by simpa using htop)
        simpa using this
      refine ⟨by rw [hend1]; exact h1, by omega, hso1l, ?_, ?_, ?_, by omega⟩
      · intro hlt
        exact hso1 (by omega)
      · intro hodd
        rw [hs1, show (it.start.val + 1) / 2 = it.start.val / 2 by omega]
        exact hps1
      · rw [hs1]
        exact h6.step (Nat.dvd_zero _) (by simpa using hstep) (by simpa using hcopy)
    · obtain ⟨rfl, hs1⟩ := hcase
      simp only [WP.spec_ok]
      have : it.start.val = 2048 := by omega
      rw [this] at h4 h6
      exact ⟨h3, h4 hsel, h6⟩
  · dsimp only
    refine ⟨hend, by omega, hso, by omega, ?_, ?_⟩
    · intro _
      rw [hstart]
      exact hps
    · rw [hstart]
      exact PassInv.init _ pending auth hauth (Nat.dvd_zero _) (Nat.zero_le _) (by omega)

/-- The outer loop of `sign`: one treehash pass for each of the 16 trees. -/
theorem fors.sign_loop0.spec (hr : HashRefines p)
    (iter : core.ops.range.Range Usize) (sk_seed public_seed : Array U8 32#usize)
    (selectors : digest.Selectors) (records : Slice U8) (slot : U32)
    (roots : Array (Array U8 16#usize) 16#usize)
    (hstart : iter.start.val = 0) (hend : iter.end.val = 16)
    (hlen : records.length = 3072) (hslot : slot.val < 2 ^ 30)
    (hleaves : ∀ j < 16, (selectors.leaves.val[j]!).val < 2 ^ 11) :
    fors.sign_loop0 192#usize iter sk_seed public_seed selectors records slot roots
      ⦃ records' roots' => records'.length = 3072 ∧ ∀ j < 16,
        bytesOfList (forsRecord records'.val j) =
          (Blincs.forsSignTree p (bytesOf sk_seed) (bytesOf public_seed) slot.val j
            (selectors.leaves.val[j]!).val).1 ∧
        bytesOf roots'.val[j]! =
          (Blincs.forsSignTree p (bytesOf sk_seed) (bytesOf public_seed) slot.val j
            (selectors.leaves.val[j]!).val).2 ⦄ := by
  unfold fors.sign_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : core.ops.range.Range Usize × Slice U8 ×
      Array (Array U8 16#usize) 16#usize) => 16 - x.1.start.val)
    (inv := fun (it, recs, cur) =>
      it.end.val = 16 ∧ it.start.val ≤ 16 ∧ recs.length = 3072 ∧
      ∀ j < it.start.val,
        bytesOfList (forsRecord recs.val j) =
          (Blincs.forsSignTree p (bytesOf sk_seed) (bytesOf public_seed) slot.val j
            (selectors.leaves.val[j]!).val).1 ∧
        bytesOf cur.val[j]! =
          (Blincs.forsSignTree p (bytesOf sk_seed) (bytesOf public_seed) slot.val j
            (selectors.leaves.val[j]!).val).2)
  · rintro ⟨it, recs, cur⟩ ⟨h1, h2, h3, h4⟩
    simp only
    unfold fors.sign_loop0.body
    step as ⟨o, it1, hcase, hend1⟩
    split at hcase
    · obtain ⟨rfl, hs1⟩ := hcase
      simp only [digest.Selectors.impl.leaves, params.N_eq, params.FORS_HEIGHT_eq]
      have hlt : it.start.val < 16 := by omega
      have hrl : recs.val.length = 3072 := h3
      step as ⟨i1, i1_post⟩
      step as ⟨selected, selected_post⟩
      step as ⟨i2, i2_post⟩
      step as ⟨i3, i3_post⟩
      step as ⟨i4, i4_post⟩
      step as ⟨record, index_mut_back, record_post, record_len, hback⟩
      have hi1 : i1.val = it.start.val := by
        rw [i1_post]
        scalar_tac
      have hsel : selected.val < 2 ^ 11 := by
        have := hleaves it.start.val hlt
        rw [getElem!_pos selectors.leaves.val it.start.val (by scalar_tac)] at this
        rw [selected_post]
        exact this
      have hselv : selected.val = (selectors.leaves.val[it.start.val]!).val := by
        rw [selected_post, getElem!_pos selectors.leaves.val it.start.val (by scalar_tac)]
      have hrecl : record.length = 192 := by
        rw [record_len, i4_post, i3_post, i2_post]
        omega
      step as ⟨secret_out, auth0, split_back, hsol, haul, hsov, hauv, hsback⟩
      step as ⟨s0, hs0⟩
      step as ⟨t, ht⟩
      step with hash.prf.spec hr as ⟨pair_secrets, hps⟩
      · rw [hs0]
        simp [Array.to_slice]
      step as ⟨i5, hi5⟩
      have hi5v : i5.val = 2048 := by
        rw [hi5, one_shl_mod 11 (by omega)]
        rfl
      have hps0 : bytesOf pair_secrets = forsQ p (bytesOf sk_seed) slot.val i1.val 0 := by
        rw [hps, ht, hs0, forsQ]
        rfl
      have haul' : auth0.length = 176 := by rw [haul, hrecl]
      step with fors.sign_loop0_loop0.spec hr as ⟨so1, auth1, pending1, hso1l, hso1, hinv⟩
      step as ⟨i6, hi6⟩
      step as ⟨a2, ha2⟩
      step as ⟨a3, ha3⟩
      obtain ⟨hroot, hpath⟩ := PassInv.final_levels_zero _
        (forsLeaves p (bytesOf sk_seed) (bytesOf public_seed) slot.val i1.val)
        (forsLeaves_size _ _ _ _) hsel hinv
      have hauth1l : auth1.length = 176 := hinv.auth_len
      have hrec1 : (split_back (so1, auth1)).val = so1.val ++ auth1.val :=
        (hsback so1 auth1 hso1l (by rw [hauth1l, hrecl])).1
      have hcl : it.start.val < cur.val.length := by scalar_tac
      refine ⟨by rw [hend1]; exact h1, by omega, ?_, ?_, by omega⟩
      · rw [hback]
        simpa using h3
      intro j hj
      rw [hback, Slice.setSlice!_val, i2_post, hrec1,
        forsRecord_setSlice _ _ _ _ (by simp; scalar_tac) (by omega)]
      by_cases hjq : j = it.start.val
      · subst hjq
        simp only [↓reduceIte]
        constructor
        · rw [bytesOfList_append, ← bytesOfSlice_eq, ← bytesOfSlice_eq, hso1, hpath, hi1, hselv]
          rfl
        · rw [ha3, Array.set_val_eq]
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hcl, Option.getD_some]
          have hi6v : i6.val = 11 := by
            rw [hi6]
            scalar_tac
          rw [getElem!_pos pending1.val 11 (by scalar_tac)] at hroot
          rw [ha2]
          simp only [hi6v]
          rw [hroot, hi1]
          rfl
      · simp only [hjq, ↓reduceIte]
        refine ⟨(h4 j (by omega)).1, ?_⟩
        rw [ha3, Array.set_val_eq]
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjq)]
        simpa [List.getElem!_eq_getElem?_getD] using (h4 j (by omega)).2
    · obtain ⟨rfl, hs1⟩ := hcase
      simp only [WP.spec_ok]
      exact ⟨h3, fun j hj => h4 j (by omega)⟩
  · dsimp only
    exact ⟨hend, by omega, hlen, fun j hj => by omega⟩

/-- `sign` writes the FORS section of `Blincs.forsSign` to `records` and returns `val_0`, for
the same secret seed, public seed, slot and selected leaves.

- `hr`: the Rust hash functions compute the primitives `p`.
- `hlen`: `records` has 3,072 bytes. This is the condition of the `debug_assert_eq!`.
- `hslot`, `hleaves`: the slot is below `2^30` and each selected leaf is below `2^11`.
  `digest.parse.spec` gives selectors in these ranges. -/
theorem fors.sign.spec (hr : HashRefines p) (sk_seed public_seed : Array U8 32#usize)
    (selectors : digest.Selectors) (records : Slice U8)
    (hlen : records.length = 3072) (hslot : selectors.slot.val < 2 ^ 30)
    (hleaves : ∀ j < 16, (selectors.leaves.val[j]!).val < 2 ^ 11) :
    fors.sign sk_seed public_seed selectors records
      ⦃ root records' => records'.length = 3072 ∧
        (bytesOfSlice records', bytesOf root) =
          Blincs.forsSign p (bytesOf sk_seed) (bytesOf public_seed) selectors.slot.val
            (selectors.leaves.val.map (·.val)) ⦄ := by
  unfold fors.sign
  simp only [params.FORS_RECORD_LEN_eq, params.FORS_TREES_eq, digest.Selectors.impl.slot]
  step*
  · apply UScalar.eq_of_val_eq
    rw [i1_post, wrapping_mul_16_192]
    exact hlen
  step with fors.sign_loop0.spec hr as ⟨records1, roots1, hlen1, htrees⟩
  step with fors.fold.spec hr as ⟨a1, r2, ha1⟩
  refine ⟨hlen1, ?_⟩
  rw [Blincs.forsSign, ha1]
  simp only [Prod.mk.injEq]
  constructor
  · rw [bytesOfSlice_eq, bytesOfList_eq_concat_records 16 records1.val hlen1]
    congr 1
    apply List.ext_getElem
    · simp
    · intro n h1 h2
      have hn : n < 16 := by simpa using h1
      have h := (htrees n hn).1
      rw [getElem!_pos selectors.leaves.val n (by simpa using hn)] at h
      simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_range]
      exact h
  · congr 2
    apply List.ext_getElem
    · simp
    · intro n h1 h2
      have hn : n < 16 := by simpa using h1
      have h := (htrees n hn).2
      rw [getElem!_pos roots1.val n (by simpa using hn),
        getElem!_pos selectors.leaves.val n (by simpa using hn)] at h
      simp only [List.getElem_map, List.getElem_mapIdx]
      exact h

end blincs_ref
