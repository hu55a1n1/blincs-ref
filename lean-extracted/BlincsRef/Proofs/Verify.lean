import BlincsRef.Proofs.Digest
import BlincsRef.Proofs.Fors
import BlincsRef.Proofs.HypertreeVerify
import Blincs.Scheme

/-! # `hazmat::verify` agrees with `Verify` of the specification

The Rust functions are `verify`, `verify_parts`, `verify_core` and `reconstruct` in
`src/hazmat.rs`. The specification functions are `Blincs.verify` and `Blincs.verifyCore` in
`lean/Blincs/Scheme.lean`. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

variable {p : Blincs.Prims}

/-! ## The model of `ct_eq` -/

theorem ct_eq_fold (l1 l2 : List U8) (acc : Bool) (h : l1.length = l2.length) :
    (l1.zip l2).foldlM (init := acc) (fun acc (q : U8 × U8) =>
      (ok (acc && decide (q.1 = q.2)) : Result Bool)) = ok (acc && decide (l1 = l2)) := by
  induction l1 generalizing l2 acc with
  | nil =>
    cases l2 with
    | nil => simp; rfl
    | cons b l2 => simp at h
  | cons a l1 ih =>
    cases l2 with
    | nil => simp at h
    | cons b l2 =>
      simp only [List.zip_cons_cons, List.foldlM_cons]
      rw [bind_tc_ok]
      rw [ih l2 _ (by simpa using h)]
      simp [Bool.and_assoc]

/-- The model of `ct_eq` on byte slices gives the equality of the two lists of bytes. -/
theorem ct_eq_spec (a b : Slice U8) :
    Slice.Insts.SubtleConstantTimeEq.ct_eq U8.Insts.SubtleConstantTimeEq a b =
      ok (decide (a.val = b.val)) := by
  unfold Slice.Insts.SubtleConstantTimeEq.ct_eq
  split
  · rename_i h
    have : a.val ≠ b.val := fun e => h (congrArg List.length e)
    simp [this]
  · rename_i h
    have h' : a.val.length = b.val.length := by simpa using h
    have := ct_eq_fold a.val b.val true h'
    simpa [U8.Insts.SubtleConstantTimeEq, U8.Insts.SubtleConstantTimeEq.ct_eq] using this

theorem ct_eq_step (a b : Slice U8) :
    Slice.Insts.SubtleConstantTimeEq.ct_eq U8.Insts.SubtleConstantTimeEq a b
      ⦃ c => c = decide (a.val = b.val) ⦄ := by
  rw [ct_eq_spec]
  simp

/-! ## Byte strings -/

theorem extract_extract (b : ByteArray) (s e i j : Nat) (h : s + j ≤ e) :
    (b.extract s e).extract i j = b.extract (s + i) (s + j) := by
  apply ByteArray.ext
  simp only [ByteArray.data_extract, Array.extract_extract]
  rw [Nat.min_eq_left h]

theorem bytesOfList_inj {a b : List U8} (h : bytesOfList a = bytesOfList b) : a = b := by
  have h1 : a.map (fun x => UInt8.ofNat x.val) = b.map (fun x => UInt8.ofNat x.val) := by
    simpa [bytesOfList] using congrArg (·.data.toList) h
  refine List.map_injective_iff.mpr ?_ h1
  intro x y hxy
  have hx : x.val < 256 := by scalar_tac
  have hy : y.val < 256 := by scalar_tac
  have := congrArg UInt8.toNat hxy
  simp only [UInt8.toNat_ofNat'] at this
  apply UScalar.eq_of_val_eq
  omega

/-! ## The constants of `src/params.rs` -/

theorem params.FORS_OFFSET_eq : params.FORS_OFFSET = 32#usize := by
  unfold params.FORS_OFFSET
  rfl

theorem params.HT_OFFSET_eq : params.HT_OFFSET = ok 3104#usize := by
  apply eq_ok_of_spec
  unfold params.HT_OFFSET
  simp only [params.FORS_RECORD_LEN_eq, params.FORS_TREES_eq, params.FORS_OFFSET_eq]
  step*

/-! ## `VerifyCore` of the specification as a function of the hypertree state -/

/-- `val_0` of Algorithm 4 step 3, for the digest `X`. -/
def specVal0 (p : Blincs.Prims) (P X sig : ByteArray) : ByteArray :=
  Blincs.forsVerify p P (Blincs.parse X).2 (Blincs.parse X).1 (sig.extract 32 3104)

/-- The nodes `val_1`, `val_2` and `root` of Algorithm 4 step 4 for `j = 0, 1, 2`. The hypertree
section is `sig[3104:6656)`. -/
def specRoot (p : Blincs.Prims) (P X sig : ByteArray) (j : Nat) : ByteArray :=
  (htState p P (sig.extract 3104 6656) (specVal0 p P X sig) (Blincs.parse X).2 (j + 1)).1

/-- `VerifyCore` compares the node after the three layers with `PK[32:48)`. -/
theorem verifyCore_eq (PK X sig : ByteArray) :
    Blincs.verifyCore p PK X sig =
      decide (specRoot p (PK.extract 0 32) X sig 2 = PK.extract 32 48) := by
  simp only [Blincs.verifyCore, specRoot, specVal0, htState, htStep, List.range_succ,
    List.range_zero, List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil]
  simp [Blincs.layerHeight, extract_extract]

/-! ## The four functions of `src/hazmat.rs` -/

/-- `reconstruct` returns `[val_0, val_1, val_2, root]` of Algorithm 4 steps 3 and 4, for the
digest `x`.

- `hr`: the Rust hash functions compute the primitives `p`. -/
theorem hazmat.reconstruct.spec (hr : HashRefines p) (public_seed x : Array U8 32#usize)
    (signature : Array U8 6656#usize) :
    hazmat.reconstruct public_seed x signature
      ⦃ a => bytesOf a.val[0]! =
          specVal0 p (bytesOf public_seed) (bytesOf x) (bytesOf signature) ∧
        ∀ j < 3, bytesOf a.val[j + 1]! =
          specRoot p (bytesOf public_seed) (bytesOf x) (bytesOf signature) j ⦄ := by
  unfold hazmat.reconstruct
  simp only [params.HT_OFFSET_eq, params.FORS_OFFSET_eq, digest.Selectors.impl.slot]
  step as ⟨selectors, hleaves, hslot⟩
  step as ⟨s, s_post⟩
  have hslot30 : selectors.slot.val < 2 ^ 30 := by
    rw [hslot, Blincs.parse]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hleaves11 : ∀ j < 16, (selectors.leaves.val[j]!).val < 2 ^ 11 := by
    intro j hj
    have h := congrArg (fun l => l[j]!) hleaves
    simp only [Blincs.parse] at h
    rw [getElem!_pos _ j (by simpa using hj), getElem!_pos _ j (by simpa using hj)] at h
    simp only [List.getElem_map, List.getElem_range] at h
    rw [getElem!_pos _ j (by simpa using hj), h]
    exact Nat.mod_lt _ (by decide)
  step with fors.root_from_signature.spec hr as ⟨val_0, hv0⟩
  step as ⟨s1, s1_post⟩
  have hsig : signature.val.length = 6656 := by simp
  have hs : bytesOfSlice s = (bytesOf signature).extract 32 3104 := by
    rw [bytesOfSlice_eq, bytesOf_eq, s_post, List.slice, bytesOfList_extract]
    simp
  have hs1l : s1.val.length = 3552 := by
    rw [s1_post]
    simp
  have hs1 : bytesOfSlice s1 = (bytesOf signature).extract 3104 6656 := by
    rw [bytesOfSlice_eq, bytesOf_eq, s1_post, bytesOfList_extract, List.take_of_length_le]
    · simp
    · simp
  step with hypertree.roots_from_signature.spec hr as ⟨a, ha⟩
  step as ⟨val_1, h1⟩
  step as ⟨val_2, h2⟩
  step as ⟨root, h3⟩
  have hv0' : bytesOf val_0 = specVal0 p (bytesOf public_seed) (bytesOf x) (bytesOf signature) := by
    rw [hv0, specVal0, hs, hslot, hleaves]
  refine ⟨hv0', ?_⟩
  intro j hj
  have hal : a.val.length = 3 := by simp
  rw [specRoot, ← hv0', ← hs1, ← hslot, ← ha j hj]
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  · rw [getElem!_pos a.val 0 (by omega), ← h1]
    rfl
  · rw [getElem!_pos a.val 1 (by omega), ← h2]
    rfl
  · rw [getElem!_pos a.val 2 (by omega), ← h3]
    rfl

/-- The two parts of the verifying key `P ∥ root`. -/
theorem key_parts (P : Array U8 32#usize) (root : Array U8 16#usize) :
    (bytesOf P ++ bytesOf root).extract 0 32 = bytesOf P ∧
      (bytesOf P ++ bytesOf root).extract 32 48 = bytesOf root := by
  have hP : P.val.length = 32 := by simp
  have hR : root.val.length = 16 := by simp
  simp only [bytesOf_eq, ← bytesOfList_append, bytesOfList_extract]
  generalize P.val = a at hP
  generalize root.val = b at hR
  constructor
  · rw [List.drop_zero, show 32 - 0 = a.length by omega, List.take_left]
  · rw [show 32 = a.length by omega, List.drop_left, List.take_of_length_le (by omega)]

/-- `verify_core` returns the result of `VerifyCore` of the specification, for the verifying key
`P ∥ root` and the digest `x`.

- `hr`: the Rust hash functions compute the primitives `p`. -/
theorem hazmat.verify_core.spec (hr : HashRefines p) (public_seed : Array U8 32#usize)
    (root : Array U8 16#usize) (x : Array U8 32#usize) (signature : Array U8 6656#usize) :
    hazmat.verify_core public_seed root x signature
      ⦃ b => b = Blincs.verifyCore p (bytesOf public_seed ++ bytesOf root) (bytesOf x)
        (bytesOf signature) ⦄ := by
  unfold hazmat.verify_core
  step with hazmat.reconstruct.spec hr as ⟨a, ha0, ha⟩
  step as ⟨a1, ha1⟩
  step as ⟨s, hs⟩
  step as ⟨s1, hs1⟩
  step with ct_eq_step as ⟨c, hc⟩
  simp only [Bool.Insts.CoreConvertFromChoice.from, WP.spec_ok]
  rw [hc, hs, hs1]
  simp only [Array.val_to_slice]
  have h3 := ha 2 (by omega)
  rw [getElem!_pos a.val 3 (by simp), ← ha1] at h3
  rw [verifyCore_eq, (key_parts public_seed root).1, (key_parts public_seed root).2, ← h3]
  apply decide_eq_decide.mpr
  constructor
  · intro h
    rw [bytesOf_eq, bytesOf_eq]
    exact congrArg bytesOfList h
  · intro h
    exact bytesOfList_inj h

/-- `verify_parts` returns the result of `VerifyCore` of the specification on the digest
`X = H_msg(P, R, M)`. `R` is `sig[0:32)` and `M` is the concatenation of the message parts.

- `hr`: the Rust hash functions compute the primitives `p`.
- `hM`: the message is shorter than `2^64` bytes. -/
theorem hazmat.verify_parts.spec (hr : HashRefines p) (public_seed : Array U8 32#usize)
    (root : Array U8 16#usize) (message : Slice (Slice U8)) (signature : Array U8 6656#usize)
    (hM : (Blincs.concat (message.val.map bytesOfSlice)).size < 2 ^ 64) :
    hazmat.verify_parts public_seed root message signature
      ⦃ b => b = Blincs.verifyCore p (bytesOf public_seed ++ bytesOf root)
        (Blincs.hMsg p (bytesOf public_seed) ((bytesOf signature).extract 0 32)
          (Blincs.concat (message.val.map bytesOfSlice))) (bytesOf signature) ⦄ := by
  unfold hazmat.verify_parts
  simp only [params.FORS_OFFSET_eq]
  step as ⟨s, back, hs, hback⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  have hsalt : bytesOf (back s2) = (bytesOf signature).extract 0 32 := by
    have hl : s1.val.length = 32 := by assumption
    rw [hback, hs2, bytesOf_eq, Array.from_slice_val _ _ (by simpa using hl), hs1, List.slice,
      bytesOf_eq, bytesOfList_extract, Array.val_to_slice]
  step with digest.message_digest.spec hr _ _ _ hM as ⟨x, hx⟩
  step with hazmat.verify_core.spec hr as ⟨b, hb⟩
  rw [hb, hx, hsalt]

/-- `hazmat::verify` returns a value for each verifying key, each list of message parts below
`2^64` bytes in total and each signature of the fixed lengths. The value is `Ok(())` exactly when
`Verify` of the specification accepts the same key, the concatenation of the message parts and
the same signature.

- `hr`: the Rust hash functions compute the primitives `p`.
- `hM`: the message is shorter than `2^64` bytes. -/
theorem hazmat.verify.spec (hr : HashRefines p) (key : Array U8 48#usize)
    (message : Slice (Slice U8)) (signature : Array U8 6656#usize)
    (hM : (Blincs.concat (message.val.map bytesOfSlice)).size < 2 ^ 64) :
    hazmat.verify key message signature
      ⦃ r => r = core.result.Result.Ok () ↔
        Blincs.verify p (bytesOf key) (Blincs.concat (message.val.map bytesOfSlice))
          (bytesOf signature) = true ⦄ := by
  unfold hazmat.verify
  step as ⟨s, back, hs, hback⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  step as ⟨s3, back1, hs3, hback1⟩
  step as ⟨s4, hs4⟩
  step as ⟨s5, hs5⟩
  have hl1 : s1.val.length = 32 := by assumption
  have hl4 : s4.val.length = 16 := by
    rw [hs4]
    simp
  have hP : bytesOf (back s2) = bytesOfList (key.val.take 32) := by
    rw [hback, hs2, bytesOf_eq, Array.from_slice_val _ _ (by simpa using hl1), hs1, List.slice,
      Array.val_to_slice]
    rfl
  have hR : bytesOf (back1 s5) = bytesOfList (key.val.drop 32) := by
    rw [hback1, hs5, bytesOf_eq, Array.from_slice_val _ _ (by simpa using hl4), hs4,
      Array.val_to_slice]
  have hkey : bytesOf (back s2) ++ bytesOf (back1 s5) = bytesOf key := by
    rw [hP, hR, ← bytesOfList_append, List.take_append_drop, bytesOf_eq]
  have hPe : bytesOf (back s2) = (bytesOf key).extract 0 32 := by
    rw [← hkey, (key_parts _ _).1]
  step with hazmat.verify_parts.spec hr _ _ _ _ hM as ⟨b, hb⟩
  rw [hkey, hPe] at hb
  have hv : Blincs.verify p (bytesOf key) (Blincs.concat (message.val.map bytesOfSlice))
      (bytesOf signature) = b := by
    rw [hb, Blincs.verify]
    simp [bytesOf_eq]
  rw [hv]
  cases b <;> simp

end blincs_ref
