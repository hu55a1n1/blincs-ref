import BlincsRef.Proofs.HashSeam
import BlincsRef.Proofs.Tweak
import Blincs.Wots

/-! # The WOTS-MT chain functions agree with the specification

The Rust functions are `chain_step`, `public_key_from_signature`, `public_key`,
`public_key_capture` and `sign` in `src/wots.rs`. The specification functions are in
`lean/Blincs/Wots.lean`. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

variable {p : Blincs.Prims}

/-! ## The hash functions -/

theorem wots_thf16_spec (hr : HashRefines p) (key : Array U8 32#usize) (input : Slice U8)
    (t : tweak.Tweak) (h : input.length ≤ 64) (ht : t.val < 2 ^ 58) :
    hash.thf16 key input t
      ⦃ out => bytesOf out = p.xof16 (bytesOf key) (bytesOfSlice input) t.val ⦄ := by
  obtain ⟨out, h1, h2⟩ := hr.thf16 key input t h ht
  rw [show hash.thf16 key input t = ok out from h1]
  simpa [WP.spec_ok] using h2

theorem wots_prf_spec (hr : HashRefines p) (key : Array U8 32#usize) (input : Slice U8)
    (t : tweak.Tweak) (h : input.length ≤ 64) (ht : t.val < 2 ^ 58) :
    hash.prf key input t
      ⦃ out => bytesOf out = p.xof32 (bytesOf key) (bytesOfSlice input) t.val ⦄ := by
  obtain ⟨out, h1, h2⟩ := hr.prf key input t h ht
  rw [show hash.prf key input t = ok out from h1]
  simpa [WP.spec_ok] using h2

theorem bytesOfSlice_to_slice {n : Usize} (x : Array U8 n) :
    bytesOfSlice x.to_slice = bytesOf x := by
  simp [bytesOfSlice, bytesOf]

/-! ## One chain step -/

/-- `chain_step` is one call of `B3Xof_16` with the tweak `t_wch`. The first three conditions are
the field ranges of the hypertree address. -/
@[step]
theorem wots.chain_step.spec (hr : HashRefines p) (public_seed : Array U8 32#usize)
    (node : Array U8 16#usize) (address : tweak.HtAddress) (chain : Usize) (step : U8)
    (h1 : address.layer.val < 3) (h2 : address.tree.val < 2 ^ 22) (h3 : address.leaf.val < 2 ^ 14)
    (h4 : chain.val < 64) (h5 : step.val < 4) :
    wots.chain_step public_seed node address chain step
      ⦃ out => bytesOf out = p.xof16 (bytesOf public_seed) (bytesOf node)
        (Blincs.tWch address.layer.val address.tree.val address.leaf.val chain.val step.val) ⦄ := by
  unfold wots.chain_step
  have hi : (UScalar.cast .U32 chain).val = chain.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  have hs : (core.convert.num.FromU32U8.from step).val = step.val :=
    core.convert.num.FromU32U8.from_val_eq step
  simp only [lift, bind_ok]
  step as ⟨t, ht, htb⟩
  apply WP.spec_mono (wots_thf16_spec hr public_seed node.to_slice t (by simp) htb)
  intro out ho
  rw [ho, ht, hi, hs, bytesOfSlice_to_slice]

/-! ## The chain loops -/

theorem wotsChain_succ (P : ByteArray) (l tree leaf c : Nat) (x : ByteArray) (step n : Nat) :
    Blincs.wotsChain p P l tree leaf c x step (n + 1) =
      Blincs.wotsChain p P l tree leaf c (p.xof16 P x (Blincs.tWch l tree leaf c step)) (step + 1) n :=
  rfl

/-- The chain loop of `public_key_from_signature` does the steps `iter.start .. iter.end` of the
chain `c`. -/
theorem wots.public_key_from_signature_loop0_loop0.spec (hr : HashRefines p)
    (iter : core.ops.range.Range U8) (public_seed : Array U8 32#usize)
    (address : tweak.HtAddress) (c : Usize) (node : Array U8 16#usize)
    (h1 : address.layer.val < 3) (h2 : address.tree.val < 2 ^ 22) (h3 : address.leaf.val < 2 ^ 14)
    (hc : c.val < 64) (he : iter.end.val ≤ 4) (hs : iter.start.val ≤ iter.end.val) :
    wots.public_key_from_signature_loop0_loop0 iter public_seed address c node ⦃ out =>
      bytesOf out = Blincs.wotsChain p (bytesOf public_seed) address.layer.val address.tree.val
        address.leaf.val c.val (bytesOf node) iter.start.val (iter.end.val - iter.start.val) ⦄ := by
  unfold wots.public_key_from_signature_loop0_loop0
  apply loop.spec_decr_nat
    (fun (q : core.ops.range.Range U8 × Array U8 16#usize) => q.1.end.val - q.1.start.val)
    (fun q => q.1.end = iter.end ∧ q.1.start.val ≤ q.1.end.val ∧
      Blincs.wotsChain p (bytesOf public_seed) address.layer.val address.tree.val
          address.leaf.val c.val (bytesOf q.2) q.1.start.val (q.1.end.val - q.1.start.val) =
        Blincs.wotsChain p (bytesOf public_seed) address.layer.val address.tree.val
          address.leaf.val c.val (bytesOf node) iter.start.val (iter.end.val - iter.start.val))
  · rintro ⟨it, nd⟩ ⟨q1, q2, q3⟩
    simp only at q1 q2 q3 ⊢
    unfold wots.public_key_from_signature_loop0_loop0.body
    step as ⟨o, it1, ho, hend⟩
    split at ho
    · rename_i hlt
      obtain ⟨rfl, hst⟩ := ho
      simp only
      have hlt4 : it.start.val < 4 := by rw [q1] at hlt; omega
      step with wots.chain_step.spec hr as ⟨nd1, hnd1⟩
      rw [hend, hst, hnd1, ← q3, q1]
      refine ⟨rfl, by rw [← q1]; omega, ?_, by rw [← q1]; omega⟩
      rw [← q1, show it.end.val - it.start.val = (it.end.val - (it.start.val + 1)) + 1 by omega,
        wotsChain_succ]
    · rename_i hge
      obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      have : it.end.val - it.start.val = 0 := by omega
      rw [← q3, this]
      rfl
  · exact ⟨rfl, hs, rfl⟩

theorem wots.sign_loop0_loop0_loop0_eq :
    wots.sign_loop0_loop0_loop0 = wots.public_key_from_signature_loop0_loop0 := by
  funext iter public_seed address c node
  unfold wots.sign_loop0_loop0_loop0 wots.public_key_from_signature_loop0_loop0
  rfl

theorem wotsN : params.N = 16#usize := by
  unfold params.N
  rfl

theorem wotsSteps : params.WOTS_STEPS = 4#u8 := by
  unfold params.WOTS_STEPS
  rfl

theorem wotsChains : params.WOTS_CHAINS = 64#usize := by
  unfold params.WOTS_CHAINS
  rfl

/-! ## `public_key_from_signature` -/

/-- The end node of the chain `c` that the verifier computes from the signature `sigma` and the
digits. -/
def verifyEnd (p : Blincs.Prims) (public_seed : Array U8 32#usize) (address : tweak.HtAddress)
    (digits : Array U8 64#usize) (sigma : ByteArray) (c : Nat) : ByteArray :=
  Blincs.wotsChain p (bytesOf public_seed) address.layer.val address.tree.val address.leaf.val c
    (Blincs.node16 sigma c) (4 - (digits.val[c]!).val) (digits.val[c]!).val

theorem node16_eq (signature : Slice U8) (c : Nat) (x : Array U8 16#usize)
    (hx : x.val = List.slice (16 * c) (16 * (c + 1)) signature.val) :
    bytesOf x = Blincs.node16 (bytesOfSlice signature) c := by
  apply ByteArray.ext
  simp [bytesOf, bytesOfSlice, Blincs.node16, hx, List.slice]
  omega

theorem getElem!_set_self {α : Type _} [Inhabited α] (l : List α) (i : Nat) (x : α)
    (h : i < l.length) : (l.set i x)[i]! = x := by
  rw [getElem!_pos _ _ (by simpa using h)]
  simp

theorem getElem!_set_ne {α : Type _} [Inhabited α] (l : List α) (i j : Nat) (x : α)
    (h : i ≠ j) : (l.set i x)[j]! = l[j]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne h]

theorem wots.public_key_from_signature_loop0.spec (hr : HashRefines p)
    (public_seed : Array U8 32#usize) (address : tweak.HtAddress) (digits : Array U8 64#usize)
    (signature : Slice U8) (ends : Array (Array U8 16#usize) 64#usize)
    (h1 : address.layer.val < 3) (h2 : address.tree.val < 2 ^ 22) (h3 : address.leaf.val < 2 ^ 14)
    (hlen : signature.length = 1024) (hrange : ∀ u ∈ digits.val, u.val ≤ 4) :
    wots.public_key_from_signature_loop0 { start := 0#usize, «end» := 64#usize } public_seed
      address digits signature ends ⦃ e => ∀ j < 64,
        bytesOf (e.val[j]!) = verifyEnd p public_seed address digits (bytesOfSlice signature) j ⦄ := by
  unfold wots.public_key_from_signature_loop0
  apply loop.spec_decr_nat
    (fun (q : core.ops.range.Range Usize × Array U8 64#usize × Array (Array U8 16#usize) 64#usize)
      => 64 - q.1.start.val)
    (fun q => q.1.end = 64#usize ∧ q.1.start.val ≤ 64 ∧ q.2.1 = digits ∧ ∀ j < q.1.start.val,
      bytesOf (q.2.2.val[j]!) = verifyEnd p public_seed address digits (bytesOfSlice signature) j)
  · rintro ⟨it, dg, en⟩ ⟨q1, q2, q3, q4⟩
    simp only at q1 q2 q3 q4 ⊢
    subst q3
    unfold wots.public_key_from_signature_loop0.body
    step as ⟨o, it1, ho, hend⟩
    split at ho
    · rename_i hlt
      obtain ⟨rfl, hst⟩ := ho
      simp only [wotsN, wotsSteps]
      have hlt64 : it.start.val < 64 := by rw [q1] at hlt; exact hlt
      step*
      · have hs16 : s.length = 16 := by
          have : s.length = s.val.length := rfl
          rw [this, s_post]
          simp
        scalar_tac
      · rw [i3_post]
        exact hrange _ (List.getElem_mem _)
      · step with wots.public_key_from_signature_loop0_loop0.spec hr as ⟨end2, hend2⟩
        step as ⟨a, ha⟩
        have hs1 : s1.val.length = 16 := by
          have : s1.length = s1.val.length := rfl
          omega
        have hx : (to_slice_mut_back s2).val =
            List.slice (16 * it.start.val) (16 * (it.start.val + 1)) signature.val := by
          rw [to_slice_mut_back_post, s2_post, Array.from_slice_val _ _ (by simpa using hs1),
            s1_post, i_post, i2_post, i1_post]
        have hn := node16_eq signature it.start.val _ hx
        have hi3 : i3.val = (dg.val[it.start.val]!).val := by
          rw [i3_post, getElem!_pos dg.val _ (by simpa using hlt64)]
        refine ⟨by rw [hend, q1], by omega, ?_, by omega⟩
        intro j hj
        rw [ha, Array.set_val_eq]
        by_cases hjs : it.start.val = j
        · subst hjs
          rw [getElem!_set_self _ _ _ (by simpa using hlt64), verifyEnd, ← hn, ← hi3, hend2,
            i4_post, show 4 - (4 - i3.val) = i3.val by omega]
        · rw [getElem!_set_ne _ _ _ _ hjs]
          exact q4 j (by omega)
    · rename_i hge
      obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      intro j hj
      exact q4 j (by rw [q1] at hge; scalar_tac)
  · exact ⟨rfl, by scalar_tac, rfl, fun j hj => by simp at hj⟩

/-- `wots::fold` is `QuadFold64` of the specification. The three conditions are the field ranges
of the hypertree address. The theorem `wots.fold.spec` of `Proofs/QuadFold.lean` proves this
proposition from `HashRefines p`. -/
def FoldRefines (p : Blincs.Prims) : Prop :=
  ∀ (public_seed : Array U8 32#usize) (ends : Array (Array U8 16#usize) 64#usize)
    (address : tweak.HtAddress),
    address.layer.val < 3 → address.tree.val < 2 ^ 22 → address.leaf.val < 2 ^ 14 →
    wots.fold public_seed ends address
      ⦃ a _ => bytesOf a =
        Blincs.quadFold64 p (bytesOf public_seed) (ends.val.map bytesOf).toArray
          address.layer.val address.tree.val address.leaf.val ⦄

/-- The digit `c` of the specification is the digit `c` of the Rust array. -/
theorem digit_eq (digits : Array U8 64#usize) (v : _root_.Array Nat)
    (hd : digits.val.map (·.val) = v.toList) (c : Nat) (hc : c < 64) :
    v[c]! = (digits.val[c]!).val := by
  have hl : digits.val.length = 64 := by simp
  have hv : v.size = 64 := by
    have := congrArg List.length hd
    simpa [hl] using this.symm
  have h1 : v.toList[c]? = some v[c]! := by
    rw [Array.getElem?_toList, getElem!_def, Array.getElem?_eq_getElem (by omega)]
  rw [← hd, List.getElem?_map, List.getElem?_eq_getElem (by omega)] at h1
  rw [getElem!_pos digits.val c (by omega)]
  exact (Option.some.inj h1).symm

/-- `public_key_from_signature` is `WOTS_VerifyPK`.

Hypotheses: `hr` is the hash seam. `hfold` is the specification of `wots::fold`. `h1`, `h2` and
`h3` are the field ranges of the hypertree address. `hlen` is the signature length
`WOTS_SIG_LEN`. `hd` and `hrange` say that `digits` holds the digits of the digest `d`: these are
the two parts of the postcondition of `wots.unrank.spec`. -/
theorem wots.public_key_from_signature.spec (hr : HashRefines p) (hfold : FoldRefines p)
    (public_seed : Array U8 32#usize) (address : tweak.HtAddress) (digits : Array U8 64#usize)
    (signature : Slice U8) (d : ByteArray)
    (h1 : address.layer.val < 3) (h2 : address.tree.val < 2 ^ 22) (h3 : address.leaf.val < 2 ^ 14)
    (hlen : signature.length = 1024)
    (hd : digits.val.map (·.val) = (Blincs.wotsMtUnrank d).toList)
    (hrange : ∀ u ∈ digits.val, u.val ≤ 4) :
    wots.public_key_from_signature public_seed address digits signature ⦃ pk =>
      bytesOf pk = Blincs.wotsVerifyPk p (bytesOf public_seed) d (bytesOfSlice signature)
        address.layer.val address.tree.val address.leaf.val ⦄ := by
  unfold wots.public_key_from_signature
  simp only [params.WOTS_SIG_LEN, wotsN, wotsChains]
  step*
  apply WP.spec_bind (wots.public_key_from_signature_loop0.spec hr public_seed address digits
    signature _ h1 h2 h3 hlen hrange)
  intro ends1 he
  apply WP.spec_bind (hfold public_seed ends1 address h1 h2 h3)
  rintro ⟨a1, e2⟩ ha
  show WP.spec (ok a1) _
  simp only [WP.spec_ok]
  simp only [WP.uncurry'] at ha
  simp only [Blincs.wotsVerifyPk]
  generalize Blincs.wotsMtUnrank d = v at hd
  have harr : (ends1.val.map bytesOf).toArray = Array.ofFn (n := 64) fun c =>
      Blincs.wotsChain p (bytesOf public_seed) address.layer.val address.tree.val
        address.leaf.val c.val (Blincs.node16 (bytesOfSlice signature) c.val) (4 - v[c.val]!)
        v[c.val]! := by
    apply Array.ext
    · simp
    · intro j hj1 hj2
      have hj : j < 64 := by simpa using hj2
      have hej := he j hj
      rw [getElem!_pos ends1.val j (by simpa using hj)] at hej
      rw [Array.getElem_ofFn, digit_eq digits v hd j hj]
      simp only [List.getElem_toArray, List.getElem_map, hej, verifyEnd]
  rw [ha, harr]

end blincs_ref

