import BlincsRef.Proofs.SignTop
import BlincsRef.Proofs.Fors
import BlincsRef.Proofs.Digest
import BlincsRef.Proofs.Verify

/-! # `hazmat::sign` agrees with `Sign_internal` of the specification

The Rust function is `sign` in `src/hazmat.rs`. The specification function is
`Blincs.signInternal` in `lean/Blincs/Scheme.lean`. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

variable {p : Blincs.Prims}

/-! ## The parts of `Blincs.signInternal` -/

/-- The digest `X` of Algorithm 3 steps 3 and 4. -/
def signX (p : Blincs.Prims) (seed optRand M : ByteArray) : ByteArray :=
  Blincs.hMsg p (seed.extract 32 64)
    (Blincs.salt p (seed.extract 0 32) (seed.extract 32 64) optRand M) M

/-- The result of Algorithm 3 steps 5 and 6: the bytes `sig[32:5408)`, the values
`[val_0, val_1, val_2]` and `leaf_2`. -/
def signLow (p : Blincs.Prims) (seed optRand M : ByteArray) :
    ByteArray × List ByteArray × Nat :=
  Blincs.signLower p (seed.extract 0 32) (seed.extract 32 64)
    (Blincs.parse (signX p seed optRand M)).1 (Blincs.parse (signX p seed optRand M)).2

/-- `val_2`: the digest that layer 2 signs. -/
def signVal2 (p : Blincs.Prims) (seed optRand M : ByteArray) : ByteArray :=
  (signLow p seed optRand M).2.1.getD 2 ByteArray.empty

/-- The signature bytes that the signer computes with the cache `c`, before the checks of the
rule C2 and before the self-check. -/
def signCand (p : Blincs.Prims) (seed optRand M : ByteArray) (c : Blincs.Cache) : ByteArray :=
  Blincs.salt p (seed.extract 0 32) (seed.extract 32 64) optRand M ++
    (signLow p seed optRand M).1 ++
    topSection p (seed.extract 0 32) (seed.extract 32 64) (signVal2 p seed optRand M)
      (signLow p seed optRand M).2.2 c

/-- Rule C2 for the signature of `M`. -/
abbrev signC2 (p : Blincs.Prims) (seed optRand M : ByteArray) (c : Blincs.Cache) : Prop :=
  topC2 p (seed.extract 0 32) (seed.extract 32 64) (signVal2 p seed optRand M)
    (signLow p seed optRand M).2.2 c

/-- The self-check of Algorithm 3 step 8 on the signature bytes `signCand`. -/
abbrev signSelf (p : Blincs.Prims) (seed PK optRand M : ByteArray) (c : Blincs.Cache) : Prop :=
  Blincs.verifyCore p PK (signX p seed optRand M) (signCand p seed optRand M c) = true

/-- The last steps of `Blincs.signInternal`: the result of layer 2, then the self-check. -/
theorem sign_tail (A : Prop) [Decidable A] (pre l2 : ByteArray) (V : ByteArray → Bool) :
    ((if A then some l2 else none).bind fun l2 =>
      (guard (V (pre ++ l2) = true) : Option Unit).bind fun _ => some (pre ++ l2)) =
      if A ∧ V (pre ++ l2) = true then some (pre ++ l2) else none := by
  by_cases ha : A
  · by_cases hv : V (pre ++ l2) = true
    · simp [ha, hv]
    · simp [ha, hv]
  · simp [ha]

/-- `Blincs.signInternal` with a cache gives `signCand` when rule C2 holds and the self-check
accepts. In the other case it gives `none`.

The hypotheses are the checks of Algorithm 3 step 2 and rule C1. -/
theorem signInternal_some (seed PK optRand M b : ByteArray) (c : Blincs.Cache)
    (h1 : seed.size = 64) (h2 : optRand.size = 32) (h3 : PK.size = 48) (h4 : M.size < 2 ^ 64)
    (hP : PK.extract 0 32 = seed.extract 32 64) (hc : Blincs.Cache.ofBytes b = some c)
    (hC1 : c.node 14 0 = PK.extract 32 48) :
    Blincs.signInternal p seed PK optRand M (some b) =
      if signC2 p seed optRand M c ∧ signSelf p seed PK optRand M c then
        some (signCand p seed optRand M c)
      else none := by
  simp only [Blincs.signInternal, h1, h2, h3, h4, hP, hc, hC1, and_self, guard_true,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, signLayer2_some]
  exact sign_tail _ _ _ (fun s => Blincs.verifyCore p PK (signX p seed optRand M) s)

/-! ## `sign` -/

theorem hazmat.LOWER_LAYER_LEN_eq : hazmat.LOWER_LAYER_LEN = ok 1152#usize := by
  apply eq_ok_of_spec
  unfold hazmat.LOWER_LAYER_LEN
  simp only [hazmat.LOWER_HEIGHT_eq, params.WOTS_SIG_LEN_eq, params.N_eq]
  step*

/-- Three writes fill the signature buffer: the salt, the FORS section and the hypertree
section. -/
theorem assemble (l a b c : List U8) (hl : l.length = 6656) (ha : a.length = 32)
    (hb : b.length = 3072) (hc : c.length = 3552) :
    ((l.setSlice! 0 a).setSlice! 32 b).setSlice! 3104 c = a ++ b ++ c := by
  have l1 : (l.setSlice! 0 a).length = 6656 := by rw [List.length_setSlice!, hl]
  have l2 : ((l.setSlice! 0 a).setSlice! 32 b).length = 6656 := by
    rw [List.length_setSlice!, l1]
  have l3 : (((l.setSlice! 0 a).setSlice! 32 b).setSlice! 3104 c).length = 6656 := by
    rw [List.length_setSlice!, l2]
  have lab : (a ++ b).length = 3104 := by rw [List.length_append, ha, hb]
  have labc : (a ++ b ++ c).length = 6656 := by rw [List.length_append, lab, hc]
  apply List.ext_getElem?
  intro k
  by_cases h1 : k < 32
  · rw [List.setSlice!_getElem?_prefix _ _ _ _ (by omega),
      List.setSlice!_getElem?_prefix _ _ _ _ (by omega),
      List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, by omega, by omega⟩,
      List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    rfl
  · by_cases h2 : k < 3104
    · rw [List.setSlice!_getElem?_prefix _ _ _ _ (by omega),
        List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, by omega, by omega⟩,
        List.getElem?_append_left (by omega), List.getElem?_append_right (by omega), ha]
    · by_cases h3 : k < 6656
      · rw [List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, by omega, by omega⟩,
          List.getElem?_append_right (by omega), lab]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- `sign` computes the signature bytes `signCand` of the specification, applies rule C2 and
then the self-check of the specification.

- The result is the error of rule C2 when rule C2 fails.
- The result is `SelfCheck` when rule C2 holds and `VerifyCore` rejects `signCand`.
- The result is `Ok` with the bytes `signCand` in the other case.

`hr`: the Rust hash functions compute the primitives `p`. `hv`: `layer2` is a valid slice for
`hmin`. `hM`: the message is shorter than `2^64` bytes. -/
theorem hazmat.sign.spec_cand (hr : HashRefines p) (seed : Array U8 64#usize)
    (layer2 : hazmat.Layer2) (message : Slice (Slice U8)) (opt_rand : Array U8 32#usize)
    (hmin : Nat) (hv : Layer2Valid layer2 hmin)
    (hM : (Blincs.concat (message.val.map bytesOfSlice)).size < 2 ^ 64) :
    hazmat.sign seed layer2 message opt_rand ⦃ r =>
      if signC2 p (bytesOf seed) (bytesOf opt_rand)
          (Blincs.concat (message.val.map bytesOfSlice)) (layer2Cache layer2 hmin) then
        if Blincs.verifyCore p ((bytesOf seed).extract 32 64 ++ bytesOf layer2.val[0]!)
            (signX p (bytesOf seed) (bytesOf opt_rand)
              (Blincs.concat (message.val.map bytesOfSlice)))
            (signCand p (bytesOf seed) (bytesOf opt_rand)
              (Blincs.concat (message.val.map bytesOfSlice)) (layer2Cache layer2 hmin)) = true then
          ∃ a, r = core.result.Result.Ok a ∧
            bytesOf a = signCand p (bytesOf seed) (bytesOf opt_rand)
              (Blincs.concat (message.val.map bytesOfSlice)) (layer2Cache layer2 hmin)
        else r = core.result.Result.Err hazmat.SignError.SelfCheck
      else r = core.result.Result.Err hazmat.SignError.Layer2Mismatch ⦄ := by
  unfold hazmat.sign
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, params.HT_OFFSET_eq,
    params.FORS_OFFSET_eq, hazmat.LOWER_LAYER_LEN_eq, hazmat.LOWER_HEIGHT_eq,
    digest.Selectors.impl.slot, Aeneas.Std.bind_ok]
  step with hazmat.split_seed.spec as ⟨sk_seed, public_seed, hsk, hpk⟩
  step as ⟨s, hs⟩
  step with tweak.SK_PRF.spec as ⟨t, ht⟩
  step with hash.prf.spec hr as ⟨sk_prf, hskprf⟩
  step as ⟨s1, hs1⟩
  step with tweak.KDF_SALT.spec as ⟨t1, ht1⟩
  step with hash.prf.spec hr as ⟨k_salt, hks⟩
  step with hash.msg.spec hr _ _ hM as ⟨salt, hsalt⟩
  step with digest.message_digest.spec hr _ _ _ hM as ⟨x, hx⟩
  step as ⟨selectors, hleaves, hslot⟩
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
  step as ⟨s2, back0, hs2a, hs2b, hs2c⟩
  step as ⟨s3, hs3⟩
  step as ⟨s4, hs4⟩
  step as ⟨s5, back1, hs5a, hs5b, hs5c⟩
  step with fors.sign.spec hr sk_seed public_seed selectors s5 (by rw [hs5b]) hslot30 hleaves11
    as ⟨node, s6, hs6l, hfors⟩
  step as ⟨s7, back2, hs7a, hs7b, hs7c⟩
  have hs7l : s7.length = 3552 := by
    rw [hs7b]
  have hol : (1152#usize).val ≤ s7.length := by
    rw [hs7l]
    decide
  step with core.slice.Slice.split_at_mut.spec s7 1152#usize hol
    as ⟨out_0, rest, sback, ho0l, hrl, ho0v, hrv, hsback⟩
  have hrl' : rest.length = 2400 := by rw [hrl, hs7l]
  have hol1 : (1152#usize).val ≤ rest.length := by
    rw [hrl']
    decide
  step with core.slice.Slice.split_at_mut.spec rest 1152#usize hol1
    as ⟨out_1, out_top, sback1, ho1l, hotl, ho1v, hotv, hsback1⟩
  have hotl' : out_top.length = 1248 := by rw [hotl, hrl']
  have hbk := PLift.up hsback
  have hbk1 := PLift.up hsback1
  clear hsback hsback1 ho0v hrv ho1v hotv
  step with hazmat.sign_lower_layer.spec hr sk_seed public_seed 0#u32 selectors.slot node out_0
    (by decide) hslot30 ho0l as ⟨node1, out_01, ho01l, hl0⟩
  step as ⟨i3, hi3⟩
  have hi3v : i3.val = selectors.slot.val / 256 := by
    rw [hi3, Nat.shiftRight_eq_div_pow]
  step with hazmat.sign_lower_layer.spec hr sk_seed public_seed 1#u32 i3 node1 out_1
    (by decide) (by omega) ho1l as ⟨node2, out_11, ho11l, hl1⟩
  step as ⟨i4, hi4⟩
  step as ⟨leaf, hleaf⟩
  have hleafv : leaf.val = selectors.slot.val / 256 / 256 := by
    rw [hleaf, hi4, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  step with hazmat.sign_top_layer.spec hr sk_seed public_seed layer2 hmin leaf node2 out_top hv
    (by omega) hotl' as ⟨r, out_top1, hot1l, hres⟩
  -- The values of the specification.
  have hR : bytesOf salt = Blincs.salt p ((bytesOf seed).extract 0 32)
      ((bytesOf seed).extract 32 64) (bytesOf opt_rand)
      (Blincs.concat (message.val.map bytesOfSlice)) := by
    rw [hsalt, hks, hskprf, ht, ht1, hs, hs1, bytesOfSlice_to_slice, bytesOfSlice_to_slice,
      hsk, hpk]
    rfl
  have hX : bytesOf x = signX p (bytesOf seed) (bytesOf opt_rand)
      (Blincs.concat (message.val.map bytesOfSlice)) := by
    rw [hx, hR, hpk]
    rfl
  rw [hi3v] at hl1
  have hLow : signLow p (bytesOf seed) (bytesOf opt_rand)
      (Blincs.concat (message.val.map bytesOfSlice)) =
      (bytesOfSlice s6 ++ bytesOfSlice out_01 ++ bytesOfSlice out_11,
        [bytesOf node, bytesOf node1, bytesOf node2], leaf.val) := by
    rw [signLow, ← hX, ← hleaves, ← hslot, ← hsk, ← hpk, Blincs.signLower, ← hfors]
    simp only
    rw [← hl0]
    simp only
    rw [← hl1, hleafv]
  have hVal2 : signVal2 p (bytesOf seed) (bytesOf opt_rand)
      (Blincs.concat (message.val.map bytesOfSlice)) = bytesOf node2 := by
    rw [signVal2, hLow]
    rfl
  have hLeaf2 : (signLow p (bytesOf seed) (bytesOf opt_rand)
      (Blincs.concat (message.val.map bytesOfSlice))).2.2 = leaf.val := by rw [hLow]
  have hLow1 : (signLow p (bytesOf seed) (bytesOf opt_rand)
      (Blincs.concat (message.val.map bytesOfSlice))).1 =
      bytesOfSlice s6 ++ bytesOfSlice out_01 ++ bytesOfSlice out_11 := by rw [hLow]
  rw [hsk, hpk, ← hVal2, ← hLeaf2] at hres
  -- The bytes of the signature buffer.
  obtain ⟨hv1, hv1l⟩ := hbk1.down out_11 out_top1 ho11l (by rw [hot1l, hrl'])
  obtain ⟨hv0, -⟩ := hbk.down out_01 (sback1 (out_11, out_top1)) ho01l (by rw [hv1l, hrl', hs7l])
  have hsig : (back2 (sback (out_01, sback1 (out_11, out_top1)))).val =
      salt.val ++ s6.val ++ (out_01.val ++ (out_11.val ++ out_top1.val)) := by
    rw [hs7c, hs5c, hs2c, hs4, hs3, hv0, hv1]
    have hs3v : salt.to_slice.val = salt.val := by simp [Array.to_slice]
    rw [hs3v]
    apply assemble
    · exact (Array.repeat 6656#usize 0#u8).property
    · exact salt.property
    · exact hs6l
    · simp only [List.length_append]
      rw [show out_01.val.length = 1152 from ho01l, show out_11.val.length = 1152 from ho11l,
        show out_top1.val.length = 1248 from hot1l]
  by_cases hc2 : signC2 p (bytesOf seed) (bytesOf opt_rand)
      (Blincs.concat (message.val.map bytesOfSlice)) (layer2Cache layer2 hmin)
  · rw [ite_eq_left hc2] at hres
    obtain ⟨rfl, htop⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    step with hazmat.Layer2.root.spec layer2 hv.length_pos as ⟨a8, ha8⟩
    step with hazmat.verify_core.spec hr as ⟨b, hb⟩
    have hbytes : bytesOf (back2 (sback (out_01, sback1 (out_11, out_top1)))) =
        signCand p (bytesOf seed) (bytesOf opt_rand)
          (Blincs.concat (message.val.map bytesOfSlice)) (layer2Cache layer2 hmin) := by
      rw [bytesOf_eq, hsig, bytesOfList_append, bytesOfList_append, bytesOfList_append,
        bytesOfList_append, signCand, hLow1, ← hR, ← htop]
      simp only [bytesOf_eq, bytesOfSlice_eq, ByteArray.append_assoc]
    rw [hpk, ha8, hX, hbytes] at hb
    by_cases hbt : b = true
    · rw [ite_eq_left hbt]
      simp only [WP.spec_ok]
      rw [ite_eq_left hc2, ite_eq_left (hb ▸ hbt)]
      exact ⟨_, rfl, hbytes⟩
    · rw [ite_eq_right hbt]
      simp only [WP.spec_ok]
      rw [ite_eq_left hc2, ite_eq_right (fun hc => hbt (hb ▸ hc))]
      trivial
  · rw [ite_eq_right hc2] at hres
    subst hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Aeneas.Std.bind_ok, bind_tc_ok, WP.spec_ok]
    rw [ite_eq_right hc2]
    trivial

/-! ## `sign` against `Blincs.signInternal` -/

/-- The parts of the verifying key `P ∥ root`. -/
theorem pk_parts (a b : List U8) (ha : a.length = 32) (hb : b.length = 16) :
    (bytesOfList a ++ bytesOfList b).size = 48 ∧
    (bytesOfList a ++ bytesOfList b).extract 0 32 = bytesOfList a ∧
    (bytesOfList a ++ bytesOfList b).extract 32 48 = bytesOfList b := by
  simp only [← bytesOfList_append, bytesOfList_extract, bytesOfList_size, List.length_append]
  refine ⟨by omega, ?_, ?_⟩
  · rw [List.drop_zero, show 32 - 0 = a.length by omega, List.take_left]
  · rw [show 32 = a.length by omega, List.drop_left, List.take_of_length_le (by omega)]

/-- The leaf index of layer 2 is below `2^14`. -/
theorem signLow_leaf_lt (seed optRand M : ByteArray) : (signLow p seed optRand M).2.2 < 2 ^ 14 := by
  simp only [signLow, Blincs.signLower, Blincs.parse]
  omega

/-- The last steps of `Blincs.signInternal` for the result `l2` of layer 2: the self-check and
the release of the signature. -/
def signFinish (p : Blincs.Prims) (seed PK optRand M : ByteArray) (l2 : Option ByteArray) :
    Option ByteArray :=
  l2.bind fun l2 =>
    (guard (Blincs.verifyCore p PK (signX p seed optRand M)
      (Blincs.salt p (seed.extract 0 32) (seed.extract 32 64) optRand M ++
        (signLow p seed optRand M).1 ++ l2) = true) : Option Unit).bind fun _ =>
    some (Blincs.salt p (seed.extract 0 32) (seed.extract 32 64) optRand M ++
      (signLow p seed optRand M).1 ++ l2)

/-- `Option.bind_some` as a rewrite rule that is not a `rfl` lemma. -/
theorem opt_bind_some {α β : Type} (a : α) (f : α → Option β) : (some a).bind f = f a := by
  cases h : f a <;> simp [h]

/-- `Blincs.signInternal` with no cache, after the checks of Algorithm 3 step 2. -/
theorem signInternal_none (seed PK optRand M : ByteArray)
    (h1 : seed.size = 64) (h2 : optRand.size = 32) (h3 : PK.size = 48) (h4 : M.size < 2 ^ 64)
    (hP : PK.extract 0 32 = seed.extract 32 64) :
    Blincs.signInternal p seed PK optRand M none =
      signFinish p seed PK optRand M (Blincs.signLayer2 p (seed.extract 0 32)
        (seed.extract 32 64) (PK.extract 32 48) (signVal2 p seed optRand M)
        (signLow p seed optRand M).2.2 none) := by
  simp only [signFinish, signVal2, signLow, signX]
  unfold Blincs.signInternal
  -- `opt_bind_some` is used here: with the `rfl` lemma `Option.bind_some`, the kernel check of
  -- this proof fails with a deep recursion.
  simp only [h1, h2, h3, h4, hP, and_self, guard_true, Option.pure_def, Option.bind_eq_bind,
    opt_bind_some]
  rfl

/-- `Blincs.signInternal` with a cache, after the checks of Algorithm 3 step 2 and rule C1. -/
theorem signInternal_cache (seed PK optRand M b : ByteArray) (c : Blincs.Cache)
    (h1 : seed.size = 64) (h2 : optRand.size = 32) (h3 : PK.size = 48) (h4 : M.size < 2 ^ 64)
    (hP : PK.extract 0 32 = seed.extract 32 64) (hc : Blincs.Cache.ofBytes b = some c)
    (hC1 : c.node 14 0 = PK.extract 32 48) :
    Blincs.signInternal p seed PK optRand M (some b) =
      signFinish p seed PK optRand M (Blincs.signLayer2 p (seed.extract 0 32)
        (seed.extract 32 64) (PK.extract 32 48) (signVal2 p seed optRand M)
        (signLow p seed optRand M).2.2 (some c)) := by
  simp only [Blincs.signInternal, signFinish, signVal2, signLow, signX, h1, h2, h3, h4, hP, hc,
    hC1, and_self, guard_true, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rfl

/-- With a cache of one node, `Blincs.signInternal` gives the same result as with no cache.
The hypotheses are the checks of Algorithm 3 step 2 and rule C1. -/
theorem signInternal_none_eq (seed PK optRand M b : ByteArray) (c : Blincs.Cache)
    (h1 : seed.size = 64) (h2 : optRand.size = 32) (h3 : PK.size = 48) (h4 : M.size < 2 ^ 64)
    (hP : PK.extract 0 32 = seed.extract 32 64) (hc : Blincs.Cache.ofBytes b = some c)
    (hC1 : c.node 14 0 = PK.extract 32 48) (hc14 : c.hmin = 14) :
    Blincs.signInternal p seed PK optRand M none =
      Blincs.signInternal p seed PK optRand M (some b) := by
  rw [signInternal_none seed PK optRand M h1 h2 h3 h4 hP,
    signInternal_cache seed PK optRand M b c h1 h2 h3 h4 hP hc hC1,
    (signLayer2_one_node (p := p) (seed.extract 0 32) (seed.extract 32 64)
      (PK.extract 32 48) (signVal2 p seed optRand M) (signLow p seed optRand M).2.2 c
      (signLow_leaf_lt (p := p) seed optRand M) hc14 hC1)]

/-- The facts about the verifying key and the cache that `Blincs.signInternal` checks. -/
theorem sign_checks (seed : Array U8 64#usize) (layer2 : hazmat.Layer2) (hmin : Nat)
    (hv : Layer2Valid layer2 hmin) :
    ((bytesOf seed).extract 32 64 ++ bytesOf layer2.val[0]!).size = 48 ∧
    ((bytesOf seed).extract 32 64 ++ bytesOf layer2.val[0]!).extract 0 32 =
      (bytesOf seed).extract 32 64 ∧
    ((bytesOf seed).extract 32 64 ++ bytesOf layer2.val[0]!).extract 32 48 =
      bytesOf layer2.val[0]! ∧
    (layer2Cache layer2 hmin).node 14 0 = bytesOf layer2.val[0]! := by
  have hs : seed.val.length = 64 := by simp
  have hr : (layer2.val[0]!).val.length = 16 := by simp
  have he : (bytesOf seed).extract 32 64 = bytesOfList ((seed.val.drop 32).take 32) := by
    rw [bytesOf_eq, bytesOfList_extract]
  obtain ⟨p1, p2, p3⟩ := pk_parts ((seed.val.drop 32).take 32) (layer2.val[0]!).val
    (by simp [hs]) hr
  rw [he, bytesOf_eq]
  refine ⟨p1, p2, p3, ?_⟩
  rw [layer2Cache_node layer2 hmin 14 0 hv hv.1 (Nat.le_refl _) (by simp), bytesOf_eq]
  rfl

/-- A result that agrees with a value of the specification in each case is `Ok a` exactly for
`some (bytesOf a)`, and an error exactly for `none`. -/
theorem result_iff_spec {n : Usize} {E : Type} (r : core.result.Result (Array U8 n) E)
    (spec : Option ByteArray)
    (h : match r with
      | core.result.Result.Ok a => spec = some (bytesOf a)
      | core.result.Result.Err _ => spec = none) :
    (∀ a, r = core.result.Result.Ok a ↔ spec = some (bytesOf a)) ∧
    ((∃ e, r = core.result.Result.Err e) ↔ spec = none) := by
  cases r with
  | Ok a0 =>
    simp only at h
    subst h
    constructor
    · intro a
      constructor
      · intro he
        cases he
        rfl
      · intro he
        have hb : bytesOf a0 = bytesOf a := Option.some.inj he
        rw [bytesOf_eq, bytesOf_eq] at hb
        rw [Aeneas.Std.Array.ext a0 a (bytesOfList_inj hb)]
    · constructor
      · rintro ⟨e, he⟩
        cases he
      · intro he
        cases he
  | Err e0 =>
    simp only at h
    subst h
    constructor
    · intro a
      constructor
      · intro he
        cases he
      · intro he
        cases he
    · exact Iff.intro (fun _ => rfl) (fun _ => Exists.intro e0 rfl)

/-- `hazmat::sign` is `Sign_internal` of the specification, for the verifying key
`PK = P ∥ layer2.root` and the cache bytes of `layer2`, for each `hmin` in `0 ..= 14`.

- `sign` returns `Ok a` exactly when the specification gives `some a`.
- `sign` returns an error exactly when the specification gives `none`.

`hazmat.sign.spec_cand` gives the error value.

- `hr`: the Rust hash functions compute the primitives `p`.
- `hv`: `layer2` is a valid slice for `hmin`. `Layer2::new` checks this.
- `hM`: the message is shorter than `2^64` bytes. The specification checks this length. -/
theorem hazmat.sign.spec (hr : HashRefines p) (seed : Array U8 64#usize)
    (layer2 : hazmat.Layer2) (message : Slice (Slice U8)) (opt_rand : Array U8 32#usize)
    (hmin : Nat) (hv : Layer2Valid layer2 hmin)
    (hM : (Blincs.concat (message.val.map bytesOfSlice)).size < 2 ^ 64) :
    hazmat.sign seed layer2 message opt_rand ⦃ r =>
      (∀ a, r = core.result.Result.Ok a ↔
        Blincs.signInternal p (bytesOf seed)
          ((bytesOf seed).extract 32 64 ++ bytesOf layer2.val[0]!) (bytesOf opt_rand)
          (Blincs.concat (message.val.map bytesOfSlice)) (some (nodesBytes layer2.val)) =
            some (bytesOf a)) ∧
      ((∃ e, r = core.result.Result.Err e) ↔
        Blincs.signInternal p (bytesOf seed)
          ((bytesOf seed).extract 32 64 ++ bytesOf layer2.val[0]!) (bytesOf opt_rand)
          (Blincs.concat (message.val.map bytesOfSlice)) (some (nodesBytes layer2.val)) =
            none) ⦄ := by
  obtain ⟨k1, k2, k3, k4⟩ := sign_checks seed layer2 hmin hv
  have hspec := signInternal_some (p := p) (bytesOf seed)
    ((bytesOf seed).extract 32 64 ++ bytesOf layer2.val[0]!) (bytesOf opt_rand)
    (Blincs.concat (message.val.map bytesOfSlice)) (nodesBytes layer2.val)
    (layer2Cache layer2 hmin) (by simp [bytesOf_eq]) (by simp [bytesOf_eq]) k1 hM k2
    (cache_ofBytes layer2 hmin hv) (by rw [k4, k3])
  apply WP.spec_mono (hazmat.sign.spec_cand hr seed layer2 message opt_rand hmin hv hM)
  intro r hr'
  apply result_iff_spec
  rw [hspec]
  by_cases hc2 : signC2 p (bytesOf seed) (bytesOf opt_rand)
      (Blincs.concat (message.val.map bytesOfSlice)) (layer2Cache layer2 hmin)
  · rw [ite_eq_left hc2] at hr'
    by_cases hvf : signSelf p (bytesOf seed)
        ((bytesOf seed).extract 32 64 ++ bytesOf layer2.val[0]!) (bytesOf opt_rand)
        (Blincs.concat (message.val.map bytesOfSlice)) (layer2Cache layer2 hmin)
    · rw [ite_eq_left hvf] at hr'
      obtain ⟨a, rfl, ha⟩ := hr'
      show _ = some (bytesOf a)
      rw [ite_eq_left ⟨hc2, hvf⟩, ha]
    · rw [ite_eq_right hvf] at hr'
      subst hr'
      exact ite_eq_right (fun h => hvf h.2)
  · rw [ite_eq_right hc2] at hr'
    subst hr'
    exact ite_eq_right (fun h => hc2 h.1)

/-- `hazmat::sign` for a key with no cache: `layer2` is a slice of one node, the root. The
specification gives the same result for no cache and for the cache of one node. Thus `sign`
returns `Ok a` exactly when the specification with no cache gives `some a`, and an error exactly
when it gives `none`.

- `hr`: the Rust hash functions compute the primitives `p`.
- `hv`: `layer2` has one node.
- `hM`: the message is shorter than `2^64` bytes. The specification checks this length. -/
theorem hazmat.sign.spec_one_node (hr : HashRefines p) (seed : Array U8 64#usize)
    (layer2 : hazmat.Layer2) (message : Slice (Slice U8)) (opt_rand : Array U8 32#usize)
    (hv : Layer2Valid layer2 14)
    (hM : (Blincs.concat (message.val.map bytesOfSlice)).size < 2 ^ 64) :
    hazmat.sign seed layer2 message opt_rand ⦃ r =>
      (∀ a, r = core.result.Result.Ok a ↔
        Blincs.signInternal p (bytesOf seed)
          ((bytesOf seed).extract 32 64 ++ bytesOf layer2.val[0]!) (bytesOf opt_rand)
          (Blincs.concat (message.val.map bytesOfSlice)) none = some (bytesOf a)) ∧
      ((∃ e, r = core.result.Result.Err e) ↔
        Blincs.signInternal p (bytesOf seed)
          ((bytesOf seed).extract 32 64 ++ bytesOf layer2.val[0]!) (bytesOf opt_rand)
          (Blincs.concat (message.val.map bytesOfSlice)) none = none) ⦄ := by
  obtain ⟨k1, k2, k3, k4⟩ := sign_checks seed layer2 14 hv
  have hnone := signInternal_none_eq (p := p) (bytesOf seed)
    ((bytesOf seed).extract 32 64 ++ bytesOf layer2.val[0]!) (bytesOf opt_rand)
    (Blincs.concat (message.val.map bytesOfSlice)) (nodesBytes layer2.val)
    (layer2Cache layer2 14) (by simp [bytesOf_eq]) (by simp [bytesOf_eq]) k1 hM k2
    (cache_ofBytes layer2 14 hv) (by rw [k4, k3]) rfl
  rw [hnone]
  exact hazmat.sign.spec hr seed layer2 message opt_rand 14 hv hM

end blincs_ref
