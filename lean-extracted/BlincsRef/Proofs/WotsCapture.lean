import BlincsRef.Proofs.WotsSign

/-! # `wots::public_key_capture` and `wots::public_key`

The Rust functions are in `src/wots.rs`. The specification functions are `Blincs.wotsPk` and
`Blincs.wotsSignCapture` in `lean/Blincs/Wots.lean`. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

variable {p : Blincs.Prims}

theorem wotsChain_step_last (P : ByteArray) (l tree leaf c : Nat) (x : ByteArray) (k : Nat) :
    Blincs.wotsChain p P l tree leaf c x 0 (k + 1) =
      p.xof16 P (Blincs.wotsChain p P l tree leaf c x 0 k) (Blincs.tWch l tree leaf c k) := by
  rw [wotsChain_add, wotsChain_succ, Nat.zero_add]
  rfl

/-- The number of rounds that the inclusive range `0..=4` did. -/
def capProgress (it : core.ops.range.RangeInclusive U8) : Nat :=
  if it.exhausted then 5 else it.start.val

/-- The chain loop of `public_key_capture` with `digits = None`: the loop does the four steps of
the chain `c`. The signature buffer keeps its value. -/
theorem wots.public_key_capture_loop0_loop0_loop0.spec_none (hr : HashRefines p)
    (public_seed : Array U8 32#usize) (address : tweak.HtAddress) (signature : Slice U8)
    (c : Usize) (node : Array U8 16#usize)
    (h1 : address.layer.val < 3) (h2 : address.tree.val < 2 ^ 22) (h3 : address.leaf.val < 2 ^ 14)
    (hc : c.val < 64) :
    wots.public_key_capture_loop0_loop0_loop0 { start := 0#u8, «end» := 4#u8, exhausted := false }
      public_seed address none signature c node ⦃ r =>
        r.1 = none ∧ r.2.1 = signature ∧
        bytesOf r.2.2 = Blincs.wotsChain p (bytesOf public_seed) address.layer.val
          address.tree.val address.leaf.val c.val (bytesOf node) 0 4 ⦄ := by
  unfold wots.public_key_capture_loop0_loop0_loop0
  apply loop.spec_decr_nat
    (fun (q : core.ops.range.RangeInclusive U8 × Option wots.Digits × Slice U8 ×
      Array U8 16#usize) => 5 - capProgress q.1)
    (fun q => q.1.end = 4#u8 ∧ (q.1.exhausted = false → q.1.start.val ≤ 4) ∧ q.2.1 = none ∧
      q.2.2.1 = signature ∧
      bytesOf q.2.2.2 = Blincs.wotsChain p (bytesOf public_seed) address.layer.val
        address.tree.val address.leaf.val c.val (bytesOf node) 0 (min (capProgress q.1) 4))
  · rintro ⟨⟨st, en, ex⟩, dg, sg, nd⟩ ⟨q1, q2, q3, q4, q5⟩
    simp only [capProgress] at q1 q2 q3 q4 q5 ⊢
    subst q1 q3 q4
    unfold wots.public_key_capture_loop0_loop0_loop0.body
    simp only [wotsSteps]
    cases ex
    · have hst := q2 rfl
      simp only [Bool.false_eq_true, ↓reduceIte] at q5
      step as ⟨o, it1, ho⟩
      have hne : ¬ 4 < st.val := by omega
      simp only [Bool.false_eq_true, false_or, hne, ↓reduceIte] at ho
      by_cases hlt : st.val < 4
      · simp only [hlt, ↓reduceIte] at ho
        obtain ⟨rfl, ho2, ho3, ho4⟩ := ho
        have hlt' : st < 4#u8 := by scalar_tac
        simp only [hlt', ↓reduceIte]
        step with wots.chain_step.spec hr as ⟨node1, hn1⟩
        simp only [ho4, Bool.false_eq_true, ↓reduceIte, ho2, ho3]
        refine ⟨trivial, fun _ => by omega, ?_, by omega⟩
        rw [hn1, q5, show min st.val 4 = st.val by omega,
          show min (st.val + 1) 4 = st.val + 1 by omega, wotsChain_step_last]
      · simp only [hlt, ↓reduceIte] at ho
        obtain ⟨rfl, ho2, ho3, ho4⟩ := ho
        have hlt' : ¬ st < 4#u8 := by scalar_tac
        simp only [hlt', ↓reduceIte, WP.spec_ok, ho4, ho3]
        have hst4 : st.val = 4 := by omega
        refine ⟨trivial, fun h => by simp at h, trivial, trivial, ?_, by simp; omega⟩
        rw [q5, hst4]
        rfl
    · step*
  · simp [capProgress, Blincs.wotsChain]

/-- The chain loop of `public_key_capture` with digits: the loop does the four steps of the
chain `c` and writes the node `z_{c, 4 - v[c]}` to the signature buffer. `S c` is this node. -/
theorem wots.public_key_capture_loop0_loop0_loop0.spec_some (hr : HashRefines p)
    (public_seed : Array U8 32#usize) (address : tweak.HtAddress) (digits : Array U8 64#usize)
    (signature : Slice U8) (c : Usize) (node : Array U8 16#usize) (S : Nat → ByteArray)
    (h1 : address.layer.val < 3) (h2 : address.tree.val < 2 ^ 22) (h3 : address.leaf.val < 2 ^ 14)
    (hc : c.val < 64) (hrange : ∀ u ∈ digits.val, u.val ≤ 4)
    (hS : S c.val = Blincs.wotsChain p (bytesOf public_seed) address.layer.val address.tree.val
      address.leaf.val c.val (bytesOf node) 0 (4 - (digits.val[c.val]!).val))
    (hsig : SigPrefix signature S c.val) :
    wots.public_key_capture_loop0_loop0_loop0 { start := 0#u8, «end» := 4#u8, exhausted := false }
      public_seed address (some digits) signature c node ⦃ r =>
        r.1 = some digits ∧ SigPrefix r.2.1 S (c.val + 1) ∧
        bytesOf r.2.2 = Blincs.wotsChain p (bytesOf public_seed) address.layer.val
          address.tree.val address.leaf.val c.val (bytesOf node) 0 4 ⦄ := by
  unfold wots.public_key_capture_loop0_loop0_loop0
  have hd4 : (digits.val[c.val]!).val ≤ 4 := by
    rw [getElem!_pos digits.val _ (by simpa using hc)]
    exact hrange _ (List.getElem_mem _)
  apply loop.spec_decr_nat
    (fun (q : core.ops.range.RangeInclusive U8 × Option wots.Digits × Slice U8 ×
      Array U8 16#usize) => 5 - capProgress q.1)
    (fun q => q.1.end = 4#u8 ∧ (q.1.exhausted = false → q.1.start.val ≤ 4) ∧
      q.2.1 = some digits ∧
      SigPrefix q.2.2.1 S
        (if 4 - (digits.val[c.val]!).val < capProgress q.1 then c.val + 1 else c.val) ∧
      bytesOf q.2.2.2 = Blincs.wotsChain p (bytesOf public_seed) address.layer.val
        address.tree.val address.leaf.val c.val (bytesOf node) 0 (min (capProgress q.1) 4))
  · rintro ⟨⟨st, en, ex⟩, dg, sg, nd⟩ ⟨q1, q2, q3, q4, q5⟩
    simp only [capProgress] at q1 q2 q3 q4 q5 ⊢
    subst q1 q3
    unfold wots.public_key_capture_loop0_loop0_loop0.body
    simp only [wotsSteps, wotsN]
    cases ex
    · have hst := q2 rfl
      simp only [Bool.false_eq_true, ↓reduceIte] at q4 q5
      step as ⟨o, it1, ho⟩
      have hne : ¬ 4 < st.val := by omega
      simp only [Bool.false_eq_true, false_or, hne, ↓reduceIte] at ho
      have ho1 : o = some st := by split at ho <;> exact ho.1
      subst ho1
      simp only
      step as ⟨i, hi⟩
      have hiv : i.val = (digits.val[c.val]!).val := by
        rw [hi, getElem!_pos digits.val _ (by simpa using hc)]
      step as ⟨i1, hi1⟩
      apply WP.spec_bind (Pₘ := fun sg1 =>
        SigPrefix sg1 S (if 4 - (digits.val[c.val]!).val < st.val + 1 then c.val + 1 else c.val))
      · split
        · rename_i heq
          have heq' : st.val = 4 - (digits.val[c.val]!).val := by rw [heq, hi1, hiv]
          have hnlt : ¬ 4 - (digits.val[c.val]!).val < st.val := by omega
          simp only [hnlt, ↓reduceIte] at q4
          have hsgl : sg.length = 1024 := q4.1
          step*
          · have hs2 : s2.length = 16 := by rw [s2_post]; simp
            scalar_tac
          · have hs3 : s3.val = nd.val := by rw [s3_post, s2_post]; simp
            have hlt1 : 4 - (digits.val[c.val]!).val < st.val + 1 := by omega
            simp only [hlt1, ↓reduceIte]
            rw [s1_post2, i2_post]
            exact q4.write hc s3 (by rw [hs3]; simp)
              (by rw [hs3, ← bytesOf_eq_wotsBytes, q5, hS, show min st.val 4 = st.val by omega,
                heq'])
        · rename_i hneq
          have hneq' : st.val ≠ 4 - (digits.val[c.val]!).val := by
            intro h
            apply hneq
            scalar_tac
          simp only [WP.spec_ok]
          have e : (4 - (digits.val[c.val]!).val < st.val + 1) ↔
              (4 - (digits.val[c.val]!).val < st.val) := by omega
          simp only [e]
          exact q4
      · intro sg1 hsg1
        by_cases hlt : st.val < 4
        · simp only [hlt, ↓reduceIte] at ho
          obtain ⟨-, ho2, ho3, ho4⟩ := ho
          have hlt' : st < 4#u8 := by scalar_tac
          simp only [hlt', ↓reduceIte]
          step with wots.chain_step.spec hr as ⟨node1, hn1⟩
          simp only [ho4, Bool.false_eq_true, ↓reduceIte, ho2, ho3]
          refine ⟨trivial, fun _ => by omega, hsg1, ?_, by omega⟩
          rw [hn1, q5, show min st.val 4 = st.val by omega,
            show min (st.val + 1) 4 = st.val + 1 by omega, wotsChain_step_last]
        · simp only [hlt, ↓reduceIte] at ho
          obtain ⟨-, ho2, ho3, ho4⟩ := ho
          have hlt' : ¬ st < 4#u8 := by scalar_tac
          have hst4 : st.val = 4 := by omega
          simp only [hlt', ↓reduceIte, WP.spec_ok, ho4, ho3]
          rw [hst4] at hsg1
          refine ⟨trivial, fun h => by simp at h, trivial, hsg1, ?_, by simp; omega⟩
          rw [q5, hst4]
          rfl
    · simp only [↓reduceIte] at q4 q5
      have h5 : 4 - (digits.val[c.val]!).val < 5 := by omega
      simp only [h5, ↓reduceIte] at q4
      step*
  · simp [capProgress, Blincs.wotsChain]
    exact hsig

/-! ## The loops over the chains -/

/-- The state of the signature buffer after `n` chains. With `digits = None`, the buffer keeps
its value. With digits, the first `n` nodes are the signature nodes. -/
def CapSig (p : Blincs.Prims) (sk_seed public_seed : Array U8 32#usize)
    (address : tweak.HtAddress) (od : Option wots.Digits) (signature sg : Slice U8) (n : Nat) :
    Prop :=
  match od with
  | none => sg = signature
  | some digits => SigPrefix sg (sigNode p sk_seed public_seed address digits) n

/-- The chain loop of `public_key_capture`, for both values of `digits`. -/
theorem wots.public_key_capture_loop0_loop0_loop0.spec (hr : HashRefines p)
    (sk_seed public_seed : Array U8 32#usize) (address : tweak.HtAddress)
    (od : Option wots.Digits) (signature sg : Slice U8) (c : Usize) (node : Array U8 16#usize)
    (h1 : address.layer.val < 3) (h2 : address.tree.val < 2 ^ 22) (h3 : address.leaf.val < 2 ^ 14)
    (hc : c.val < 64) (hrange : ∀ digits, od = some digits → ∀ u ∈ digits.val, u.val ≤ 4)
    (hnode : bytesOf node = chainStart p sk_seed address c.val)
    (hsig : CapSig p sk_seed public_seed address od signature sg c.val) :
    wots.public_key_capture_loop0_loop0_loop0 { start := 0#u8, «end» := 4#u8, exhausted := false }
      public_seed address od sg c node ⦃ r =>
        r.1 = od ∧ CapSig p sk_seed public_seed address od signature r.2.1 (c.val + 1) ∧
        bytesOf r.2.2 = chainNode p sk_seed public_seed address c.val 4 ⦄ := by
  cases od with
  | none =>
    simp only [CapSig] at hsig ⊢
    subst hsig
    apply WP.spec_mono (wots.public_key_capture_loop0_loop0_loop0.spec_none hr public_seed address
      sg c node h1 h2 h3 hc)
    rintro r ⟨r1, r2, r3⟩
    exact ⟨r1, r2, by rw [r3, hnode]; rfl⟩
  | some digits =>
    simp only [CapSig] at hsig ⊢
    apply WP.spec_mono (wots.public_key_capture_loop0_loop0_loop0.spec_some hr public_seed address
      digits sg c node _ h1 h2 h3 hc (hrange digits rfl) (by rw [sigNode, chainNode, hnode]) hsig)
    rintro r ⟨r1, r2, r3⟩
    exact ⟨r1, r2, by rw [r3, hnode]; rfl⟩

theorem wots.public_key_capture_loop0_loop0.spec (hr : HashRefines p)
    (sk_seed public_seed : Array U8 32#usize) (address : tweak.HtAddress)
    (od : Option wots.Digits) (signature sg : Slice U8)
    (ends : Array (Array U8 16#usize) 64#usize) (pair : Usize) (secrets : Array U8 32#usize)
    (h1 : address.layer.val < 3) (h2 : address.tree.val < 2 ^ 22) (h3 : address.leaf.val < 2 ^ 14)
    (hpair : pair.val < 32) (hrange : ∀ digits, od = some digits → ∀ u ∈ digits.val, u.val ≤ 4)
    (hsec : bytesOf secrets = p.xof32 (bytesOf sk_seed) ByteArray.empty
      (Blincs.tWprf address.layer.val address.tree.val address.leaf.val pair.val))
    (hsig : CapSig p sk_seed public_seed address od signature sg (2 * pair.val))
    (hends : ∀ j < 2 * pair.val,
      bytesOf (ends.val[j]!) = chainNode p sk_seed public_seed address j 4) :
    wots.public_key_capture_loop0_loop0 { start := 0#usize, «end» := 2#usize } public_seed address
      od sg ends pair secrets ⦃ r =>
        r.1 = od ∧ CapSig p sk_seed public_seed address od signature r.2.1 (2 * pair.val + 2) ∧
        ∀ j < 2 * pair.val + 2,
          bytesOf (r.2.2.val[j]!) = chainNode p sk_seed public_seed address j 4 ⦄ := by
  unfold wots.public_key_capture_loop0_loop0
  apply loop.spec_decr_nat
    (fun (q : core.ops.range.Range Usize × Option wots.Digits × Slice U8 ×
      Array (Array U8 16#usize) 64#usize) => 2 - q.1.start.val)
    (fun q => q.1.end = 2#usize ∧ q.1.start.val ≤ 2 ∧ q.2.1 = od ∧
      CapSig p sk_seed public_seed address od signature q.2.2.1 (2 * pair.val + q.1.start.val) ∧
      ∀ j < 2 * pair.val + q.1.start.val,
        bytesOf (q.2.2.2.val[j]!) = chainNode p sk_seed public_seed address j 4)
  · rintro ⟨it, dg, sg1, en⟩ ⟨q1, q2, q3, q4, q5⟩
    simp only at q1 q2 q3 q4 q5 ⊢
    subst q3
    unfold wots.public_key_capture_loop0_loop0.body
    step as ⟨o, it1, ho, hend⟩
    split at ho
    · rename_i hlt
      obtain ⟨rfl, hst⟩ := ho
      have hlt2 : it.start.val < 2 := by rw [q1] at hlt; exact hlt
      simp only [wotsSteps, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_ok,
        core.ops.range.RangeInclusive.new]
      step as ⟨i, hi⟩
      step as ⟨c, hc⟩
      step as ⟨node, hnode⟩
      have hc64 : c.val < 64 := by omega
      have hcs : c.val = 2 * pair.val + it.start.val := by omega
      have hstart : bytesOf node = chainStart p sk_seed address c.val := by
        rw [hnode, hsec, chainStart, show c.val / 2 = pair.val by omega,
          show c.val % 2 = it.start.val by omega]
      step with wots.public_key_capture_loop0_loop0_loop0.spec hr sk_seed public_seed address dg
        signature sg1 c node h1 h2 h3 hc64 hrange hstart (by rw [hcs]; exact q4)
        as ⟨dg1, sg2, node1, hr1, hr2, hr3⟩
      step as ⟨a1, ha1⟩
      rw [hst, ← Nat.add_assoc, ← hcs]
      refine ⟨by rw [hend, q1], by omega, hr1, hr2, ?_, by omega⟩
      intro j hj
      rw [ha1, Array.set_val_eq]
      by_cases hjc : c.val = j
      · subst hjc
        rw [getElem!_set_self _ _ _ (by simpa using hc64), hr3]
      · rw [getElem!_set_ne _ _ _ _ hjc]
        exact q5 j (by omega)
    · rename_i hge
      obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      have : it.start.val = 2 := by rw [q1] at hge; scalar_tac
      rw [this] at q4 q5
      exact ⟨trivial, q4, q5⟩
  · exact ⟨rfl, by scalar_tac, rfl, hsig, hends⟩

theorem wots.public_key_capture_loop0.spec (hr : HashRefines p)
    (sk_seed public_seed : Array U8 32#usize) (address : tweak.HtAddress)
    (od : Option wots.Digits) (signature : Slice U8)
    (ends : Array (Array U8 16#usize) 64#usize)
    (h1 : address.layer.val < 3) (h2 : address.tree.val < 2 ^ 22) (h3 : address.leaf.val < 2 ^ 14)
    (hrange : ∀ digits, od = some digits → ∀ u ∈ digits.val, u.val ≤ 4)
    (hsig : CapSig p sk_seed public_seed address od signature signature 0) :
    wots.public_key_capture_loop0 { start := 0#usize, «end» := 32#usize } sk_seed public_seed
      address od signature ends ⦃ r =>
        CapSig p sk_seed public_seed address od signature r.1 64 ∧
        ∀ j < 64, bytesOf (r.2.val[j]!) = chainNode p sk_seed public_seed address j 4 ⦄ := by
  unfold wots.public_key_capture_loop0
  apply loop.spec_decr_nat
    (fun (q : core.ops.range.Range Usize × Option wots.Digits × Slice U8 ×
      Array (Array U8 16#usize) 64#usize) => 32 - q.1.start.val)
    (fun q => q.1.end = 32#usize ∧ q.1.start.val ≤ 32 ∧ q.2.1 = od ∧
      CapSig p sk_seed public_seed address od signature q.2.2.1 (2 * q.1.start.val) ∧
      ∀ j < 2 * q.1.start.val,
        bytesOf (q.2.2.2.val[j]!) = chainNode p sk_seed public_seed address j 4)
  · rintro ⟨it, dg, sg, en⟩ ⟨q1, q2, q3, q4, q5⟩
    simp only at q1 q2 q3 q4 q5 ⊢
    subst q3
    unfold wots.public_key_capture_loop0.body
    step as ⟨o, it1, ho, hend⟩
    split at ho
    · rename_i hlt
      obtain ⟨rfl, hst⟩ := ho
      have hlt32 : it.start.val < 32 := by rw [q1] at hlt; exact hlt
      have hi : (UScalar.cast .U32 it.start).val = it.start.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by scalar_tac)
      simp only [lift, bind_ok]
      step as ⟨t, ht⟩
      step with wots_prf_spec hr as ⟨secrets, hsecrets⟩
      rw [bytesOfSlice_empty, ht, hi] at hsecrets
      step with wots.public_key_capture_loop0_loop0.spec hr sk_seed public_seed address dg
        signature sg en it.start secrets h1 h2 h3 hlt32 hrange hsecrets q4 q5
        as ⟨dg1, sg1, en1, hr1, hr2, hr3⟩
      rw [hst, show 2 * (it.start.val + 1) = 2 * it.start.val + 2 by omega]
      exact ⟨by rw [hend, q1], by omega, hr1, hr2, hr3, by omega⟩
    · rename_i hge
      obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      have : it.start.val = 32 := by rw [q1] at hge; scalar_tac
      rw [this] at q4 q5
      exact ⟨q4, q5⟩
  · exact ⟨rfl, by scalar_tac, rfl, hsig, fun j hj => by simp at hj⟩

/-! ## `public_key_capture` and `public_key` -/

theorem ends_eq (ends : Array (Array U8 16#usize) 64#usize) (E : Nat → ByteArray)
    (h : ∀ j < 64, bytesOf (ends.val[j]!) = E j) :
    (ends.val.map bytesOf).toArray = ((List.range 64).map E).toArray := by
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    have hj : j < 64 := by simpa using h2
    have hej := h j hj
    rw [getElem!_pos ends.val j (by simpa using hj)] at hej
    simp [hej]

/-- The public key of the specification is the fold of the chain ends `z_{c,4}`. -/
theorem wotsPk_eq (sk_seed public_seed : Array U8 32#usize) (address : tweak.HtAddress) :
    Blincs.wotsPk p (bytesOf sk_seed) (bytesOf public_seed) address.layer.val address.tree.val
        address.leaf.val =
      Blincs.quadFold64 p (bytesOf public_seed)
        ((List.range 64).map fun c => chainNode p sk_seed public_seed address c 4).toArray
        address.layer.val address.tree.val address.leaf.val := by
  simp only [Blincs.wotsPk]
  have harr : ((Blincs.wotsStarts p (bytesOf sk_seed) address.layer.val address.tree.val
      address.leaf.val).mapIdx fun c z =>
        Blincs.wotsChain p (bytesOf public_seed) address.layer.val address.tree.val
          address.leaf.val c z 0 4) =
      ((List.range 64).map fun c => chainNode p sk_seed public_seed address c 4).toArray := by
    apply Array.toList_inj.mp
    rw [Array.toList_mapIdx, wotsStarts_toList, mapIdx_map_range]
    rfl
  rw [harr]

/-- `WOTS_SignCapture` of the specification gives the fold of the chain ends and the nodes
`sigNode`. -/
theorem wotsSignCapture_eq (sk_seed public_seed : Array U8 32#usize) (address : tweak.HtAddress)
    (digits : Array U8 64#usize) (d : ByteArray)
    (hd : digits.val.map (·.val) = (Blincs.wotsMtUnrank d).toList)
    (hrange : ∀ u ∈ digits.val, u.val ≤ 4) :
    Blincs.wotsSignCapture p (bytesOf sk_seed) (bytesOf public_seed) d address.layer.val
        address.tree.val address.leaf.val =
      (Blincs.quadFold64 p (bytesOf public_seed)
        ((List.range 64).map fun c => chainNode p sk_seed public_seed address c 4).toArray
        address.layer.val address.tree.val address.leaf.val,
       Blincs.concat ((List.range 64).map (sigNode p sk_seed public_seed address digits))) := by
  simp only [Blincs.wotsSignCapture]
  generalize Blincs.wotsMtUnrank d = v at hd
  have hsig : ((Blincs.wotsStarts p (bytesOf sk_seed) address.layer.val address.tree.val
      address.leaf.val).mapIdx fun c z =>
        Blincs.wotsChain p (bytesOf public_seed) address.layer.val address.tree.val
          address.leaf.val c z 0 (4 - v[c]!)) =
      ((List.range 64).map (sigNode p sk_seed public_seed address digits)).toArray := by
    apply Array.toList_inj.mp
    rw [Array.toList_mapIdx, wotsStarts_toList, mapIdx_map_range]
    apply List.map_congr_left
    intro c hc
    rw [digit_eq digits v hd c (by simpa using hc)]
    rfl
  rw [hsig]
  have hends : (((List.range 64).map (sigNode p sk_seed public_seed address digits)).toArray.mapIdx
      fun c s => Blincs.wotsChain p (bytesOf public_seed) address.layer.val address.tree.val
        address.leaf.val c s (4 - v[c]!) v[c]!) =
      ((List.range 64).map fun c => chainNode p sk_seed public_seed address c 4).toArray := by
    apply Array.toList_inj.mp
    rw [Array.toList_mapIdx]
    dsimp only
    rw [mapIdx_map_range]
    apply List.map_congr_left
    intro c hc
    have hc64 : c < 64 := by simpa using hc
    have hdc : (digits.val[c]!).val ≤ 4 := by
      rw [getElem!_pos digits.val c (by simpa using hc64)]
      exact hrange _ (List.getElem_mem _)
    rw [digit_eq digits v hd c hc64]
    simp only [sigNode, chainNode]
    conv_rhs => rw [show (4 : Nat) = (4 - (digits.val[c]!).val) + (digits.val[c]!).val by omega]
    rw [wotsChain_add, Nat.zero_add]
  rw [hends]

/-- `public_key_capture` for both values of `digits`: the result is the fold of the chain ends,
and the signature buffer is in the state `CapSig`. -/
theorem wots.public_key_capture.spec_gen (hr : HashRefines p) (hfold : FoldRefines p)
    (sk_seed public_seed : Array U8 32#usize) (address : tweak.HtAddress)
    (od : Option wots.Digits) (signature : Slice U8)
    (h1 : address.layer.val < 3) (h2 : address.tree.val < 2 ^ 22) (h3 : address.leaf.val < 2 ^ 14)
    (hrange : ∀ digits, od = some digits → ∀ u ∈ digits.val, u.val ≤ 4)
    (hsig : CapSig p sk_seed public_seed address od signature signature 0) :
    wots.public_key_capture sk_seed public_seed address od signature ⦃ r =>
      bytesOf r.1 = Blincs.quadFold64 p (bytesOf public_seed)
        ((List.range 64).map fun c => chainNode p sk_seed public_seed address c 4).toArray
        address.layer.val address.tree.val address.leaf.val ∧
      CapSig p sk_seed public_seed address od signature r.2 64 ⦄ := by
  unfold wots.public_key_capture
  simp only [wotsChains]
  step as ⟨i, hi⟩
  have hi32 : i = 32#usize := by scalar_tac
  subst hi32
  apply WP.spec_bind (wots.public_key_capture_loop0.spec hr sk_seed public_seed address od
    signature _ h1 h2 h3 hrange hsig)
  rintro ⟨sg, ends1⟩ ⟨hsg, hends⟩
  apply WP.spec_bind (hfold public_seed ends1 address h1 h2 h3)
  rintro ⟨a1, e2⟩ ha
  show WP.spec (ok (a1, sg)) _
  simp only [WP.spec_ok]
  simp only [WP.uncurry'] at ha
  rw [ha, ends_eq ends1 _ hends]
  exact ⟨rfl, hsg⟩

/-- `public_key_capture` with `digits = None` is `WOTS_PK`. The signature buffer keeps its
value.

Hypotheses: `hr` is the hash seam. `hfold` is the specification of `wots::fold`. `h1`, `h2` and
`h3` are the field ranges of the hypertree address. -/
theorem wots.public_key_capture.spec_none (hr : HashRefines p) (hfold : FoldRefines p)
    (sk_seed public_seed : Array U8 32#usize) (address : tweak.HtAddress) (signature : Slice U8)
    (h1 : address.layer.val < 3) (h2 : address.tree.val < 2 ^ 22) (h3 : address.leaf.val < 2 ^ 14) :
    wots.public_key_capture sk_seed public_seed address none signature ⦃ pk sg =>
      bytesOf pk = Blincs.wotsPk p (bytesOf sk_seed) (bytesOf public_seed) address.layer.val
        address.tree.val address.leaf.val ∧ sg = signature ⦄ := by
  apply WP.spec_mono (wots.public_key_capture.spec_gen hr hfold sk_seed public_seed address none
    signature h1 h2 h3 (fun _ h => by simp at h) rfl)
  rintro ⟨pk, sg⟩ ⟨hpk, hsg⟩
  simp only [WP.uncurry']
  exact ⟨by rw [hpk, wotsPk_eq], hsg⟩

/-- `public_key_capture` with digits is `WOTS_SignCapture`: the public key and the signature.

Hypotheses: `hr` is the hash seam. `hfold` is the specification of `wots::fold`. `h1`, `h2` and
`h3` are the field ranges of the hypertree address. `hlen` is the signature length
`WOTS_SIG_LEN`. `hd` and `hrange` say that `digits` holds the digits of the digest `d`: these are
the two parts of the postcondition of `wots.unrank.spec`. -/
theorem wots.public_key_capture.spec_some (hr : HashRefines p) (hfold : FoldRefines p)
    (sk_seed public_seed : Array U8 32#usize) (address : tweak.HtAddress)
    (digits : Array U8 64#usize) (signature : Slice U8) (d : ByteArray)
    (h1 : address.layer.val < 3) (h2 : address.tree.val < 2 ^ 22) (h3 : address.leaf.val < 2 ^ 14)
    (hlen : signature.length = 1024)
    (hd : digits.val.map (·.val) = (Blincs.wotsMtUnrank d).toList)
    (hrange : ∀ u ∈ digits.val, u.val ≤ 4) :
    wots.public_key_capture sk_seed public_seed address (some digits) signature ⦃ pk sg =>
      (bytesOf pk, bytesOfSlice sg) = Blincs.wotsSignCapture p (bytesOf sk_seed)
        (bytesOf public_seed) d address.layer.val address.tree.val address.leaf.val ⦄ := by
  apply WP.spec_mono (wots.public_key_capture.spec_gen hr hfold sk_seed public_seed address
    (some digits) signature h1 h2 h3 (fun dg h => by cases h; exact hrange) ⟨hlen, rfl⟩)
  rintro ⟨pk, sg⟩ ⟨hpk, hsg⟩
  simp only [WP.uncurry']
  rw [wotsSignCapture_eq sk_seed public_seed address digits d hd hrange, hpk,
    SigPrefix.full hsg]

/-- `public_key` is `WOTS_PK`.

Hypotheses: `hr` is the hash seam. `hfold` is the specification of `wots::fold`. `h1`, `h2` and
`h3` are the field ranges of the hypertree address. -/
theorem wots.public_key.spec (hr : HashRefines p) (hfold : FoldRefines p)
    (sk_seed public_seed : Array U8 32#usize) (address : tweak.HtAddress)
    (h1 : address.layer.val < 3) (h2 : address.tree.val < 2 ^ 22) (h3 : address.leaf.val < 2 ^ 14) :
    wots.public_key sk_seed public_seed address ⦃ pk =>
      bytesOf pk = Blincs.wotsPk p (bytesOf sk_seed) (bytesOf public_seed) address.layer.val
        address.tree.val address.leaf.val ⦄ := by
  unfold wots.public_key
  simp only [lift, bind_ok]
  apply WP.spec_bind (wots.public_key_capture.spec_none hr hfold sk_seed public_seed address _
    h1 h2 h3)
  rintro ⟨pk, sg⟩ ⟨hpk, hsg⟩
  show WP.spec (ok pk) _
  simp only [WP.spec_ok]
  exact hpk

end blincs_ref

