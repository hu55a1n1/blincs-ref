import BlincsRef.Proofs.WotsChains

/-! # `wots::sign`, `wots::public_key` and `wots::public_key_capture`

The Rust functions are in `src/wots.rs`. The specification functions are `Blincs.wotsSign`,
`Blincs.wotsPk` and `Blincs.wotsSignCapture` in `lean/Blincs/Wots.lean`. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

variable {p : Blincs.Prims}

/-! ## Byte strings -/

/-- The byte string of the specification that has the bytes of a list. -/
def wotsBytes (l : List U8) : ByteArray := ⟨(l.map fun b => UInt8.ofNat b.val).toArray⟩

theorem bytesOf_eq_wotsBytes {n : Usize} (x : Array U8 n) : bytesOf x = wotsBytes x.val := rfl

theorem bytesOfSlice_eq_wotsBytes (s : Slice U8) : bytesOfSlice s = wotsBytes s.val := rfl

theorem wotsBytes_append (a b : List U8) : wotsBytes (a ++ b) = wotsBytes a ++ wotsBytes b := by
  apply ByteArray.ext
  simp [wotsBytes]

theorem wotsBytes_nil : wotsBytes [] = ByteArray.empty := rfl

theorem node16_wotsBytes (l : List U8) (c : Nat) :
    Blincs.node16 (wotsBytes l) c = wotsBytes (List.slice (16 * c) (16 * (c + 1)) l) := by
  apply ByteArray.ext
  simp [wotsBytes, Blincs.node16, List.slice]
  omega

theorem concat_snoc (bs : List ByteArray) (b : ByteArray) :
    Blincs.concat (bs ++ [b]) = Blincs.concat bs ++ b := by
  simp [Blincs.concat]

theorem concat_range_succ (S : Nat → ByteArray) (n : Nat) :
    Blincs.concat ((List.range (n + 1)).map S) = Blincs.concat ((List.range n).map S) ++ S n := by
  rw [List.range_succ, List.map_append, List.map_singleton, concat_snoc]

theorem take_setSlice! {α : Type _} (l s : List α) (i : Nat) (h : i + s.length ≤ l.length) :
    (l.setSlice! i s).take (i + s.length) = l.take i ++ s := by
  have hn : min s.length (l.length - i) = s.length := by omega
  simp only [List.setSlice!, hn, List.take_length]
  rw [List.take_append_of_le_length (by simp; omega)]
  simp

/-! ## The chain starts -/

theorem dualSecrets_toList (n : Nat) (Q : Nat → ByteArray) :
    (Blincs.dualSecrets n Q).toList =
      (List.range (2 * n)).map fun c => Blincs.node16 (Q (c / 2)) (c % 2) := by
  simp only [Blincs.dualSecrets]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      List.range_succ, List.range_succ]
    simp [Blincs.node16]
    rw [show (2 * n + 1) / 2 = n by omega]

theorem mapIdx_map_range {α β : Type _} (n : Nat) (g : Nat → α) (f : Nat → α → β) :
    ((List.range n).map g).mapIdx f = (List.range n).map fun c => f c (g c) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem wotsChain_add (P : ByteArray) (l tree leaf c : Nat) (x : ByteArray) (s m n : Nat) :
    Blincs.wotsChain p P l tree leaf c x s (m + n) =
      Blincs.wotsChain p P l tree leaf c (Blincs.wotsChain p P l tree leaf c x s m) (s + m) n := by
  induction m generalizing x s with
  | zero => simp [Blincs.wotsChain]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, wotsChain_succ, ih, wotsChain_succ,
      show s + 1 + m = s + (m + 1) by omega]

/-- The start node `z_{c,0}` of the chain `c`. -/
def chainStart (p : Blincs.Prims) (sk_seed : Array U8 32#usize) (address : tweak.HtAddress)
    (c : Nat) : ByteArray :=
  Blincs.node16 (p.xof32 (bytesOf sk_seed) ByteArray.empty
    (Blincs.tWprf address.layer.val address.tree.val address.leaf.val (c / 2))) (c % 2)

/-- The node `z_{c,n}` of the chain `c`. -/
def chainNode (p : Blincs.Prims) (sk_seed public_seed : Array U8 32#usize)
    (address : tweak.HtAddress) (c n : Nat) : ByteArray :=
  Blincs.wotsChain p (bytesOf public_seed) address.layer.val address.tree.val address.leaf.val c
    (chainStart p sk_seed address c) 0 n

theorem wotsStarts_toList (sk_seed : Array U8 32#usize) (address : tweak.HtAddress) :
    (Blincs.wotsStarts p (bytesOf sk_seed) address.layer.val address.tree.val
      address.leaf.val).toList = (List.range 64).map (chainStart p sk_seed address) := by
  rw [Blincs.wotsStarts, dualSecrets_toList]
  rfl

/-- `chain_start(secrets, r)` is the half `r` of the 32 bytes `secrets`. -/
@[step]
theorem wots.chain_start.spec (secrets : Array U8 32#usize) (r : Usize) (hr : r.val < 2) :
    wots.chain_start secrets r
      ⦃ node => bytesOf node = Blincs.node16 (bytesOf secrets) r.val ⦄ := by
  unfold wots.chain_start
  simp only [wotsN]
  step*
  · have hs16 : s.length = 16 := by
      have : s.length = s.val.length := rfl
      rw [this, s_post]
      simp
    scalar_tac
  · have hs1 : s1.val.length = 16 := by
      have : s1.length = s1.val.length := rfl
      omega
    rw [bytesOf_eq_wotsBytes, bytesOf_eq_wotsBytes, node16_wotsBytes, to_slice_mut_back_post,
      s2_post, Array.from_slice_val _ _ (by simpa using hs1), s1_post, i_post, i2_post, i1_post]
    simp

/-! ## `sign` -/

/-- The first `c` nodes of the signature are the nodes `S 0, .., S (c - 1)`. -/
def SigPrefix (sig : Slice U8) (S : Nat → ByteArray) (c : Nat) : Prop :=
  sig.length = 1024 ∧
    wotsBytes (sig.val.take (16 * c)) = Blincs.concat ((List.range c).map S)

/-- A write of the node `c` extends the prefix. -/
theorem SigPrefix.write {sig : Slice U8} {S : Nat → ByteArray} {c : Nat}
    (h : SigPrefix sig S c) (hc : c < 64) (node : Slice U8) (hlen : node.val.length = 16)
    (hnode : wotsBytes node.val = S c) :
    SigPrefix (sig.setSlice! (16 * c) node.val) S (c + 1) := by
  obtain ⟨h1, h2⟩ := h
  have hl : sig.val.length = 1024 := h1
  refine ⟨by simpa using h1, ?_⟩
  rw [concat_range_succ, ← h2, ← hnode, ← wotsBytes_append, Slice.setSlice!_val,
    show 16 * (c + 1) = 16 * c + node.val.length by omega, take_setSlice! _ _ _ (by omega)]

/-- The signature node `c`: `z_{c, 4 - v[c]}`. -/
def sigNode (p : Blincs.Prims) (sk_seed public_seed : Array U8 32#usize)
    (address : tweak.HtAddress) (digits : Array U8 64#usize) (c : Nat) : ByteArray :=
  chainNode p sk_seed public_seed address c (4 - (digits.val[c]!).val)

theorem wots.sign_loop0_loop0.spec (hr : HashRefines p) (sk_seed public_seed : Array U8 32#usize)
    (address : tweak.HtAddress) (digits : Array U8 64#usize) (signature : Slice U8)
    (pair : Usize) (secrets : Array U8 32#usize)
    (h1 : address.layer.val < 3) (h2 : address.tree.val < 2 ^ 22) (h3 : address.leaf.val < 2 ^ 14)
    (hpair : pair.val < 32) (hrange : ∀ u ∈ digits.val, u.val ≤ 4)
    (hsec : bytesOf secrets = p.xof32 (bytesOf sk_seed) ByteArray.empty
      (Blincs.tWprf address.layer.val address.tree.val address.leaf.val pair.val))
    (hsig : SigPrefix signature (sigNode p sk_seed public_seed address digits) (2 * pair.val)) :
    wots.sign_loop0_loop0 { start := 0#usize, «end» := 2#usize } public_seed address digits
      signature pair secrets ⦃ dg sg => dg = digits ∧
        SigPrefix sg (sigNode p sk_seed public_seed address digits) (2 * pair.val + 2) ⦄ := by
  unfold wots.sign_loop0_loop0
  apply loop.spec_decr_nat
    (fun (q : core.ops.range.Range Usize × Array U8 64#usize × Slice U8) => 2 - q.1.start.val)
    (fun q => q.1.end = 2#usize ∧ q.1.start.val ≤ 2 ∧ q.2.1 = digits ∧
      SigPrefix q.2.2 (sigNode p sk_seed public_seed address digits) (2 * pair.val + q.1.start.val))
  · rintro ⟨it, dg, sg⟩ ⟨q1, q2, q3, q4⟩
    simp only at q1 q2 q3 q4 ⊢
    subst q3
    unfold wots.sign_loop0_loop0.body
    step as ⟨o, it1, ho, hend⟩
    split at ho
    · rename_i hlt
      obtain ⟨rfl, hst⟩ := ho
      have hlt2 : it.start.val < 2 := by rw [q1] at hlt; exact hlt
      simp only [wotsN, wotsSteps, wots.sign_loop0_loop0_loop0_eq,
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_ok]
      step*
      · rw [i1_post]
        exact hrange _ (List.getElem_mem _)
      · have hc64 : c.val < 64 := by omega
        step with wots.public_key_from_signature_loop0_loop0.spec hr as ⟨node1, hnode1⟩
        have hsg : sg.length = 1024 := q4.1
        step*
        · have hs1 : s1.length = 16 := by rw [s1_post]; simp
          scalar_tac
        · have hs2 : s2.val = node1.val := by rw [s2_post, s1_post]; simp
          have hcs : c.val = 2 * pair.val + it.start.val := by omega
          have hi1 : i1.val = (dg.val[c.val]!).val := by
            rw [i1_post, getElem!_pos dg.val _ (by simpa using hc64)]
          have hdiv : c.val / 2 = pair.val := by omega
          have hmod : c.val % 2 = it.start.val := by omega
          have hnode : wotsBytes s2.val = sigNode p sk_seed public_seed address dg c.val := by
            rw [hs2, ← bytesOf_eq_wotsBytes, hnode1, node_post, hsec]
            simp only [sigNode, chainNode, chainStart, hdiv, hmod, ← hi1, i2_post, Nat.sub_zero]
          have hw := q4.write (by omega) s2 (by rw [hs2]; simp) (by rw [← hcs]; exact hnode)
          rw [s_post2, i3_post, hcs, hst, ← Nat.add_assoc]
          exact ⟨by rw [hend, q1], by omega, hw, by omega⟩
    · rename_i hge
      obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      have : it.start.val = 2 := by rw [q1] at hge; scalar_tac
      rw [this] at q4
      exact ⟨trivial, q4⟩
  · exact ⟨rfl, by scalar_tac, rfl, hsig⟩

theorem bytesOfSlice_empty :
    bytesOfSlice (Array.to_slice (Std.Array.empty U8)) = ByteArray.empty := rfl

theorem wots.sign_loop0.spec (hr : HashRefines p) (sk_seed public_seed : Array U8 32#usize)
    (address : tweak.HtAddress) (digits : Array U8 64#usize) (signature : Slice U8)
    (h1 : address.layer.val < 3) (h2 : address.tree.val < 2 ^ 22) (h3 : address.leaf.val < 2 ^ 14)
    (hrange : ∀ u ∈ digits.val, u.val ≤ 4)
    (hsig : SigPrefix signature (sigNode p sk_seed public_seed address digits) 0) :
    wots.sign_loop0 { start := 0#usize, «end» := 32#usize } sk_seed public_seed address digits
      signature ⦃ sg => SigPrefix sg (sigNode p sk_seed public_seed address digits) 64 ⦄ := by
  unfold wots.sign_loop0
  apply loop.spec_decr_nat
    (fun (q : core.ops.range.Range Usize × Array U8 64#usize × Slice U8) => 32 - q.1.start.val)
    (fun q => q.1.end = 32#usize ∧ q.1.start.val ≤ 32 ∧ q.2.1 = digits ∧
      SigPrefix q.2.2 (sigNode p sk_seed public_seed address digits) (2 * q.1.start.val))
  · rintro ⟨it, dg, sg⟩ ⟨q1, q2, q3, q4⟩
    simp only at q1 q2 q3 q4 ⊢
    subst q3
    unfold wots.sign_loop0.body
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
      step with wots.sign_loop0_loop0.spec hr sk_seed as ⟨dg1, sg1, hdg1, hsg1⟩
      rw [hst, show 2 * (it.start.val + 1) = 2 * it.start.val + 2 by omega]
      exact ⟨by rw [hend, q1], by omega, hdg1, hsg1, by omega⟩
    · rename_i hge
      obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      have : it.start.val = 32 := by rw [q1] at hge; scalar_tac
      rw [this] at q4
      exact q4
  · exact ⟨rfl, by scalar_tac, rfl, hsig⟩

/-- A full prefix is the whole signature. -/
theorem SigPrefix.full {sig : Slice U8} {S : Nat → ByteArray} (h : SigPrefix sig S 64) :
    bytesOfSlice sig = Blincs.concat ((List.range 64).map S) := by
  obtain ⟨h1, h2⟩ := h
  have hl : sig.val.length = 1024 := h1
  rw [← h2, List.take_of_length_le (by omega)]
  rfl

/-- The signature of the specification is the concatenation of the nodes `sigNode`. -/
theorem wotsSign_eq (sk_seed public_seed : Array U8 32#usize) (address : tweak.HtAddress)
    (digits : Array U8 64#usize) (d : ByteArray)
    (hd : digits.val.map (·.val) = (Blincs.wotsMtUnrank d).toList) :
    Blincs.wotsSign p (bytesOf sk_seed) (bytesOf public_seed) d address.layer.val address.tree.val
        address.leaf.val =
      Blincs.concat ((List.range 64).map (sigNode p sk_seed public_seed address digits)) := by
  simp only [Blincs.wotsSign]
  generalize Blincs.wotsMtUnrank d = v at hd
  rw [Array.toList_mapIdx, wotsStarts_toList, mapIdx_map_range]
  congr 1
  apply List.map_congr_left
  intro c hc
  rw [digit_eq digits v hd c (by simpa using hc)]
  rfl

/-- `sign` is `WOTS_Sign`.

Hypotheses: `hr` is the hash seam. `h1`, `h2` and `h3` are the field ranges of the hypertree
address. `hlen` is the signature length `WOTS_SIG_LEN`. `hd` and `hrange` say that `digits` holds
the digits of the digest `d`: these are the two parts of the postcondition of
`wots.unrank.spec`. -/
theorem wots.sign.spec (hr : HashRefines p) (sk_seed public_seed : Array U8 32#usize)
    (address : tweak.HtAddress) (digits : Array U8 64#usize) (signature : Slice U8)
    (d : ByteArray)
    (h1 : address.layer.val < 3) (h2 : address.tree.val < 2 ^ 22) (h3 : address.leaf.val < 2 ^ 14)
    (hlen : signature.length = 1024)
    (hd : digits.val.map (·.val) = (Blincs.wotsMtUnrank d).toList)
    (hrange : ∀ u ∈ digits.val, u.val ≤ 4) :
    wots.sign sk_seed public_seed address digits signature ⦃ sg =>
      bytesOfSlice sg = Blincs.wotsSign p (bytesOf sk_seed) (bytesOf public_seed) d
        address.layer.val address.tree.val address.leaf.val ⦄ := by
  unfold wots.sign
  simp only [wotsChains]
  step as ⟨i, hi⟩
  have hi32 : i = 32#usize := by scalar_tac
  subst hi32
  apply WP.spec_mono (wots.sign_loop0.spec hr sk_seed public_seed address digits signature
    h1 h2 h3 hrange ⟨hlen, rfl⟩)
  intro sg hsg
  rw [hsg.full, wotsSign_eq sk_seed public_seed address digits d hd]

end blincs_ref

