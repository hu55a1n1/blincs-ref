import Blincs.Scheme
import BlincsSecurity.Bytes
import BlincsSecurity.Tweak

/-! # The Level 1 model of a Level 2 primitive pair

`model p` is the Level 1 packed model for the functions `liftH p` and `liftD p`. For a
well-formed `p` (each output has 32 bytes), each Level 2 hash call on encoded inputs gives the
encoding of the Level 1 call. -/

namespace BlincsSecurity
open SlincsV2EndToEnd SlincsV2Prob SlincsV2Prob.Sample SlincsV2Prob.Capped

/-- Each output of `H` and `D` has 32 bytes. -/
structure WF (p : Blincs.Prims) : Prop where
  H_size : ∀ K B t, (p.H K B t).size = 32
  D_size : ∀ K M, (p.D K M).size = 32

/-- The first 32 bytes of `b`, with zero padding. For a 32-byte `b` the result is `b`. -/
def fix32 (b : ByteArray) : Seed := ⟨(b.data.toList ++ List.replicate 32 0).take 32, by simp⟩

/-- The Level 1 short primitive that `p.H` gives. -/
def liftH (p : Blincs.Prims) : Short := fun K B t => fix32 (p.H (ba K) (ofList B) t)

/-- The Level 1 message hash that `p.D` gives. -/
def liftD (p : Blincs.Prims) : Seed → List UInt8 → Seed := fun K M => fix32 (p.D (ba K) (ofList M))

/-- The Level 1 model for the primitives `p`. -/
abbrev model (p : Blincs.Prims) : Prim Msg := packed (liftH p) (liftD p)

theorem ba_fix32 {b : ByteArray} (h : b.size = 32) : ba (fix32 b) = b := by
  have hl : b.data.toList.length = 32 := by rw [length_data]; exact h
  have : (fix32 b).val = b.data.toList := by
    show (b.data.toList ++ List.replicate 32 0).take 32 = _
    rw [← hl, List.take_left]
  show ofList (fix32 b).val = b
  rw [this]; rfl

variable {p : Blincs.Prims}

theorem H_eq (hp : WF p) (K : Seed) (B : ByteArray) (t : Nat) :
    p.H (ba K) B t = ba (liftH p K B.data.toList t) := (ba_fix32 (hp.H_size _ _ _)).symm

theorem D_eq (hp : WF p) (K : Seed) (M : ByteArray) :
    p.D (ba K) M = ba (liftD p K M.data.toList) := (ba_fix32 (hp.D_size _ _)).symm

theorem ba_halves_fst (s : Seed) : (ba s).extract 0 16 = ba (halves s).1 := by
  apply ByteArray.ext; apply Array.ext'; rw [toList_extract]; simp [halves]

theorem ba_halves_snd (s : Seed) : (ba s).extract 16 32 = ba (halves s).2 := by
  apply ByteArray.ext; apply Array.ext'; rw [toList_extract]
  have := s.property
  simp only [halves, data_ba, Nat.reduceSub]
  have hd : (s.val.drop 16).length ≤ 16 := by rw [List.length_drop]; omega
  exact List.take_of_length_le hd

theorem xof16_eq (hp : WF p) (K : Seed) (B : ByteArray) (t : Nat) :
    p.xof16 (ba K) B t = ba (halves (liftH p K B.data.toList t)).1 := by
  rw [Blincs.Prims.xof16, H_eq hp, ba_halves_fst]

/-! ## The six public single-block domains -/

theorem forsLeaf_eq (hp : WF p) (P : Seed) {J i g : Nat} (hJ : J < 2 ^ 30) (hi : i < 16)
    (hg : g < 2 ^ 11) (s : Node) :
    Blincs.forsLeaf p (ba P) J i g (ba s) = ba ((model p).forsLeaf P J i g s) := by
  rw [Blincs.forsLeaf, xof16_eq hp, tLeaf_eq hJ hi hg]; rfl

theorem forsNode_eq (hp : WF p) (P : Seed) {J i h u : Nat} (hJ : J < 2 ^ 30) (hi : i < 16)
    (hh : h < 16) (hu : u < 2 ^ 11) (a b : Node) :
    Blincs.forsNode p (ba P) J i h u (ba a ++ ba b) = ba ((model p).forsNode P J i h u a b) := by
  rw [Blincs.forsNode, xof16_eq hp, tFnode_eq hJ hi hh hu, toList_append]; rfl

theorem forsQuad_eq (hp : WF p) (P : Seed) {J lvl q : Nat} (hJ : J < 2 ^ 30) (hl : lvl < 4)
    (hq : q < 4) (a b c d : Node) :
    p.xof16 (ba P) (ba a ++ ba b ++ ba c ++ ba d) (Blincs.tFq J lvl q) =
      ba ((model p).forsQuad P J lvl q a b c d) := by
  rw [xof16_eq hp, tFq_eq hJ hl hq, toList_append, toList_append, toList_append]; rfl

theorem wotsStep_eq (hp : WF p) (P : Seed) {l tree leaf c step : Nat} (hl : l < 4)
    (ht : tree < 2 ^ 22) (hf : leaf < 2 ^ 14) (hc : c < 64) (hs : step < 4) (x : Node) :
    p.xof16 (ba P) (ba x) (Blincs.tWch l tree leaf c step) =
      ba ((model p).wotsStep P l tree leaf c step x) := by
  rw [xof16_eq hp, tWch_eq hl ht hf hc hs]; rfl

theorem wotsQuad_eq (hp : WF p) (P : Seed) {l tree leaf lvl q : Nat} (hl : l < 4)
    (ht : tree < 2 ^ 22) (hf : leaf < 2 ^ 14) (hv : lvl < 4) (hq : q < 16) (a b c d : Node) :
    p.xof16 (ba P) (ba a ++ ba b ++ ba c ++ ba d) (Blincs.tWq l tree leaf lvl q) =
      ba ((model p).wotsQuad P l tree leaf lvl q a b c d) := by
  rw [xof16_eq hp, tWq_eq hl ht hf hv hq, toList_append, toList_append, toList_append]; rfl

theorem htNode_eq (hp : WF p) (P : Seed) {l tree h u : Nat} (hl : l < 4) (ht : tree < 2 ^ 22)
    (hh : h < 16) (hu : u < 2 ^ 14) (a b : Node) :
    Blincs.htNode p (ba P) l tree h u (ba a ++ ba b) = ba ((model p).htNode P l tree h u a b) := by
  rw [Blincs.htNode, xof16_eq hp, tHt_eq hl ht hh hu, toList_append]; rfl

/-! ## Merkle paths, chains and folds -/

/-- The Level 2 root from a path is the Level 1 path evaluation. -/
theorem rootFromPath_eq (node : Nat → Nat → ByteArray → ByteArray)
    (Hn : Nat → Nat → Node → Node → Node) (U : Nat)
    (hnode : ∀ h u a b, h < 16 → u < U → node h u (ba a ++ ba b) = ba (Hn h u a b)) :
    ∀ (auth : List Node) (y : Node) (idx h : Nat), idx < 2 * U → h + auth.length < 16 →
      Blincs.rootFromPath node (ba y) idx (auth.map ba) (h + 1) = ba (merkleEval Hn h idx y auth)
  | [], y, idx, h, _, _ => rfl
  | a :: rest, y, idx, h, hi, hl => by
    simp only [List.length_cons] at hl
    simp only [List.map_cons, Blincs.rootFromPath, merkleEval]
    have ih := fun z => rootFromPath_eq node Hn U hnode rest z (idx / 2) (h + 1) (by omega) (by omega)
    by_cases he : idx % 2 = 0
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true he), hnode _ _ _ _ (by omega) (by omega), ih]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), ite_eq_right_of_eq_false _ _ (eq_false he), hnode _ _ _ _ (by omega) (by omega), ih]

/-- A Level 2 chain is the Level 1 chain iteration. -/
theorem wotsChain_eq (hp : WF p) (P : Seed) {l tree leaf c : Nat} (hl : l < 4)
    (ht : tree < 2 ^ 22) (hf : leaf < 2 ^ 14) (hc : c < 64) :
    ∀ (n step : Nat) (x : Node), step + n ≤ 4 →
      Blincs.wotsChain p (ba P) l tree leaf c (ba x) step n =
        ba (chainIter ((model p).wotsStep P l tree leaf c) step n x)
  | 0, _, _, _ => rfl
  | n + 1, step, x, h => by
    simp only [Blincs.wotsChain, chainIter]
    rw [wotsStep_eq hp P hl ht hf hc (by omega), wotsChain_eq hp P hl ht hf hc n (step + 1) _ (by omega)]

theorem quadLevel_cons (P : ByteArray) (t : Nat → Nat) (a b c d : ByteArray)
    (rest : List ByteArray) :
    Blincs.quadLevel p P t (a :: b :: c :: d :: rest).toArray =
      #[p.xof16 P (a ++ b ++ c ++ d) (t 0)] ++
        Blincs.quadLevel p P (fun q => t (q + 1)) rest.toArray := by
  apply Array.ext
  · simp [Blincs.quadLevel]; omega
  · intro i h1 h2
    cases i with
    | zero => simp [Blincs.quadLevel]
    | succ i =>
      have e : 4 * (i + 1) = 4 * i + 4 := by omega
      simp [Blincs.quadLevel, e]

/-- One Level 2 fold level is one Level 1 group pass. -/
theorem quadLevel_eq (P : Seed) (Hq : Nat → Nat → Node → Node → Node → Node → Node)
    (lv : Nat) (t : Nat → Nat) :
    ∀ (l : List Node) (grp : Nat),
      (∀ q a b c d, q < l.length / 4 →
        p.xof16 (ba P) (ba a ++ ba b ++ ba c ++ ba d) (t (grp + q)) = ba (Hq lv (grp + q) a b c d)) →
      Blincs.quadLevel p (ba P) (fun q => t (grp + q)) (l.map ba).toArray =
        ((quadGroup Hq lv grp l).map ba).toArray
  | [], _, _ => by simp [Blincs.quadLevel, quadGroup]
  | [_], _, _ => by simp [Blincs.quadLevel, quadGroup]
  | [_, _], _, _ => by simp [Blincs.quadLevel, quadGroup]
  | [_, _, _], _, _ => by simp [Blincs.quadLevel, quadGroup]
  | a :: b :: c :: d :: rest, grp, h => by
    simp only [List.map_cons, quadLevel_cons, quadGroup, Nat.add_zero]
    have h0 := h 0 a b c d (by simp)
    have ih := quadLevel_eq P Hq lv t rest (grp + 1) (fun q a b c d hq => by
      have := h (q + 1) a b c d (by simp; omega)
      rw [show grp + 1 + q = grp + (q + 1) by omega]; exact this)
    simp only [Nat.add_zero] at h0
    rw [h0]
    have e : (fun q => t (grp + (q + 1))) = fun q => t (grp + 1 + q) := by
      funext q; rw [show grp + 1 + q = grp + (q + 1) by omega]
    rw [e, ih]; simp

end BlincsSecurity
