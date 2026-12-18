import BlincsSecurity.Prims
import BlincsSecurity.Unrank

/-! # Level 2 `verify` is the Level 1 byte verifier -/

namespace BlincsSecurity
open SlincsV2EndToEnd SlincsV2Prob SlincsV2Prob.Sample SlincsV2Prob.Capped

theorem map_range_eq {α β : Type} {n : Nat} (g : Nat → β) (f : Fin n → α) (φ : α → β)
    (h : ∀ j : Fin n, g j.val = φ (f j)) : (List.range n).map g = (List.ofFn f).map φ := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simpa using h ⟨i, by simpa using h1⟩

theorem mapIdx_ofFn {α β : Type} {n : Nat} (f : Fin n → α) (g : Nat → α → β) :
    (List.ofFn f).mapIdx g = List.ofFn fun i => g i.val (f i) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem extract_extract' (b : ByteArray) (a c i j : Nat) (h : a + j ≤ c) :
    (b.extract a c).extract i j = b.extract (a + i) (a + j) := by
  rw [ByteArray.extract_extract, Nat.min_eq_left h]

theorem node16_extract (b : ByteArray) (a c k : Nat) (h : a + 16 * k + 16 ≤ c) (hc : c ≤ b.size) :
    Blincs.node16 (b.extract a c) k = ba (sl b (a + 16 * k) 16 (by omega)) := by
  rw [Blincs.node16, extract_extract' b a c _ _ (by omega)]
  exact extract_eq_ba b _ 16 _ (by omega) _

variable {p : Blincs.Prims}

/-! ## Message digest and `Parse` -/

theorem hMsg_eq (hp : WF p) (P R : Seed) (M : ByteArray) :
    Blincs.hMsg p (ba P) (ba R) M =
      ba (liftH p P (liftD p (liftH p P R.val SlincsV2S1.tKMsg) M.data.toList).val
        SlincsV2S1.tHMsgFin) := by
  simp only [Blincs.hMsg, Blincs.dMsg, Blincs.Prims.xof32, H_eq hp, D_eq hp, data_ba, tKMsg_eq,
    tHMsgFin_eq]

theorem parse_eq (hp : WF p) (P R : Seed) (M : ByteArray) (m : Msg) (hM : M.data.toList = m.val) :
    Blincs.parse (Blincs.hMsg p (ba P) (ba R) M) =
      (List.ofFn ((model p).hMsg P R m).2, ((model p).hMsg P R m).1) := by
  rw [hMsg_eq hp, hM]
  unfold Blincs.parse
  have e : ∀ s : Seed, (ba s).extract 0 32 = ba s := fun s => by
    have := ByteArray.extract_zero_size (b := ba s); rwa [size_ba] at this
  simp only [e, leNat_eq, data_ba]
  refine Prod.ext ?_ rfl
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rfl

/-! ## Folds -/

theorem eq_singleton {α : Type} (l : List α) (h : l.length = 1) : ∃ r, l = [r] := by
  match l, h with
  | [r], _ => exact ⟨r, rfl⟩

theorem quadFold16_eq (hp : WF p) (P : Seed) {J : Nat} (hJ : J < 2 ^ 30) (xs : List Node)
    (hx : xs.length = 16) :
    Blincs.quadFold16 p (ba P) (xs.map ba).toArray J =
      ba (quadFold16 ((model p).forsQuad P J) (model p).defNode xs) := by
  have h1 := quadLevel_eq (p := p) P ((model p).forsQuad P J) 0 (Blincs.tFq J 0) xs 0
    (fun q a b c d hq => by
      rw [Nat.zero_add]; exact forsQuad_eq hp P hJ (by omega) (by omega) a b c d)
  have h2 := quadLevel_eq (p := p) P ((model p).forsQuad P J) 1 (Blincs.tFq J 1)
    (quadGroup ((model p).forsQuad P J) 0 0 xs) 0
    (fun q a b c d hq => by
      rw [quadGroup_length, hx] at hq
      rw [Nat.zero_add]; exact forsQuad_eq hp P hJ (by omega) (by omega) a b c d)
  simp only [Nat.zero_add] at h1 h2
  have h1' : Blincs.quadLevel p (ba P) (Blincs.tFq J 0) (xs.map ba).toArray = _ := h1
  have h2' : Blincs.quadLevel p (ba P) (Blincs.tFq J 1) _ = _ := h2
  unfold Blincs.quadFold16 quadFold16
  simp only [h1', h2']
  have hl : (quadGroup ((model p).forsQuad P J) 1 0
      (quadGroup ((model p).forsQuad P J) 0 0 xs)).length = 1 := by
    rw [quadGroup_length, quadGroup_length, hx]
  obtain ⟨r, hr⟩ := eq_singleton _ hl
  rw [hr]; rfl

theorem quadFold64_eq (hp : WF p) (P : Seed) {l tree leaf : Nat} (hl : l < 4)
    (ht : tree < 2 ^ 22) (hf : leaf < 2 ^ 14) (xs : List Node) (hx : xs.length = 64) :
    Blincs.quadFold64 p (ba P) (xs.map ba).toArray l tree leaf =
      ba (quadFold64 ((model p).wotsQuad P l tree leaf) (model p).defNode xs) := by
  have h1 := quadLevel_eq (p := p) P ((model p).wotsQuad P l tree leaf) 0
    (Blincs.tWq l tree leaf 0) xs 0
    (fun q a b c d hq => by
      rw [Nat.zero_add]; exact wotsQuad_eq hp P hl ht hf (by omega) (by omega) a b c d)
  have h2 := quadLevel_eq (p := p) P ((model p).wotsQuad P l tree leaf) 1
    (Blincs.tWq l tree leaf 1) (quadGroup ((model p).wotsQuad P l tree leaf) 0 0 xs) 0
    (fun q a b c d hq => by
      rw [quadGroup_length, hx] at hq
      rw [Nat.zero_add]; exact wotsQuad_eq hp P hl ht hf (by omega) (by omega) a b c d)
  have h3 := quadLevel_eq (p := p) P ((model p).wotsQuad P l tree leaf) 2
    (Blincs.tWq l tree leaf 2)
    (quadGroup ((model p).wotsQuad P l tree leaf) 1 0
      (quadGroup ((model p).wotsQuad P l tree leaf) 0 0 xs)) 0
    (fun q a b c d hq => by
      rw [quadGroup_length, quadGroup_length, hx] at hq
      rw [Nat.zero_add]; exact wotsQuad_eq hp P hl ht hf (by omega) (by omega) a b c d)
  simp only [Nat.zero_add] at h1 h2 h3
  have h1' : Blincs.quadLevel p (ba P) (Blincs.tWq l tree leaf 0) (xs.map ba).toArray = _ := h1
  have h2' : Blincs.quadLevel p (ba P) (Blincs.tWq l tree leaf 1) _ = _ := h2
  have h3' : Blincs.quadLevel p (ba P) (Blincs.tWq l tree leaf 2) _ = _ := h3
  unfold Blincs.quadFold64 quadFold64
  simp only [h1', h2', h3']
  have hl : (quadGroup ((model p).wotsQuad P l tree leaf) 2 0
      (quadGroup ((model p).wotsQuad P l tree leaf) 1 0
        (quadGroup ((model p).wotsQuad P l tree leaf) 0 0 xs))).length = 1 := by
    rw [quadGroup_length, quadGroup_length, quadGroup_length, hx]
  obtain ⟨r, hr⟩ := eq_singleton _ hl
  rw [hr]; rfl

/-! ## WOTS-MT public key from a signature -/

theorem verStepOf_eq (d : Node) (c : Fin 64) :
    verStepOf (model p) d c =
      (wotsMtBytes d)[c.val]'(by rw [wotsMtBytes_len]; exact c.isLt) := rfl

attribute [local irreducible] SlincsV2Prob.wotsMtBytes Blincs.wotsMtUnrank

theorem wotsVerifyPk_eq (hp : WF p) (P : Seed) (l : Fin 3) {tree leaf : Nat}
    (ht : tree < 2 ^ 22) (hf : leaf < 2 ^ 14) (d : Node) (sigma : ByteArray)
    (wsig : Fin 64 → Node) (hw : ∀ c : Fin 64, Blincs.node16 sigma c.val = ba (wsig c)) :
    Blincs.wotsVerifyPk p (ba P) (ba d) sigma l.val tree leaf =
      ba (verifyWotsPk (model p) P l tree leaf d wsig) := by
  have hl : l.val < 4 := by omega
  have hv : ∀ c : Fin 64, (Blincs.wotsMtUnrank (ba d))[c.val]! = verStepOf (model p) d c := by
    intro c
    have hlen : c.val < (wotsMtBytes d).length := by rw [wotsMtBytes_len]; exact c.isLt
    rw [unrankAgrees, verStepOf_eq]
    simp [getElem!_pos, hlen]
  unfold Blincs.wotsVerifyPk verifyWotsPk
  have he : (Array.ofFn (n := 64) fun c =>
      Blincs.wotsChain p (ba P) l.val tree leaf c.val (Blincs.node16 sigma c.val)
        (4 - (Blincs.wotsMtUnrank (ba d))[c.val]!) (Blincs.wotsMtUnrank (ba d))[c.val]!) =
      ((List.ofFn fun c : Fin 64 =>
        chainIter ((model p).wotsStep P l.val tree leaf c.val) (cutPointOf (model p) d c)
          (verStepOf (model p) d c) (wsig c)).map ba).toArray := by
    apply Array.ext'
    rw [Array.toList_ofFn, List.map_ofFn]
    congr 1
    funext c
    have h4 := verStepOf_le4 (model p) d c
    rw [hv c, hw c, wotsChain_eq hp P hl ht hf c.isLt _ _ _ (by omega)]
    rfl
  simp only [he]
  exact quadFold64_eq hp P hl ht hf _ (by simp)

/-! ## The signature fields -/

/-- The Level 1 signature record of a 6,656-byte signature. -/
def decSig (sig : ByteArray) (h : sig.size = 6656) : Sig128 Node Seed where
  rand := sl sig 0 32 (by omega)
  forsSk := fun i => sl sig (32 + i.val * 192) 16 (by have := i.isLt; omega)
  forsAuth := fun i => List.ofFn fun j : Fin 11 =>
    sl sig (32 + i.val * 192 + 16 + j.val * 16) 16 (by have := i.isLt; have := j.isLt; omega)
  wotsSig := fun l c =>
    match l with
    | ⟨0, _⟩ => sl sig (3104 + c.val * 16) 16 (by have := c.isLt; omega)
    | ⟨1, _⟩ => sl sig (4256 + c.val * 16) 16 (by have := c.isLt; omega)
    | ⟨2, _⟩ => sl sig (5408 + c.val * 16) 16 (by have := c.isLt; omega)
  htAuth := fun l =>
    match l with
    | ⟨0, _⟩ => List.ofFn fun j : Fin 8 => sl sig (4128 + j.val * 16) 16 (by have := j.isLt; omega)
    | ⟨1, _⟩ => List.ofFn fun j : Fin 8 => sl sig (5280 + j.val * 16) 16 (by have := j.isLt; omega)
    | ⟨2, _⟩ => List.ofFn fun j : Fin 14 => sl sig (6432 + j.val * 16) 16 (by have := j.isLt; omega)

theorem concreteDecSig_eq (sig : ByteArray) (h : sig.size = 6656) :
    concreteDecSig sig.data.toList = some (decSig sig h) := by
  unfold concreteDecSig
  simp only [length_data, h, ↓reduceDIte]
  rfl

theorem decSig_wellFormed (sig : ByteArray) (h : sig.size = 6656) : (decSig sig h).wellFormed := by
  refine ⟨fun i => by simp [decSig], fun l => ?_⟩
  match l with
  | ⟨0, _⟩ => simp [decSig, htHeight]
  | ⟨1, _⟩ => simp [decSig, htHeight]
  | ⟨2, _⟩ => simp [decSig, htHeight]

/-! ## FORS, the hypertree layers and `VerifyCore` -/

theorem forsVerify_eq (hp : WF p) (P : Seed) {J : Nat} (hJ : J < 2 ^ 30) (fidx : Fin 16 → Nat)
    (hf : ∀ i, fidx i < 2 ^ 11) (sig : ByteArray) (h : sig.size = 6656) :
    Blincs.forsVerify p (ba P) J (List.ofFn fidx) (sig.extract 32 3104) =
      ba (verifyForsPk (model p) P J fidx (decSig sig h)) := by
  unfold Blincs.forsVerify verifyForsPk
  rw [mapIdx_ofFn]
  have he : (List.ofFn fun i : Fin 16 => Blincs.forsRootFromRecord p (ba P) J i.val (fidx i)
        ((sig.extract 32 3104).extract (192 * i.val) (192 * i.val + 192))) =
      (List.ofFn fun i : Fin 16 => merkleEval ((model p).forsNode P J i.val) 0 (fidx i)
        ((model p).forsLeaf P J i.val (fidx i) ((decSig sig h).forsSk i))
        ((decSig sig h).forsAuth i)).map ba := by
    rw [List.map_ofFn]; congr 1; funext i
    have hi := i.isLt
    unfold Blincs.forsRootFromRecord
    rw [extract_extract' sig 32 3104 _ _ (by omega)]
    rw [node16_extract sig _ _ 0 (by omega) (by omega)]
    have ha : ((List.range 11).map fun j =>
        Blincs.node16 (sig.extract (32 + 192 * i.val) (32 + (192 * i.val + 192))) (j + 1)) =
        ((decSig sig h).forsAuth i).map ba := by
      refine map_range_eq _ (fun j : Fin 11 => sl sig (32 + i.val * 192 + 16 + j.val * 16) 16
        (by have := j.isLt; omega)) ba (fun j => ?_)
      rw [node16_extract sig _ _ _ (by have := j.isLt; omega) (by omega)]
      exact congrArg ba (sl_congr sig (by omega) _)
    rw [ha]
    have h0 : sl sig (32 + 192 * i.val + 16 * 0) 16 (by omega) = (decSig sig h).forsSk i :=
      sl_congr sig (by omega) _
    rw [h0, forsLeaf_eq hp P hJ hi (hf i)]
    exact rootFromPath_eq _ _ (2 ^ 10)
      (fun hh u a b h1 h2 => forsNode_eq hp P hJ hi h1 (by omega) a b) _ _ _ 0
      (by have := hf i; omega) (by simp [decSig])
  simp only [he]
  exact quadFold16_eq hp P hJ _ (by simp)

theorem htVerifyLayer_eq (hp : WF p) (P : Seed) (l : Fin 3) {tree leaf : Nat}
    (ht : tree < 2 ^ 22) (hf : leaf < 2 ^ 14) (d : Node) (sigma : ByteArray)
    (wsig : Fin 64 → Node) (hw : ∀ c : Fin 64, Blincs.node16 sigma c.val = ba (wsig c))
    (auth : List Node) (ha : auth.length < 16) :
    Blincs.htVerifyLayer p (ba P) (ba d) l.val tree leaf sigma (auth.map ba) =
      ba (merkleEval ((model p).htNode P l.val tree) 0 leaf
        (verifyWotsPk (model p) P l tree leaf d wsig) auth) := by
  unfold Blincs.htVerifyLayer
  rw [wotsVerifyPk_eq hp P l ht hf d sigma wsig hw]
  exact rootFromPath_eq _ _ (2 ^ 13)
    (fun hh u a b h1 h2 => htNode_eq hp P (by omega) ht h1 (by omega) a b) _ _ _ 0
    (by omega) (by omega)

theorem verifyCore_eq (hp : WF p) (PK sig X : ByteArray) (hPK : PK.size = 48)
    (hs : sig.size = 6656) (J : Nat) (fidx : Fin 16 → Nat)
    (hX : Blincs.parse X = (List.ofFn fidx, J)) (hJ : J < 2 ^ 30) (hf : ∀ i, fidx i < 2 ^ 11) :
    Blincs.verifyCore p PK X sig = true ↔
      verifyHtLayer (model p) (sl PK 0 32 (by omega)) J ⟨2, by decide⟩
        (verifyHtLayer (model p) (sl PK 0 32 (by omega)) J ⟨1, by decide⟩
          (verifyHtLayer (model p) (sl PK 0 32 (by omega)) J ⟨0, by decide⟩
            (verifyForsPk (model p) (sl PK 0 32 (by omega)) J fidx (decSig sig hs))
            (decSig sig hs)) (decSig sig hs)) (decSig sig hs) = sl PK 32 16 (by omega) := by
  unfold Blincs.verifyCore
  simp only [hX, List.foldl, Blincs.layerHeight, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd,
    Nat.reduceMul, Nat.reducePow, decide_eq_true_eq]
  have e1 : J / 256 / 256 = J / 65536 := by omega
  have e2 : J / 65536 / 16384 = 0 := by omega
  have e3 : J / 65536 % 16384 = J / 65536 := by omega
  rw [e1, e2, e3]
  have a0 : (List.map (fun j => Blincs.node16 (sig.extract 4128 4256) j) (List.range 8)) =
      ((decSig sig hs).htAuth ⟨0, by decide⟩).map ba :=
    map_range_eq _ (fun j : Fin 8 => sl sig (4128 + j.val * 16) 16 (by have := j.isLt; omega)) ba
      (fun j => by
        rw [node16_extract sig _ _ _ (by have := j.isLt; omega) (by omega)]
        exact congrArg ba (sl_congr sig (by omega) _))
  have a1 : (List.map (fun j => Blincs.node16 (sig.extract 5280 5408) j) (List.range 8)) =
      ((decSig sig hs).htAuth ⟨1, by decide⟩).map ba :=
    map_range_eq _ (fun j : Fin 8 => sl sig (5280 + j.val * 16) 16 (by have := j.isLt; omega)) ba
      (fun j => by
        rw [node16_extract sig _ _ _ (by have := j.isLt; omega) (by omega)]
        exact congrArg ba (sl_congr sig (by omega) _))
  have a2 : (List.map (fun j => Blincs.node16 (sig.extract 6432 6656) j) (List.range 14)) =
      ((decSig sig hs).htAuth ⟨2, by decide⟩).map ba :=
    map_range_eq _ (fun j : Fin 14 => sl sig (6432 + j.val * 16) 16 (by have := j.isLt; omega)) ba
      (fun j => by
        rw [node16_extract sig _ _ _ (by have := j.isLt; omega) (by omega)]
        exact congrArg ba (sl_congr sig (by omega) _))
  have w0 : ∀ c : Fin 64, Blincs.node16 (sig.extract 3104 4128) c.val =
      ba ((decSig sig hs).wotsSig ⟨0, by decide⟩ c) := fun c => by
    rw [node16_extract sig _ _ _ (by have := c.isLt; omega) (by omega)]
    exact congrArg ba (sl_congr sig (by omega) _)
  have w1 : ∀ c : Fin 64, Blincs.node16 (sig.extract 4256 5280) c.val =
      ba ((decSig sig hs).wotsSig ⟨1, by decide⟩ c) := fun c => by
    rw [node16_extract sig _ _ _ (by have := c.isLt; omega) (by omega)]
    exact congrArg ba (sl_congr sig (by omega) _)
  have w2 : ∀ c : Fin 64, Blincs.node16 (sig.extract 5408 6432) c.val =
      ba ((decSig sig hs).wotsSig ⟨2, by decide⟩ c) := fun c => by
    rw [node16_extract sig _ _ _ (by have := c.isLt; omega) (by omega)]
    exact congrArg ba (sl_congr sig (by omega) _)
  rw [a0, a1, a2, extract_eq_ba PK 0 32 32 rfl (by omega), extract_eq_ba PK 32 16 48 rfl (by omega),
    forsVerify_eq hp _ hJ fidx hf sig hs]
  have L0 := fun d => htVerifyLayer_eq hp (sl PK 0 32 (by omega)) ⟨0, by decide⟩
    (tree := J / 256) (leaf := J % 256) (by omega) (by omega) d _ _ w0 _
    (show ((decSig sig hs).htAuth ⟨0, by decide⟩).length < 16 by simp [decSig])
  have L1 := fun d => htVerifyLayer_eq hp (sl PK 0 32 (by omega)) ⟨1, by decide⟩
    (tree := J / 65536) (leaf := J / 256 % 256) (by omega) (by omega) d _ _ w1 _
    (show ((decSig sig hs).htAuth ⟨1, by decide⟩).length < 16 by simp [decSig])
  have L2 := fun d => htVerifyLayer_eq hp (sl PK 0 32 (by omega)) ⟨2, by decide⟩
    (tree := 0) (leaf := J / 65536) (by omega) (by omega) d _ _ w2 _
    (show ((decSig sig hs).htAuth ⟨2, by decide⟩).length < 16 by simp [decSig])
  rw [L0, L1, L2]
  unfold verifyHtLayer
  simp only [htTree, htLeaf, Nat.shiftRight_eq_div_pow, Nat.reducePow]
  exact ⟨fun h => ba_inj h, fun h => congrArg ba h⟩

/-! ## `Verify` -/

/-- Level 2 `verify` accepts exactly when the Level 1 byte verifier of `model p` accepts. -/
theorem verify_iff (hp : WF p) (PK M sig : ByteArray) (hM : M.size < 2 ^ 64) :
    Blincs.verify p PK M sig = true ↔
      verifyBytes (model p) concreteDecVK concreteDecSig PK.data.toList
        ⟨M.data.toList, by rw [length_data]; exact hM⟩ sig.data.toList := by
  unfold Blincs.verify verifyBytes
  by_cases hPK : PK.size = 48
  · by_cases hs : sig.size = 6656
    · have hvk : concreteDecVK PK.data.toList =
          some (sl PK 0 32 (by omega), sl PK 32 16 (by omega)) := by
        unfold concreteDecVK; simp only [length_data, hPK, ↓reduceDIte]; rfl
      rw [hvk, concreteDecSig_eq sig hs]
      simp only [hPK, hs, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
      rw [extract_eq_ba PK 0 32 32 rfl (by omega), extract_eq_ba sig 0 32 32 rfl (by omega)]
      have hX := parse_eq hp (sl PK 0 32 (by omega)) (sl sig 0 32 (by omega)) M
        ⟨M.data.toList, by rw [length_data]; exact hM⟩ rfl
      rw [verifyCore_eq hp PK sig _ hPK hs _ _ hX ((model p).hMsg_J_lt _ _ _)
        ((model p).hMsg_fidx_lt _ _ _)]
      exact ⟨fun h => ⟨decSig_wellFormed sig hs, h⟩, fun h => h.2⟩
    · have hd : concreteDecSig sig.data.toList = none := by
        unfold concreteDecSig; simp only [length_data, hs, ↓reduceDIte]
      rw [hd]
      cases concreteDecVK PK.data.toList <;> simp [hs]
  · have hd : concreteDecVK PK.data.toList = none := by
      unfold concreteDecVK; simp only [length_data, hPK, ↓reduceDIte]
    rw [hd]
    simp [hPK]

end BlincsSecurity
