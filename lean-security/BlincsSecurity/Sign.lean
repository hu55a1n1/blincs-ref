import SlincsV2Wire
import BlincsSecurity.KeyGen

/-! # Level 2 `signInternal` gives the Level 1 signature bytes -/

namespace BlincsSecurity
open SlincsV2EndToEnd SlincsV2Prob SlincsV2Prob.Sample SlincsV2Prob.Capped

variable {p : Blincs.Prims}

/-! ## Byte concatenation -/

theorem toList_foldl_append : ∀ (bs : List ByteArray) (acc : ByteArray),
    (bs.foldl (· ++ ·) acc).data.toList = acc.data.toList ++ (bs.map (·.data.toList)).flatten
  | [], acc => by simp
  | b :: bs, acc => by
    rw [List.foldl_cons, toList_foldl_append bs, toList_append]; simp

theorem toList_concat (bs : List ByteArray) :
    (Blincs.concat bs).data.toList = (bs.map (·.data.toList)).flatten := by
  rw [Blincs.concat, toList_foldl_append]; rfl

theorem toList_concat_ba {k : Nat} (l : List (Bytes k)) :
    (Blincs.concat (l.map ba)).data.toList = (l.map Subtype.val).flatten := by
  rw [toList_concat, List.map_map]; rfl

theorem map_toList_map_ba {k : Nat} (l : List (Bytes k)) :
    (l.map ba).map (fun x => x.data.toList) = l.map Subtype.val := by
  rw [List.map_map]; rfl

/-! ## Authentication paths -/

theorem xor_one (x : Nat) : x ^^^ 1 = if x % 2 = 0 then x + 1 else x - 1 := by
  have h1 : (x ^^^ 1) / 2 = x / 2 := by rw [Nat.xor_div_two]; simp
  have h2 := @Nat.xor_mod_two_eq_one x 1
  split <;> omega

theorem shr_succ (x j : Nat) : x >>> (j + 1) = (x / 2) >>> j := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ,
    Nat.mul_comm]

theorem authPath_from (levels : Array (Array ByteArray)) (Hn : Nat → Nat → Node → Node → Node)
    (leafN : Nat → Node) (H : Nat)
    (hspec : ∀ i, i ≤ H → ∀ u, u < 2 ^ (H - i) → levels[i]![u]! = ba (merkleBuild Hn leafN i u)) :
    ∀ n lvl idx, lvl + n ≤ H → idx < 2 ^ (H - lvl) →
      (List.range n).map (fun j => levels[lvl + j]![(idx >>> j) ^^^ 1]!) =
        (merkleAuthFrom Hn leafN lvl n idx).map ba
  | 0, _, _, _, _ => rfl
  | n + 1, lvl, idx, hl, hi => by
    have hpow : 2 ^ (H - lvl) = 2 * 2 ^ (H - (lvl + 1)) := by
      rw [show H - lvl = (H - (lvl + 1)) + 1 by omega, Nat.pow_succ]; omega
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [merkleAuthFrom, List.map_cons]
    congr 1
    · rw [Nat.add_zero, Nat.shiftRight_zero, xor_one]
      exact hspec lvl (by omega) _ (by split <;> omega)
    · have ih := authPath_from levels Hn leafN H hspec n (lvl + 1) (idx / 2) (by omega) (by omega)
      rw [← ih]
      apply List.map_congr_left
      intro j _
      show levels[lvl + (j + 1)]![(idx >>> (j + 1)) ^^^ 1]! = _
      rw [shr_succ, show lvl + (j + 1) = lvl + 1 + j by omega]

/-- The Level 2 authentication path is the Level 1 path. -/
theorem authPath_eq (levels : Array (Array ByteArray)) (Hn : Nat → Nat → Node → Node → Node)
    (leafN : Nat → Node) (H : Nat)
    (hspec : ∀ i, i ≤ H → ∀ u, u < 2 ^ (H - i) → levels[i]![u]! = ba (merkleBuild Hn leafN i u))
    (leaf : Nat) (hl : leaf < 2 ^ H) :
    Blincs.authPath levels leaf H = (merkleAuth Hn leafN H leaf).map ba := by
  have h := authPath_from levels Hn leafN H hspec H 0 leaf (by omega) (by simpa using hl)
  simp only [Nat.zero_add] at h
  exact h

/-! ## Dual secret generation -/

theorem dualSecrets_eq (n : Nat) (Q : Nat → ByteArray) (Q' : Nat → Seed)
    (h : ∀ pair, pair < n → Q pair = ba (Q' pair)) :
    Blincs.dualSecrets n Q = ((List.range (2 * n)).map fun c => ba (lane c (Q' (c / 2)))).toArray := by
  unfold Blincs.dualSecrets
  congr 1
  rw [← dualSecrets_list Q' n, List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro pair hm
  rw [h pair (List.mem_range.mp hm)]

/-! ## FORS signing -/

theorem getElem!_mapIdx_range (n : Nat) (f : Nat → ByteArray) (g : Nat → ByteArray → ByteArray)
    (u : Nat) (hu : u < n) : (((List.range n).map f).toArray.mapIdx g)[u]! = g u (f u) := by
  rw [getElem!_pos _ u (by simp; exact hu)]; simp

theorem forsSignTree_eq (hp : WF p) (sk P : Seed) {J : Nat} (hJ : J < 2 ^ 30) (i : Fin 16)
    {x : Nat} (hx : x < 2 ^ 11) :
    Blincs.forsSignTree p (ba sk) (ba P) J i.val x =
      (ba ((model p).prfFors sk J i x) ++ Blincs.concat ((buildForsAuthFromLeaves (model p) P
          (forsLeafHashesOf (model p) P ((model p).prfFors sk)) J i x).map ba),
       ba (buildForsTreeRootFromLeaves (model p) P
          (forsLeafHashesOf (model p) P ((model p).prfFors sk)) J i)) := by
  have hsec : Blincs.forsSecrets p (ba sk) J i.val =
      ((List.range 2048).map fun g => ba ((model p).prfFors sk J i g)).toArray := by
    unfold Blincs.forsSecrets
    exact dualSecrets_eq 1024 _ (fun pair => liftH p sk [] (SlincsV2S1.tForsPrf J i.val pair))
      (fun pair h => by
        rw [Blincs.Prims.xof32, H_eq hp, tFprf_eq hJ i.isLt h]; rfl)
  have hget : ∀ g, g < 2048 →
      (Blincs.forsSecrets p (ba sk) J i.val)[g]! = ba ((model p).prfFors sk J i g) := fun g hg => by
    rw [hsec, getElem!_pos _ g (by simp; exact hg)]; simp
  have hspec := merkleLevels_spec (Blincs.forsNode p (ba P) J i.val) ((model p).forsNode P J i.val)
    (forsLeafHashesOf (model p) P ((model p).prfFors sk) J i) 11
    (fun h u a b h0 h1 hu => forsNode_eq hp P hJ i.isLt (by omega)
      (Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) (by omega))) a b)
    ((Blincs.forsSecrets p (ba sk) J i.val).mapIdx fun g s => Blincs.forsLeaf p (ba P) J i.val g s)
    (by rw [hsec]; simp)
    (fun u hu => by
      have hu' : u < 2048 := by omega
      rw [hsec, getElem!_mapIdx_range 2048 _ _ u hu', forsLeaf_eq hp P hJ i.isLt hu]; rfl) 11
    (Nat.le_refl _)
  have hsp : ∀ i', i' ≤ 11 → ∀ u, u < 2 ^ (11 - i') → _ := fun i' hi' u hu => (hspec.2 i' hi').2 u hu
  unfold Blincs.forsSignTree
  simp only []
  rw [hget x (by omega), authPath_eq _ _ _ 11 hsp x hx, hsp 11 (Nat.le_refl _) 0 (by omega)]
  rfl

/-! ## WOTS-MT signing -/

theorem unrank_getElem (d : Node) (c : Fin 64) :
    (Blincs.wotsMtUnrank (ba d))[c.val]! = verStepOf (model p) d c := by
  have hlen : c.val < (wotsMtBytes d).length := by rw [wotsMtBytes_len]; exact c.isLt
  rw [unrankAgrees, verStepOf_eq]
  simp [getElem!_pos, hlen]

attribute [local irreducible] SlincsV2Prob.wotsMtBytes Blincs.wotsMtUnrank

/-- The Level 1 signature elements of one WOTS-MT instance. -/
def wsigOf (p : Blincs.Prims) (sk P : Seed) (l : Fin 3) (tree leaf : Nat) (d : Node) :
    Fin 64 → Node := fun c =>
  chainIter ((model p).wotsStep P l.val tree leaf c.val) 0 (cutPointOf (model p) d c)
    ((model p).prfWots sk l tree leaf c)

theorem wotsSignCapture_eq (hp : WF p) (sk P : Seed) (l : Fin 3) {tree leaf : Nat}
    (ht : tree < 2 ^ 22) (hf : leaf < 2 ^ 14) (d : Node) :
    Blincs.wotsSignCapture p (ba sk) (ba P) (ba d) l.val tree leaf =
      (ba (wotsPkDigitOblivious (model p) P ((model p).prfWots sk) l tree leaf),
       Blincs.concat ((List.ofFn (wsigOf p sk P l tree leaf d)).map ba)) := by
  have hl : l.val < 4 := by omega
  unfold Blincs.wotsSignCapture
  rw [wotsStarts_eq hp sk l ht hf]
  have h1 : ((List.ofFn fun c : Fin 64 => ba ((model p).prfWots sk l tree leaf c)).toArray.mapIdx
        fun c z => Blincs.wotsChain p (ba P) l.val tree leaf c z 0
          (4 - (Blincs.wotsMtUnrank (ba d))[c]!)) =
      ((List.ofFn (wsigOf p sk P l tree leaf d)).map ba).toArray := by
    rw [List.mapIdx_toArray, mapIdx_ofFn, List.map_ofFn]
    congr 2
    funext c
    have h4 := verStepOf_le4 (model p) d c
    rw [unrank_getElem (p := p) d c, wotsChain_eq hp P hl ht hf c.isLt _ _ _ (by omega)]
    rfl
  have h2 : (((List.ofFn (wsigOf p sk P l tree leaf d)).map ba).toArray.mapIdx fun c s =>
        Blincs.wotsChain p (ba P) l.val tree leaf c s (4 - (Blincs.wotsMtUnrank (ba d))[c]!)
          (Blincs.wotsMtUnrank (ba d))[c]!) =
      ((List.ofFn fun c : Fin 64 => chainIter ((model p).wotsStep P l.val tree leaf c.val) 0 4
        ((model p).prfWots sk l tree leaf c)).map ba).toArray := by
    rw [List.map_ofFn, List.mapIdx_toArray, mapIdx_ofFn, List.map_ofFn]
    congr 2
    funext c
    have h4 := verStepOf_le4 (model p) d c
    show Blincs.wotsChain p (ba P) l.val tree leaf c.val (ba (wsigOf p sk P l tree leaf d c)) _ _ = _
    rw [unrank_getElem (p := p) d c, wotsChain_eq hp P hl ht hf c.isLt _ _ _ (by omega)]
    show ba (chainIter _ (4 - verStepOf (model p) d c) (verStepOf (model p) d c)
      (chainIter _ 0 (4 - verStepOf (model p) d c) _)) = ba (chainIter _ 0 4 _)
    have e := chainIter_split ((model p).wotsStep P l.val tree leaf c.val) 0
      (4 - verStepOf (model p) d c) (verStepOf (model p) d c) ((model p).prfWots sk l tree leaf c)
    rw [Nat.zero_add, show 4 - verStepOf (model p) d c + verStepOf (model p) d c = 4 by omega] at e
    rw [e]
  simp only [h1, h2, List.toList_toArray]
  rw [quadFold64_eq hp P hl ht hf _ (by simp)]
  rfl

/-- The leaves that Level 2 builds for a subtree are the Level 1 WOTS-MT public keys. -/
theorem htLeaves_spec (hp : WF p) (sk P : Seed) (l : Fin 3) {tree : Nat} (ht : tree < 2 ^ 22)
    (cur : Node) (base count leaf : Nat) (hb : base + count ≤ 2 ^ 14) (hf : leaf < 2 ^ 14) :
    ∃ leaves, Blincs.htLeaves p (ba sk) (ba P) (ba cur) l.val tree base count leaf =
        (leaves, Blincs.concat ((List.ofFn (wsigOf p sk P l tree leaf cur)).map ba)) ∧
      leaves.size = count ∧
      ∀ u, u < count → leaves[u]! =
        ba (wotsPkDigitOblivious (model p) P ((model p).prfWots sk) l tree (base + u)) := by
  unfold Blincs.htLeaves
  rw [wotsSignCapture_eq hp sk P l ht hf cur]
  refine ⟨_, rfl, by simp, fun u hu => ?_⟩
  rw [getElem!_pos _ u (by simpa using hu), Array.getElem_ofFn]
  by_cases h : base + u = leaf
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    exact wotsPk_eq hp sk P l ht (by omega)

/-- One Level 2 signing layer (`ℓ = 0, 1`). -/
theorem htSignLayer_eq (hp : WF p) (sk P : Seed) (l : Fin 3) {tree leaf : Nat} (ht : tree < 2 ^ 22)
    (hf : leaf < 2 ^ 8) (cur : Node) :
    Blincs.htSignLayer p (ba sk) (ba P) (ba cur) l.val tree leaf =
      (Blincs.concat ((List.ofFn (wsigOf p sk P l tree leaf cur)).map ba) ++
        Blincs.concat ((merkleAuth ((model p).htNode P l.val tree)
          (fun lf => wotsPkDigitOblivious (model p) P ((model p).prfWots sk) l tree lf) 8 leaf).map ba),
       ba (merkleBuild ((model p).htNode P l.val tree)
          (fun lf => wotsPkDigitOblivious (model p) P ((model p).prfWots sk) l tree lf) 8 0)) := by
  obtain ⟨leaves, he, hs, hlv⟩ := htLeaves_spec hp sk P l ht cur 0 256 leaf (by omega) (by omega)
  unfold Blincs.htSignLayer
  rw [he]
  have hspec := merkleLevels_spec (Blincs.htNode p (ba P) l.val tree) ((model p).htNode P l.val tree)
    (fun lf => wotsPkDigitOblivious (model p) P ((model p).prfWots sk) l tree lf) 8
    (fun h u a b h0 h1 hu => htNode_eq hp P (by omega) ht (by omega)
      (Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) (by omega))) a b)
    leaves hs (fun u hu => by have := hlv u hu; rwa [Nat.zero_add] at this) 8 (Nat.le_refl _)
  have hsp : ∀ i', i' ≤ 8 → ∀ u, u < 2 ^ (8 - i') → _ := fun i' hi' u hu => (hspec.2 i' hi').2 u hu
  simp only []
  rw [authPath_eq _ _ _ 8 hsp leaf hf, hsp 8 (Nat.le_refl _) 0 (by omega)]

/-! ## `Sign_internal` -/

/-- The Level 1 WOTS-MT public key function of the seed `sk`. -/
abbrev wpkOf (p : Blincs.Prims) (sk P : Seed) (l : Fin 3) (tree : Nat) : Nat → Node :=
  fun lf => wotsPkDigitOblivious (model p) P ((model p).prfWots sk) l tree lf

/-- The Level 1 FORS leaf values of the seed `sk`. -/
abbrev flvOf (p : Blincs.Prims) (sk P : Seed) : Nat → Fin 16 → Nat → Node :=
  forsLeafHashesOf (model p) P ((model p).prfFors sk)

theorem forsSign_eq (hp : WF p) (sk P : Seed) {J : Nat} (hJ : J < 2 ^ 30) (fidx : Fin 16 → Nat)
    (hf : ∀ i, fidx i < 2 ^ 11) :
    Blincs.forsSign p (ba sk) (ba P) J (List.ofFn fidx) =
      (Blincs.concat (List.ofFn fun i : Fin 16 => ba ((model p).prfFors sk J i (fidx i)) ++
          Blincs.concat ((buildForsAuthFromLeaves (model p) P (flvOf p sk P) J i (fidx i)).map ba)),
       ba (buildForsPkFromLeaves (model p) P (flvOf p sk P) J)) := by
  unfold Blincs.forsSign
  rw [mapIdx_ofFn]
  have he : (List.ofFn fun i : Fin 16 => Blincs.forsSignTree p (ba sk) (ba P) J i.val (fidx i)) =
      List.ofFn fun i : Fin 16 => (ba ((model p).prfFors sk J i (fidx i)) ++
          Blincs.concat ((buildForsAuthFromLeaves (model p) P (flvOf p sk P) J i (fidx i)).map ba),
        ba (buildForsTreeRootFromLeaves (model p) P (flvOf p sk P) J i)) := by
    exact congrArg List.ofFn (funext fun i => forsSignTree_eq hp sk P hJ i (hf i))
  simp only [he, List.map_ofFn, Function.comp_def]
  have hr : (List.ofFn fun i : Fin 16 =>
      ba (buildForsTreeRootFromLeaves (model p) P (flvOf p sk P) J i)) =
      (List.ofFn fun i : Fin 16 =>
        buildForsTreeRootFromLeaves (model p) P (flvOf p sk P) J i).map ba := List.map_ofFn.symm
  rw [hr, quadFold16_eq hp P hJ _ (by simp)]
  rfl

theorem signLayer2_none_eq (hp : WF p) (sk P : Seed) (cur : Node) {leaf2 : Nat}
    (hf : leaf2 < 2 ^ 14) :
    Blincs.signLayer2 p (ba sk) (ba P) (ba (keyGenTopG0 (model p) P ((model p).prfWots sk)))
        (ba cur) leaf2 none =
      some (Blincs.concat ((List.ofFn (wsigOf p sk P ⟨2, by decide⟩ 0 leaf2 cur)).map ba) ++
        Blincs.concat ((merkleAuth ((model p).htNode P 2 0)
          (wpkOf p sk P ⟨2, by decide⟩ 0) 14 leaf2).map ba)) := by
  obtain ⟨leaves, he, hs, hlv⟩ := htLeaves_spec hp sk P ⟨2, by decide⟩ (tree := 0) (by omega) cur
    0 (2 ^ 14) leaf2 (by omega) hf
  unfold Blincs.signLayer2
  simp only []
  rw [he]
  have hspec := merkleLevels_spec (Blincs.htNode p (ba P) 2 0) ((model p).htNode P 2 0)
    (wpkOf p sk P ⟨2, by decide⟩ 0) 14
    (fun h u a b h0 h1 hu => htNode_eq hp P (by omega) (by omega) (by omega)
      (Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) (by omega))) a b)
    leaves hs (fun u hu => by have := hlv u hu; rwa [Nat.zero_add] at this) 14 (Nat.le_refl _)
  have hsp : ∀ i', i' ≤ 14 → ∀ u, u < 2 ^ (14 - i') → _ := fun i' hi' u hu => (hspec.2 i' hi').2 u hu
  simp only []
  rw [authPath_eq _ _ _ 14 hsp leaf2 hf, hsp 14 (Nat.le_refl _) 0 (by omega)]
  have : ba (merkleBuild ((model p).htNode P 2 0) (wpkOf p sk P ⟨2, by decide⟩ 0) 14 0) =
      ba (keyGenTopG0 (model p) P ((model p).prfWots sk)) := rfl
  simp only [this, ↓reduceIte]

/-- The Level 1 verifier accepts the Level 1 signature under the Level 1 public key. -/
theorem honest_verify (sk P r : Seed) (m : Msg) :
    slincsVerify (model p) (P, keyGenTopG0 (model p) P ((model p).prfWots sk)) m
      (signLazyG0 (model p) P ((model p).prfFors sk) ((model p).prfWots sk) r m) := by
  let uc : UserCoins Node := ⟨(model p).prfFors sk, (model p).prfWots sk,
    fun _ _ _ _ => bytesZero 16, fun _ _ _ _ => bytesZero 16, fun _ _ _ _ => bytesZero 16⟩
  have h : slincsVerify (model p)
      (P, buildHtRoot2 (model p) P (forsLeafHashesOf (model p) P uc.forsSk) uc 0) m
      (signHybrid (model p) P uc 0 r m) := signHybrid_verify_true (model p) P uc 0 r m
  rw [← signLazyG0_eq_full (model p) P uc r m, ← keyGenTopG0_eq_full (model p) P uc] at h
  exact h

theorem salt_eq (hp : WF p) (sk P opt : Seed) (M : ByteArray) (m : Msg)
    (hM : M.data.toList = m.val) :
    Blincs.salt p (ba sk) (ba P) (ba opt) M =
      ba ((model p).prfMsg ((model p).prfSkPrf sk P) opt m) := by
  simp only [Blincs.salt, Blincs.skPrf, Blincs.Prims.xof32, H_eq hp, D_eq hp, data_ba, tSkPrf_eq,
    tKdfSalt_eq, hM]
  rfl

theorem guard_pos {c : Prop} [Decidable c] (h : c) : (guard c : Option Unit) = some () := by
  simp [guard, h]

theorem some_bind' {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := by
  have h : ∀ o : Option α, o = some a → (o >>= f) = f a := by
    intro o ho; subst ho; rfl
  exact h _ rfl

theorem pure_bind' {α β : Type} (a : α) (f : α → Option β) : (pure a >>= f) = f a :=
  some_bind' a f

/-- `Sign_internal` with no cache gives its signature when each check passes. -/
theorem signInternal_of (kp PK opt M : ByteArray) (hkp : kp.size = 64)
    (ho : opt.size = 32) (hpk : PK.size = 48) (hM : M.size < 2 ^ 64)
    (h3 : PK.extract 0 32 = kp.extract 32 64) (l2 : ByteArray)
    (hl2 : Blincs.signLayer2 p (kp.extract 0 32) (kp.extract 32 64) (PK.extract 32 48)
      ((Blincs.signLower p (kp.extract 0 32) (kp.extract 32 64)
        (Blincs.parse (Blincs.hMsg p (kp.extract 32 64)
          (Blincs.salt p (kp.extract 0 32) (kp.extract 32 64) opt M) M)).1
        (Blincs.parse (Blincs.hMsg p (kp.extract 32 64)
          (Blincs.salt p (kp.extract 0 32) (kp.extract 32 64) opt M) M)).2).2.1.getD 2
        ByteArray.empty)
      (Blincs.signLower p (kp.extract 0 32) (kp.extract 32 64)
        (Blincs.parse (Blincs.hMsg p (kp.extract 32 64)
          (Blincs.salt p (kp.extract 0 32) (kp.extract 32 64) opt M) M)).1
        (Blincs.parse (Blincs.hMsg p (kp.extract 32 64)
          (Blincs.salt p (kp.extract 0 32) (kp.extract 32 64) opt M) M)).2).2.2 none = some l2)
    (hv : Blincs.verifyCore p PK (Blincs.hMsg p (kp.extract 32 64)
        (Blincs.salt p (kp.extract 0 32) (kp.extract 32 64) opt M) M)
      (Blincs.salt p (kp.extract 0 32) (kp.extract 32 64) opt M ++
        (Blincs.signLower p (kp.extract 0 32) (kp.extract 32 64)
          (Blincs.parse (Blincs.hMsg p (kp.extract 32 64)
            (Blincs.salt p (kp.extract 0 32) (kp.extract 32 64) opt M) M)).1
          (Blincs.parse (Blincs.hMsg p (kp.extract 32 64)
            (Blincs.salt p (kp.extract 0 32) (kp.extract 32 64) opt M) M)).2).1 ++ l2) = true) :
    Blincs.signInternal p kp PK opt M =
      some (Blincs.salt p (kp.extract 0 32) (kp.extract 32 64) opt M ++
        (Blincs.signLower p (kp.extract 0 32) (kp.extract 32 64)
          (Blincs.parse (Blincs.hMsg p (kp.extract 32 64)
            (Blincs.salt p (kp.extract 0 32) (kp.extract 32 64) opt M) M)).1
          (Blincs.parse (Blincs.hMsg p (kp.extract 32 64)
            (Blincs.salt p (kp.extract 0 32) (kp.extract 32 64) opt M) M)).2).1 ++ l2) := by
  have g1 : kp.size = 64 ∧ opt.size = 32 ∧ PK.size = 48 ∧ M.size < 2 ^ 64 := ⟨hkp, ho, hpk, hM⟩
  unfold Blincs.signInternal
  rw [guard_pos g1, some_bind']
  simp only []
  rw [guard_pos h3, some_bind']
  simp only [pure_bind']
  rw [hl2, some_bind', guard_pos hv, some_bind']
  rfl

/-- The bytes `σ ∥ auth` of one hypertree layer of height `h`. -/
def layerBytes (p : Blincs.Prims) (sk P : Seed) (l : Fin 3) (tree leaf : Nat) (cur : Node)
    (h : Nat) : ByteArray :=
  Blincs.concat ((List.ofFn (wsigOf p sk P l tree leaf cur)).map ba) ++
    Blincs.concat ((merkleAuth ((model p).htNode P l.val tree) (wpkOf p sk P l tree) h leaf).map ba)

/-- The bytes of the FORS section. -/
def forsBytes (p : Blincs.Prims) (sk P : Seed) (J : Nat) (fidx : Fin 16 → Nat) : ByteArray :=
  Blincs.concat (List.ofFn fun i : Fin 16 => ba ((model p).prfFors sk J i (fidx i)) ++
    Blincs.concat ((buildForsAuthFromLeaves (model p) P (flvOf p sk P) J i (fidx i)).map ba))

/-- The root of the subtree `(ℓ, tree)` for `ℓ = 0, 1`. -/
abbrev rootOf (p : Blincs.Prims) (sk P : Seed) (l : Fin 3) (tree : Nat) : Node :=
  merkleBuild ((model p).htNode P l.val tree) (wpkOf p sk P l tree) 8 0

theorem signLower_eq (hp : WF p) (sk P : Seed) {J : Nat} (hJ : J < 2 ^ 30) (fidx : Fin 16 → Nat)
    (hf : ∀ i, fidx i < 2 ^ 11) :
    Blincs.signLower p (ba sk) (ba P) (List.ofFn fidx) J =
      (forsBytes p sk P J fidx ++
        layerBytes p sk P ⟨0, by decide⟩ (J / 256) (J % 256)
          (buildForsPkFromLeaves (model p) P (flvOf p sk P) J) 8 ++
        layerBytes p sk P ⟨1, by decide⟩ (J / 256 / 256) (J / 256 % 256)
          (rootOf p sk P ⟨0, by decide⟩ (J / 256)) 8,
       [ba (buildForsPkFromLeaves (model p) P (flvOf p sk P) J),
        ba (rootOf p sk P ⟨0, by decide⟩ (J / 256)),
        ba (rootOf p sk P ⟨1, by decide⟩ (J / 256 / 256))],
       J / 256 / 256) := by
  have L0 : ∀ cur : Node, Blincs.htSignLayer p (ba sk) (ba P) (ba cur) 0 (J / 256) (J % 256) =
      (layerBytes p sk P ⟨0, by decide⟩ (J / 256) (J % 256) cur 8,
       ba (rootOf p sk P ⟨0, by decide⟩ (J / 256))) :=
    fun cur => htSignLayer_eq hp sk P ⟨0, by decide⟩ (by omega) (by omega) cur
  have L1 : ∀ cur : Node, Blincs.htSignLayer p (ba sk) (ba P) (ba cur) 1 (J / 256 / 256)
      (J / 256 % 256) =
      (layerBytes p sk P ⟨1, by decide⟩ (J / 256 / 256) (J / 256 % 256) cur 8,
       ba (rootOf p sk P ⟨1, by decide⟩ (J / 256 / 256))) :=
    fun cur => htSignLayer_eq hp sk P ⟨1, by decide⟩ (by omega) (by omega) cur
  unfold Blincs.signLower
  rw [forsSign_eq hp sk P hJ fidx hf]
  simp only []
  rw [L0]
  simp only []
  rw [L1]
  rfl

theorem layout (sk P r : Seed) (m : Msg) :
    (ba r ++ (forsBytes p sk P ((model p).hMsg P r m).1 ((model p).hMsg P r m).2 ++
        layerBytes p sk P ⟨0, by decide⟩ (((model p).hMsg P r m).1 / 256)
          (((model p).hMsg P r m).1 % 256)
          (buildForsPkFromLeaves (model p) P (flvOf p sk P) ((model p).hMsg P r m).1) 8 ++
        layerBytes p sk P ⟨1, by decide⟩ (((model p).hMsg P r m).1 / 256 / 256)
          (((model p).hMsg P r m).1 / 256 % 256)
          (rootOf p sk P ⟨0, by decide⟩ (((model p).hMsg P r m).1 / 256)) 8) ++
      layerBytes p sk P ⟨2, by decide⟩ 0 (((model p).hMsg P r m).1 / 256 / 256)
        (rootOf p sk P ⟨1, by decide⟩ (((model p).hMsg P r m).1 / 256 / 256)) 14) =
      ofList (concreteEncSig
        (signLazyG0 (model p) P ((model p).prfFors sk) ((model p).prfWots sk) r m)) := by
  apply ByteArray.ext; apply Array.ext'
  show _ = concreteEncSig _
  generalize hJ : ((model p).hMsg P r m).1 = J
  unfold concreteEncSig concatFinBytes signLazyG0 forsBytes layerBytes
  simp only [toList_append, toList_concat, map_toList_map_ba, data_ba, List.map_ofFn,
    Function.comp_def, List.append_assoc, hJ, htTree, htLeaf, Nat.shiftRight_eq_div_pow,
    Nat.reducePow, Nat.div_div_eq_div_mul, Nat.reduceMul]
  rfl

/-- Level 2 `signInternal` with no cache, on the seed `sk ∥ P` and its public key, gives the
Level 1 signature bytes. -/
theorem signInternal_core (hp : WF p) (sk P opt : Seed) (m : Msg) (M : ByteArray)
    (hM : M.data.toList = m.val) :
    Blincs.signInternal p (ba sk ++ ba P)
        (ba P ++ ba (keyGenTopG0 (model p) P ((model p).prfWots sk))) (ba opt) M =
      some (ofList (concreteEncSig (signLazyG0 (model p) P ((model p).prfFors sk)
        ((model p).prfWots sk) ((model p).prfMsg ((model p).prfSkPrf sk P) opt m) m))) := by
  have e1 : (ba sk ++ ba P).extract 0 32 = ba sk :=
    ByteArray.extract_append_eq_left (by rw [size_ba])
  have e2 : (ba sk ++ ba P).extract 32 64 = ba P :=
    ByteArray.extract_append_eq_right (by rw [size_ba]) (by rw [size_ba, size_ba])
  have hs : (ba sk ++ ba P).size = 64 := by rw [ByteArray.size_append, size_ba, size_ba]
  have k1 : (ba P ++ ba (keyGenTopG0 (model p) P ((model p).prfWots sk))).extract 0 32 = ba P :=
    ByteArray.extract_append_eq_left (by rw [size_ba])
  have k2 : (ba P ++ ba (keyGenTopG0 (model p) P ((model p).prfWots sk))).extract 32 48 =
      ba (keyGenTopG0 (model p) P ((model p).prfWots sk)) :=
    ByteArray.extract_append_eq_right (by rw [size_ba]) (by rw [size_ba, size_ba])
  have hk : (ba P ++ ba (keyGenTopG0 (model p) P ((model p).prfWots sk))).size = 48 := by
    rw [ByteArray.size_append, size_ba, size_ba]
  have hMs : M.size < 2 ^ 64 := by rw [← length_data, hM]; exact m.property
  generalize hr : (model p).prfMsg ((model p).prfSkPrf sk P) opt m = r
  have hsalt := salt_eq hp sk P opt M m hM
  rw [hr] at hsalt
  have hX := parse_eq hp P r M m hM
  have hJ := (model p).hMsg_J_lt P r m
  have hf := (model p).hMsg_fidx_lt P r m
  have hlow := signLower_eq hp sk P hJ _ hf
  have hl2 := signLayer2_none_eq hp sk P
    (rootOf p sk P ⟨1, by decide⟩ (((model p).hMsg P r m).1 / 256 / 256))
    (show ((model p).hMsg P r m).1 / 256 / 256 < 2 ^ 14 by omega)
  have hlay := layout (p := p) sk P r m
  have hwf := honest_verify (p := p) sk P r m
  have hsz : (ofList (concreteEncSig (signLazyG0 (model p) P ((model p).prfFors sk)
      ((model p).prfWots sk) r m))).size = 6656 := by
    rw [← length_data]; exact concreteEncSig_len _ hwf.1.1 (hwf.1.2 0) (hwf.1.2 1) (hwf.1.2 2)
  have hP : sl (ba P ++ ba (keyGenTopG0 (model p) P ((model p).prfWots sk))) 0 32
      (by rw [hk]; omega) = P := ba_inj ((extract_eq_ba _ 0 32 32 rfl _).symm.trans k1)
  have hR : sl (ba P ++ ba (keyGenTopG0 (model p) P ((model p).prfWots sk))) 32 16
      (by rw [hk]; omega) = keyGenTopG0 (model p) P ((model p).prfWots sk) :=
    ba_inj ((extract_eq_ba _ 32 16 48 rfl _).symm.trans k2)
  have hdec : decSig _ hsz = signLazyG0 (model p) P ((model p).prfFors sk)
      ((model p).prfWots sk) r m :=
    Option.some.inj ((concreteDecSig_eq _ hsz).symm.trans (SlincsV2Prob.Wire.sig_rt _ hwf.1))
  have hv := (verifyCore_eq hp _ _ _ hk hsz _ _ hX hJ hf).mpr (by
    rw [hP, hR, hdec]; exact hwf.2)
  have key := signInternal_of (p := p) (ba sk ++ ba P)
    (ba P ++ ba (keyGenTopG0 (model p) P ((model p).prfWots sk))) (ba opt) M hs (size_ba _) hk hMs
    (k1.trans e2.symm)
    (layerBytes p sk P ⟨2, by decide⟩ 0 (((model p).hMsg P r m).1 / 256 / 256)
      (rootOf p sk P ⟨1, by decide⟩ (((model p).hMsg P r m).1 / 256 / 256)) 14)
  rw [e1, e2, k2, hsalt] at key
  simp only [hX, hlow, List.getD_cons_succ, List.getD_cons_zero] at key
  rw [hlay] at key
  exact key hl2 hv

end BlincsSecurity
