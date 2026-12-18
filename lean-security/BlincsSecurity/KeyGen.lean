import BlincsSecurity.Verify

/-! # Level 2 `keyGenInternal` gives the Level 1 public key -/

namespace BlincsSecurity
open SlincsV2EndToEnd SlincsV2Prob SlincsV2Prob.Sample SlincsV2Prob.Capped

variable {p : Blincs.Prims}

/-! ## Merkle tree levels -/

theorem getElem!_push_lt' {α : Type} [Inhabited α] (xs : Array α) (x : α) (i : Nat)
    (h : i < xs.size) : (xs.push x)[i]! = xs[i]! := by
  rw [getElem!_pos (xs.push x) i (by simp; omega), getElem!_pos xs i h, Array.getElem_push_lt h]

theorem getElem!_push_eq' {α : Type} [Inhabited α] (xs : Array α) (x : α) (i : Nat)
    (h : i = xs.size) : (xs.push x)[i]! = x := by
  subst h
  rw [getElem!_pos (xs.push x) xs.size (by simp), Array.getElem_push_eq]

/-- Entry `i` of the Level 2 tree levels holds the Level 1 nodes of height `i`. -/
theorem merkleLevels_spec (node : Nat → Nat → ByteArray → ByteArray)
    (Hn : Nat → Nat → Node → Node → Node) (leafN : Nat → Node) (H : Nat)
    (hnode : ∀ h u a b, 0 < h → h ≤ H → u < 2 ^ (H - h) →
      node h u (ba a ++ ba b) = ba (Hn h u a b))
    (leaves : Array ByteArray) (hsz : leaves.size = 2 ^ H)
    (hl : ∀ u, u < 2 ^ H → leaves[u]! = ba (leafN u)) :
    ∀ j, j ≤ H → (Blincs.merkleLevels node leaves j).size = j + 1 ∧
      ∀ i, i ≤ j → ((Blincs.merkleLevels node leaves j)[i]!).size = 2 ^ (H - i) ∧
        ∀ u, u < 2 ^ (H - i) →
          (Blincs.merkleLevels node leaves j)[i]![u]! = ba (merkleBuild Hn leafN i u)
  | 0, _ => by
    refine ⟨rfl, fun i hi => ?_⟩
    have : i = 0 := by omega
    subst this
    exact ⟨hsz, fun u hu => hl u hu⟩
  | j + 1, hj => by
    obtain ⟨s, ih⟩ := merkleLevels_spec node Hn leafN H hnode leaves hsz hl j (by omega)
    obtain ⟨sj, ej⟩ := ih j (Nat.le_refl _)
    have hpow : 2 ^ (H - j) = 2 * 2 ^ (H - (j + 1)) := by
      rw [show H - j = (H - (j + 1)) + 1 by omega, Nat.pow_succ]; omega
    simp only [Blincs.merkleLevels]
    refine ⟨by simp [s], fun i hi => ?_⟩
    by_cases hij : i ≤ j
    · rw [getElem!_push_lt' _ _ i (by omega)]; exact ih i hij
    · have : i = j + 1 := by omega
      subst this
      rw [getElem!_push_eq' _ _ (j + 1) s.symm]
      have hs : (Blincs.merkleNext node (j + 1)
          (Blincs.merkleLevels node leaves j)[j]!).size = 2 ^ (H - (j + 1)) := by
        simp [Blincs.merkleNext, sj]; omega
      refine ⟨hs, fun u hu => ?_⟩
      rw [getElem!_pos _ u (by rw [hs]; exact hu)]
      simp only [Blincs.merkleNext, Array.getElem_ofFn]
      rw [(ej (2 * u) (by omega)), (ej (2 * u + 1) (by omega)), hnode _ _ _ _ (by omega) hj hu]
      rfl

/-! ## WOTS-MT public key from the secret seed -/

theorem dualSecrets_list (Q' : Nat → Seed) : ∀ n : Nat,
    ((List.range n).flatMap fun pair =>
      [(ba (Q' pair)).extract 0 16, (ba (Q' pair)).extract 16 32]) =
    (List.range (2 * n)).map fun c => ba (lane c (Q' (c / 2)))
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, dualSecrets_list Q' n,
      show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ, List.range_succ,
      List.map_append, List.map_append, List.append_assoc]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, ba_halves_fst, ba_halves_snd, lane]
    rw [show 2 * n % 2 = 0 by omega, show (2 * n + 1) % 2 = 1 by omega,
      show 2 * n / 2 = n by omega, show (2 * n + 1) / 2 = n by omega]
    rfl

theorem wotsStarts_eq (hp : WF p) (sk : Seed) (l : Fin 3) {tree leaf : Nat} (ht : tree < 2 ^ 22)
    (hf : leaf < 2 ^ 14) :
    Blincs.wotsStarts p (ba sk) l.val tree leaf =
      (List.ofFn fun c : Fin 64 => ba ((model p).prfWots sk l tree leaf c)).toArray := by
  unfold Blincs.wotsStarts Blincs.dualSecrets
  have hq : ∀ pair, pair < 32 →
      p.xof32 (ba sk) ByteArray.empty (Blincs.tWprf l.val tree leaf pair) =
        ba (liftH p sk [] (SlincsV2S1.tWotsPrf l.val tree leaf pair)) := fun pair h => by
    rw [Blincs.Prims.xof32, H_eq hp, tWprf_eq (by omega) ht hf h]; rfl
  congr 1
  have e : ((List.range 32).flatMap fun pair =>
      [(p.xof32 (ba sk) ByteArray.empty (Blincs.tWprf l.val tree leaf pair)).extract 0 16,
       (p.xof32 (ba sk) ByteArray.empty (Blincs.tWprf l.val tree leaf pair)).extract 16 32]) =
      ((List.range 32).flatMap fun pair =>
      [(ba (liftH p sk [] (SlincsV2S1.tWotsPrf l.val tree leaf pair))).extract 0 16,
       (ba (liftH p sk [] (SlincsV2S1.tWotsPrf l.val tree leaf pair))).extract 16 32]) := by
    rw [List.flatMap_def, List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro pair hm
    rw [hq pair (List.mem_range.mp hm)]
  rw [e, dualSecrets_list (fun pair => liftH p sk [] (SlincsV2S1.tWotsPrf l.val tree leaf pair)) 32]
  rw [show (List.ofFn fun c : Fin 64 => ba ((model p).prfWots sk l tree leaf c)) =
    (List.ofFn fun c : Fin 64 => (model p).prfWots sk l tree leaf c).map ba from
    List.map_ofFn.symm]
  exact map_range_eq _ _ ba (fun c => rfl)

theorem wotsPk_eq (hp : WF p) (sk P : Seed) (l : Fin 3) {tree leaf : Nat} (ht : tree < 2 ^ 22)
    (hf : leaf < 2 ^ 14) :
    Blincs.wotsPk p (ba sk) (ba P) l.val tree leaf =
      ba (wotsPkDigitOblivious (model p) P ((model p).prfWots sk) l tree leaf) := by
  unfold Blincs.wotsPk wotsPkDigitOblivious
  rw [wotsStarts_eq hp sk l ht hf]
  have he : ((List.ofFn fun c : Fin 64 => ba ((model p).prfWots sk l tree leaf c)).toArray.mapIdx
        fun c z => Blincs.wotsChain p (ba P) l.val tree leaf c z 0 4) =
      ((List.ofFn fun c : Fin 64 => chainIter ((model p).wotsStep P l.val tree leaf c.val) 0 4
        ((model p).prfWots sk l tree leaf c)).map ba).toArray := by
    rw [List.mapIdx_toArray, mapIdx_ofFn, List.map_ofFn]
    congr 2
    funext c
    exact wotsChain_eq hp P (by omega) ht hf c.isLt 4 0 _ (by omega)
  simp only [he]
  exact quadFold64_eq hp P (by omega) ht hf _ (by simp)

/-! ## `KeyGen_internal` -/

/-- The root of the Level 2 layer-2 tree is the Level 1 top root. -/
theorem layer2Root_eq (hp : WF p) (sk P : Seed) :
    (Blincs.layer2Tree p (ba sk) (ba P))[14]![0]! =
      ba (keyGenTopG0 (model p) P ((model p).prfWots sk)) := by
  unfold Blincs.layer2Tree keyGenTopG0
  have h := merkleLevels_spec (Blincs.htNode p (ba P) 2 0) ((model p).htNode P 2 0)
    (fun lf => wotsPkDigitOblivious (model p) P ((model p).prfWots sk) ⟨2, by decide⟩ 0 lf) 14
    (fun h u a b h0 h1 hu => htNode_eq hp P (by omega) (by omega) (by omega)
      (Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) (by omega))) a b)
    (Array.ofFn (n := 2 ^ 14) fun leaf => Blincs.wotsPk p (ba sk) (ba P) 2 0 leaf.val)
    (by simp) (fun u hu => by
      rw [getElem!_pos _ u (by simp; exact hu), Array.getElem_ofFn]
      exact wotsPk_eq hp sk P ⟨2, by decide⟩ (by omega) hu) 14 (Nat.le_refl _)
  exact (h.2 14 (Nat.le_refl _)).2 0 (by omega)

/-- Level 2 `keyGenInternal` on the seed `sk ∥ P` gives the Level 1 public key bytes. -/
theorem keyGenInternal_pk (hp : WF p) (sk P : Seed) (hmin : Nat) :
    (Blincs.keyGenInternal p (ba sk ++ ba P) hmin).map (·.1) =
      some (ofList (concreteEncVK (P, keyGenTopG0 (model p) P ((model p).prfWots sk)))) := by
  have e1 : (ba sk ++ ba P).extract 0 32 = ba sk :=
    ByteArray.extract_append_eq_left (by rw [size_ba])
  have e2 : (ba sk ++ ba P).extract 32 64 = ba P :=
    ByteArray.extract_append_eq_right (by rw [size_ba]) (by rw [size_ba, size_ba])
  have hs : (ba sk ++ ba P).size = 64 := by rw [ByteArray.size_append, size_ba, size_ba]
  unfold Blincs.keyGenInternal
  simp only [hs, ne_eq, not_true_eq_false, ↓reduceIte, e1, e2, Option.map_some, layer2Root_eq hp]
  congr 1

end BlincsSecurity
