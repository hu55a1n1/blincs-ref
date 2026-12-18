import BlincsSecurity.Sign

/-! # `Sign_internal` with a layer-2 cache from `KeyGen_internal` -/

namespace BlincsSecurity
open SlincsV2EndToEnd SlincsV2Prob SlincsV2Prob.Sample SlincsV2Prob.Capped

variable {p : Blincs.Prims}

/-! ## Paths and subtrees of a Level 1 Merkle tree -/

theorem authFrom_gen (nd : Nat → Nat → ByteArray) (Hn : Nat → Nat → Node → Node → Node)
    (leafN : Nat → Node) (lo H : Nat)
    (hspec : ∀ i, lo ≤ i → i ≤ H → ∀ u, u < 2 ^ (H - i) → nd i u = ba (merkleBuild Hn leafN i u)) :
    ∀ n lvl idx, lo ≤ lvl → lvl + n ≤ H → idx < 2 ^ (H - lvl) →
      (List.range n).map (fun j => nd (lvl + j) ((idx >>> j) ^^^ 1)) =
        (merkleAuthFrom Hn leafN lvl n idx).map ba
  | 0, _, _, _, _, _ => rfl
  | n + 1, lvl, idx, h0, hl, hi => by
    have hpow : 2 ^ (H - lvl) = 2 * 2 ^ (H - (lvl + 1)) := by
      rw [show H - lvl = (H - (lvl + 1)) + 1 by omega, Nat.pow_succ]; omega
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [merkleAuthFrom, List.map_cons]
    congr 1
    · rw [Nat.add_zero, Nat.shiftRight_zero, xor_one]
      exact hspec lvl h0 (by omega) _ (by split <;> omega)
    · have ih := authFrom_gen nd Hn leafN lo H hspec n (lvl + 1) (idx / 2) (by omega) (by omega)
        (by omega)
      rw [← ih]
      apply List.map_congr_left
      intro j _
      show nd (lvl + (j + 1)) ((idx >>> (j + 1)) ^^^ 1) = _
      rw [shr_succ, show lvl + (j + 1) = lvl + 1 + j by omega]

theorem merkleAuthFrom_append {N : Type} (H : Nat → Nat → N → N → N) (leaf : Nat → N) :
    ∀ a lvl idx b, merkleAuthFrom H leaf lvl (a + b) idx =
      merkleAuthFrom H leaf lvl a idx ++ merkleAuthFrom H leaf (lvl + a) b (idx / 2 ^ a)
  | 0, lvl, idx, b => by simp [merkleAuthFrom]
  | a + 1, lvl, idx, b => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [merkleAuthFrom, List.cons_append]
    rw [merkleAuthFrom_append H leaf a (lvl + 1) (idx / 2) b, Nat.div_div_eq_div_mul,
      show 2 * 2 ^ a = 2 ^ (a + 1) by rw [Nat.pow_succ]; omega,
      show lvl + 1 + a = lvl + (a + 1) by omega]

section Subtree
variable (Hn : Nat → Nat → Node → Node → Node) (leafN : Nat → Node) (t hm : Nat)

/-- The node hash of the subtree of height `hm` at position `t`. -/
def subH : Nat → Nat → Node → Node → Node := fun h u => Hn h (t * 2 ^ (hm - h) + u)

/-- The leaves of the subtree of height `hm` at position `t`. -/
def subLeaf : Nat → Node := fun u => leafN (t * 2 ^ hm + u)

theorem pow_sub_succ {hm i : Nat} (h : i + 1 ≤ hm) : 2 ^ (hm - i) = 2 * 2 ^ (hm - (i + 1)) := by
  rw [show hm - i = (hm - (i + 1)) + 1 by omega, Nat.pow_succ]; omega

theorem subBuild : ∀ i, i ≤ hm → ∀ u,
    merkleBuild (subH Hn t hm) (subLeaf leafN t hm) i u =
      merkleBuild Hn leafN i (t * 2 ^ (hm - i) + u)
  | 0, _, u => rfl
  | i + 1, hi, u => by
    simp only [merkleBuild]
    rw [subBuild i (by omega), subBuild i (by omega), pow_sub_succ hi, Nat.mul_left_comm]
    show Hn (i + 1) (t * 2 ^ (hm - (i + 1)) + u) _ _ = _
    rw [show 2 * (t * 2 ^ (hm - (i + 1))) + 2 * u = 2 * (t * 2 ^ (hm - (i + 1)) + u) by omega,
      show 2 * (t * 2 ^ (hm - (i + 1))) + (2 * u + 1) =
        2 * (t * 2 ^ (hm - (i + 1)) + u) + 1 by omega]

theorem subAuth : ∀ n lvl r, lvl + n ≤ hm →
    merkleAuthFrom (subH Hn t hm) (subLeaf leafN t hm) lvl n r =
      merkleAuthFrom Hn leafN lvl n (t * 2 ^ (hm - lvl) + r)
  | 0, _, _, _ => rfl
  | n + 1, lvl, r, h => by
    simp only [merkleAuthFrom]
    have e := pow_sub_succ (hm := hm) (i := lvl) (by omega)
    have e2 : t * 2 ^ (hm - lvl) = 2 * (t * 2 ^ (hm - (lvl + 1))) := by
      rw [e, Nat.mul_left_comm]
    rw [subBuild Hn leafN t hm lvl (by omega), subAuth n (lvl + 1) (r / 2) (by omega)]
    generalize t * 2 ^ (hm - (lvl + 1)) = A at e2 ⊢
    rw [e2]
    congr 1
    · congr 1; split <;> split <;> omega
    · congr 1; omega

end Subtree

theorem sub_idx_lt {t hm h u : Nat} (ht : t < 2 ^ (14 - hm)) (hh : h ≤ hm) (hm14 : hm ≤ 14)
    (hu : u < 2 ^ (hm - h)) : t * 2 ^ (hm - h) + u < 2 ^ (14 - h) := by
  have e : 2 ^ (14 - h) = 2 ^ (14 - hm) * 2 ^ (hm - h) := by
    rw [← Nat.pow_add]; congr 1; omega
  have h1 : (t + 1) * 2 ^ (hm - h) ≤ 2 ^ (14 - hm) * 2 ^ (hm - h) := Nat.mul_le_mul_right _ ht
  rw [Nat.succ_mul] at h1
  omega

theorem shr_base (t hm h : Nat) (hh : h ≤ hm) : (t <<< hm) >>> h = t * 2 ^ (hm - h) := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    show t * 2 ^ hm = t * 2 ^ (hm - h) * 2 ^ h by
      rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega]
  exact Nat.mul_div_cancel _ (Nat.pow_pos (by omega))

/-! ## The compact cache bytes -/

theorem flatten_range_length (f : Nat → List UInt8) (hf : ∀ e, (f e).length = 16 * 2 ^ e) :
    ∀ n, ((List.range n).map f).flatten.length = 16 * (2 ^ n - 1)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append,
      flatten_range_length f hf n]
    have := Nat.pow_pos (a := 2) (n := n) (by omega)
    simp [hf, Nat.pow_succ]; omega

theorem flatten_range_piece (f : Nat → List UInt8) (hf : ∀ e, (f e).length = 16 * 2 ^ e) :
    ∀ n e, e < n →
      (((List.range n).map f).flatten.drop (16 * (2 ^ e - 1))).take (16 * 2 ^ e) = f e
  | n + 1, e, he => by
    have hl := flatten_range_length f hf n
    rw [List.range_succ, List.map_append, List.flatten_append]
    by_cases h : e < n
    · have hle := flatten_range_length f hf (e + 1)
      have hmono : 2 ^ (e + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      have hp := Nat.pow_pos (a := 2) (n := e) (by omega)
      rw [Nat.pow_succ] at hmono
      rw [List.drop_append_of_le_length (by rw [hl]; omega),
        List.take_append_of_le_length (by rw [List.length_drop, hl]; omega)]
      exact flatten_range_piece f hf n e h
    · have : e = n := by omega
      subst this
      rw [List.drop_left' hl]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      exact List.take_of_length_le (by rw [hf]; omega)

theorem flatten_node : ∀ (l : List (Bytes 16)) (u : Nat) (hu : u < l.length),
    ((l.map Subtype.val).flatten.drop (16 * u)).take 16 = l[u].val
  | x :: xs, 0, _ => by
    simp only [List.map_cons, List.flatten_cons, Nat.mul_zero, List.drop_zero,
      List.getElem_cons_zero]
    rw [List.take_append_of_le_length (by rw [x.property]; omega)]
    exact List.take_of_length_le (by rw [x.property]; omega)
  | x :: xs, u + 1, hu => by
    simp only [List.map_cons, List.flatten_cons, List.getElem_cons_succ]
    rw [show 16 * (u + 1) = 16 + 16 * u by omega, ← List.drop_drop, List.drop_left' x.property]
    exact flatten_node xs u (by simpa using hu)

/-- The levels of a 14-level tree hold the Level 1 nodes `bd i u`. -/
def LevelsOK (levels : Array (Array ByteArray)) (bd : Nat → Nat → Node) : Prop :=
  ∀ i, i ≤ 14 → (levels[i]!).size = 2 ^ (14 - i) ∧
    ∀ u, u < 2 ^ (14 - i) → levels[i]![u]! = ba (bd i u)

/-- The byte list of the levels `14, 13, .., 14 - n + 1`. -/
def cacheList (bd : Nat → Nat → Node) (n : Nat) : List UInt8 :=
  ((List.range n).map fun e =>
    (((List.range (2 ^ e)).map (bd (14 - e))).map Subtype.val).flatten).flatten

theorem cacheList_piece_len (bd : Nat → Nat → Node) (e : Nat) :
    (((List.range (2 ^ e)).map (bd (14 - e))).map Subtype.val).flatten.length = 16 * 2 ^ e := by
  have h : ∀ l : List (Bytes 16), (l.map Subtype.val).flatten.length = 16 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.flatten_cons, List.length_append, ih,
        x.property, List.length_cons]; omega
  rw [h]; simp

theorem toList_cacheBytes {levels : Array (Array ByteArray)} {bd : Nat → Nat → Node}
    (hok : LevelsOK levels bd) (hmin : Nat) (h : hmin ≤ 14) :
    (Blincs.cacheBytes levels hmin).data.toList = cacheList bd (15 - hmin) := by
  unfold Blincs.cacheBytes cacheList
  rw [toList_concat, List.map_map]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < 15 - hmin := by simpa using h2
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_range', List.getElem_range,
      Function.comp_apply, List.length_range', Nat.one_mul]
    rw [show hmin + (15 - hmin - 1 - i) = 14 - i by omega, toList_concat]
    congr 1
    obtain ⟨hs, he⟩ := hok (14 - i) (by omega)
    rw [show 14 - (14 - i) = i by omega] at hs he
    rw [List.map_map]
    apply List.ext_getElem
    · simp [hs]
    · intro u g1 g2
      have hu : u < 2 ^ i := by simpa using g2
      have hu' : u < (levels[14 - i]!).size := by rw [hs]; exact hu
      have := he u hu
      rw [getElem!_pos _ u hu'] at this
      simp [this]

theorem cacheBytes_size {levels : Array (Array ByteArray)} {bd : Nat → Nat → Node}
    (hok : LevelsOK levels bd) (hmin : Nat) (h : hmin ≤ 14) :
    (Blincs.cacheBytes levels hmin).size = 16 * (2 ^ (15 - hmin) - 1) := by
  rw [← length_data, toList_cacheBytes hok hmin h]
  exact flatten_range_length _ (cacheList_piece_len bd) _

/-- A cached node is the node of the tree levels. -/
theorem cache_node {levels : Array (Array ByteArray)} {bd : Nat → Nat → Node}
    (hok : LevelsOK levels bd) (hmin : Nat) (h : hmin ≤ 14) (i u : Nat) (hi : hmin ≤ i)
    (hi14 : i ≤ 14) (hu : u < 2 ^ (14 - i)) :
    Blincs.Cache.node ⟨hmin, Blincs.cacheBytes levels hmin⟩ i u = ba (bd i u) := by
  have hp := Nat.pow_pos (a := 2) (n := 14 - i) (by omega)
  apply ByteArray.ext; apply Array.ext'
  show ((Blincs.cacheBytes levels hmin).extract _ _).data.toList = (bd i u).val
  rw [toList_extract, toList_cacheBytes hok hmin h]
  unfold Blincs.topHeapSlot cacheList
  rw [show 16 * (2 ^ (14 - i) + u - 1) + 16 - 16 * (2 ^ (14 - i) + u - 1) = 16 by omega,
    show 16 * (2 ^ (14 - i) + u - 1) = 16 * (2 ^ (14 - i) - 1) + 16 * u by omega, ← List.drop_drop]
  have hpiece := flatten_range_piece _ (cacheList_piece_len bd) (15 - hmin) (14 - i) (by omega)
  have hnode := flatten_node ((List.range (2 ^ (14 - i))).map (bd (14 - (14 - i)))) u
    (by simpa using hu)
  rw [← hpiece, List.drop_take, List.take_take, Nat.min_eq_left (by omega)] at hnode
  rw [hnode]
  simp [show 14 - (14 - i) = i by omega]

theorem find_range (q : Nat → Bool) : ∀ (n k : Nat), k < n → q k = true →
    (∀ j, j < k → q j = false) → (List.range n).find? q = some k
  | n + 1, k, hk, hq, hu => by
    rw [List.range_succ, List.find?_append]
    by_cases h : k < n
    · rw [find_range q n k h hq hu]; rfl
    · have : k = n := by omega
      subst this
      have hn : (List.range k).find? q = none := by
        rw [List.find?_eq_none]
        intro x hx; rw [hu x (List.mem_range.mp hx)]; simp
      rw [hn]; simp [hq]

theorem cache_ofBytes {levels : Array (Array ByteArray)} {bd : Nat → Nat → Node}
    (hok : LevelsOK levels bd) (hmin : Nat) (h : hmin ≤ 14) :
    Blincs.Cache.ofBytes (Blincs.cacheBytes levels hmin) =
      some ⟨hmin, Blincs.cacheBytes levels hmin⟩ := by
  unfold Blincs.Cache.ofBytes
  rw [find_range _ 15 hmin (by omega) (by simpa using cacheBytes_size hok hmin h)
    (fun j hj => by
      have h1 : 2 ^ (15 - hmin) < 2 ^ (15 - j) := Nat.pow_lt_pow_right (by omega) (by omega)
      have h2 := Nat.pow_pos (a := 2) (n := 15 - hmin) (by omega)
      rw [cacheBytes_size hok hmin h]
      simp; omega)]
  rfl

/-! ## Layer-2 signing with a cache -/

attribute [local irreducible] SlincsV2Prob.wotsMtBytes Blincs.wotsMtUnrank

theorem wotsSign_eq (hp : WF p) (sk P : Seed) (l : Fin 3) {tree leaf : Nat}
    (ht : tree < 2 ^ 22) (hf : leaf < 2 ^ 14) (d : Node) :
    Blincs.wotsSign p (ba sk) (ba P) (ba d) l.val tree leaf =
      Blincs.concat ((List.ofFn (wsigOf p sk P l tree leaf d)).map ba) := by
  have hl : l.val < 4 := by omega
  unfold Blincs.wotsSign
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
  simp only [h1, List.toList_toArray]

/-- The Level 1 node `(i, u)` of the layer-2 tree of the seed `sk`. -/
abbrev bd2 (p : Blincs.Prims) (sk P : Seed) : Nat → Nat → Node :=
  merkleBuild ((model p).htNode P 2 0) (wpkOf p sk P ⟨2, by decide⟩ 0)

theorem signLayer2_cache_eq (hp : WF p) (sk P : Seed) (cur : Node) {leaf2 : Nat}
    (hf : leaf2 < 2 ^ 14) (hmin : Nat) (hm : hmin ≤ 14) (levels : Array (Array ByteArray))
    (hok : LevelsOK levels (bd2 p sk P)) :
    Blincs.signLayer2 p (ba sk) (ba P) (ba (bd2 p sk P 14 0)) (ba cur) leaf2
        (some ⟨hmin, Blincs.cacheBytes levels hmin⟩) =
      some (layerBytes p sk P ⟨2, by decide⟩ 0 leaf2 cur 14) := by
  have hpw : 2 ^ 14 = 2 ^ (14 - hmin) * 2 ^ hmin := by rw [← Nat.pow_add]; congr 1; omega
  have hpp := Nat.pow_pos (a := 2) (n := hmin) (by omega)
  have ht : leaf2 >>> hmin < 2 ^ (14 - hmin) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul hpp, ← hpw]; exact hf
  have cn := cache_node hok hmin hm
  have hnode : ∀ h u a b, h < 16 → u < 2 ^ 13 →
      Blincs.htNode p (ba P) 2 0 h u (ba a ++ ba b) = ba ((model p).htNode P 2 0 h u a b) :=
    fun h u a b h1 h2 => htNode_eq hp P (by omega) (by omega) h1 (by omega) a b
  have hupper : (List.range' hmin (14 - hmin)).map (fun j =>
        Blincs.Cache.node ⟨hmin, Blincs.cacheBytes levels hmin⟩ j ((leaf2 >>> j) ^^^ 1)) =
      (merkleAuthFrom ((model p).htNode P 2 0) (wpkOf p sk P ⟨2, by decide⟩ 0) hmin (14 - hmin)
        (leaf2 >>> hmin)).map ba := by
    rw [List.range'_eq_map_range, List.map_map,
      ← authFrom_gen (fun i u => Blincs.Cache.node ⟨hmin, Blincs.cacheBytes levels hmin⟩ i u)
        _ _ hmin 14 (fun i h1 h2 u hu => cn i u h1 h2 hu) (14 - hmin) hmin (leaf2 >>> hmin)
        (Nat.le_refl _) (by omega) ht]
    apply List.map_congr_left
    intro j _
    show Blincs.Cache.node _ (hmin + j) ((leaf2 >>> (hmin + j)) ^^^ 1) = _
    rw [Nat.shiftRight_add]
  have hc3 : Blincs.rootFromPath (Blincs.htNode p (ba P) 2 0) (ba (bd2 p sk P hmin (leaf2 >>> hmin)))
      (leaf2 >>> hmin) ((merkleAuthFrom ((model p).htNode P 2 0) (wpkOf p sk P ⟨2, by decide⟩ 0)
        hmin (14 - hmin) (leaf2 >>> hmin)).map ba) (hmin + 1) = ba (bd2 p sk P 14 0) := by
    have hpl : 2 ^ (14 - hmin) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [rootFromPath_eq _ _ (2 ^ 13) hnode _ _ _ hmin (by omega)
      (by rw [merkleAuthFrom_length]; omega)]
    congr 1
    rw [merkleEval_merkleAuthFrom, show hmin + (14 - hmin) = 14 by omega, Nat.div_eq_of_lt ht]
  have hsplit : merkleAuth ((model p).htNode P 2 0) (wpkOf p sk P ⟨2, by decide⟩ 0) 14 leaf2 =
      merkleAuthFrom ((model p).htNode P 2 0) (wpkOf p sk P ⟨2, by decide⟩ 0) 0 hmin leaf2 ++
      merkleAuthFrom ((model p).htNode P 2 0) (wpkOf p sk P ⟨2, by decide⟩ 0) hmin (14 - hmin)
        (leaf2 >>> hmin) := by
    have := merkleAuthFrom_append ((model p).htNode P 2 0) (wpkOf p sk P ⟨2, by decide⟩ 0) hmin 0
      leaf2 (14 - hmin)
    rw [show hmin + (14 - hmin) = 14 by omega, Nat.zero_add, ← Nat.shiftRight_eq_div_pow] at this
    exact this
  unfold Blincs.signLayer2
  simp only []
  rw [hupper]
  by_cases h0 : hmin = 0
  · subst h0
    simp only [↓reduceIte, Nat.shiftRight_zero] at hc3 ⊢
    have hx : leaf2 < 2 ^ (14 - 0) := by rw [Nat.sub_zero]; exact hf
    have hcn := cn 0 leaf2 (Nat.le_refl _) (by omega) hx
    simp only [hcn, hc3, decide_true, ↓reduceIte]
    rw [wotsSign_eq hp sk P ⟨2, by decide⟩ (by omega) hf cur]
    rfl
  · have hdiv : leaf2 >>> hmin = leaf2 / 2 ^ hmin := Nat.shiftRight_eq_div_pow _ _
    have hbase_eq : (leaf2 >>> hmin) <<< hmin = (leaf2 >>> hmin) * 2 ^ hmin := Nat.shiftLeft_eq _ _
    have hb1 : (leaf2 >>> hmin) * 2 ^ hmin ≤ leaf2 := by rw [hdiv]; exact Nat.div_mul_le_self _ _
    have hb2 : leaf2 - (leaf2 >>> hmin) * 2 ^ hmin < 2 ^ hmin := by
      rw [hdiv]
      have h1 := Nat.div_add_mod leaf2 (2 ^ hmin)
      have h2 := Nat.mod_lt leaf2 hpp
      rw [Nat.mul_comm] at h1
      omega
    have hb3 : (leaf2 >>> hmin) <<< hmin + 2 ^ hmin ≤ 2 ^ 14 := by
      have h1 := Nat.mul_le_mul_right (2 ^ hmin) (show leaf2 >>> hmin + 1 ≤ 2 ^ (14 - hmin) from ht)
      rw [Nat.succ_mul, ← hpw] at h1
      rw [hbase_eq]; exact h1
    simp only [h0, ↓reduceIte]
    obtain ⟨leaves, he, hs, hlv⟩ := htLeaves_spec hp sk P ⟨2, by decide⟩ (tree := 0) (by omega) cur
      ((leaf2 >>> hmin) <<< hmin) (2 ^ hmin) leaf2 hb3 hf
    rw [he]
    simp only []
    have hspec := merkleLevels_spec
      (fun h u => Blincs.htNode p (ba P) 2 0 h (((leaf2 >>> hmin) <<< hmin) >>> h + u))
      (subH ((model p).htNode P 2 0) (leaf2 >>> hmin) hmin)
      (subLeaf (wpkOf p sk P ⟨2, by decide⟩ 0) (leaf2 >>> hmin) hmin) hmin
      (fun h u a b _ h1 hu => by
        show Blincs.htNode p (ba P) 2 0 h (((leaf2 >>> hmin) <<< hmin) >>> h + u) (ba a ++ ba b) =
          ba ((model p).htNode P 2 0 h ((leaf2 >>> hmin) * 2 ^ (hmin - h) + u) a b)
        rw [shr_base _ _ _ h1]
        exact htNode_eq hp P (by omega) (by omega) (by omega)
          (Nat.lt_of_lt_of_le (sub_idx_lt ht h1 hm hu) (Nat.pow_le_pow_right (by omega) (by omega)))
          a b)
      leaves hs (fun u hu => by have := hlv u hu; rw [hbase_eq] at this; exact this) hmin
      (Nat.le_refl _)
    have hsp : ∀ i', i' ≤ hmin → ∀ u, u < 2 ^ (hmin - i') → _ :=
      fun i' hi' u hu => (hspec.2 i' hi').2 u hu
    have hsub := hsp hmin (Nat.le_refl _) 0 (by simp)
    rw [subBuild _ _ _ _ hmin (Nat.le_refl _)] at hsub
    simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.add_zero] at hsub
    have hcn := cn hmin _ (Nat.le_refl _) hm ht
    simp only [hsub, hcn, hc3, decide_true, and_self, ↓reduceIte]
    rw [authPath_eq _ _ _ hmin hsp _ (by rw [hbase_eq]; exact hb2)]
    unfold merkleAuth
    rw [subAuth _ _ _ _ hmin 0 _ (by omega), Nat.sub_zero, hbase_eq, Nat.add_sub_cancel' hb1,
      ← List.map_append, ← hsplit]
    rfl

/-! ## `Sign_internal` with a cache -/

/-- `Sign_internal` with a cache gives its signature when each check passes. -/
theorem signInternal_of_cache (kp PK opt M : ByteArray) (hkp : kp.size = 64)
    (ho : opt.size = 32) (hpk : PK.size = 48) (hM : M.size < 2 ^ 64)
    (h3 : PK.extract 0 32 = kp.extract 32 64) (l2 b : ByteArray) (c : Blincs.Cache)
    (hob : Blincs.Cache.ofBytes b = some c) (hc1 : c.node 14 0 = PK.extract 32 48)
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
          (Blincs.salt p (kp.extract 0 32) (kp.extract 32 64) opt M) M)).2).2.2 (some c) = some l2)
    (hv : Blincs.verifyCore p PK (Blincs.hMsg p (kp.extract 32 64)
        (Blincs.salt p (kp.extract 0 32) (kp.extract 32 64) opt M) M)
      (Blincs.salt p (kp.extract 0 32) (kp.extract 32 64) opt M ++
        (Blincs.signLower p (kp.extract 0 32) (kp.extract 32 64)
          (Blincs.parse (Blincs.hMsg p (kp.extract 32 64)
            (Blincs.salt p (kp.extract 0 32) (kp.extract 32 64) opt M) M)).1
          (Blincs.parse (Blincs.hMsg p (kp.extract 32 64)
            (Blincs.salt p (kp.extract 0 32) (kp.extract 32 64) opt M) M)).2).1 ++ l2) = true) :
    Blincs.signInternal p kp PK opt M (some b) =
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
  simp only [hob, some_bind', guard_pos hc1, pure_bind']
  rw [hl2, some_bind', guard_pos hv, some_bind']
  rfl

/-- Level 2 `signInternal` with the compact cache of the tree levels `levels` gives the Level 1
signature bytes. -/
theorem signInternal_core_cache (hp : WF p) (sk P opt : Seed) (m : Msg) (M : ByteArray)
    (hM : M.data.toList = m.val) (hmin : Nat) (hm : hmin ≤ 14)
    (levels : Array (Array ByteArray)) (hok : LevelsOK levels (bd2 p sk P)) :
    Blincs.signInternal p (ba sk ++ ba P)
        (ba P ++ ba (keyGenTopG0 (model p) P ((model p).prfWots sk))) (ba opt) M
        (some (Blincs.cacheBytes levels hmin)) =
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
  have hroot : ba (bd2 p sk P 14 0) = ba (keyGenTopG0 (model p) P ((model p).prfWots sk)) := rfl
  have hl2 := signLayer2_cache_eq hp sk P
    (rootOf p sk P ⟨1, by decide⟩ (((model p).hMsg P r m).1 / 256 / 256))
    (show ((model p).hMsg P r m).1 / 256 / 256 < 2 ^ 14 by omega) hmin hm levels hok
  rw [hroot] at hl2
  have hc1 : Blincs.Cache.node ⟨hmin, Blincs.cacheBytes levels hmin⟩ 14 0 =
      (ba P ++ ba (keyGenTopG0 (model p) P ((model p).prfWots sk))).extract 32 48 :=
    (cache_node hok hmin hm 14 0 hm (Nat.le_refl _) (by simp)).trans (hroot.trans k2.symm)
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
  have key := signInternal_of_cache (p := p) (ba sk ++ ba P)
    (ba P ++ ba (keyGenTopG0 (model p) P ((model p).prfWots sk))) (ba opt) M hs (size_ba _) hk hMs
    (k1.trans e2.symm)
    (layerBytes p sk P ⟨2, by decide⟩ 0 (((model p).hMsg P r m).1 / 256 / 256)
      (rootOf p sk P ⟨1, by decide⟩ (((model p).hMsg P r m).1 / 256 / 256)) 14)
    (Blincs.cacheBytes levels hmin) ⟨hmin, Blincs.cacheBytes levels hmin⟩
    (cache_ofBytes hok hmin hm) hc1
  rw [e1, e2, k2, hsalt] at key
  simp only [hX, hlow, List.getD_cons_succ, List.getD_cons_zero] at key
  rw [hlay] at key
  exact key hl2 hv

/-- The levels of the Level 2 layer-2 tree hold the Level 1 nodes. -/
theorem layer2_ok (hp : WF p) (sk P : Seed) :
    LevelsOK (Blincs.layer2Tree p (ba sk) (ba P)) (bd2 p sk P) := by
  unfold Blincs.layer2Tree
  have h := merkleLevels_spec (Blincs.htNode p (ba P) 2 0) ((model p).htNode P 2 0)
    (wpkOf p sk P ⟨2, by decide⟩ 0) 14
    (fun h u a b h0 h1 hu => htNode_eq hp P (by omega) (by omega) (by omega)
      (Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) (by omega))) a b)
    (Array.ofFn (n := 2 ^ 14) fun leaf => Blincs.wotsPk p (ba sk) (ba P) 2 0 leaf.val)
    (by simp) (fun u hu => by
      rw [getElem!_pos _ u (by simp; exact hu), Array.getElem_ofFn]
      exact wotsPk_eq hp sk P ⟨2, by decide⟩ (by omega) hu) 14 (Nat.le_refl _)
  exact h.2

/-- A cache from Level 2 `keyGenInternal` does not change the signature. -/
theorem signInternal_cache (hp : WF p) (sk P opt : Seed) (m : Msg) (hmin : Nat) (h : hmin ≤ 14)
    (pk cache : ByteArray)
    (hk : Blincs.keyGenInternal p (ba sk ++ ba P) hmin = some (pk, cache)) :
    Blincs.signInternal p (ba sk ++ ba P) pk (ba opt) (ofList m.val) (some cache) =
      Blincs.signInternal p (ba sk ++ ba P) pk (ba opt) (ofList m.val) := by
  have e1 : (ba sk ++ ba P).extract 0 32 = ba sk :=
    ByteArray.extract_append_eq_left (by rw [size_ba])
  have e2 : (ba sk ++ ba P).extract 32 64 = ba P :=
    ByteArray.extract_append_eq_right (by rw [size_ba]) (by rw [size_ba, size_ba])
  have hs : (ba sk ++ ba P).size = 64 := by rw [ByteArray.size_append, size_ba, size_ba]
  unfold Blincs.keyGenInternal at hk
  simp only [hs, ne_eq, not_true_eq_false, ↓reduceIte, e1, e2, layer2Root_eq hp, Option.some.injEq,
    Prod.mk.injEq] at hk
  obtain ⟨rfl, rfl⟩ := hk
  rw [signInternal_core_cache hp sk P opt m _ rfl hmin h _ (layer2_ok hp sk P),
    signInternal_core hp sk P opt m _ rfl]

end BlincsSecurity
