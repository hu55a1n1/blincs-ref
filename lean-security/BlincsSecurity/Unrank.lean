import Blincs.WotsMT
import BlincsSecurity.Bytes
import BlincsSecurity.Tweak

/-! # WOTS-MT unranking

Level 2 computes the binomial and the digit search with the iterative steps of Algorithm 1.
Level 1 uses the Pascal recursion `choose` and a linear search. -/

namespace BlincsSecurity
open SlincsV2S1 SlincsV2EndToEnd SlincsV2Prob SlincsV2Prob.Sample

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_eq_zero : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [choose]
    rw [choose_eq_zero (show n < k by omega), choose_eq_zero (show n < k + 1 by omega)]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [choose]; rw [choose_self n, choose_eq_zero (Nat.lt_succ_self n)]

theorem succ_mul_choose : ∀ n k : Nat, (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by
    simp only [choose, Nat.add_zero, Nat.mul_zero]
  | n + 1, 0 => by
    have h := succ_mul_choose n 0
    simp only [choose, choose_zero_right] at h ⊢
    omega
  | n + 1, k + 1 => by
    have h1 := succ_mul_choose n k
    have h2 := succ_mul_choose n (k + 1)
    have e : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
    show (k + 1 + 1) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 1 + 1)) =
      (n + 1 + 1) * choose (n + 1) (k + 1)
    generalize choose (n + 1) (k + 1) = a at *
    generalize choose (n + 1) (k + 1 + 1) = b at *
    generalize choose n k = c at *
    generalize choose n (k + 1) = d at *
    grind

theorem choose_symm : ∀ n k : Nat, k ≤ n → choose n k = choose n (n - k)
  | 0, 0, _ => rfl
  | n + 1, 0, _ => by rw [choose_zero_right, Nat.sub_zero, choose_self]
  | n + 1, k + 1, h => by
    rcases Nat.eq_or_lt_of_le (show k ≤ n by omega) with rfl | hlt
    · rw [choose_self, Nat.sub_self, choose_zero_right]
    · have e : n + 1 - (k + 1) = (n - k - 1) + 1 := by omega
      rw [e]; simp only [choose]
      rw [choose_symm n k (by omega), choose_symm n (k + 1) (by omega),
        show n - (k + 1) = n - k - 1 by omega, show n - k - 1 + 1 = n - k by omega]
      omega

theorem choose_mul_sub (x m : Nat) : choose (x + 1) m * (x + 1 - m) = choose x m * (x + 1) := by
  by_cases h : m ≤ x
  · have h1 := succ_mul_choose x (x - m)
    rw [← choose_symm x m h] at h1
    have e2 : choose (x + 1) (x - m + 1) = choose (x + 1) m := by
      rw [choose_symm (x + 1) m (by omega), show x + 1 - m = x - m + 1 by omega]
    rw [e2] at h1
    rw [show x + 1 - m = x - m + 1 by omega, Nat.mul_comm, h1, Nat.mul_comm]
  · rw [choose_eq_zero (show x < m by omega), Nat.zero_mul]
    by_cases h2 : m = x + 1
    · rw [h2, Nat.sub_self, Nat.mul_zero]
    · rw [choose_eq_zero (show x + 1 < m by omega), Nat.zero_mul]

/-- The iterative binomial of Algorithm 1 is the Pascal binomial. -/
theorem comb_eq (x m : Nat) : Blincs.comb x m = choose x m := by
  unfold Blincs.comb
  by_cases h : m > x
  · simp only [h, ↓reduceIte]; exact (choose_eq_zero h).symm
  · simp only [h, ↓reduceIte]
    have key : ∀ (b j : Nat),
        (List.range j).foldl (fun res i => res * (b + (i + 1)) / (i + 1)) 1 = choose (b + j) j := by
      intro b j
      induction j with
      | zero => exact (choose_zero_right _).symm
      | succ j ih =>
        rw [List.range_succ, List.foldl_append, ih]
        show choose (b + j) j * (b + (j + 1)) / (j + 1) = choose (b + (j + 1)) (j + 1)
        have h1 := succ_mul_choose (b + j) j
        rw [Nat.mul_comm (choose (b + j) j), show b + (j + 1) = b + j + 1 by omega, ← h1,
          Nat.mul_div_cancel_left _ (Nat.succ_pos j)]
    rw [key (x - min m (x - m)) (min m (x - m)),
      show x - min m (x - m) + min m (x - m) = x by omega]
    rcases Nat.le_total m (x - m) with h2 | h2
    · rw [Nat.min_eq_left h2]
    · rw [Nat.min_eq_right h2]; exact (choose_symm x m (by omega)).symm

/-- The descent of Algorithm 1 step 2(b) finds the Level 1 digit. -/
theorem unrankDescend_eq (m r : Nat) : ∀ x : Nat,
    Blincs.unrankDescend m r x (choose x m) = (cnsFindDigit x m r, choose (cnsFindDigit x m r) m)
  | 0 => rfl
  | x + 1 => by
    simp only [Blincs.unrankDescend, cnsFindDigit]
    by_cases h : choose (x + 1) m ≤ r
    · simp only [h, Nat.not_lt.mpr h, ↓reduceIte]
    · simp only [h, Nat.lt_of_not_le h, ↓reduceIte]
      rw [choose_mul_sub, Nat.mul_div_cancel _ (Nat.succ_pos x)]
      exact unrankDescend_eq m r x

/-- `UnrankComb` of Algorithm 1 is the Level 1 unranking, for a rank in range. -/
theorem unrankCombDesc_eq : ∀ k n r : Nat, r < choose n k →
    Blincs.unrankCombDesc k (n - 1) r = cnsUnrankDesc n k r
  | 0, n, r, _ => by cases n <;> rfl
  | j + 1, 0, r, h => by rw [choose_eq_zero (Nat.succ_pos j)] at h; omega
  | j + 1, top + 1, r, h => by
    simp only [Blincs.unrankCombDesc, cnsUnrankDesc, Nat.add_sub_cancel, comb_eq, unrankDescend_eq]
    obtain ⟨_, h2, h3⟩ := cnsFindDigit_spec top j r h
    congr 1
    refine unrankCombDesc_eq j _ _ ?_
    have e : choose (cnsFindDigit top (j + 1) r + 1) (j + 1) =
      choose (cnsFindDigit top (j + 1) r) j + choose (cnsFindDigit top (j + 1) r) (j + 1) := rfl
    omega

theorem unrankComb_eq (n k r : Nat) (h : r < choose n k) :
    Blincs.unrankComb n k r = (cnsUnrankDesc n k r).reverse := by
  rw [Blincs.unrankComb, unrankCombDesc_eq k n r h]

/-! ## Buckets

Level 2 keeps the list `avail` of free chains and deletes the chosen positions. Level 1 merges
the chosen positions with the digits of the later buckets. -/

/-- `avail` without the entries at the positions in `ps`. The position count starts at `idx`. -/
def filt : Nat → List Nat → List Nat → List Nat
  | _, [], _ => []
  | idx, a :: as, ps => if ps.contains idx then filt (idx + 1) as ps else a :: filt (idx + 1) as ps

theorem filterMap_zipIdx (ps : List Nat) (f : Nat × Nat → Option Nat)
    (hf : ∀ c j, f (c, j) = if ps.contains j then none else some c) :
    ∀ (avail : List Nat) (idx : Nat), (avail.zipIdx idx).filterMap f = filt idx avail ps
  | [], _ => rfl
  | a :: as, idx => by
    rw [List.zipIdx_cons, List.filterMap_cons, hf, filt]
    by_cases h : ps.contains idx = true
    · simp only [h, ↓reduceIte]; exact filterMap_zipIdx ps f hf as (idx + 1)
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; rw [filterMap_zipIdx ps f hf as (idx + 1)]

theorem filt_cons_lt (q : Nat) : ∀ (as : List Nat) (idx : Nat) (ps : List Nat), q < idx →
    filt idx as (q :: ps) = filt idx as ps
  | [], _, _, _ => rfl
  | a :: as, idx, ps, h => by
    have e : (q :: ps).contains idx = ps.contains idx := by
      have : (idx == q) = false := by simp; omega
      rw [List.contains_cons, this, Bool.false_or]
    simp only [filt, e, filt_cons_lt q as (idx + 1) ps (by omega)]

theorem filt_sublist : ∀ (avail : List Nat) (idx : Nat) (ps : List Nat),
    (filt idx avail ps).Sublist avail
  | [], _, _ => .slnil
  | a :: as, idx, ps => by
    simp only [filt]
    split
    · exact .cons _ (filt_sublist as (idx + 1) ps)
    · exact .cons_cons _ (filt_sublist as (idx + 1) ps)

theorem strictAsc_ge : ∀ {lo : Nat} {ps : List Nat}, StrictAsc lo ps → ∀ a ∈ ps, lo ≤ a
  | _, _, .nil, _, h => by cases h
  | _, _, .cons h1 h2, a, hm => by
    rcases List.mem_cons.mp hm with rfl | h
    · exact h1
    · have := strictAsc_ge h2 a h; omega

theorem strictDesc_lt : ∀ {b : Nat} {xs : List Nat}, StrictDesc b xs → ∀ x ∈ xs, x < b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons h1 h2, a, hm => by
    rcases List.mem_cons.mp hm with rfl | h
    · exact h1
    · have := strictDesc_lt h2 a h; omega

theorem filt_cons_eq {a : Nat} {as : List Nat} {p : Nat} {ps : List Nat} :
    filt p (a :: as) (p :: ps) = filt (p + 1) as ps := by
  have hc : (p :: ps).contains p = true := by simp
  simp only [filt, hc, ↓reduceIte]; exact filt_cons_lt p as (p + 1) ps (by omega)

theorem filt_cons_ne {a : Nat} {as : List Nat} {idx : Nat} {ps : List Nat} (hs : StrictAsc (idx + 1) ps) :
    filt idx (a :: as) ps = a :: filt (idx + 1) as ps := by
  have hn : idx ∉ ps := fun hm => by have := strictAsc_ge hs idx hm; omega
  have hc : ps.contains idx = false := by simpa using hn
  simp only [filt, hc]; rfl

theorem filt_length : ∀ (avail : List Nat) (idx : Nat) (ps : List Nat), StrictAsc idx ps →
    (∀ q ∈ ps, q < idx + avail.length) → (filt idx avail ps).length + ps.length = avail.length
  | [], idx, ps, hs, hb => by
    cases ps with
    | nil => rfl
    | cons q ps =>
      have h1 := strictAsc_ge hs q (by simp)
      have h2 := hb q (by simp)
      simp at h2; omega
  | a :: as, idx, [], _, _ => by
    rw [filt_cons_ne .nil]
    have := filt_length as (idx + 1) [] .nil (by simp)
    simp at this ⊢; exact this
  | a :: as, idx, p :: ps, hs, hb => by
    cases hs with
    | cons h1 h2 =>
      by_cases hp : p = idx
      · subst hp
        rw [filt_cons_eq]
        have := filt_length as (p + 1) ps h2 (fun q hq => by
          have := hb q (List.mem_cons_of_mem _ hq); simp at this; omega)
        simp; omega
      · rw [filt_cons_ne (.cons (by omega) h2)]
        have := filt_length as (idx + 1) (p :: ps) (.cons (by omega) h2) (fun q hq => by
          have := hb q hq; simp at this; omega)
        simp at this ⊢; omega

theorem not_mem_filt : ∀ (avail : List Nat) (idx : Nat) (ps : List Nat), avail.Nodup →
    ∀ (j : Nat) (hj : j < avail.length), idx + j ∈ ps → avail[j] ∉ filt idx avail ps
  | a :: as, idx, ps, hn, 0, _, hm => by
    have hc : ps.contains idx = true := by simpa using hm
    simp only [filt, hc, ↓reduceIte, List.getElem_cons_zero]
    intro h; exact (List.nodup_cons.mp hn).1 ((filt_sublist as (idx + 1) ps).mem h)
  | a :: as, idx, ps, hn, j + 1, hj, hm => by
    have hj' : j < as.length := by simpa using hj
    have ih := not_mem_filt as (idx + 1) ps (List.nodup_cons.mp hn).2 j hj'
      (by rw [show idx + 1 + j = idx + (j + 1) by omega]; exact hm)
    simp only [List.getElem_cons_succ, filt]
    split
    · exact ih
    · intro h
      rcases List.mem_cons.mp h with h | h
      · exact (List.nodup_cons.mp hn).1 (h ▸ List.getElem_mem hj')
      · exact ih h

/-- The digits of `avail` are the Level 1 merge of the bucket digit with the later digits. -/
theorem map_eq_merge (G : Nat → Nat) (val : Nat) :
    ∀ (avail : List Nat) (idx : Nat) (ps rem : List Nat), StrictAsc idx ps →
      (∀ (j : Nat) (hj : j < avail.length), idx + j ∈ ps → G avail[j] = val) →
      (filt idx avail ps).map G = rem →
      avail.map G = mergeBucketAt val idx avail.length ps rem
  | [], idx, ps, rem, _, _, _ => by cases ps <;> rfl
  | a :: as, idx, [], rem, _, _, hr => by
    rw [filt_cons_ne .nil, List.map_cons] at hr
    subst hr
    simp only [List.map_cons, List.length_cons, mergeBucketAt]
    congr 1
    exact map_eq_merge G val as (idx + 1) [] _ .nil (fun j hj hm => by cases hm) rfl
  | a :: as, idx, p :: ps, rem, hs, hi, hr => by
    cases hs with
    | cons h1 h2 =>
      by_cases hp : p = idx
      · subst hp
        rw [filt_cons_eq] at hr
        have ha : G a = val := hi 0 (by simp) (by simp)
        simp only [List.map_cons, List.length_cons, mergeBucketAt, ↓reduceIte, ha]
        congr 1
        exact map_eq_merge G val as (p + 1) ps rem h2 (fun j hj hm => by
          have := hi (j + 1) (by simp; omega)
            (by rw [show p + (j + 1) = p + 1 + j by omega]; exact List.mem_cons_of_mem _ hm)
          simpa using this) hr
      · rw [filt_cons_ne (.cons (by omega) h2), List.map_cons] at hr
        subst hr
        simp only [List.map_cons, List.length_cons, mergeBucketAt, hp, ↓reduceIte]
        congr 1
        exact map_eq_merge G val as (idx + 1) (p :: ps) _ (.cons (by omega) h2) (fun j hj hm => by
          have := hi (j + 1) (by simp; omega)
            (by rw [show idx + (j + 1) = idx + 1 + j by omega]; exact hm)
          simpa using this) rfl

theorem size_foldl_set (b : Nat) : ∀ (qs : List Nat) (v : Array Nat),
    (qs.foldl (fun v q => v.set! q b) v).size = v.size
  | [], _ => rfl
  | q :: qs, v => by rw [List.foldl_cons, size_foldl_set b qs]; simp

theorem getElem?_foldl_set (b : Nat) : ∀ (qs : List Nat) (v : Array Nat) (c : Nat),
    (qs.foldl (fun v q => v.set! q b) v)[c]? = if c ∈ qs then (v[c]?).map (fun _ => b) else v[c]?
  | [], v, c => by simp
  | q :: qs, v, c => by
    rw [List.foldl_cons, getElem?_foldl_set b qs]
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, List.mem_cons]
    by_cases h1 : c ∈ qs <;> by_cases h2 : q = c <;> by_cases h3 : c < v.size <;>
      simp [h1, h2, h3, eq_comm] <;> grind

/-- The Level 2 loop from a state, for the buckets `(digit, k, rank)`. -/
def finish : List Nat × Array Nat → List (Nat × Nat × Nat) → Array Nat
  | st, [] => st.1.foldl (fun v c => v.set! c 4) st.2
  | st, (b, k, r) :: rest => finish (Blincs.unrankBucket st b k r) rest

/-- The Level 1 nested merge for `len` free chains. -/
def mergeAll : Nat → List (Nat × Nat × Nat) → List Nat
  | len, [] => List.replicate len 4
  | len, (b, k, r) :: rest =>
    mergeBucketAt b 0 len (cnsUnrankDesc len k r).reverse (mergeAll (len - k) rest)

/-- Each rank is in the range of its binomial. -/
def Valid : Nat → List (Nat × Nat × Nat) → Prop
  | _, [] => True
  | len, (_, k, r) :: rest => r < choose len k ∧ Valid (len - k) rest

theorem unrankBucket_eq (avail : List Nat) (v : Array Nat) (b k r : Nat) :
    Blincs.unrankBucket (avail, v) b k r =
      (filt 0 avail (Blincs.unrankComb avail.length k r),
       ((Blincs.unrankComb avail.length k r).map (fun pj => avail[pj]!)).foldl
         (fun v q => v.set! q b) v) := by
  unfold Blincs.unrankBucket
  refine Prod.ext ?_ ?_
  · exact filterMap_zipIdx _ _ (fun _ _ => rfl) avail 0
  · simp [List.foldl_map]

theorem finish_spec : ∀ (bs : List (Nat × Nat × Nat)) (avail : List Nat) (v : Array Nat),
    avail.Nodup → (∀ c ∈ avail, c < v.size) → Valid avail.length bs →
    (finish (avail, v) bs).size = v.size ∧
    (∀ c, c ∉ avail → (finish (avail, v) bs)[c]? = v[c]?) ∧
    avail.map (fun c => ((finish (avail, v) bs)[c]?).getD 0) = mergeAll avail.length bs
  | [], avail, v, _, hb, _ => by
    simp only [finish, mergeAll]
    refine ⟨size_foldl_set 4 avail v, fun c hc => by rw [getElem?_foldl_set]; simp [hc], ?_⟩
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp, ?_⟩
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    have := hb c hc
    rw [getElem?_foldl_set]; simp [hc, this]
  | (b, k, r) :: rest, avail, v, hn, hb, hv => by
    obtain ⟨hr, hv'⟩ := hv
    obtain ⟨hd, hlen, _⟩ := cnsUnrankDesc_spec k avail.length r hr
    have hasc := strictDesc_reverse hd
    have hlt : ∀ q ∈ (cnsUnrankDesc avail.length k r).reverse, q < avail.length :=
      fun q hq => strictDesc_lt hd q (List.mem_reverse.mp hq)
    simp only [finish, mergeAll]
    rw [unrankBucket_eq, unrankComb_eq avail.length k r hr]
    have hpl : (cnsUnrankDesc avail.length k r).reverse.length = k := by
      rw [List.length_reverse]; exact hlen
    generalize (cnsUnrankDesc avail.length k r).reverse = ps at hasc hlt hpl ⊢
    have hfl := filt_length avail 0 ps hasc (by simpa using hlt)
    have hsz := size_foldl_set b (ps.map (fun pj => avail[pj]!)) v
    obtain ⟨i1, i2, i3⟩ := finish_spec rest (filt 0 avail ps) _
      (hn.sublist (filt_sublist avail 0 ps))
      (fun c hc => by rw [hsz]; exact hb c ((filt_sublist avail 0 ps).mem hc))
      (by rw [show (filt 0 avail ps).length = avail.length - k by omega]; exact hv')
    refine ⟨i1.trans hsz, ?_, ?_⟩
    · intro c hc
      rw [i2 c (fun h => hc ((filt_sublist avail 0 ps).mem h)), getElem?_foldl_set]
      have hnm : c ∉ ps.map (fun pj => avail[pj]!) := by
        intro hm
        obtain ⟨pj, hpj, rfl⟩ := List.mem_map.mp hm
        exact hc (by rw [getElem!_pos avail pj (hlt pj hpj)]; exact List.getElem_mem _)
      simp only [hnm, ↓reduceIte]
    · apply map_eq_merge _ b avail 0 ps _ hasc
      · intro j hj hm
        rw [Nat.zero_add] at hm
        have hin : avail[j] ∈ ps.map (fun pj => avail[pj]!) :=
          List.mem_map.mpr ⟨j, hm, getElem!_pos avail j hj⟩
        have hlt' := hb avail[j] (List.getElem_mem hj)
        rw [i2 _ (not_mem_filt avail 0 ps hn j hj (by simpa using hm)), getElem?_foldl_set]
        simp only [hin, ↓reduceIte]
        simp [hlt']
      · rw [i3]; congr 1; omega

/-! ## The digit function -/

theorem bytesToNatLE_append : ∀ xs ys : List UInt8,
    bytesToNatLE (xs ++ ys) = bytesToNatLE xs + 256 ^ xs.length * bytesToNatLE ys
  | [], ys => by simp [bytesToNatLE]
  | x :: xs, ys => by
    simp only [List.cons_append, bytesToNatLE, List.length_cons, bytesToNatLE_append xs ys,
      Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ xs.length)]; omega

theorem wotsSlices_eq (d : Node) :
    Blincs.wotsSlices (ba d) =
      [bytes16ToNat d % 2 ^ 57, bytes16ToNat d / 2 ^ 57 % 2 ^ 35,
       bytes16ToNat d / 2 ^ 92 % 2 ^ 24, bytes16ToNat d / 2 ^ 116 % 2 ^ 12] := by
  unfold Blincs.wotsSlices
  simp only [leNat_eq, toList_extract, data_ba, List.drop_zero, Nat.sub_zero, Nat.reduceSub]
  have hl := d.property
  have hsplit : d.val = d.val.take 8 ++ (d.val.drop 8).take 8 := by
    have h8 : (d.val.drop 8).take 8 = d.val.drop 8 :=
      List.take_of_length_le (by rw [List.length_drop]; omega)
    rw [h8, List.take_append_drop]
  have hn : bytes16ToNat d =
      bytesToNatLE (d.val.take 8) + 2 ^ 64 * bytesToNatLE ((d.val.drop 8).take 8) := by
    unfold bytes16ToNat
    conv => lhs; rw [hsplit]
    rw [bytesToNatLE_append, List.length_take, hl]; rfl
  have hlo : bytesToNatLE (d.val.take 8) < 2 ^ 64 := by
    have := bytesToNatLE_lt (d.val.take 8)
    rw [List.length_take, hl] at this; exact this
  rw [hn]
  generalize bytesToNatLE (d.val.take 8) = lo at hlo
  generalize bytesToNatLE ((d.val.drop 8).take 8) = hi
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rw [Nat.or_comm, or_eq_add 7 (by omega) (by omega)]
  congr 1
  · omega
  · congr 1
    · omega
    · congr 1
      · omega
      · congr 1; omega

/-- The four buckets `(digit, k, rank)` of the 128-bit integer `n`. -/
def bucketsOf (n : Nat) : List (Nat × Nat × Nat) :=
  [(0, 23, n % 2 ^ 57), (1, 14, n / 2 ^ 57 % 2 ^ 35), (2, 12, n / 2 ^ 92 % 2 ^ 24),
   (3, 9, n / 2 ^ 116 % 2 ^ 12)]

theorem level1_eq (n : Nat) : SlincsV2S1.wotsMtUnrank n = mergeAll 64 (bucketsOf n) := by
  unfold SlincsV2S1.wotsMtUnrank
  simp only [mergeAll, bucketsOf, Nat.reduceSub]

theorem level2_eq (d : ByteArray) (n : Nat)
    (h : Blincs.wotsSlices d =
      [n % 2 ^ 57, n / 2 ^ 57 % 2 ^ 35, n / 2 ^ 92 % 2 ^ 24, n / 2 ^ 116 % 2 ^ 12]) :
    Blincs.wotsMtUnrank d = finish (List.range 64, Array.replicate 64 0) (bucketsOf n) := by
  unfold Blincs.wotsMtUnrank
  rw [h]
  simp only [List.zip_cons_cons, List.zip_nil_right, List.zipIdx_cons, List.zipIdx_nil,
    List.foldl_cons, List.foldl_nil, finish, bucketsOf, Nat.zero_add, Nat.reduceAdd]

/-- The Level 2 digit function gives the Level 1 verifier steps. -/
theorem unrankAgrees (d : Node) : Blincs.wotsMtUnrank (ba d) = (wotsMtBytes d).toArray := by
  have cap := s1_slice_capacities
  have hv : Valid (List.range 64).length (bucketsOf (bytes16ToNat d)) := by
    simp only [Valid, List.length_range, Nat.reduceSub, bucketsOf]
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · have := cap.1; omega
    · have := cap.2.1; omega
    · have := cap.2.2.1; omega
    · have := cap.2.2.2.1; omega
  obtain ⟨c1, _, c3⟩ := finish_spec (bucketsOf (bytes16ToNat d)) (List.range 64)
    (Array.replicate 64 0) List.nodup_range (by simp) hv
  rw [level2_eq _ _ (wotsSlices_eq d), wotsMtBytes, level1_eq]
  apply Array.ext'
  rw [List.length_range] at c3
  rw [← c3]
  apply List.ext_getElem
  · simp [c1]
  · intro i h1 h2
    have hi : i < (finish (List.range 64, Array.replicate 64 0)
        (bucketsOf (bytes16ToNat d))).size := by simpa using h1
    simp [hi]

end BlincsSecurity
