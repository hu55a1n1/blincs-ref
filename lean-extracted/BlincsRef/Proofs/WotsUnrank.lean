import BlincsRef.Proofs.WotsUnrankComb
import BlincsRef.Proofs.Parse

/-! # `wots::unrank` agrees with `WOTS_MT_Unrank` of the specification

The Rust function is `unrank` in `src/wots.rs`. The specification function is
`Blincs.wotsMtUnrank` in `lean/Blincs/WotsMT.lean`. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

/-! ## Lists -/

/-- The list `l` with the items at the positions `ps` deleted. `Blincs.unrankBucket` has the same
term. -/
def delAt (ps l : List Nat) : List Nat :=
  l.zipIdx.filterMap fun cj => if ps.contains cj.2 then none else some cj.1

theorem delAt_take_succ (ps l : List Nat) (n : Nat) (h : n < l.length) :
    delAt ps (l.take (n + 1)) =
      delAt ps (l.take n) ++ (if ps.contains n then [] else [l[n]]) := by
  have hn : min n l.length = n := by omega
  rw [List.take_succ_eq_append_getElem h]
  simp only [delAt, List.zipIdx_append, List.filterMap_append, List.length_take, hn]
  congr 1
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.filterMap_cons, List.filterMap_nil, Nat.zero_add]
  split <;> simp_all

theorem filterMap_zipIdx_sublist (P : Nat → Bool) (l : List Nat) (n : Nat) :
    ((l.zipIdx n).filterMap fun cj => if P cj.2 then none else some cj.1).Sublist l := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    simp only [List.zipIdx_cons, List.filterMap_cons]
    by_cases h : P n
    · simp only [h, ↓reduceIte]
      exact (ih (n + 1)).cons a
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact (ih (n + 1)).cons_cons a

theorem delAt_sublist (ps l : List Nat) : (delAt ps l).Sublist l :=
  filterMap_zipIdx_sublist (fun j => ps.contains j) l 0

theorem mem_delAt (ps l : List Nat) (c : Nat) (hnd : l.Nodup) :
    c ∈ delAt ps l ↔ c ∈ l ∧ ¬ ∃ p ∈ ps, l[p]? = some c := by
  simp only [delAt, List.mem_filterMap, Prod.exists, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨a, j, hj, hf⟩
    split at hf
    · simp at hf
    · rename_i hc
      simp only [Option.some.injEq] at hf
      subst hf
      refine ⟨List.mem_of_getElem? hj, ?_⟩
      rintro ⟨p, hp, hp2⟩
      have hj' := List.getElem?_eq_some_iff.mp hj
      have hp' := List.getElem?_eq_some_iff.mp hp2
      obtain ⟨h1, h2⟩ := hj'
      obtain ⟨h3, h4⟩ := hp'
      have := (List.Nodup.getElem_inj_iff hnd).mp (h2.trans h4.symm)
      subst this
      simp_all
  · rintro ⟨hc, hne⟩
    obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem hc
    refine ⟨c, j, by simp [hj, hjc], ?_⟩
    have : ¬ j ∈ ps := fun hm => hne ⟨j, hm, by simp [hj, hjc]⟩
    simp [this]

theorem foldl_set_length {α β : Type _} (g : β → Nat) (b : α) (ps : List β) (l : List α) :
    (ps.foldl (fun l p => l.set (g p) b) l).length = l.length := by
  induction ps generalizing l with
  | nil => rfl
  | cons p ps ih => simp [ih]

/-- The item `c` after a sequence of writes of the value `b`. -/
theorem foldl_set_getElem? {α β : Type _} (g : β → Nat) (b : α) (ps : List β) (l : List α)
    (c : Nat) (hc : c < l.length) :
    (ps.foldl (fun l p => l.set (g p) b) l)[c]? =
      if ∃ p ∈ ps, g p = c then some b else l[c]? := by
  induction ps generalizing l with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp]
    rw [ih _ (by simpa using hc)]
    by_cases h1 : ∃ p ∈ ps, g p = c
    · simp [h1]
    · by_cases h2 : g p = c
      · simp [h1, h2, hc]
      · simp [h1, h2, List.getElem?_set_ne h2]

/-! ## The loop that writes one digit -/

/-- The first inner loop of `unrank` writes `digit` at the chain `avail[p]`, for each position
`p`. -/
theorem wots.unrank_loop0_loop0.spec (iter : core.slice.iter.Iter Usize)
    (digits avail : Array U8 64#usize) (digit : U8)
    (hp : ∀ p ∈ iter.slice.val, p.val < 64)
    (hav : ∀ p ∈ iter.slice.val, (avail.val[p.val]!).val < 64) :
    wots.unrank_loop0_loop0 iter digits avail digit ⦃ d =>
      d.val.map (·.val) = (iter.slice.val.drop iter.i).foldl
        (fun l p => l.set (avail.val[p.val]!).val digit.val) (digits.val.map (·.val)) ⦄ := by
  unfold wots.unrank_loop0_loop0
  apply loop.spec_decr_nat
    (fun (p : core.slice.iter.Iter Usize × Array U8 64#usize) => p.1.slice.val.length - p.1.i)
    (fun p => p.1.slice = iter.slice ∧
      (p.1.slice.val.drop p.1.i).foldl
          (fun l p => l.set (avail.val[p.val]!).val digit.val) (p.2.val.map (·.val)) =
        (iter.slice.val.drop iter.i).foldl
          (fun l p => l.set (avail.val[p.val]!).val digit.val) (digits.val.map (·.val)))
  · rintro ⟨it, d⟩ ⟨h1, h2⟩
    simp only at h1 h2 ⊢
    unfold wots.unrank_loop0_loop0.body
    simp only [core.slice.iter.IteratorSliceIter.next]
    split
    · rename_i hi
      have hi' : it.i < it.slice.val.length := hi
      have hmem : it.slice.val[it.i] ∈ iter.slice.val := by rw [← h1]; exact List.getElem_mem _
      have hp' := hp _ hmem
      have hav' := hav _ hmem
      simp only [bind_ok]
      step as ⟨i, hi⟩
      have hiv : i.val = (avail.val[(it.slice.val[it.i]).val]!).val := by
        rw [hi, getElem!_pos avail.val _ (by simpa using hp')]
        rfl
      have hfrom : (core.convert.num.FromUsizeU8.from i).val =
          (avail.val[(it.slice.val[it.i]).val]!).val := by
        rw [core.convert.num.FromUsizeU8.from_val_eq, hiv]
      simp only [lift, bind_ok]
      step as ⟨a, ha⟩
      refine ⟨h1, ?_, by omega⟩
      rw [← h2, List.drop_eq_getElem_cons hi', List.foldl_cons, ha, Array.set_val_eq,
        List.map_set, hfrom]
    · rename_i hi
      have hi' : it.slice.val.length ≤ it.i := by
        have : it.slice.len.val = it.slice.val.length := rfl
        scalar_tac
      rw [← h2, List.drop_eq_nil_of_le hi']
      simp only [bind_ok]
      show WP.spec (ok (ControlFlow.done d)) _
      simp only [WP.spec_ok, List.foldl_nil]
  · exact ⟨rfl, rfl⟩

/-! ## The loop that deletes the positions from `avail` -/

theorem take_set_succ {α : Type _} (l : List α) (n : Nat) (x : α) (h : n < l.length) :
    (l.set n x).take (n + 1) = l.take n ++ [x] := by
  rw [List.take_succ_eq_append_getElem (by simpa using h), List.getElem_set_self,
    List.take_set_of_le (Nat.le_refl n)]

/-- The positions are in ascending order. Thus the loop finds each position with one compare. -/
theorem sorted_split (ps : List Nat) (hs : ps.Pairwise (· < ·)) (del read : Nat)
    (h5 : ∀ y ∈ ps.take del, y < read) (h6 : ∀ y ∈ ps.drop del, read ≤ y) :
    (ps.contains read = true ↔ ∃ h : del < ps.length, ps[del] = read) ∧
    (∀ h : del < ps.length, ps[del] = read →
      (∀ y ∈ ps.take (del + 1), y < read + 1) ∧ (∀ y ∈ ps.drop (del + 1), read + 1 ≤ y)) ∧
    (ps.contains read = false →
      (∀ y ∈ ps.take del, y < read + 1) ∧ (∀ y ∈ ps.drop del, read + 1 ≤ y)) := by
  have hpw : (ps.drop del).Pairwise (· < ·) := hs.sublist (List.drop_sublist _ _)
  refine ⟨⟨fun hc => ?_, fun ⟨h, e⟩ => ?_⟩, fun h e => ⟨fun y hy => ?_, fun y hy => ?_⟩,
    fun hc => ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
  · have hm : read ∈ ps := by simpa using hc
    rw [← List.take_append_drop del ps, List.mem_append] at hm
    rcases hm with hm | hm
    · have := h5 _ hm; omega
    · have hlt : del < ps.length := by
        by_contra hn
        rw [List.drop_eq_nil_of_le (by omega)] at hm
        simp at hm
      refine ⟨hlt, ?_⟩
      rw [List.drop_eq_getElem_cons hlt] at hm hpw h6
      rcases List.mem_cons.mp hm with hm | hm
      · exact hm.symm
      · have h1 := (List.pairwise_cons.mp hpw).1 _ hm
        have h2 := h6 ps[del] (List.mem_cons_self)
        omega
  · subst e
    simp
  · rw [List.take_succ_eq_append_getElem h, List.mem_append] at hy
    rcases hy with hy | hy
    · have := h5 _ hy; omega
    · simp at hy; omega
  · rw [List.drop_eq_getElem_cons h] at hpw
    have := (List.pairwise_cons.mp hpw).1 _ hy
    omega
  · have := h5 _ hy; omega
  · have h1 := h6 _ hy
    have hne : y ≠ read := by
      rintro rfl
      have : y ∈ ps := List.mem_of_mem_drop hy
      simp_all
    omega

theorem delete_skip (avail av : List U8) (read : Nat)
    (h7 : av.drop read = avail.drop read) : av.drop (read + 1) = avail.drop (read + 1) := by
  have := congrArg (List.drop 1) h7
  simpa [List.drop_drop] using this

theorem delete_write (avail av : List U8) (ps : List Nat) (read del : Nat)
    (hr : read < avail.length) (hl : av.length = avail.length) (hd : del ≤ read)
    (h7 : av.drop read = avail.drop read)
    (h8 : (av.take (read - del)).map (·.val) = delAt ps ((avail.map (·.val)).take read))
    (hn : ps.contains read = false) (x : U8) (hx : av[read]? = some x) :
    (av.set (read - del) x).drop (read + 1) = avail.drop (read + 1) ∧
    ((av.set (read - del) x).take (read + 1 - del)).map (·.val) =
      delAt ps ((avail.map (·.val)).take (read + 1)) := by
  have hxa : avail[read] = x := by
    have := congrArg (·[0]?) h7
    simp only [List.getElem?_drop, Nat.add_zero, hx] at this
    have h2 := List.getElem?_eq_getElem hr
    rw [h2] at this
    exact (Option.some.inj this).symm
  constructor
  · rw [List.drop_set_of_lt (by omega)]
    exact delete_skip _ _ _ h7
  · rw [show read + 1 - del = (read - del) + 1 by omega, take_set_succ _ _ _ (by omega),
      List.map_append, h8, delAt_take_succ _ _ _ (by simpa using hr), hn]
    simp [hxa]

/-- The second inner loop of `unrank` deletes the positions from the first `avail_len` items of
`avail`. The positions are in ascending order and below `avail_len`. -/
theorem wots.unrank_loop0_loop1.spec (avail_len k : Usize) (avail : Array U8 64#usize)
    (positions : Slice Usize) (ps : List Nat)
    (hlen : avail_len.val ≤ 64) (hk : positions.length = k.val)
    (hps : positions.val.map (·.val) = ps)
    (hsorted : ps.Pairwise (· < ·)) (hlt : ∀ y ∈ ps, y < avail_len.val) :
    wots.unrank_loop0_loop1 { start := 0#usize, «end» := avail_len } avail k positions 0#usize
    ⦃ a => (a.val.take (avail_len.val - k.val)).map (·.val) =
        delAt ps ((avail.val.map (·.val)).take avail_len.val) ⦄ := by
  unfold wots.unrank_loop0_loop1
  have hpsl : ps.length = k.val := by rw [← hps, ← hk]; simp
  apply loop.spec_decr_nat
    (fun (p : core.ops.range.Range Usize × Array U8 64#usize × Usize) =>
      avail_len.val - p.1.start.val)
    (fun p => p.1.end = avail_len ∧ p.1.start.val ≤ avail_len.val ∧ p.2.2.val ≤ k.val ∧
      p.2.2.val ≤ p.1.start.val ∧
      (∀ y ∈ ps.take p.2.2.val, y < p.1.start.val) ∧
      (∀ y ∈ ps.drop p.2.2.val, p.1.start.val ≤ y) ∧
      p.2.1.val.drop p.1.start.val = avail.val.drop p.1.start.val ∧
      (p.2.1.val.take (p.1.start.val - p.2.2.val)).map (·.val) =
        delAt ps ((avail.val.map (·.val)).take p.1.start.val))
  · rintro ⟨it, av, del⟩ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    simp only at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
    unfold wots.unrank_loop0_loop1.body
    step as ⟨o, it1, ho, hend⟩
    split at ho
    · rename_i hlt'
      obtain ⟨rfl, hst⟩ := ho
      simp only
      obtain ⟨hs1, hs2, hs3⟩ := sorted_split ps hsorted del.val it.start.val h5 h6
      have hlt2 : it.start.val < avail_len.val := by rw [← h1]; exact hlt'
      have hread : it.start.val < 64 := by omega
      have hrl : it.start.val < av.val.length := by simpa using hread
      have hx : av.val[it.start.val]? = some (av.val[it.start.val]'hrl) :=
        List.getElem?_eq_getElem _
      split
      · rename_i hdk
        have hdk' : del.val < ps.length := by rw [hpsl]; scalar_tac
        step as ⟨i, hi⟩
        have hiv : i.val = ps[del.val] := by
          rw [hi]; simp [← hps]
        split
        · rename_i heq
          have heq' : ps[del.val] = it.start.val := by rw [← hiv, heq]
          obtain ⟨hs4, hs5⟩ := hs2 hdk' heq'
          have hc : ps.contains it.start.val = true := hs1.mpr ⟨hdk', heq'⟩
          have hd := delAt_take_succ ps (avail.val.map (·.val)) it.start.val (by simpa using hread)
          rw [hc] at hd
          simp only [↓reduceIte, List.append_nil] at hd
          step*
          rw [hst, deleted1_post, hend, h1,
            show it.start.val + 1 - (del.val + 1) = it.start.val - del.val by omega, hd]
          exact ⟨rfl, by omega, by omega, by omega, hs4, hs5, delete_skip _ _ _ h7, h8, by omega⟩
        · rename_i hne
          have hnc : ps.contains it.start.val = false := by
            rw [Bool.eq_false_iff]
            intro hc
            obtain ⟨_, e⟩ := hs1.mp hc
            apply hne
            scalar_tac
          obtain ⟨hs4, hs5⟩ := hs3 hnc
          have hw := delete_write avail.val av.val ps it.start.val del.val (by simpa using hread)
            (by simp) h4 h7 h8 hnc _ hx
          step*
          have ha : a.val = av.val.set (it.start.val - del.val) (av.val[it.start.val]'hrl) := by
            rw [a_post, Array.set_val_eq, i2_post, i1_post]
          rw [hst, hend, h1, ha]
          exact ⟨rfl, by omega, by omega, by omega, hs4, hs5, hw.1, hw.2, by omega⟩
      · rename_i hdk
        have hnc : ps.contains it.start.val = false := by
          rw [Bool.eq_false_iff]
          intro hc
          obtain ⟨h, _⟩ := hs1.mp hc
          scalar_tac
        obtain ⟨hs4, hs5⟩ := hs3 hnc
        have hw := delete_write avail.val av.val ps it.start.val del.val (by simpa using hread)
          (by simp) h4 h7 h8 hnc _ hx
        step*
        have ha : a.val = av.val.set (it.start.val - del.val) (av.val[it.start.val]'hrl) := by
          rw [a_post, Array.set_val_eq, i1_post, i_post]
        rw [hst, hend, h1, ha]
        exact ⟨rfl, by omega, by omega, by omega, hs4, hs5, hw.1, hw.2, by omega⟩
    · rename_i hge
      obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      have hse : it.start.val = avail_len.val := by rw [h1] at hge; omega
      have hdel : del.val = k.val := by
        by_contra hn
        have hlt3 : del.val < ps.length := by omega
        have hm : ps[del.val] ∈ ps.drop del.val := by
          rw [List.drop_eq_getElem_cons hlt3]
          exact List.mem_cons_self
        have := h6 _ hm
        have := hlt _ (List.mem_of_mem_drop hm)
        omega
      rw [← hse, ← hdel]
      exact h8
  · simp [delAt]

/-! ## The loop over the buckets -/

/-- The iterator of the main loop of `unrank`: the digit `b`, the bucket sizes `ks` and the ranks
`rs` that remain. -/
abbrev unrankIter (b : U8) (ks : List Usize) (rs : List U64) :
    core.iter.adapters.zip.Zip (core.ops.range.RangeFrom U8)
      (core.iter.adapters.zip.Zip (core.array.iter.IntoIter Usize 4#usize)
        (core.array.iter.IntoIter U64 4#usize)) :=
  ⟨⟨b⟩, ⟨⟨ks⟩, ⟨rs⟩⟩⟩

theorem unrankIter_next_cons (b : U8) (k : Usize) (ks : List Usize) (r : U64) (rs : List U64)
    (hb : b.val < 255) :
    core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.ops.range.RangeFrom.Insts.CoreIterTraitsIteratorIterator core.iter.range.StepU8)
      (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
        (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator Usize 4#usize)
        (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator U64 4#usize))
      (unrankIter b (k :: ks) (r :: rs))
    ⦃ res => ∃ b' : U8, b'.val = b.val + 1 ∧ res = (some (b, (k, r)), unrankIter b' ks rs) ⦄ := by
  have hfwd : b.val < U8.max := by scalar_tac
  simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    core.ops.range.RangeFrom.Insts.CoreIterTraitsIteratorIterator.next,
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked, hfwd,
    WP.spec_ok, unrankIter]

theorem unrankIter_next_nil (b : U8) (rs : List U64) (hb : b.val < 255) :
    core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.ops.range.RangeFrom.Insts.CoreIterTraitsIteratorIterator core.iter.range.StepU8)
      (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
        (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator Usize 4#usize)
        (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator U64 4#usize))
      (unrankIter b [] rs)
    ⦃ res => res.1 = none ⦄ := by
  have hfwd : b.val < U8.max := by scalar_tac
  simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    core.ops.range.RangeFrom.Insts.CoreIterTraitsIteratorIterator.next,
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked, hfwd,
    WP.spec_ok]

theorem unrankComb_props' (n k r : Nat) (hk : k ≤ 23) (hn : n ≤ 64) (hkn : k ≤ n) :
    (∀ y ∈ Blincs.unrankComb n k r, y < n) ∧ (Blincs.unrankComb n k r).Pairwise (· < ·) := by
  by_cases hz : n = 0
  · have : Blincs.unrankComb n k r = [] :=
      List.length_eq_zero_iff.mp (by rw [unrankComb_length]; omega)
    rw [this]
    simp
  · exact unrankComb_props n k r hk hn hkn (by omega)

/-- The relation between the Rust state `(digits, avail, avail_len)` of the main loop and the
state `(avail, v)` of Algorithm 1 step 3.

The Rust code starts with the digit 4 in each chain. The specification writes the digit 4 to the
chains that remain in `avail` after the last bucket. -/
structure UnrankRel (digits avail : Array U8 64#usize) (avail_len : Usize)
    (st : List Nat × Array Nat) : Prop where
  le : avail_len.val ≤ 64
  av : (avail.val.map (·.val)).take avail_len.val = st.1
  lt : ∀ c ∈ st.1, c < 64
  nodup : st.1.Nodup
  size : st.2.size = 64
  dig : ∀ c < 64, (digits.val.map (·.val))[c]? = some (if c ∈ st.1 then 4 else st.2[c]!)
  range : ∀ x ∈ digits.val.map (·.val), x ≤ 4

theorem UnrankRel.length {digits avail : Array U8 64#usize} {avail_len : Usize}
    {st : List Nat × Array Nat} (h : UnrankRel digits avail avail_len st) :
    st.1.length = avail_len.val := by
  have := h.le
  rw [← h.av]
  simp
  omega

theorem UnrankRel.getElem? {digits avail : Array U8 64#usize} {avail_len : Usize}
    {st : List Nat × Array Nat} (h : UnrankRel digits avail avail_len st) (p : Nat)
    (hp : p < avail_len.val) : st.1[p]? = some (avail.val[p]!).val := by
  have hle := h.le
  have hp' : p < avail.val.length := by simp; omega
  rw [← h.av, List.getElem?_take_of_lt hp, List.getElem?_map, List.getElem?_eq_getElem hp',
    getElem!_pos avail.val p hp']
  rfl

theorem foldl_set!_toList {β : Type _} (g : β → Nat) (b : Nat) (ps : List β) (v : Array Nat) :
    (ps.foldl (fun v p => v.set! (g p) b) v).toList =
      ps.foldl (fun l p => l.set (g p) b) v.toList := by
  induction ps generalizing v with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp

theorem mem_foldl_set {α β : Type _} (g : β → Nat) (b : α) (ps : List β) (l : List α) (x : α)
    (h : x ∈ ps.foldl (fun l p => l.set (g p) b) l) : x = b ∨ x ∈ l := by
  induction ps generalizing l with
  | nil => exact Or.inr h
  | cons p ps ih =>
    rcases ih _ h with h | h
    · exact Or.inl h
    · rcases List.mem_or_eq_of_mem_set h with h | h
      · exact Or.inr h
      · exact Or.inl h

/-- One bucket of Algorithm 1 step 3 keeps the relation. -/
theorem UnrankRel.step {digits avail digits1 avail1 : Array U8 64#usize}
    {avail_len avail_len1 k : Usize} {st : List Nat × Array Nat} (digit : U8) (rank : Nat)
    (psU : List Usize)
    (h : UnrankRel digits avail avail_len st)
    (hk : k.val ≤ 23) (hkl : k.val ≤ avail_len.val) (hd : digit.val ≤ 4)
    (hps : psU.map (·.val) = Blincs.unrankComb st.1.length k.val rank)
    (hdig : digits1.val.map (·.val) = psU.foldl
      (fun l p => l.set (avail.val[p.val]!).val digit.val) (digits.val.map (·.val)))
    (hav : (avail1.val.map (·.val)).take (avail_len.val - k.val) =
      delAt (Blincs.unrankComb st.1.length k.val rank) ((avail.val.map (·.val)).take avail_len.val))
    (hlen : avail_len1.val = avail_len.val - k.val) :
    UnrankRel digits1 avail1 avail_len1 (Blincs.unrankBucket st digit.val k.val rank) := by
  obtain ⟨al, v⟩ := st
  have hl := h.length
  simp only at hl hps hav
  have hle := h.le
  generalize hpsdef : Blincs.unrankComb al.length k.val rank = ps at hps hav
  have hbucket : Blincs.unrankBucket (al, v) digit.val k.val rank =
      (delAt ps al, ps.foldl (fun v pj => v.set! al[pj]! digit.val) v) := by
    rw [← hpsdef]
    rfl
  have hpslt : ∀ p ∈ ps, p < al.length := by
    intro p hp
    rw [← hpsdef] at hp
    exact (unrankComb_props' al.length k.val rank hk (by omega) (by omega)).1 p hp
  rw [hbucket, h.av] at *
  have hsub := delAt_sublist ps al
  refine ⟨by omega, by rw [hlen]; exact hav, fun c hc => h.lt c (hsub.subset hc),
    h.nodup.sublist hsub, ?_, ?_, ?_⟩
  · have := congrArg List.length (foldl_set!_toList (fun pj => al[pj]!) digit.val ps v)
    rw [foldl_set_length] at this
    simpa [h.size] using this
  · intro c hc
    simp only
    have hE1 : (∃ p ∈ psU, (avail.val[p.val]!).val = c) ↔ ∃ p ∈ ps, al[p]? = some c := by
      constructor
      · rintro ⟨p, hp, e⟩
        have hm : p.val ∈ ps := by rw [← hps]; exact List.mem_map_of_mem hp
        have hpl := hpslt _ hm
        exact ⟨p.val, hm, by rw [h.getElem? p.val (by omega), e]⟩
      · rintro ⟨p, hp, e⟩
        have hpl := hpslt p hp
        rw [← hps] at hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        refine ⟨q, hq, ?_⟩
        rw [h.getElem? q.val (by omega)] at e
        exact Option.some.inj e
    have hE2 : (∃ p ∈ ps, al[p]! = c) ↔ ∃ p ∈ ps, al[p]? = some c := by
      constructor <;> rintro ⟨p, hp, e⟩ <;> refine ⟨p, hp, ?_⟩
      · rw [List.getElem?_eq_getElem (hpslt p hp), ← e, getElem!_pos al p (hpslt p hp)]
      · have hpl := hpslt p hp
        rw [List.getElem?_eq_getElem hpl] at e
        rw [getElem!_pos al p hpl]
        exact Option.some.inj e
    have h3 : ∀ a : Array Nat, a[c]! = (a.toList[c]?).getD 0 := by
      intro a
      rw [Array.getElem?_toList]
      exact getElem!_def a c
    have hv : (ps.foldl (fun v pj => v.set! al[pj]! digit.val) v)[c]! =
        if ∃ p ∈ ps, al[p]? = some c then digit.val else v[c]! := by
      have h1 := foldl_set!_toList (fun pj => al[pj]!) digit.val ps v
      have h2 := foldl_set_getElem? (fun pj => al[pj]!) digit.val ps v.toList c
        (by simpa [h.size] using hc)
      rw [← h1] at h2
      simp only [hE2] at h2
      rw [h3, h2, h3]
      split <;> rfl
    rw [hdig, foldl_set_getElem? _ _ _ _ _ (by simpa using hc), hv]
    simp only [hE1, mem_delAt ps al c h.nodup]
    have hdc := h.dig c hc
    simp only at hdc
    by_cases hE : ∃ p ∈ ps, al[p]? = some c
    · simp [hE]
    · simp [hE, hdc]
  · intro x hx
    rw [hdig] at hx
    rcases mem_foldl_set _ _ _ _ _ hx with hx | hx
    · omega
    · exact h.range x hx

/-- Algorithm 1 step 3 from the bucket `b` on. `krs` holds the pairs `(k, r)` that remain. -/
def unrankFold : Nat → List (Nat × Nat) → List Nat × Array Nat → List Nat × Array Nat
  | _, [], st => st
  | b, (k, r) :: krs, st => unrankFold (b + 1) krs (Blincs.unrankBucket st b k r)

theorem unrankFold_eq (b : Nat) (krs : List (Nat × Nat)) (st : List Nat × Array Nat) :
    (krs.zipIdx b).foldl (fun st ((k, r), b) => Blincs.unrankBucket st b k r) st =
      unrankFold b krs st := by
  induction krs generalizing b st with
  | nil => rfl
  | cons kr krs ih =>
    obtain ⟨k, r⟩ := kr
    simp only [List.zipIdx_cons, List.foldl_cons, unrankFold]
    exact ih _ _

theorem wots.unrank_loop0.unfold
    (iter : core.iter.adapters.zip.Zip (core.ops.range.RangeFrom U8)
      (core.iter.adapters.zip.Zip (core.array.iter.IntoIter Usize 4#usize)
        (core.array.iter.IntoIter U64 4#usize)))
    (digits avail : Array U8 64#usize) (avail_len : Usize) :
    wots.unrank_loop0 iter digits avail avail_len = (do
      let r ← wots.unrank_loop0.body iter digits avail avail_len
      match r with
      | ControlFlow.cont (iter1, digits1, avail1, avail_len1) =>
        wots.unrank_loop0 iter1 digits1 avail1 avail_len1
      | ControlFlow.done x => ok x) := by
  unfold wots.unrank_loop0
  conv_lhs => unfold loop
  congr 1
  funext r
  cases r with
  | cont x =>
    obtain ⟨a, b, c, d⟩ := x
    rfl
  | done x => rfl

theorem wots.unrank_loop0.body_nil_spec (b : U8) (rs : List U64)
    (digits avail : Array U8 64#usize) (avail_len : Usize) (hb : b.val < 255) :
    wots.unrank_loop0.body (unrankIter b [] rs) digits avail avail_len
    ⦃ res => res = ControlFlow.done digits ⦄ := by
  unfold wots.unrank_loop0.body
  apply WP.spec_bind (unrankIter_next_nil b rs hb)
  rintro ⟨o, it⟩ ho
  simp only at ho
  subst ho
  show WP.spec (ok (ControlFlow.done digits)) _
  simp only [WP.spec_ok]

/-- One round of the main loop of `unrank` is `unrankBucket`. -/
theorem wots.unrank_loop0.body_cons_spec (b : U8) (k : Usize) (ks : List Usize) (r : U64)
    (rs : List U64) (digits avail : Array U8 64#usize) (avail_len : Usize)
    (st : List Nat × Array Nat) (hR : UnrankRel digits avail avail_len st)
    (hb : b.val < 4) (hk : k.val ≤ 23) (hkl : k.val ≤ avail_len.val) :
    wots.unrank_loop0.body (unrankIter b (k :: ks) (r :: rs)) digits avail avail_len
    ⦃ res => ∃ (b' : U8) (d1 a1 : Array U8 64#usize) (l1 : Usize), b'.val = b.val + 1 ∧
      res = ControlFlow.cont (unrankIter b' ks rs, d1, a1, l1) ∧
      UnrankRel d1 a1 l1 (Blincs.unrankBucket st b.val k.val r.val) ∧
      l1.val = avail_len.val - k.val ⦄ := by
  unfold wots.unrank_loop0.body
  apply WP.spec_bind (unrankIter_next_cons b k ks r rs (by omega))
  rintro ⟨o, it⟩ ⟨b', hb', ho⟩
  simp only [Prod.mk.injEq] at ho
  obtain ⟨rfl, rfl⟩ := ho
  simp only
  have hle := hR.le
  have hl := hR.length
  step as ⟨positions1, back, hp1, hp1l⟩
  step as ⟨i, hi⟩
  have hiv : i.val = st.1.length := by
    rw [hi, hl]
    scalar_tac
  step as ⟨positions2, hp2⟩
  rw [hiv, hp1l] at hp2
  obtain ⟨hlt, hsorted⟩ := unrankComb_props' st.1.length k.val r.val hk (by omega) (by omega)
  have hp2l : positions2.length = k.val := by
    have := congrArg List.length hp2
    rw [unrankComb_length] at this
    simpa using this
  have hmem : ∀ p ∈ positions2.val, p.val < avail_len.val := by
    intro p hp
    have := hlt p.val (by rw [← hp2]; exact List.mem_map_of_mem hp)
    omega
  simp only [core.slice.Slice.iter, bind_ok]
  apply WP.spec_bind (wots.unrank_loop0_loop0.spec ⟨positions2, 0⟩ digits avail b
    (fun p hp => by have := hmem p hp; omega)
    (fun p hp => hR.lt _ (List.mem_of_getElem? (hR.getElem? p.val (hmem p hp)))))
  intro digits1 hd1
  apply WP.spec_bind (wots.unrank_loop0_loop1.spec avail_len k avail positions2 _ hle hp2l hp2
    hsorted (fun y hy => by have := hlt y hy; omega))
  intro avail1 ha1
  step as ⟨l1, hl1⟩
  exact ⟨b', digits1, avail1, l1, hb', rfl,
    UnrankRel.step b r.val positions2.val hR hk hkl (by omega) hp2 hd1
      (by rw [← List.map_take]; exact ha1) hl1, hl1⟩

/-- The main loop of `unrank` does the buckets that remain. -/
theorem wots.unrank_loop0.spec (ks : List Usize) :
    ∀ (b : U8) (rs : List U64) (digits avail : Array U8 64#usize) (avail_len : Usize)
      (st : List Nat × Array Nat),
      UnrankRel digits avail avail_len st →
      ks.length = rs.length → b.val + ks.length ≤ 4 →
      (∀ k ∈ ks, k.val ≤ 23) → (ks.map (·.val)).sum ≤ avail_len.val →
      wots.unrank_loop0 (unrankIter b ks rs) digits avail avail_len ⦃ d =>
        ∃ a l, UnrankRel d a l
          (unrankFold b.val ((ks.zip rs).map fun kr => (kr.1.val, kr.2.val)) st) ⦄ := by
  induction ks with
  | nil =>
    intro b rs digits avail avail_len st hR hlen hb hk hsum
    rw [wots.unrank_loop0.unfold]
    apply WP.spec_bind (wots.unrank_loop0.body_nil_spec b rs digits avail avail_len (by omega))
    rintro res rfl
    simp only [WP.spec_ok, List.zip_nil_left, List.map_nil, unrankFold]
    exact ⟨avail, avail_len, hR⟩
  | cons k ks ih =>
    intro b rs digits avail avail_len st hR hlen hb hk hsum
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
        at hlen hb hk hsum
      rw [wots.unrank_loop0.unfold]
      apply WP.spec_bind (wots.unrank_loop0.body_cons_spec b k ks r rs digits avail avail_len st
        hR (by omega) hk.1 (by omega))
      rintro res ⟨b', d1, a1, l1, hb', rfl, hR', hl1⟩
      simp only [List.zip_cons_cons, List.map_cons, unrankFold]
      rw [← hb']
      exact ih b' rs d1 a1 l1 _ hR' (by omega) (by omega) hk.2 (by omega)

/-! ## The bit slices -/

theorem leNat_eq (b : ByteArray) :
    Blincs.leNat b = b.data.toList.foldr (fun x acc => x.toNat + 256 * acc) 0 := by
  simp [Blincs.leNat, ByteArray.toList, toList_loop]

theorem foldr_ofNat (l : List U8) :
    (l.map fun b => UInt8.ofNat b.val).foldr (fun x acc => x.toNat + 256 * acc) 0 = leVal l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb : b.val < 256 := by scalar_tac
    simp only [List.map_cons, List.foldr_cons, ih, leVal]
    simp

/-- The little-endian integer of the bytes `i .. j` of a Rust byte array. -/
theorem leNat_extract {n : Usize} (x : Array U8 n) (i j : Nat) :
    Blincs.leNat ((bytesOf x).extract i j) = leVal ((x.val.take j).drop i) := by
  rw [leNat_eq, ← foldr_ofNat]
  congr 1
  simp [bytesOf, List.map_drop, List.map_take, List.drop_take]

theorem leVal_split (l : List U8) (k : Nat) :
    leVal l = leVal (l.take k) + 256 ^ k * leVal (l.drop k) := by
  induction k generalizing l with
  | zero => simp [leVal]
  | succ k ih =>
    cases l with
    | nil => simp [leVal]
    | cons b l =>
      have := ih l
      simp only [List.take_succ_cons, List.drop_succ_cons, leVal, List.foldr_cons] at this ⊢
      rw [this, Nat.pow_succ]
      ring

/-- The four bit slices of the 128-bit integer `lo + 2^64 * hi`. -/
theorem slices_arith (lo hi : Nat) (hlo : lo < 2 ^ 64) (hhi : hi < 2 ^ 64) :
    (lo + 2 ^ 64 * hi) % 2 ^ 64 % 2 ^ 57 = lo % 2 ^ 57 ∧
    ((lo + 2 ^ 64 * hi) >>> 57) % 2 ^ 64 % 2 ^ 35 = ((lo >>> 57) ||| (hi <<< 7)) % 2 ^ 35 ∧
    ((lo + 2 ^ 64 * hi) >>> 92) % 2 ^ 64 % 2 ^ 24 = (hi >>> 28) % 2 ^ 24 ∧
    ((lo + 2 ^ 64 * hi) >>> 116) % 2 ^ 64 = (hi >>> 52) % 2 ^ 12 := by
  have hor : (lo >>> 57) ||| (hi <<< 7) = hi * 2 ^ 7 + lo / 2 ^ 57 := by
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by rw [Nat.shiftRight_eq_div_pow]; omega),
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [hor]
  simp only [Nat.shiftRight_eq_div_pow]
  norm_num at hlo hhi ⊢
  omega

/-- The four bit slices of the specification are the bit slices of the 128-bit little-endian
integer of the digest. -/
theorem wotsSlices_eq (digest : Array U8 16#usize) :
    Blincs.wotsSlices (bytesOf digest) =
      [leVal digest.val % 2 ^ 64 % 2 ^ 57, (leVal digest.val >>> 57) % 2 ^ 64 % 2 ^ 35,
       (leVal digest.val >>> 92) % 2 ^ 64 % 2 ^ 24, (leVal digest.val >>> 116) % 2 ^ 64] := by
  have hlen : digest.val.length = 16 := by simp
  have hlo := leVal_lt (digest.val.take 8)
  have hhi := leVal_lt (digest.val.drop 8)
  rw [List.length_take, hlen] at hlo
  rw [List.length_drop, hlen] at hhi
  have hs := leVal_split digest.val 8
  rw [show (256 : Nat) ^ 8 = 2 ^ 64 by norm_num] at hs
  obtain ⟨a1, a2, a3, a4⟩ := slices_arith _ _ hlo hhi
  have h16 : digest.val.take 16 = digest.val := List.take_of_length_le (by omega)
  simp only [Blincs.wotsSlices, leNat_extract, List.drop_zero, h16]
  rw [hs, a1, a2, a3, a4]

/-! ## The function `unrank` -/

theorem mask_val (x i1 i2 i3 : U64) (n : Nat) (hn : n < 64) (h1 : i1.val = 1 <<< n % U64.size)
    (h2 : i2.val = i1.val - 1) (h3 : i3.val = (x &&& i2).val) : i3.val = x.val % 2 ^ n := by
  have hp : 2 ^ n < U64.size := by
    have := Nat.pow_lt_pow_right (a := 2) (by decide) hn
    scalar_tac
  rw [h3, UScalar.val_and, h2, h1, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hp,
    Nat.and_two_pow_sub_one_eq_mod]

theorem cast_u64_val (y : U128) : (UScalar.cast .U64 y).val = y.val % 2 ^ 64 := by
  rw [UScalar.cast_val_eq]
  rfl

/-- The value of `u128::from_le_bytes`. -/
theorem from_le_bytes_val_u128 (a : Array U8 16#usize) (w : U128)
    (h : w.bv = BitVec.cast (by simp) (BitVec.fromLEBytes (List.map U8.bv a.val))) :
    w.val = leVal a.val := by
  rw [← fromLEBytes_toNat]
  show w.bv.toNat = _
  rw [h, BitVec.toNat_cast]

/-- The start state of `unrank` and the start state of Algorithm 1 step 3. -/
theorem UnrankRel.init (avail : Array U8 64#usize) (havail : ∀ j < 64, (avail.val[j]!).val = j) :
    UnrankRel (Array.repeat 64#usize 4#u8) avail 64#usize (List.range 64, Array.replicate 64 0) := by
  refine ⟨by simp, ?_, by simp, List.nodup_range, by simp, ?_, ?_⟩
  · apply List.ext_getElem
    · simp
    · intro j h1 h2
      have hj : j < 64 := by simpa using h2
      have := havail j hj
      rw [getElem!_pos avail.val j (by simpa using hj)] at this
      simp [this]
  · intro c hc
    have hrep : (Array.repeat 64#usize 4#u8).val = List.replicate 64 4#u8 := rfl
    rw [hrep, List.map_replicate, List.getElem?_replicate]
    simp only [hc, ↓reduceIte, List.mem_range]
    rfl
  · intro x hx
    simp at hx
    omega

/-- The last step of Algorithm 1 step 3 writes the digit 4. The Rust code has the digit 4 in
these chains from the start. -/
theorem UnrankRel.final {d a : Array U8 64#usize} {l : Usize} {st : List Nat × Array Nat}
    (hR : UnrankRel d a l st) :
    d.val.map (·.val) = (st.1.foldl (fun v c => v.set! c 4) st.2).toList := by
  rw [foldl_set!_toList (fun c => c) 4 st.1 st.2]
  apply List.ext_getElem?
  intro c
  by_cases hc : c < 64
  · rw [foldl_set_getElem? _ _ _ _ _ (by simpa [hR.size] using hc), hR.dig c hc]
    have hsz : c < st.2.size := by rw [hR.size]; exact hc
    by_cases hm : c ∈ st.1
    · simp [hm]
    · simp [hm, hsz]
  · have h1 : (d.val.map (·.val)).length ≤ c := by simp; omega
    have h2 : (st.1.foldl (fun l p => l.set p 4) st.2.toList).length ≤ c := by
      rw [foldl_set_length (fun c => c)]
      simp [hR.size]
      omega
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

theorem wotsMtUnrank_eq (d : ByteArray) :
    Blincs.wotsMtUnrank d =
      (unrankFold 0 ([23, 14, 12, 9].zip (Blincs.wotsSlices d))
        (List.range 64, Array.replicate 64 0)).1.foldl (fun v c => v.set! c 4)
      (unrankFold 0 ([23, 14, 12, 9].zip (Blincs.wotsSlices d))
        (List.range 64, Array.replicate 64 0)).2 := by
  simp only [Blincs.wotsMtUnrank]
  rw [unrankFold_eq]

/-- The closure of `unrank` gives the chain index as a byte. -/
theorem unrank_closure_spec (j : Usize) (hj : j.val < 64) :
    wots.unrank.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut () j
      ⦃ v c => v.val = j.val ∧ c = () ⦄ := by
  unfold wots.unrank.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut
  step*

/-- `unrank(digest)` returns the digits of `WOTS_MT_Unrank(digest)`. The function returns a value
for each 16-byte digest. Each digit is in `0..=4`. -/
@[step]
theorem wots.unrank.spec (digest : Array U8 16#usize) :
    wots.unrank digest ⦃ d =>
      d.val.map (·.val) = (Blincs.wotsMtUnrank (bytesOf digest)).toList ∧
      ∀ u ∈ d.val, u.val ≤ 4 ⦄ := by
  unfold wots.unrank
  iterate 17 step
  have hD := from_le_bytes_val_u128 digest d d_post
  have e3 : i3.val = leVal digest.val % 2 ^ 64 % 2 ^ 57 := by
    rw [mask_val i i1 i2 i3 57 (by decide) i1_post i2_post i3_post, i_post, cast_u64_val, hD]
  have e8 : i8.val = (leVal digest.val >>> 57) % 2 ^ 64 % 2 ^ 35 := by
    rw [mask_val i5 i6 i7 i8 35 (by decide) i6_post i7_post i8_post, i5_post, cast_u64_val,
      i4_post, hD]
  have e13 : i13.val = (leVal digest.val >>> 92) % 2 ^ 64 % 2 ^ 24 := by
    rw [mask_val i10 i11 i12 i13 24 (by decide) i11_post i12_post i13_post, i10_post,
      cast_u64_val, i9_post, hD]
  have e15 : i15.val = (leVal digest.val >>> 116) % 2 ^ 64 := by
    rw [i15_post, cast_u64_val, i14_post, hD]
  step with core.array.from_fn.spec_stateless_getElem! _ _ _ (fun j (v : U8) => v.val = j)
    as ⟨avail, havail⟩
  · intro j hj
    exact unrank_closure_spec j (by simpa using hj)
  simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
    core.iter.traits.iterator.Iterator.zip.trait_default,
    core.iter.traits.iterator.Iterator.zip.default,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok]
  have hb : wots.BUCKETS.val = [23#usize, 14#usize, 12#usize, 9#usize] := by
    unfold wots.BUCKETS
    rfl
  have hsteps : params.WOTS_STEPS = 4#u8 := by
    unfold params.WOTS_STEPS
    rfl
  have hchains : params.WOTS_CHAINS = 64#usize := by
    unfold params.WOTS_CHAINS
    rfl
  rw [hb, hsteps, hchains]
  have havail' : ∀ j < 64, (avail.val[j]!).val = j := by
    intro j hj
    have := havail j hj
    rwa [Array.getElem!_Nat_eq] at this
  have hloop := wots.unrank_loop0.spec [23#usize, 14#usize, 12#usize, 9#usize] 0#u8
    [i3, i8, i13, i15] _ avail 64#usize _ (UnrankRel.init avail havail') rfl (by simp)
    (by simp) (by simp)
  apply WP.spec_bind hloop
  rintro d1 ⟨a, l, hR⟩
  simp only [WP.spec_ok]
  refine ⟨?_, fun u hu => hR.range u.val (List.mem_map_of_mem hu)⟩
  rw [hR.final, wotsMtUnrank_eq, wotsSlices_eq]
  simp [e3, e8, e13, e15]

/-! ## The digit range

The chain functions need each digit in `0..=4`. The two lemmas below state this fact for the Rust
function and for the specification. -/

/-- Each digit of `unrank(digest)` is in `0..=4`. -/
theorem wots.unrank.digit_range (digest : Array U8 16#usize) :
    wots.unrank digest ⦃ d => ∀ u ∈ d.val, u.val ≤ 4 ⦄ :=
  WP.spec_mono (wots.unrank.spec digest) fun _ h => h.2

/-- `WOTS_MT_Unrank` of a 16-byte digest has 64 digits, and each digit is in `0..=4`. -/
theorem wotsMtUnrank_digit_le (digest : Array U8 16#usize) :
    (Blincs.wotsMtUnrank (bytesOf digest)).size = 64 ∧
    ∀ x ∈ (Blincs.wotsMtUnrank (bytesOf digest)).toList, x ≤ 4 := by
  obtain ⟨d, hd, hrange⟩ := WP.spec_exists (wots.unrank.spec digest)
  constructor
  · have := congrArg List.length hd
    simpa using this.symm
  · intro x hx
    rw [← hd] at hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact hrange u hu

end blincs_ref
