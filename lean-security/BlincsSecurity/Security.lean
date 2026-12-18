import BlincsSecurity.Verify
import BlincsSecurity.KeyGen
import BlincsSecurity.Sign
import BlincsSecurity.Cache
import BlincsSecurity.Blake3WF

/-! # The Level 1 security bound, stated for the Level 2 scheme

`forgery2 p A x` is the winning event of the byte game with Level 2 `Blincs.keyGenInternal`,
`Blincs.signInternal` (no cache) and `Blincs.verify`. `forgery p A x` is the same event with
the Level 1 signer of `model p` as the signing oracle. The two events are equal. -/

namespace BlincsSecurity
open SlincsV2EndToEnd SlincsV2Prob SlincsV2Prob.Sample SlincsV2Prob.Capped

variable {p : Blincs.Prims} {U n per : Nat}

/-- The public key bytes that Level 2 `keyGenInternal` gives for the seed `sk ∥ P`. -/
def pkOf (p : Blincs.Prims) (sk P : Seed) : List UInt8 :=
  match Blincs.keyGenInternal p (ba sk ++ ba P) with
  | some out => out.1.data.toList
  | none => []

theorem pkOf_eq (hp : WF p) (sk P : Seed) :
    pkOf p sk P = concreteEncVK (P, keyGenTopG0 (model p) P ((model p).prfWots sk)) := by
  have h := keyGenInternal_pk hp sk P 0
  unfold pkOf
  cases hk : Blincs.keyGenInternal p (ba sk ++ ba P) with
  | none => rw [hk] at h; cases h
  | some out =>
    rw [hk] at h
    simp only [Option.map_some, Option.some.injEq] at h
    simp only [h]; rfl

/-- The adversary `A` gives a pair `(M, sig)` that Level 2 `verify` accepts for the public key of
one user, and that user did not get `sig` as the answer to a signing query on `M`. -/
def forgery (p : Blincs.Prims) (A : ByteAdv U Msg)
    (x : (Fin U → Seed) × (Fin U → Seed) × (Nat → Seed)) : Prop :=
  let Pi := model p
  let vkB : Fin U → List UInt8 := fun u => pkOf p (x.1 u) (x.2.1 u)
  let signB : Nat → (Fin U × Msg) → List UInt8 := fun s qm =>
    let r := Pi.prfMsg (Pi.prfSkPrf (x.1 qm.1) (x.2.1 qm.1)) (x.2.2 s) qm.2
    concreteEncSig (signLazyG0 Pi (x.2.1 qm.1) (Pi.prfFors (x.1 qm.1)) (Pi.prfWots (x.1 qm.1)) r qm.2)
  let exB := runOracle (logOracle signB) (0, []) (A vkB)
  Blincs.verify p (ofList (vkB exB.2.1)) (ofList exB.2.2.1.val) (ofList exB.2.2.2) = true ∧
  ∀ q ∈ userHistory exB.1.2 exB.2.1, ¬(q.1 = exB.2.2.1 ∧ q.2 = exB.2.2.2)

theorem size_ofList_msg (m : Msg) : (ofList m.val).size < 2 ^ 64 := by
  rw [← length_data]; exact m.property

theorem forgery_iff (hp : WF p) (A : ByteAdv U Msg)
    (x : (Fin U → Seed) × (Fin U → Seed) × (Nat → Seed)) :
    forgery p A x ↔ winExpG0Bytes (model p) A x := by
  obtain ⟨sk, P, opt⟩ := x
  unfold forgery
  simp only [pkOf_eq hp]
  exact and_congr (verify_iff hp _ _ _ (size_ofList_msg _)) Iff.rfl

/-- The forgery event on a trial of the capped game. -/
def forgeryEvent (p : Blincs.Prims) : Event U Msg n per :=
  fun z => forgery p z.1.play (z.2.1.skSeed, z.2.1.P, z.2.1.opt)

/-- The Level 1 capped MU-SUF-CMA bound, for the event that Level 2 `verify` accepts a new
`(M, sig)` pair under a public key from Level 2 `keyGenInternal`. -/
theorem verify_capped_mu_suf_cma (hp : WF p) (cap : Cap)
    (c : FinDist (Player U Msg n per)) (hu : U ≤ 10 ^ 15) (hc : 0 < totalW c) :
    let d := runs alphabet c
    let Pi := model p
    let T := totalW d; let G := mass d (good cap); let B := denominator cap
    0 < G ∧ mass d (forgeryEvent p) * G * B ≤
      numerator U cap * T * G + prfs Pi d * G * B + post Pi d cap * T * B := by
  have h := slincs128_packed_capped_mu_suf_cma cap (liftH p) (liftD p) c hu hc
  have e : mass (runs alphabet c) (forgeryEvent p) = mass (runs alphabet c) (byteWin (model p)) :=
    mass_congr _ _ _ (fun z => forgery_iff hp _ _)
  intro d Pi T G B
  rw [show mass d (forgeryEvent p) = mass d (byteWin (model p)) from e]
  exact h

/-! ## The signing oracle -/

theorem ofList_pkOf (hp : WF p) (sk P : Seed) :
    ofList (pkOf p sk P) = ba P ++ ba (keyGenTopG0 (model p) P ((model p).prfWots sk)) := by
  rw [pkOf_eq hp]
  apply ByteArray.ext; apply Array.ext'
  rw [toList_append]; rfl

/-- Level 2 `signInternal` with no cache, on a seed `sk ∥ P` and its public key, gives the
Level 1 signature bytes. -/
theorem signInternal_eq (hp : WF p) (sk P opt : Seed) (m : Msg) :
    Blincs.signInternal p (ba sk ++ ba P) (ofList (pkOf p sk P)) (ba opt) (ofList m.val) =
      some (ofList (concreteEncSig (signLazyG0 (model p) P ((model p).prfFors sk)
        ((model p).prfWots sk) ((model p).prfMsg ((model p).prfSkPrf sk P) opt m) m))) := by
  rw [ofList_pkOf hp]
  exact signInternal_core hp sk P opt m (ofList m.val) rfl

/-- The signature bytes that Level 2 `signInternal` gives, with no cache. -/
def sigOf (p : Blincs.Prims) (sk P opt : Seed) (m : Msg) : List UInt8 :=
  match Blincs.signInternal p (ba sk ++ ba P) (ofList (pkOf p sk P)) (ba opt) (ofList m.val) with
  | some sig => sig.data.toList
  | none => []

/-- The winning event of the byte game, with Level 2 `keyGenInternal`, `signInternal` and
`verify`. Each user `u` has the seed `x.1 u ∥ x.2.1 u`. Query `s` uses `opt_rand = x.2.2 s`. -/
def forgery2 (p : Blincs.Prims) (A : ByteAdv U Msg)
    (x : (Fin U → Seed) × (Fin U → Seed) × (Nat → Seed)) : Prop :=
  let vkB : Fin U → List UInt8 := fun u => pkOf p (x.1 u) (x.2.1 u)
  let signB : Nat → (Fin U × Msg) → List UInt8 := fun s qm =>
    sigOf p (x.1 qm.1) (x.2.1 qm.1) (x.2.2 s) qm.2
  let exB := runOracle (logOracle signB) (0, []) (A vkB)
  Blincs.verify p (ofList (vkB exB.2.1)) (ofList exB.2.2.1.val) (ofList exB.2.2.2) = true ∧
  ∀ q ∈ userHistory exB.1.2 exB.2.1, ¬(q.1 = exB.2.2.1 ∧ q.2 = exB.2.2.2)

theorem forgery2_iff (hp : WF p) (A : ByteAdv U Msg)
    (x : (Fin U → Seed) × (Fin U → Seed) × (Nat → Seed)) : forgery2 p A x ↔ forgery p A x := by
  have e : ∀ sk P opt m, sigOf p sk P opt m =
      concreteEncSig (signLazyG0 (model p) P ((model p).prfFors sk) ((model p).prfWots sk)
        ((model p).prfMsg ((model p).prfSkPrf sk P) opt m) m) := fun sk P opt m => by
    unfold sigOf; rw [signInternal_eq hp]; rfl
  unfold forgery2 forgery
  simp only [e]

/-- The Level 2 forgery event on a trial of the capped game. -/
def forgeryEvent2 (p : Blincs.Prims) : Event U Msg n per :=
  fun z => forgery2 p z.1.play (z.2.1.skSeed, z.2.1.P, z.2.1.opt)

/-- The end-to-end statement: the Level 1 capped MU-SUF-CMA bound for the Level 2 scheme. -/
theorem level2_capped_mu_suf_cma (hp : WF p) (cap : Cap) (c : FinDist (Player U Msg n per))
    (hu : U ≤ 10 ^ 15) (hc : 0 < totalW c) :
    let d := runs alphabet c
    let Pi := model p
    let T := totalW d; let G := mass d (good cap); let B := denominator cap
    0 < G ∧ mass d (forgeryEvent2 p) * G * B ≤
      numerator U cap * T * G + prfs Pi d * G * B + post Pi d cap * T * B := by
  have h := verify_capped_mu_suf_cma hp cap c hu hc
  have e : mass (runs alphabet c) (forgeryEvent2 p) = mass (runs alphabet c) (forgeryEvent p) :=
    mass_congr _ _ _ (fun z => forgery2_iff hp _ _)
  intro d Pi T G B
  rw [show mass d (forgeryEvent2 p) = mass d (forgeryEvent p) from e]
  exact h

/-- The bound for the BLAKE3 primitives of BLINCS. -/
theorem blincs_capped_mu_suf_cma (cap : Cap) (c : FinDist (Player U Msg n per))
    (hu : U ≤ 10 ^ 15) (hc : 0 < totalW c) :
    let d := runs alphabet c
    let Pi := model Blincs.blake3Prims
    let T := totalW d; let G := mass d (good cap); let B := denominator cap
    0 < G ∧ mass d (forgeryEvent2 Blincs.blake3Prims) * G * B ≤
      numerator U cap * T * G + prfs Pi d * G * B + post Pi d cap * T * B :=
  level2_capped_mu_suf_cma blake3Prims_wf cap c hu hc

/-! ## The signing oracle with a layer-2 cache -/

/-- The signature bytes that Level 2 `signInternal` gives with the public key and the cache of
`keyGenInternal` for `hmin`. -/
def sigOfCache (p : Blincs.Prims) (hmin : Nat) (sk P opt : Seed) (m : Msg) : List UInt8 :=
  match Blincs.keyGenInternal p (ba sk ++ ba P) hmin with
  | some out =>
    match Blincs.signInternal p (ba sk ++ ba P) out.1 (ba opt) (ofList m.val) (some out.2) with
    | some sig => sig.data.toList
    | none => []
  | none => []

theorem sigOfCache_eq (hp : WF p) (hmin : Nat) (h : hmin ≤ 14) (sk P opt : Seed) (m : Msg) :
    sigOfCache p hmin sk P opt m = sigOf p sk P opt m := by
  have hpk := keyGenInternal_pk hp sk P hmin
  unfold sigOfCache sigOf
  cases hk : Blincs.keyGenInternal p (ba sk ++ ba P) hmin with
  | none => rw [hk] at hpk; cases hpk
  | some out =>
    obtain ⟨pk, cache⟩ := out
    rw [hk] at hpk
    simp only [Option.map_some, Option.some.injEq] at hpk
    simp only []
    rw [signInternal_cache hp sk P opt m hmin h pk cache hk, hpk, ← pkOf_eq hp]

/-- The winning event of the byte game, with Level 2 `keyGenInternal`, `signInternal` and
`verify`. The signer of user `u` uses the cache of `keyGenInternal` for `hmin u`. -/
def forgeryCache (p : Blincs.Prims) (hmin : Fin U → Nat) (A : ByteAdv U Msg)
    (x : (Fin U → Seed) × (Fin U → Seed) × (Nat → Seed)) : Prop :=
  let vkB : Fin U → List UInt8 := fun u => pkOf p (x.1 u) (x.2.1 u)
  let signB : Nat → (Fin U × Msg) → List UInt8 := fun s qm =>
    sigOfCache p (hmin qm.1) (x.1 qm.1) (x.2.1 qm.1) (x.2.2 s) qm.2
  let exB := runOracle (logOracle signB) (0, []) (A vkB)
  Blincs.verify p (ofList (vkB exB.2.1)) (ofList exB.2.2.1.val) (ofList exB.2.2.2) = true ∧
  ∀ q ∈ userHistory exB.1.2 exB.2.1, ¬(q.1 = exB.2.2.1 ∧ q.2 = exB.2.2.2)

theorem forgeryCache_iff (hp : WF p) (hmin : Fin U → Nat) (h : ∀ u, hmin u ≤ 14)
    (A : ByteAdv U Msg) (x : (Fin U → Seed) × (Fin U → Seed) × (Nat → Seed)) :
    forgeryCache p hmin A x ↔ forgery2 p A x := by
  unfold forgeryCache forgery2
  simp only [sigOfCache_eq hp _ (h _)]

/-- The Level 2 forgery event with cached signers, on a trial of the capped game. -/
def forgeryEventCache (p : Blincs.Prims) (hmin : Fin U → Nat) : Event U Msg n per :=
  fun z => forgeryCache p hmin z.1.play (z.2.1.skSeed, z.2.1.P, z.2.1.opt)

/-- The Level 1 capped MU-SUF-CMA bound for the Level 2 scheme with cached signers. -/
theorem level2_cache_capped_mu_suf_cma (hp : WF p) (hmin : Fin U → Nat) (h : ∀ u, hmin u ≤ 14)
    (cap : Cap) (c : FinDist (Player U Msg n per)) (hu : U ≤ 10 ^ 15) (hc : 0 < totalW c) :
    let d := runs alphabet c
    let Pi := model p
    let T := totalW d; let G := mass d (good cap); let B := denominator cap
    0 < G ∧ mass d (forgeryEventCache p hmin) * G * B ≤
      numerator U cap * T * G + prfs Pi d * G * B + post Pi d cap * T * B := by
  have h1 := level2_capped_mu_suf_cma hp cap c hu hc
  have e : mass (runs alphabet c) (forgeryEventCache p hmin) =
      mass (runs alphabet c) (forgeryEvent2 p) :=
    mass_congr _ _ _ (fun z => forgeryCache_iff hp hmin h _ _)
  intro d Pi T G B
  rw [show mass d (forgeryEventCache p hmin) = mass d (forgeryEvent2 p) from e]
  exact h1

/-- The bound for the BLAKE3 primitives of BLINCS, with cached signers. -/
theorem blincs_cache_capped_mu_suf_cma (hmin : Fin U → Nat) (h : ∀ u, hmin u ≤ 14)
    (cap : Cap) (c : FinDist (Player U Msg n per)) (hu : U ≤ 10 ^ 15) (hc : 0 < totalW c) :
    let d := runs alphabet c
    let Pi := model Blincs.blake3Prims
    let T := totalW d; let G := mass d (good cap); let B := denominator cap
    0 < G ∧ mass d (forgeryEventCache Blincs.blake3Prims hmin) * G * B ≤
      numerator U cap * T * G + prfs Pi d * G * B + post Pi d cap * T * B :=
  level2_cache_capped_mu_suf_cma blake3Prims_wf hmin h cap c hu hc

end BlincsSecurity
