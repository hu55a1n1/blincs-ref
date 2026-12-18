import Blincs.Blake3Instance
import BlincsSecurity.Security

/-! # Statements that are not yet proved

The default build target does not include this file. Each `sorry` below is an open proof
obligation. `level2_capped_mu_suf_cma` has a complete proof from `signInternal_eq`. -/

namespace BlincsSecurity
open SlincsV2EndToEnd SlincsV2Prob SlincsV2Prob.Sample SlincsV2Prob.Capped

variable {p : Blincs.Prims} {U n per : Nat}

/-- Not yet proved. Level 2 `signInternal` with no cache, on a seed `sk ∥ P` and its public key,
gives the Level 1 signature bytes. -/
theorem signInternal_eq (hp : WF p) (sk P opt : Seed) (m : Msg) :
    Blincs.signInternal p (ba sk ++ ba P) (ofList (pkOf p sk P)) (ba opt) (ofList m.val) =
      some (ofList (concreteEncSig (signLazyG0 (model p) P ((model p).prfFors sk)
        ((model p).prfWots sk) ((model p).prfMsg ((model p).prfSkPrf sk P) opt m) m))) := by
  sorry

/-- Not yet proved. A cache from Level 2 `keyGenInternal` does not change the signature. -/
theorem signInternal_cache (hp : WF p) (sk P opt : Seed) (m : Msg) (hmin : Nat) (h : hmin ≤ 14)
    (pk cache : ByteArray)
    (hk : Blincs.keyGenInternal p (ba sk ++ ba P) hmin = some (pk, cache)) :
    Blincs.signInternal p (ba sk ++ ba P) pk (ba opt) (ofList m.val) (some cache) =
      Blincs.signInternal p (ba sk ++ ba P) pk (ba opt) (ofList m.val) := by
  sorry

/-- Not yet proved. Each output of the BLAKE3 primitives has 32 bytes. -/
theorem blake3Prims_wf : WF Blincs.blake3Prims := by
  sorry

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

/-- The forgery event on a trial of the capped game. -/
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

end BlincsSecurity
