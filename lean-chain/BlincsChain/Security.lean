import BlincsChain.Rust

/-! # The security bound for the Rust functions

`rustForgery` is the winning event of the byte game of `BlincsSecurity.forgeryCache`, with the
total functions of the Rust `hazmat` module in the place of the Level 2 functions. For
`HashRefines p`, the two events are equal. Thus the bound of
`BlincsSecurity.blincs_cache_capped_mu_suf_cma` holds for the Rust event. -/

open Aeneas Aeneas.Std Result
open blincs_ref BlincsSecurity
open SlincsV2EndToEnd SlincsV2Prob SlincsV2Prob.Sample SlincsV2Prob.Capped

namespace BlincsChain

variable {p : Blincs.Prims} {U n per : Nat}

/-! ## Bytes of the game as Rust values -/

/-- The Rust byte for a byte of the game. -/
def u8 (b : UInt8) : U8 := ⟨b.toBitVec⟩

/-- The Rust bytes for a byte list of the game. -/
def u8s (l : List UInt8) : List U8 := l.map u8

@[simp] theorem length_u8s (l : List UInt8) : (u8s l).length = l.length := List.length_map _

theorem bytesOfList_u8s (l : List UInt8) : bytesOfList (u8s l) = ofList l := by
  have e : ∀ b : UInt8, UInt8.ofNat (u8 b).val = b := fun b => by
    show UInt8.ofNat b.toBitVec.toNat = b
    simp
  simp [bytesOfList, u8s, ofList, List.map_map, Function.comp_def, e]

/-- The Rust array for a byte list of length `n`. -/
def arr {n : Usize} (l : List UInt8) (h : l.length = n.val) : Array U8 n :=
  Array.from (u8s l) (by rw [length_u8s, h])

theorem bytesOf_arr {n : Usize} (l : List UInt8) (h : l.length = n.val) :
    bytesOf (arr l h : Array U8 n) = ofList l := by
  rw [bytesOf_eq, arr, Array.from_val, bytesOfList_u8s]

/-- The 64-byte Rust seed `sk ∥ P`. -/
def seedArr (sk P : Seed) : Array U8 64#usize :=
  arr (sk.val ++ P.val) (by rw [List.length_append, sk.property, P.property]; rfl)

theorem bytesOf_seedArr (sk P : Seed) : bytesOf (seedArr sk P) = ba sk ++ ba P := by
  rw [seedArr, bytesOf_arr]
  apply ByteArray.ext; apply Array.ext'
  rw [toList_append]; rfl

/-- The 32-byte Rust array of a Level 1 value. -/
def arr32 (x : Seed) : Array U8 32#usize := arr x.val (by rw [x.property]; rfl)

theorem bytesOf_arr32 (x : Seed) : bytesOf (arr32 x) = ba x := bytesOf_arr _ _

/-- The message of the game as one Rust message part. `hsz` says that a Rust slice can hold
`2^64 - 1` elements (a 64-bit `usize`). -/
def msgParts (hsz : 2 ^ 64 - 1 ≤ Usize.max) (m : Msg) : Slice (Slice U8) :=
  Slice.from [Slice.from (u8s m.val) (by have := m.property; rw [length_u8s]; omega)]
    (by have : 1 ≤ 2 ^ 64 - 1 := by decide
        exact Nat.le_trans this hsz)

theorem concat_msgParts (hsz : 2 ^ 64 - 1 ≤ Usize.max) (m : Msg) :
    Blincs.concat ((msgParts hsz m).val.map bytesOfSlice) = ofList m.val := by
  simp only [msgParts, Slice.from_val, List.map_cons, List.map_nil, Blincs.concat,
    List.foldl_cons, List.foldl_nil, bytesOfSlice_eq, bytesOfList_u8s]
  exact ByteArray.empty_append

/-! ## The three functions of the game, from the Rust functions -/

/-- The public key bytes that Rust key generation gives for the seed `sk ∥ P` and `hmin`. -/
def rustPkOf (sk P : Seed) (hmin : Nat) : List UInt8 :=
  match rustKeygen (seedArr sk P) hmin with
  | some layer2 => (rustPk (seedArr sk P) layer2).data.toList
  | none => []

/-- The signature bytes that Rust `sign` gives with the layer-2 slice of Rust key generation for
`hmin`. -/
def rustSigOf (hsz : 2 ^ 64 - 1 ≤ Usize.max) (hmin : Nat) (sk P opt : Seed) (m : Msg) :
    List UInt8 :=
  match rustKeygen (seedArr sk P) hmin with
  | some layer2 =>
    match rustSign (seedArr sk P) layer2 (msgParts hsz m) (arr32 opt) with
    | some sig => (bytesOf sig).data.toList
    | none => []
  | none => []

/-- Rust `verify` on byte lists. The Rust function takes a 48-byte key and a 6,656-byte
signature. A list of a different length is outside the Rust array type, and the result is `false`. -/
def rustVerifyBytes (hsz : 2 ^ 64 - 1 ≤ Usize.max) (pk : List UInt8) (m : Msg)
    (sig : List UInt8) : Bool :=
  if h : pk.length = 48 ∧ sig.length = 6656 then
    rustVerify (arr pk (by rw [h.1]; rfl)) (msgParts hsz m) (arr sig (by rw [h.2]; rfl))
  else false

theorem rustPkOf_eq (hr : HashRefines p) (hp : WF p) (sk P : Seed) {hmin : Nat}
    (h : hmin ≤ 14) : rustPkOf sk P hmin = pkOf p sk P := by
  obtain ⟨layer2, hk, -, hK⟩ := rustKeygen_eq hr (seedArr sk P) hmin h
  rw [bytesOf_seedArr] at hK
  have h1 := keyGenInternal_pk hp sk P hmin
  rw [hK] at h1
  simp only [Option.map_some, Option.some.injEq] at h1
  rw [rustPkOf, hk, pkOf_eq hp]
  simp only [h1]
  rfl

theorem rustSigOf_eq (hr : HashRefines p) (hsz : 2 ^ 64 - 1 ≤ Usize.max) {hmin : Nat}
    (h : hmin ≤ 14) (sk P opt : Seed) (m : Msg) :
    rustSigOf hsz hmin sk P opt m = sigOfCache p hmin sk P opt m := by
  obtain ⟨layer2, hk, hv, hK⟩ := rustKeygen_eq hr (seedArr sk P) hmin h
  have hs := rustSign_eq hr (seedArr sk P) layer2 (msgParts hsz m) (arr32 opt) hmin hv
    (by rw [concat_msgParts]; exact size_ofList_msg m)
  rw [bytesOf_seedArr] at hK
  rw [bytesOf_seedArr, bytesOf_arr32, concat_msgParts] at hs
  rw [rustSigOf, sigOfCache, hk, hK]
  simp only []
  rw [← hs]
  cases rustSign (seedArr sk P) layer2 (msgParts hsz m) (arr32 opt) <;> rfl

theorem rustVerifyBytes_eq (hr : HashRefines p) (hsz : 2 ^ 64 - 1 ≤ Usize.max)
    (pk : List UInt8) (m : Msg) (sig : List UInt8) :
    rustVerifyBytes hsz pk m sig = Blincs.verify p (ofList pk) (ofList m.val) (ofList sig) := by
  unfold rustVerifyBytes
  split
  · rw [rustVerify_eq hr _ _ _ (by rw [concat_msgParts]; exact size_ofList_msg m), bytesOf_arr,
      bytesOf_arr, concat_msgParts]
  · rename_i h
    have e : ∀ l : List UInt8, (ofList l).size = l.length := fun l => (length_data _).symm
    unfold Blincs.verify
    rw [e, e, ite_eq_left (by omega)]

/-! ## The forgery event -/

/-- The winning event of the byte game, with the Rust functions. User `u` has the seed
`x.1 u ∥ x.2.1 u` and the height `hmin u`. Rust key generation gives the public key and the
layer-2 slice of each user. Query `s` uses `opt_rand = x.2.2 s`, and Rust `sign` with the layer-2
slice of the user gives the answer. The adversary wins when Rust `verify` accepts its pair
`(M, sig)` for the public key of one user, and that user did not get `sig` as the answer to a
signing query on `M`. -/
def rustForgery (hsz : 2 ^ 64 - 1 ≤ Usize.max) (hmin : Fin U → Nat) (A : ByteAdv U Msg)
    (x : (Fin U → Seed) × (Fin U → Seed) × (Nat → Seed)) : Prop :=
  let vkB : Fin U → List UInt8 := fun u => rustPkOf (x.1 u) (x.2.1 u) (hmin u)
  let signB : Nat → (Fin U × Msg) → List UInt8 := fun s qm =>
    rustSigOf hsz (hmin qm.1) (x.1 qm.1) (x.2.1 qm.1) (x.2.2 s) qm.2
  let exB := runOracle (logOracle signB) (0, []) (A vkB)
  rustVerifyBytes hsz (vkB exB.2.1) exB.2.2.1 exB.2.2.2 = true ∧
  ∀ q ∈ userHistory exB.1.2 exB.2.1, ¬(q.1 = exB.2.2.1 ∧ q.2 = exB.2.2.2)

/-- The Rust event is the Level 2 event with cached signers. -/
theorem rustForgery_iff (hr : HashRefines p) (hp : WF p) (hsz : 2 ^ 64 - 1 ≤ Usize.max)
    (hmin : Fin U → Nat) (h : ∀ u, hmin u ≤ 14) (A : ByteAdv U Msg)
    (x : (Fin U → Seed) × (Fin U → Seed) × (Nat → Seed)) :
    rustForgery hsz hmin A x ↔ forgeryCache p hmin A x := by
  unfold rustForgery forgeryCache
  simp only [rustPkOf_eq hr hp _ _ (h _), rustSigOf_eq hr hsz (h _), rustVerifyBytes_eq hr hsz]

/-- The Rust forgery event on a trial of the capped game. -/
def rustForgeryEvent (hsz : 2 ^ 64 - 1 ≤ Usize.max) (hmin : Fin U → Nat) : Event U Msg n per :=
  fun z => rustForgery hsz hmin z.1.play (z.2.1.skSeed, z.2.1.P, z.2.1.opt)

/-- For `HashRefines p` and `WF p`, the Rust event and the Level 2 event have the same mass. -/
theorem mass_rustForgeryEvent (hr : HashRefines p) (hp : WF p) (hsz : 2 ^ 64 - 1 ≤ Usize.max)
    (hmin : Fin U → Nat) (h : ∀ u, hmin u ≤ 14) (d : FinDist (Trial U Msg n per)) :
    mass d (rustForgeryEvent hsz hmin) = mass d (forgeryEventCache p hmin) :=
  mass_congr _ _ _ (fun _ => rustForgery_iff hr hp hsz hmin h _ _)

/-! ## The headline theorems -/

/-- The capped MU-SUF-CMA bound for the Rust functions `hazmat::keygen`, `hazmat::sign` and
`hazmat::verify`, with a layer-2 cache for the height `hmin u ≤ 14` of each user `u`.

- `hr`: the Rust module `hash` computes the BLAKE3 primitives of the specification.
- `hsz`: a Rust slice can hold `2^64 - 1` elements (a 64-bit `usize`).
- The other hypotheses are those of `BlincsSecurity.blincs_cache_capped_mu_suf_cma`. -/
theorem rust_cache_capped_mu_suf_cma (hr : HashRefines Blincs.blake3Prims)
    (hsz : 2 ^ 64 - 1 ≤ Usize.max) (hmin : Fin U → Nat) (h : ∀ u, hmin u ≤ 14)
    (cap : Cap) (c : FinDist (Player U Msg n per)) (hu : U ≤ 10 ^ 15) (hc : 0 < totalW c) :
    let d := runs alphabet c
    let Pi := model Blincs.blake3Prims
    let T := totalW d; let G := mass d (good cap); let B := denominator cap
    0 < G ∧ mass d (rustForgeryEvent hsz hmin) * G * B ≤
      numerator U cap * T * G + prfs Pi d * G * B + post Pi d cap * T * B := by
  intro d Pi T G B
  rw [show mass d (rustForgeryEvent hsz hmin) = mass d (forgeryEventCache Blincs.blake3Prims hmin)
    from mass_rustForgeryEvent hr blake3Prims_wf hsz hmin h d]
  exact blincs_cache_capped_mu_suf_cma hmin h cap c hu hc

/-- The same bound for a signer with no cache: each user has `hmin = 14`, and the layer-2 slice
holds one node, the root. -/
theorem rust_capped_mu_suf_cma (hr : HashRefines Blincs.blake3Prims)
    (hsz : 2 ^ 64 - 1 ≤ Usize.max)
    (cap : Cap) (c : FinDist (Player U Msg n per)) (hu : U ≤ 10 ^ 15) (hc : 0 < totalW c) :
    let d := runs alphabet c
    let Pi := model Blincs.blake3Prims
    let T := totalW d; let G := mass d (good cap); let B := denominator cap
    0 < G ∧ mass d (rustForgeryEvent hsz (fun _ => 14)) * G * B ≤
      numerator U cap * T * G + prfs Pi d * G * B + post Pi d cap * T * B :=
  rust_cache_capped_mu_suf_cma hr hsz (fun _ => 14) (fun _ => Nat.le_refl 14) cap c hu hc

end BlincsChain
