import Blincs.Message
import Blincs.Fors
import Blincs.Hypertree

/-! # KeyGen, Sign and Verify (spec sections 4.1 and 4.3, Algorithms 2 to 4)

Wire layout (Table 4): `R` (32) ∥ FORS (3,072) ∥ three times `σ^(ℓ)` (1,024) ∥ `auth^(ℓ)` (16 h_ℓ).
Total 6,656 bytes. The value `none` is the abort result `⊥`. -/

namespace Blincs

variable (p : Prims)

/-- Algorithm 4 steps 3 to 5: `VerifyCore(PK, X, sig)`. The caller gives a 48-byte `PK` and a
6,656-byte `sig`. -/
def verifyCore (PK X sig : ByteArray) : Bool :=
  let P := PK.extract 0 32
  let (xs, J) := parse X
  let val0 := forsVerify p P J xs (sig.extract 32 3104)
  -- Step 4: the state is `(cur, rem, pos)`.
  let (cur, _, _) := [0, 1, 2].foldl (init := (val0, J, 3104)) fun (cur, rem, pos) l =>
    let h := layerHeight l
    let leaf := rem % 2 ^ h
    let tree := rem / 2 ^ h
    let sigma := sig.extract pos (pos + 1024)
    let auth := (List.range h).map fun j => node16 (sig.extract (pos + 1024) (pos + 1024 + 16 * h)) j
    (htVerifyLayer p P cur l tree leaf sigma auth, tree, pos + 1024 + 16 * h)
  cur = PK.extract 32 48

/-- Algorithm 4: `Verify(PK, M, sig)`. `true` is accept. -/
def verify (PK M sig : ByteArray) : Bool :=
  if PK.size ≠ 48 ∨ sig.size ≠ 6656 then false
  else verifyCore p PK (hMsg p (PK.extract 0 32) (sig.extract 0 32) M) sig

/-- Algorithm 2 step 1: `KeyGen_internal(keypair_seed)`. The result is `PK` and the compact
layer-2 cache for heights `hmin .. 14`. -/
def keyGenInternal (keypairSeed : ByteArray) (hmin : Nat := 0) : Option (ByteArray × ByteArray) :=
  if keypairSeed.size ≠ 64 then none
  else
    let P := keypairSeed.extract 32 64
    let levels := layer2Tree p (keypairSeed.extract 0 32) P
    some (P ++ levels[14]![0]!, cacheBytes levels hmin)

/-- Algorithm 3 steps 5 and 6: the FORS section and the layer 0 and layer 1 sections for `(xs, J)`.
The result is the bytes `sig[32:5408)`, the values `[val_0, val_1, val_2]` and `leaf_2`. -/
def signLower (skSeed P : ByteArray) (xs : List Nat) (J : Nat) : ByteArray × List ByteArray × Nat :=
  let (fors, val0) := forsSign p skSeed P J xs
  let (l0, val1) := htSignLayer p skSeed P val0 0 (J / 256) (J % 256)
  let rem := J / 256
  let (l1, val2) := htSignLayer p skSeed P val1 1 (rem / 256) (rem % 256)
  (fors ++ l0 ++ l1, [val0, val1, val2], rem / 256)

/-- Algorithm 3 steps 2 to 8: `Sign_internal(keypair_seed, PK, opt_rand, M [, cache])`.
`cache` holds the bytes of a compact layer-2 cache. -/
def signInternal (keypairSeed PK optRand M : ByteArray) (cache : Option ByteArray := none) :
    Option ByteArray := do
  -- Step 2: validation.
  guard (keypairSeed.size = 64 ∧ optRand.size = 32 ∧ PK.size = 48 ∧ M.size < 2 ^ 64)
  let skSeed := keypairSeed.extract 0 32
  let P := keypairSeed.extract 32 64
  let root := PK.extract 32 48
  guard (PK.extract 0 32 = P)
  let cache ← match cache with
    | none => pure none
    | some b => do
      let c ← Cache.ofBytes b
      guard (c.node 14 0 = root)  -- C1
      pure (some c)
  -- Steps 3 and 4.
  let R := salt p skSeed P optRand M
  let X := hMsg p P R M
  let (xs, J) := parse X
  -- Steps 5 to 7.
  let (lower, vals, leaf2) := signLower p skSeed P xs J
  let l2 ← signLayer2 p skSeed P root (vals.getD 2 ByteArray.empty) leaf2 cache
  let sig := R ++ lower ++ l2
  -- Step 8: pre-release self-check.
  guard (verifyCore p PK X sig)
  pure sig

end Blincs
