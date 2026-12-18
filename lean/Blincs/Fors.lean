import Blincs.Merkle
import Blincs.QuadFold

/-! # FORS forest, `k = 16`, `a = 11` (spec section 3.1; Algorithm 3 step 5; Algorithm 4 step 3) -/

namespace Blincs

variable (p : Prims)

/-- The 2,048 leaf secrets `s_{J,i,g}` of tree `i`, from 1,024 calls on domain 0x4. -/
def forsSecrets (skSeed : ByteArray) (J i : Nat) : Array ByteArray :=
  dualSecrets 1024 fun pair => p.xof32 skSeed ByteArray.empty (tFprf J i pair)

/-- The FORS leaf node `B3Xof_16(P, s, t_leaf(J, i, g))`. -/
def forsLeaf (P : ByteArray) (J i g : Nat) (s : ByteArray) : ByteArray := p.xof16 P s (tLeaf J i g)

/-- The FORS internal node hash at `(h, u)` of tree `i`. -/
def forsNode (P : ByteArray) (J i h u : Nat) (blk : ByteArray) : ByteArray :=
  p.xof16 P blk (tFnode J i h u)

/-- Signer, tree `i`: the 192-byte record `s_{J,i,x} ∥ auth_{i,1..11}` and `root_i`. -/
def forsSignTree (skSeed P : ByteArray) (J i x : Nat) : ByteArray × ByteArray :=
  let secrets := forsSecrets p skSeed J i
  let leaves := secrets.mapIdx fun g s => forsLeaf p P J i g s
  let levels := merkleLevels (forsNode p P J i) leaves 11
  (secrets[x]! ++ concat (authPath levels x 11), levels[11]![0]!)

/-- Algorithm 3 step 5: the 3,072-byte FORS section and `val_0`. -/
def forsSign (skSeed P : ByteArray) (J : Nat) (xs : List Nat) : ByteArray × ByteArray :=
  let trees := xs.mapIdx fun i x => forsSignTree p skSeed P J i x
  (concat (trees.map (·.1)), quadFold16 p P (trees.map (·.2)).toArray J)

/-- Verifier, tree `i`: `root_i` from the 192-byte record. -/
def forsRootFromRecord (P : ByteArray) (J i x : Nat) (record : ByteArray) : ByteArray :=
  let y := forsLeaf p P J i x (node16 record 0)
  rootFromPath (forsNode p P J i) y x ((List.range 11).map fun j => node16 record (j + 1))

/-- Algorithm 4 step 3: `val_0` from the 3,072-byte FORS section. -/
def forsVerify (P : ByteArray) (J : Nat) (xs : List Nat) (fors : ByteArray) : ByteArray :=
  let roots := xs.mapIdx fun i x => forsRootFromRecord p P J i x (fors.extract (192 * i) (192 * i + 192))
  quadFold16 p P roots.toArray J

end Blincs
