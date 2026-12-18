import Blincs.WotsMT
import Blincs.QuadFold

/-! # WOTS-MT chains and helper procedures (spec section 3.3) -/

namespace Blincs

variable (p : Prims)

/-- Dual secret generation: the 64 chain starts `z_{c,0}` at address `(ℓ, tree, leaf)`,
from 32 calls on domain 0x8. -/
def wotsStarts (skSeed : ByteArray) (l tree leaf : Nat) : Array ByteArray :=
  dualSecrets 32 fun pair => p.xof32 skSeed ByteArray.empty (tWprf l tree leaf pair)

/-- Chain advance: from `x = z_{c,step}`, do `n` steps. The result is `z_{c,step+n}`. -/
def wotsChain (P : ByteArray) (l tree leaf c : Nat) (x : ByteArray) (step : Nat) : (n : Nat) → ByteArray
  | 0 => x
  | n + 1 => wotsChain P l tree leaf c (p.xof16 P x (tWch l tree leaf c step)) (step + 1) n

/-- `WOTS_PK`: the public key `wpk` of the leaf at `(ℓ, tree, leaf)` (309 calls). -/
def wotsPk (skSeed P : ByteArray) (l tree leaf : Nat) : ByteArray :=
  let ends := (wotsStarts p skSeed l tree leaf).mapIdx fun c z => wotsChain p P l tree leaf c z 0 4
  quadFold64 p P ends l tree leaf

/-- `WOTS_Sign`: the 64 chain elements `σ_c = z_{c, 4 - v[c]}` as 1,024 bytes. -/
def wotsSign (skSeed P d : ByteArray) (l tree leaf : Nat) : ByteArray :=
  let v := wotsMtUnrank d
  concat ((wotsStarts p skSeed l tree leaf).mapIdx fun c z =>
    wotsChain p P l tree leaf c z 0 (4 - v[c]!)).toList

/-- `WOTS_SignCapture`: `(wpk, σ_0..63)` in one pass (309 calls). Each chain goes `4 - v[c]`
steps to `σ_c`, then `v[c]` more steps to the endpoint. -/
def wotsSignCapture (skSeed P d : ByteArray) (l tree leaf : Nat) : ByteArray × ByteArray :=
  let v := wotsMtUnrank d
  let sigma := (wotsStarts p skSeed l tree leaf).mapIdx fun c z =>
    wotsChain p P l tree leaf c z 0 (4 - v[c]!)
  let ends := sigma.mapIdx fun c s => wotsChain p P l tree leaf c s (4 - v[c]!) v[c]!
  (quadFold64 p P ends l tree leaf, concat sigma.toList)

/-- `WOTS_VerifyPK`: the public key that the 1,024-byte `σ` gives for the digest `d`
(89 chain calls and 21 fold calls). -/
def wotsVerifyPk (P d sigma : ByteArray) (l tree leaf : Nat) : ByteArray :=
  let v := wotsMtUnrank d
  let ends := Array.ofFn (n := 64) fun c =>
    wotsChain p P l tree leaf c.val (node16 sigma c.val) (4 - v[c.val]!) v[c.val]!
  quadFold64 p P ends l tree leaf

end Blincs
