import Blincs.Merkle
import Blincs.Wots

/-! # Three-layer hypertree `[8, 8, 14]` and the layer-2 cache (spec sections 3.4 and 4.2) -/

namespace Blincs

variable (p : Prims)

/-- The height `h_ℓ` of layer `ℓ`: `(8, 8, 14)`. -/
def layerHeight (l : Nat) : Nat := if l = 2 then 14 else 8

/-- The hypertree internal node hash at `(h, u)` of subtree `(ℓ, tree)` (domain 0xB). -/
def htNode (P : ByteArray) (l tree h u : Nat) (blk : ByteArray) : ByteArray :=
  p.xof16 P blk (tHt l tree h u)

/-- The leaves `base .. base + count - 1` of subtree `(ℓ, tree)` and the WOTS-MT signature of `cur`
at `leaf`. The leaf at `leaf` comes from `WOTS_SignCapture`. Each other leaf comes from `WOTS_PK`
(Algorithm 3 step 6b). -/
def htLeaves (skSeed P cur : ByteArray) (l tree base count leaf : Nat) :
    Array ByteArray × ByteArray :=
  let (wpk, sigma) := wotsSignCapture p skSeed P cur l tree leaf
  (Array.ofFn (n := count) fun idx =>
     if base + idx.val = leaf then wpk else wotsPk p skSeed P l tree (base + idx.val),
   sigma)

/-- Algorithm 3 step 6, one layer `ℓ ∈ {0, 1}`: the bytes `σ ∥ auth_{1..8}` and the subtree root. -/
def htSignLayer (skSeed P cur : ByteArray) (l tree leaf : Nat) : ByteArray × ByteArray :=
  let (leaves, sigma) := htLeaves p skSeed P cur l tree 0 256 leaf
  let levels := merkleLevels (htNode p P l tree) leaves 8
  (sigma ++ concat (authPath levels leaf 8), levels[8]![0]!)

/-- The root of subtree `(ℓ, tree)` that `σ ∥ auth` gives for the digest `cur`
(Algorithm 4 steps 4c and 4d). -/
def htVerifyLayer (P cur : ByteArray) (l tree leaf : Nat) (sigma : ByteArray)
    (auth : List ByteArray) : ByteArray :=
  rootFromPath (htNode p P l tree) (wotsVerifyPk p P cur sigma l tree leaf) leaf auth

/-- All levels of the layer-2 tree (Algorithm 2 steps 1a and 1b). -/
def layer2Tree (skSeed P : ByteArray) : Array (Array ByteArray) :=
  merkleLevels (htNode p P 2 0)
    (Array.ofFn (n := 2 ^ 14) fun leaf => wotsPk p skSeed P 2 0 leaf.val) 14

/-! ## Layer-2 cache (section 4.2, Table 5), compact layout -/

/-- `top_heap_slot(h, u) = 2^(14-h) + u`, the 1-based heap slot of layer-2 node `(h, u)`. -/
def topHeapSlot (h u : Nat) : Nat := 2 ^ (14 - h) + u

/-- A layer-2 cache in the compact layout: the nodes of heights `hmin .. 14`, where slot `s` is at
byte offset `16 (s - 1)`. -/
structure Cache where
  hmin : Nat
  bytes : ByteArray

/-- The cached node `(h, u)`, for `h ≥ hmin`. -/
def Cache.node (c : Cache) (h u : Nat) : ByteArray := node16 c.bytes (topHeapSlot h u - 1)

/-- The cache that a byte string encodes. `hmin` comes from the byte length
`16 (2^(15-hmin) - 1)`. A different length gives `none` (Table 5, "Layout"). -/
def Cache.ofBytes (b : ByteArray) : Option Cache :=
  ((List.range 15).find? fun hmin => b.size = 16 * (2 ^ (15 - hmin) - 1)).map fun hmin => ⟨hmin, b⟩

/-- The compact cache bytes for heights `hmin .. 14` of the layer-2 tree `levels`. -/
def cacheBytes (levels : Array (Array ByteArray)) (hmin : Nat) : ByteArray :=
  concat ((List.range' hmin (15 - hmin)).reverse.map fun h => concat levels[h]!.toList)

/-- Algorithm 3 step 7: the bytes `σ^(2) ∥ auth^(2)_{1..14}` for the digest `cur` at `leaf2`.
`root` is `PK[32:48)`. The result is `none` when a check fails (C2, C3 or the root check). -/
def signLayer2 (skSeed P root cur : ByteArray) (leaf2 : Nat) : Option Cache → Option ByteArray
  | none =>
    -- Uncached: rebuild layer 2 and compare `node (14, 0)` with the root.
    let (leaves, sigma) := htLeaves p skSeed P cur 2 0 0 (2 ^ 14) leaf2
    let levels := merkleLevels (htNode p P 2 0) leaves 14
    if levels[14]![0]! = root then some (sigma ++ concat (authPath levels leaf2 14)) else none
  | some c =>
    let hmin := c.hmin
    let top := leaf2 >>> hmin
    let upper := (List.range' hmin (14 - hmin)).map fun j => c.node j ((leaf2 >>> j) ^^^ 1)
    -- C3: the upper path goes from node `(hmin, top)` to the root.
    let c3 (y : ByteArray) : Bool := rootFromPath (htNode p P 2 0) y top upper (hmin + 1) = root
    if hmin = 0 then
      if c3 (c.node 0 leaf2) then some (wotsSign p skSeed P cur 2 0 leaf2 ++ concat upper) else none
    else
      -- Rebuild heights `0 .. hmin` of the `2^hmin`-leaf subtree that contains `leaf2`.
      let base := top <<< hmin
      let (leaves, sigma) := htLeaves p skSeed P cur 2 0 base (2 ^ hmin) leaf2
      let levels := merkleLevels (fun h u => htNode p P 2 0 h ((base >>> h) + u)) leaves hmin
      let sub := levels[hmin]![0]!
      -- C2: the rebuilt node `(hmin, top)` equals the cached node.
      if sub = c.node hmin top ∧ c3 sub then
        some (sigma ++ concat (authPath levels (leaf2 - base) hmin ++ upper))
      else none

end Blincs
