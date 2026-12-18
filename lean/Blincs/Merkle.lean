import Blincs.Prims

/-! # Binary Merkle trees

The FORS trees (section 3.1) and the hypertree subtrees (section 3.4) use the same tree shape.
The caller gives the node hash `node h u blk`, where `blk = left ∥ right` and `(h, u)` is the
position of the parent. -/

namespace Blincs

/-- The nodes of height `h` from the nodes of height `h - 1`. -/
def merkleNext (node : Nat → Nat → ByteArray → ByteArray) (h : Nat) (prev : Array ByteArray) :
    Array ByteArray :=
  Array.ofFn (n := prev.size / 2) fun u => node h u.val (prev[2 * u.val]! ++ prev[2 * u.val + 1]!)

/-- All levels of the tree over `leaves`, from height 0 to `height`. Entry `h` holds the nodes of
height `h`. -/
def merkleLevels (node : Nat → Nat → ByteArray → ByteArray) (leaves : Array ByteArray) :
    (height : Nat) → Array (Array ByteArray)
  | 0 => #[leaves]
  | h + 1 =>
    let levels := merkleLevels node leaves h
    levels.push (merkleNext node (h + 1) levels[h]!)

/-- The authentication path of `leaf`: the sibling nodes `auth_h = node (h - 1, ⌊leaf / 2^(h-1)⌋ ⊕ 1)`
for `h = 1 .. height`. -/
def authPath (levels : Array (Array ByteArray)) (leaf height : Nat) : List ByteArray :=
  (List.range height).map fun j => levels[j]![(leaf >>> j) ^^^ 1]!

/-- The node that a path gives (Algorithm 4, steps 3 and 4d). `y` is the node at index `idx` of
height `h - 1`. Each sibling goes to the left when `idx` is odd. -/
def rootFromPath (node : Nat → Nat → ByteArray → ByteArray) (y : ByteArray) (idx : Nat)
    (auth : List ByteArray) (h : Nat := 1) : ByteArray :=
  match auth with
  | [] => y
  | a :: rest =>
    let blk := if idx % 2 = 1 then a ++ y else y ++ a
    rootFromPath node (node h (idx / 2) blk) (idx / 2) rest (h + 1)

end Blincs
