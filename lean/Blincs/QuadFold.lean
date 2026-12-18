import Blincs.Prims
import Blincs.Tweak

/-! # 4-ary single-block folding (spec section 3.2) -/

namespace Blincs

variable (p : Prims)

/-- One fold level: each group of four 16-byte nodes gives one node. `t q` is the tweak of
group `q`. -/
def quadLevel (P : ByteArray) (t : Nat → Nat) (xs : Array ByteArray) : Array ByteArray :=
  Array.ofFn (n := xs.size / 4) fun q =>
    p.xof16 P (xs[4 * q.val]! ++ xs[4 * q.val + 1]! ++ xs[4 * q.val + 2]! ++ xs[4 * q.val + 3]!)
      (t q.val)

/-- `QuadFold16` (domain 0x7, 5 calls): the 16 FORS roots give `val_0`. -/
def quadFold16 (P : ByteArray) (roots : Array ByteArray) (J : Nat) : ByteArray :=
  let a := quadLevel p P (tFq J 0) roots
  (quadLevel p P (tFq J 1) a)[0]!

/-- `QuadFold64` (domain 0xA, 21 calls): the 64 chain endpoints give `wpk`. -/
def quadFold64 (P : ByteArray) (ys : Array ByteArray) (l tree leaf : Nat) : ByteArray :=
  let b := quadLevel p P (tWq l tree leaf 0) ys
  let e := quadLevel p P (tWq l tree leaf 1) b
  (quadLevel p P (tWq l tree leaf 2) e)[0]!

end Blincs
