import Blincs.Prims

/-! # WOTS-MT digit encoding: table-free CNS unranking (spec section 3.3, Algorithm 1) -/

namespace Blincs

/-- Algorithm 1 step 1: the binomial `Comb(x, m)`. -/
def comb (x m : Nat) : Nat :=
  if m > x then 0
  else
    let m' := min m (x - m)
    (List.range m').foldl (fun res j => res * (x - m' + (j + 1)) / (j + 1)) 1

/-- Algorithm 1 step 2(b): while `c > r`, set `c ← ⌊c (x - m) / x⌋` and `x ← x - 1`.
The result is the final `(x, c)`. -/
def unrankDescend (m r : Nat) : (x c : Nat) → Nat × Nat
  | 0, c => (0, c)
  | x + 1, c => if c > r then unrankDescend m r x (c * (x + 1 - m) / (x + 1)) else (x + 1, c)

/-- Algorithm 1 step 2, loop `j = k - 1` down to `0`. The result is `[p_{k-1}, .., p_0]`. -/
def unrankCombDesc : (k top r : Nat) → List Nat
  | 0, _, _ => []
  | j + 1, top, r =>
    let (x, c) := unrankDescend (j + 1) r top (comb top (j + 1))
    x :: unrankCombDesc j (x - 1) (r - c)

/-- Algorithm 1 step 2: `UnrankComb(n, k, r) = (p_0, .., p_{k-1})`, strictly increasing. -/
def unrankComb (n k r : Nat) : List Nat := (unrankCombDesc k (n - 1) r).reverse

/-- The four bit slices `(r_0, r_1, r_2, r_3)` of widths `(57, 35, 24, 12)` of a 16-byte digest. -/
def wotsSlices (d : ByteArray) : List Nat :=
  let lo := leNat (d.extract 0 8)
  let hi := leNat (d.extract 8 16)
  [lo % 2 ^ 57, ((lo >>> 57) ||| (hi <<< 7)) % 2 ^ 35, (hi >>> 28) % 2 ^ 24, (hi >>> 52) % 2 ^ 12]

/-- Algorithm 1 step 3, one bucket `b` with `(k, r)`: set the digit `b` at the chosen chains and
delete them from `avail`. The state is `(avail, v)`. -/
def unrankBucket (state : List Nat × Array Nat) (b k r : Nat) : List Nat × Array Nat :=
  let (avail, v) := state
  let ps := unrankComb avail.length k r
  (avail.zipIdx.filterMap fun (c, j) => if ps.contains j then none else some c,
   ps.foldl (fun v pj => v.set! avail[pj]! b) v)

/-- Algorithm 1 step 3: `WOTS_MT_Unrank(d)`, the 64 digits `v[0..63]` in `{0, .., 4}`. -/
def wotsMtUnrank (d : ByteArray) : Array Nat :=
  let buckets := [23, 14, 12, 9].zip (wotsSlices d)
  let (avail, v) := buckets.zipIdx.foldl (fun st ((k, r), b) => unrankBucket st b k r)
    (List.range 64, Array.replicate 64 0)
  avail.foldl (fun v c => v.set! c 4) v

end Blincs
