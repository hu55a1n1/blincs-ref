/-! # Hash primitives and byte helpers

SLINCS-128 uses three keyed 256-bit primitives (spec section 1, "Generic SLINCS-128 primitives").
The two short-input slots `ΠPRF` and `ΠTHF` take the same arguments `(K, B, t)`, so one function
`H` models both. The message hash `Πmsg` is `D`. All scheme algorithms in this project take a
`Prims` value as a parameter. `Blincs/Blake3Instance.lean` gives the BLAKE3 value. -/

namespace Blincs

/-- The hash primitives of SLINCS-128. -/
structure Prims where
  /-- `H K B t`: the short tweakable primitive, `B3Xof_32(K, B, t)` in the BLINCS profile.
  `K` is a 32-byte key, `B` is an input of at most 64 bytes, `t` is the counter tweak.
  The output is 32 bytes. -/
  H : ByteArray → ByteArray → Nat → ByteArray
  /-- `D K M`: the keyed message hash, `B3Keyed(K, M)` in the BLINCS profile.
  The output is 32 bytes. -/
  D : ByteArray → ByteArray → ByteArray

/-- `B3Xof_32(K, B, t)`: the full 32-byte output of `H`. -/
def Prims.xof32 (p : Prims) (K B : ByteArray) (t : Nat) : ByteArray := p.H K B t

/-- `B3Xof_16(K, B, t)`: the first 16 bytes of `H` (`ΠTHF,16 = ΠTHF[0:16)`, requirement P1). -/
def Prims.xof16 (p : Prims) (K B : ByteArray) (t : Nat) : ByteArray := (p.H K B t).extract 0 16

/-- Concatenation of a list of byte strings. -/
def concat (bs : List ByteArray) : ByteArray := bs.foldl (· ++ ·) ByteArray.empty

/-- The 16-byte node `i` of a byte string that holds consecutive 16-byte nodes. -/
def node16 (b : ByteArray) (i : Nat) : ByteArray := b.extract (16 * i) (16 * i + 16)

/-- The little-endian unsigned integer that a byte string encodes (`u64le` for 8 bytes). -/
def leNat (b : ByteArray) : Nat := b.toList.foldr (fun x acc => x.toNat + 256 * acc) 0

/-- The two 16-byte halves of each 32-byte output `Q pair`, for `pair = 0 .. pairs - 1`
("dual secret generation", sections 3.1 and 3.3). -/
def dualSecrets (pairs : Nat) (Q : Nat → ByteArray) : Array ByteArray :=
  ((List.range pairs).flatMap fun pair =>
    let q := Q pair
    [q.extract 0 16, q.extract 16 32]).toArray

end Blincs
