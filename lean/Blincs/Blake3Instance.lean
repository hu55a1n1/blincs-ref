import Blake3
import Blincs.Prims

/-! # The BLINCS profile: BLAKE3 for `H` and `D` (spec section 1, "BLINCS binding"; Table 3)

`Blake3.lean` is the BLAKE3 definition. -/

namespace Blincs

open Blake3 in
/-- `B3Xof_32(K, B, t)`: one compression on `(K, B, t, |B|, 0x1B)`, where `B` has zero padding to
64 bytes. The output is the 32-byte folded value, the first 8 words in little-endian order. -/
def b3Xof32 (K B : ByteArray) (t : Nat) : ByteArray :=
  let v := BLAKE3_COMPRESS (wordsLE K 0 8) (wordsLE B 0 16) t.toUInt64 B.size.toUInt32
    (KEYED_HASH ||| CHUNK_START ||| CHUNK_END ||| ROOT)
  bytesLE (first8 v).toList

/-- `B3Keyed(K, M)`: standard BLAKE3 keyed hashing with 32 bytes of output. -/
def b3Keyed (K M : ByteArray) : ByteArray := Blake3.keyed_hash K M 32

/-- The hash primitives of BLINCS, SLINCS-128[BLAKE3]. -/
def blake3Prims : Prims := ⟨b3Xof32, b3Keyed⟩

end Blincs
