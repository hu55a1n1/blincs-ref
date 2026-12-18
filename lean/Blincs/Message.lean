import Blincs.Prims
import Blincs.Tweak

/-! # Salt derivation, the three-call message digest and `Parse` (spec section 3.1) -/

namespace Blincs

variable (p : Prims)

/-- `sk_prf = B3Xof_32(sk_seed, P, 0xC ≪ 54)`. -/
def skPrf (skSeed P : ByteArray) : ByteArray := p.xof32 skSeed P tSkPrf

/-- The salt `R = B3Keyed(K_salt, M)` with `K_salt = B3Xof_32(sk_prf, opt_rand, 0x3 ≪ 54)`. -/
def salt (skSeed P optRand M : ByteArray) : ByteArray :=
  p.D (p.xof32 (skPrf p skSeed P) optRand tKdfSalt) M

/-- `D_msg = B3Keyed(K_msg, M)` with `K_msg = B3Xof_32(P, R, 0x1 ≪ 54)`. -/
def dMsg (P R M : ByteArray) : ByteArray := p.D (p.xof32 P R tKMsg) M

/-- The message digest `X = B3Xof_32(P, D_msg, 0x2 ≪ 54)`. -/
def hMsg (P R M : ByteArray) : ByteArray := p.xof32 P (dMsg p P R M) tHMsgFin

/-- `Parse(X)`: the sixteen 11-bit FORS leaf indices `x_0 .. x_15` and the 30-bit slot `J`,
from the low 206 bits of the little-endian integer `N_X`. -/
def parse (X : ByteArray) : List Nat × Nat :=
  let N := leNat (X.extract 0 32)
  ((List.range 16).map fun i => N / 2 ^ (11 * i) % 2048, N / 2 ^ 176 % 2 ^ 30)

end Blincs
