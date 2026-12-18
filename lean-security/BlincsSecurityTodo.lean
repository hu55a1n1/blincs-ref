import BlincsSecurity.Security

/-! # Statements that are not yet proved

The default build target does not include this file. Each `sorry` below is an open proof
obligation. No theorem of the default library uses this file. -/

namespace BlincsSecurity
open SlincsV2EndToEnd SlincsV2Prob SlincsV2Prob.Sample SlincsV2Prob.Capped

variable {p : Blincs.Prims}

/-- Not yet proved. A cache from Level 2 `keyGenInternal` does not change the signature. -/
theorem signInternal_cache (hp : WF p) (sk P opt : Seed) (m : Msg) (hmin : Nat) (h : hmin ≤ 14)
    (pk cache : ByteArray)
    (hk : Blincs.keyGenInternal p (ba sk ++ ba P) hmin = some (pk, cache)) :
    Blincs.signInternal p (ba sk ++ ba P) pk (ba opt) (ofList m.val) (some cache) =
      Blincs.signInternal p (ba sk ++ ba P) pk (ba opt) (ofList m.val) := by
  sorry

end BlincsSecurity
