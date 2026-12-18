import BlincsSecurity.Bytes
import BlincsSecurity.Tweak
import BlincsSecurity.Prims
import BlincsSecurity.Unrank
import BlincsSecurity.Verify
import BlincsSecurity.KeyGen
import BlincsSecurity.Sign
import BlincsSecurity.Blake3WF
import BlincsSecurity.Security

/-! The axioms of the main theorems. -/
#print axioms BlincsSecurity.unrankAgrees
#print axioms BlincsSecurity.verify_iff
#print axioms BlincsSecurity.keyGenInternal_pk
#print axioms BlincsSecurity.signInternal_eq
#print axioms BlincsSecurity.blake3Prims_wf
#print axioms BlincsSecurity.verify_capped_mu_suf_cma
#print axioms BlincsSecurity.level2_capped_mu_suf_cma
#print axioms BlincsSecurity.blincs_capped_mu_suf_cma
