import BlincsSecurity.Bytes
import BlincsSecurity.Tweak
import BlincsSecurity.Prims
import BlincsSecurity.Unrank
import BlincsSecurity.Verify
import BlincsSecurity.KeyGen
import BlincsSecurity.Sign
import BlincsSecurity.Cache
import BlincsSecurity.Blake3WF
import BlincsSecurity.Security

/-! # The axioms of the headline theorems

Each command prints the axioms of one theorem, and `#guard_msgs` compares the output with the
expected list. The build fails when a theorem depends on a different list of axioms. An incomplete proof adds
the axiom `sorryAx` to the list. -/

/-- info: 'BlincsSecurity.unrankAgrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BlincsSecurity.unrankAgrees

/-- info: 'BlincsSecurity.verify_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BlincsSecurity.verify_iff

/-- info: 'BlincsSecurity.keyGenInternal_pk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BlincsSecurity.keyGenInternal_pk

/-- info: 'BlincsSecurity.signInternal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BlincsSecurity.signInternal_eq

/-- info: 'BlincsSecurity.signInternal_cache' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BlincsSecurity.signInternal_cache

/-- info: 'BlincsSecurity.blake3Prims_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BlincsSecurity.blake3Prims_wf

/-- info: 'BlincsSecurity.verify_capped_mu_suf_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BlincsSecurity.verify_capped_mu_suf_cma

/-- info: 'BlincsSecurity.level2_capped_mu_suf_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BlincsSecurity.level2_capped_mu_suf_cma

/-- info: 'BlincsSecurity.blincs_capped_mu_suf_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BlincsSecurity.blincs_capped_mu_suf_cma

/-- info: 'BlincsSecurity.level2_cache_capped_mu_suf_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BlincsSecurity.level2_cache_capped_mu_suf_cma

/-- info: 'BlincsSecurity.blincs_cache_capped_mu_suf_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BlincsSecurity.blincs_cache_capped_mu_suf_cma
