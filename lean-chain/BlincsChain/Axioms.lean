import BlincsChain.HashModel

/-! # The axioms of the headline theorems

Each command prints the axioms of one theorem, and `#guard_msgs` compares the output with the
expected list. The build fails when a theorem depends on a different list of axioms. An incomplete proof adds
the axiom `sorryAx` to the list. -/

/-- info: 'BlincsChain.rustVerify_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BlincsChain.rustVerify_eq

/-- info: 'BlincsChain.rustSign_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BlincsChain.rustSign_eq

/-- info: 'BlincsChain.rustKeygen_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BlincsChain.rustKeygen_eq

/-- info: 'BlincsChain.rustForgery_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BlincsChain.rustForgery_iff

/-- info: 'BlincsChain.rust_cache_capped_mu_suf_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BlincsChain.rust_cache_capped_mu_suf_cma

/-- info: 'BlincsChain.rust_capped_mu_suf_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BlincsChain.rust_capped_mu_suf_cma

/-- info: 'BlincsChain.hashRefinesFor_blake3_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BlincsChain.hashRefinesFor_blake3_exists
