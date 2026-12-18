import BlincsRef.Proofs.ApiKeyOk

/-! # The axioms of the headline theorems

Each command prints the axioms of one theorem, and `#guard_msgs` compares the output with the
expected list. The build fails when a theorem depends on a different list of axioms. An incomplete proof adds
the axiom `sorryAx` to the list. -/

/-- info: 'blincs_ref.hazmat.verify.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blincs_ref.hazmat.verify.spec

/-- info: 'blincs_ref.hazmat.sign.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blincs_ref.hazmat.sign.spec

/-- info: 'blincs_ref.hazmat.keygen.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blincs_ref.hazmat.keygen.spec

/-- info: 'blincs_ref.verifying_key.VerifyingKey.multipart_verify.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blincs_ref.verifying_key.VerifyingKey.multipart_verify.spec

/-- info: 'blincs_ref.verifying_key.VerifyingKey.verify.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blincs_ref.verifying_key.VerifyingKey.verify.spec

/-- info: 'blincs_ref.signing_key.SigningKey.sign_parts.spec_no_cache' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blincs_ref.signing_key.SigningKey.sign_parts.spec_no_cache

/-- info: 'blincs_ref.signing_key.SigningKey.sign_parts.spec_cache' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blincs_ref.signing_key.SigningKey.sign_parts.spec_cache

/-- info: 'blincs_ref.signing_key.SigningKey.from_keypair_seed.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blincs_ref.signing_key.SigningKey.from_keypair_seed.spec

/-- info: 'blincs_ref.signing_key.SigningKey.from_keypair_seed_with_cache.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blincs_ref.signing_key.SigningKey.from_keypair_seed_with_cache.spec

/-- info: 'blincs_ref.signing_key.SigningKey.from_keypair_seed.keyOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blincs_ref.signing_key.SigningKey.from_keypair_seed.keyOk

/-- info: 'blincs_ref.signing_key.SigningKey.from_keypair_seed_with_cache.keyOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blincs_ref.signing_key.SigningKey.from_keypair_seed_with_cache.keyOk

/-- info: 'blincs_ref.signing_key.SigningKey.try_generate_from_rng.keyOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blincs_ref.signing_key.SigningKey.try_generate_from_rng.keyOk

/-- info: 'blincs_ref.signing_key.SigningKey.sign_parts.verify_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blincs_ref.signing_key.SigningKey.sign_parts.verify_ok

/-- info: 'blincs_ref.signing_key.SigningKey.sign_parts.multipart_verify_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blincs_ref.signing_key.SigningKey.sign_parts.multipart_verify_ok

/-- info: 'blincs_ref.digest.parse.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blincs_ref.digest.parse.spec

/-- info: 'blincs_ref.wots.unrank.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blincs_ref.wots.unrank.spec
