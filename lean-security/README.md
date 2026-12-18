# BLINCS: link from the executable specification to the security proof

This Lake package connects two Lean 4 developments:

- Level 2: the executable byte-level specification in `../lean` (`Blincs.keyGenInternal`,
  `Blincs.signInternal`, `Blincs.verify`).
- Level 1: the machine-checked security proof of SLINCS-128 in
  `servil-software-factory/blincs-paper`, directory `lean`, at commit
  `a87aa3640d3c7cb21a98778f030c750b89d5b04b`. Its entry theorem is
  `SlincsV2Prob.Capped.slincs128_packed_capped_mu_suf_cma`. Its model is
  `SlincsV2Prob.Capped.packed H D`.

The package proves that Level 2 computes the functions of the Level 1 model. The proofs are
hash-free: they hold for each primitive pair `p : Blincs.Prims` whose outputs have 32 bytes.

## Build

Install `elan`. The file `lean-toolchain` selects Lean v4.36.0. The first build fetches the
Level 1 sources.

    lake build    # all theorems, zero `sorry`

`lake build` checks the axioms of the main theorems. `BlincsSecurity/Axioms.lean` runs
`#print axioms` in `#guard_msgs` with the expected list for each one. The build fails when a list
is different. Each theorem uses only `propext`, `Classical.choice` and `Quot.sound`.
`blake3Prims_wf` uses only `propext` and `Quot.sound`.

The library `SlincsV2` in `lakefile.toml` compiles the thirteen Level 1 proof modules from the
fetched sources, with no change to them.

## Encoding

| Item | Definition |
|---|---|
| `ba x` | The `ByteArray` of a Level 1 value `x : Bytes k` (a list of `k` bytes) |
| `ofList l` | The `ByteArray` of a byte list |
| `sl b off m h` | The Level 1 value of the `m` bytes of `b` at offset `off` |
| `WF p` | Each output of `p.H` and `p.D` has 32 bytes |
| `liftH p`, `liftD p` | The Level 1 functions `H` and `D` that `p` gives |
| `model p` | `packed (liftH p) (liftD p)`, the Level 1 model for `p` |
| `decSig sig h` | The Level 1 signature record of a 6,656-byte signature |

## Files

| File | Content |
|---|---|
| `BlincsSecurity/Bytes.lean` | `ba`, `ofList`, `sl`, `ByteArray.toList`, `leNat_eq` |
| `BlincsSecurity/Tweak.lean` | The twelve tweaks: shift and OR form equals product and sum form, for fields in range |
| `BlincsSecurity/Prims.lean` | `WF`, `model`, the six public hash domains, Merkle paths, chains, one fold level |
| `BlincsSecurity/Unrank.lean` | `comb_eq`, `unrankComb_eq`, `unrankAgrees` (Algorithm 1 equals the Level 1 digit function) |
| `BlincsSecurity/Verify.lean` | `parse_eq`, `forsVerify_eq`, `wotsVerifyPk_eq`, `htVerifyLayer_eq`, `verifyCore_eq`, `verify_iff` |
| `BlincsSecurity/KeyGen.lean` | `merkleLevels_spec`, `wotsPk_eq`, `layer2Root_eq`, `keyGenInternal_pk` |
| `BlincsSecurity/Sign.lean` | `authPath_eq`, `dualSecrets_eq`, `forsSign_eq`, `wotsSignCapture_eq`, `htSignLayer_eq`, `signLower_eq`, `signLayer2_none_eq`, `layout`, `honest_verify`, `signInternal_of`, `signInternal_core` |
| `BlincsSecurity/Cache.lean` | `authFrom_gen`, `merkleAuthFrom_append`, `subBuild`, `subAuth`, `toList_cacheBytes`, `cache_node`, `cache_ofBytes`, `signLayer2_cache_eq`, `signInternal_of_cache`, `signInternal_core_cache`, `layer2_ok`, `signInternal_cache` |
| `BlincsSecurity/Blake3WF.lean` | `blake3Prims_wf` |
| `BlincsSecurity/Axioms.lean` | The check of the axiom lists of the main theorems |
| `BlincsSecurity/Security.lean` | `forgery`, `forgery2`, `forgeryCache`, `signInternal_eq`, `verify_capped_mu_suf_cma`, `level2_capped_mu_suf_cma`, `blincs_capped_mu_suf_cma`, `level2_cache_capped_mu_suf_cma`, `blincs_cache_capped_mu_suf_cma` |

## Main theorems (proved)

- `unrankAgrees`: `Blincs.wotsMtUnrank (ba d) = (wotsMtBytes d).toArray`.
- `verify_iff`: for `WF p` and `M.size < 2^64`, `Blincs.verify p PK M sig = true` holds exactly
  when `verifyBytes (model p) concreteDecVK concreteDecSig` accepts the same bytes.
- `keyGenInternal_pk`: for `WF p`, `Blincs.keyGenInternal p (ba sk ++ ba P)` gives the public key
  bytes `concreteEncVK (P, keyGenTopG0 (model p) P ((model p).prfWots sk))`.
- `signInternal_eq`: for `WF p`, `Blincs.signInternal` with no cache, on the seed `sk ∥ P` and its
  public key, gives `concreteEncSig (signLazyG0 (model p) ..)` with the Level 1 salt.
- `blake3Prims_wf`: `WF Blincs.blake3Prims`.
- `level2_capped_mu_suf_cma`: for `WF p`, the Level 1 bound for the event `forgeryEvent2 p`. In
  this event key generation, signing (no cache) and verification are the Level 2 functions.
- `blincs_capped_mu_suf_cma`: the same bound for `Blincs.blake3Prims`, with no assumption on the
  primitives. The terms `prfs` and `post` on its right side are the Level 1 reduction terms.

- `signInternal_cache`: for `WF p` and `hmin ≤ 14`, `Blincs.signInternal` with the public key and
  the cache of `Blincs.keyGenInternal p (ba sk ++ ba P) hmin` gives the same result as
  `Blincs.signInternal` with no cache.
- `level2_cache_capped_mu_suf_cma` and `blincs_cache_capped_mu_suf_cma`: the same bounds for the
  event `forgeryEventCache p hmin`. In this event the signer of each user `u` uses the cache of
  `keyGenInternal` for `hmin u ≤ 14`.

Each statement of this package has a proof. The package contains zero `sorry`.
