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

    lake build                      # the proved theorems, zero `sorry`
    lake build BlincsSecurityTodo   # the statements that are not yet proved (type-check only)

`lake build` prints the axioms of the main theorems. Each one uses only `propext`,
`Classical.choice` and `Quot.sound`.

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
| `BlincsSecurity/Security.lean` | `forgery`, `forgery_iff`, `verify_capped_mu_suf_cma` |
| `BlincsSecurityTodo.lean` | Statements that are not yet proved, and `level2_capped_mu_suf_cma` |

## Main theorems (proved)

- `unrankAgrees`: `Blincs.wotsMtUnrank (ba d) = (wotsMtBytes d).toArray`.
- `verify_iff`: for `WF p` and `M.size < 2^64`, `Blincs.verify p PK M sig = true` holds exactly
  when `verifyBytes (model p) concreteDecVK concreteDecSig` accepts the same bytes.
- `keyGenInternal_pk`: for `WF p`, `Blincs.keyGenInternal p (ba sk ++ ba P)` gives the public key
  bytes `concreteEncVK (P, keyGenTopG0 (model p) P ((model p).prfWots sk))`.
- `verify_capped_mu_suf_cma`: the Level 1 bound for the event `forgeryEvent p`. In this event the
  public keys come from Level 2 `keyGenInternal`, the acceptance test is Level 2 `verify`, and
  the signing oracle is the Level 1 signer of `model p`.

## Not yet proved

- `signInternal_eq`: Level 2 `signInternal` with no cache gives the Level 1 signature bytes.
- `signInternal_cache`: a cache from `keyGenInternal` gives the same signature.
- `blake3Prims_wf`: `WF Blincs.blake3Prims`.

`level2_capped_mu_suf_cma` states the Level 1 bound for the event in which key generation,
signing and verification are all Level 2 functions. Its proof is complete from `signInternal_eq`.
