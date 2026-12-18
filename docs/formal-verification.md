# Formal verification

Goal: one machine-checked chain from the security theorem of SLINCS-128 down
to the Rust source of this crate.

## Status

| Link | Statement | Status | Location |
|---|---|---|---|
| 1 | Security reduction: MU-SUF-CMA of the scheme over two arbitrary functions `H` and `D` | Proved | `blincs-paper/lean` |
| 2 | The byte-level Lean specification (Level 2) gives the vectors of the specification | 173 checks pass | `lean/`, `lake exe kat` |
| 3 | Level 2 `keyGenInternal`, `signInternal` and `verify` are equal to the model of the security proof (Level 1) | Proved | `lean-security/` |
| 4 | The reduction bound of link 1 holds for Level 2, for a signer with or without a layer-2 cache, for the BLAKE3 primitives | Proved | `lean-security/`, `blincs_cache_capped_mu_suf_cma` |
| 5 | `hazmat::verify`, `hazmat::sign` and `hazmat::keygen` of this crate are equal to Level 2 | Proved, with the hypothesis `HashRefines` | `lean-extracted/` |
| 5a | `VerifyingKey`, `Signature`, `SigningKey`, `Layer2Cache` and `Layer2::new` are wrappers of the functions of link 5 | Proved | `lean-extracted/`, `Proofs/Api*.lean` |
| 6 | The module `hash` of this crate computes the BLAKE3 primitives of Level 2 (`HashRefines`). For the three short functions: for inputs of at most 64 bytes and tweaks below `2^58`. For the message hash: for messages below `2^64` bytes | Assumption. Tests: the vectors of Tables 9 and 10 pass on both sides. A model with the property exists (`hashRefinesFor_blake3_exists`) | `src/hash.rs` |
| 7 | The reduction bound of link 1 holds for the Rust functions `hazmat::keygen`, `hazmat::sign` and `hazmat::verify` | Proved, with the hypothesis `HashRefines` | `lean-chain/`, `rust_cache_capped_mu_suf_cma` |
| 8 | Tweak packing and selector parsing | Also proved for the Rust code with Kani | `src/proofs.rs` |

Each Lean package builds with zero `sorry`. Each theorem of links 3, 4, 5, 5a and 7
depends on the axioms `propext`, `Classical.choice` and `Quot.sound` only. The build checks this:
the file `Axioms.lean` of each package compares the axiom list of each headline theorem with the
expected list, and `lake build` fails when a list is different.

## The three top theorems of link 5

`p` is the pair of hash primitives of Level 2. `HashRefines p` says that the
four functions of the Rust module `hash` compute `p`. For the three short
functions it covers inputs of at most 64 bytes and tweaks below `2^58`. For the
message hash it covers messages below `2^64` bytes.

- `hazmat.verify.spec`: for each key, message below `2^64` bytes and signature,
  `hazmat::verify` returns `Ok(())` exactly when `Blincs.verify` accepts.
- `hazmat.sign.spec`: for each seed, valid layer-2 slice, message below `2^64`
  bytes and `opt_rand`, `hazmat::sign` returns `Ok(sig)` exactly when
  `Blincs.signInternal` gives `sig`, and an error exactly when it gives no signature.
- `hazmat.keygen.spec`: for each seed and `h_min ≤ 14`, `hazmat::keygen` writes
  the cache of `Blincs.keyGenInternal`, and its first node is the root of the
  public key. For a buffer of a different length it gives the length error and
  the buffer keeps its value.

## The end-to-end theorem of link 7

`rust_cache_capped_mu_suf_cma` in `lean-chain/` has the form of the security
theorem of `blincs-paper`. Its forgery event uses only the Aeneas translations
of the three Rust functions: the public keys and caches come from
`hazmat::keygen`, the signatures from `hazmat::sign`, and acceptance is
`hazmat::verify`. `rust_capped_mu_suf_cma` is the form for a signer with no cache.

## Design: cut the proof at the hash boundary

The specification defines the scheme as `SLINCS-128[PRF, THF, MSG]`: the scheme
logic is generic in its three primitives. The security proof uses the same
cut. It holds for each pair of functions `H` (short tweakable hash) and `D`
(message hash).

The refinement proofs use this cut too. Each proof about the scheme logic
treats `H` and `D` as opaque functions, and no proof step computes a hash.
In this crate, the cut is the module `hash`. The other modules call only the
four functions `prf`, `thf32`, `thf16` and `msg`.

```mermaid
flowchart TD
  A["Security theorem<br/>for all H, D (blincs-paper)"] --> B["Level 1: model of the proof"]
  B -->|"link 3: equal (lean-security)"| C["Level 2: byte-level algorithms over H, D (lean)"]
  C -->|"link 5: equal, by Aeneas (lean-extracted)"| D["blincs-ref: hazmat::keygen, sign, verify"]
  C -->|"link 2: compiled Lean"| K["Vectors of Section 6"]
  E["BLAKE3 Lean specification"] -->|"instance of H, D"| C
  D -.->|"link 6: assumption HashRefines"| E
```

## How the Rust code becomes Lean

Charon and Aeneas translate the Rust source to pure Lean functions. The script
`lean-extracted/extract.sh` makes the translation with pinned tool versions.
The plumbing functions use index loops and the step function
`merkle::treehash_step`, because Aeneas translates these forms.

The translation covers the public API of the crate with the features `alloc`
and `hazmat`, with debug assertions on. External functions of `core`, `subtle` and `zeroize` have
hand-written Lean models in `lean-extracted/BlincsRef/FunsExternal.lean`.

## Why the signer self-check matters

The signer runs the verifier on each new signature before release. Thus each
released signature is accepted by a verified verifier. Rule C3 of the layer-2
cache relies on this check, as Table 5 of the specification permits.

## Limits of the claim

- **Reduction.** The theorems of links 1, 4 and 7 are reduction inequalities.
  The right side holds the terms `prfs` and `post` of the security proof. These
  are the success probabilities of the PRF and hash-property games for the
  primitives. Their size for BLAKE3 is an assumption. The parameters `n` and
  `per` of the adversary class are free in the statements.
- **Adversary view.** The adversary of the game gets the public keys and a
  signing oracle with a new uniform `opt_rand` for each query. The bytes of a
  layer-2 cache, the errors of a signer, and a repeated `opt_rand` are outside the game.
- **Public key of `hazmat::sign`.** `hazmat::sign` takes a seed and a layer-2
  slice. The theorem `hazmat.sign.spec` uses the public key `P || layer2[0]`,
  and the self-check is against the root `layer2[0]`. Rule C1 is the check of
  `SigningKey::with_layer2_cache`.

- **Hash seam.** `HashRefines` is an assumption about the `blake3` crate and
  `src/hash.rs`. For `prf`, `thf32` and `thf16` it covers inputs of at most 64 bytes
  and tweaks below `2^58`. Each tweak of the crate is below `2^58`, and the tweak
  theorems prove this. For `msg` it covers messages below `2^64` bytes, the input
  range of the `blake3` crate. The theorem `hashRefinesFor_blake3_exists` in
  `lean-chain/` proves that a model of the module `hash` with this property
  exists for the BLAKE3 primitives. Thus the hypothesis is consistent. The
  property of the real module stays an assumption. A proof of `HashRefines` is future work.
- **Game.** In the theorem of link 7, the game samples the seeds and `opt_rand`
  uniformly, as the security proof does. The Rust code enters through the
  three `hazmat` functions. The theorem also takes the hypothesis that `usize` has 64 bits.
- **Key types.** The types `SigningKey`, `VerifyingKey`, `Signature` and
  `Layer2Cache` are proved equal to the `hazmat` functions (link 5a). Each
  constructor of `SigningKey` gives a key with `KeyOk`: the seed, the verifying
  key and the cache agree. For such a key, `sign_parts.verify_ok` proves that
  `Blincs.verify` accepts each signature that `sign_parts` returns, for the
  verifying key of the key. The
  theorem of link 7 enters through the `hazmat` functions. The theorems about
  a random number generator take the bytes of the generator as given. The
  methods of the feature `getrandom` are outside the translation.
- **Cache source.** The reduction bound covers a cache that key generation
  made for the same seed. For a cache from a different source, rules C1 and C2
  and the self-check apply.
- **Models.** The Lean models of `subtle`, `zeroize` and the `core` helpers
  are trusted definitions.
- **Trusted tools.** The Rust compiler, Charon, Aeneas, the Lean kernel, and
  the fidelity of the Level 1 model and of the BLAKE3 Lean specification.
- **Outside the claim.** Side channels, timing, fault injection and the
  compiled binary.
