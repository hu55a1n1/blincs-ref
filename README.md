# blincs-ref

A reference implementation of BLINCS (`SLINCS-128[BLAKE3]`) in pure Rust.

BLINCS is a stateless hash-based signature scheme. The verifying key has 48
bytes. A signature has 6,656 bytes. One key can make 10^9 signatures.

This crate was written from the text of the [BLINCS specification] only
(normative revision 2026-12-10-r2). The authors used no other implementation
as a source. The purpose is to show that the specification is complete, and to
give a small and clear base for formal verification.

<div class="warning">

This crate had no independent security audit. The API can change. Speed was
no design goal: the crate does one BLAKE3 compression at a time.

</div>

## Conformance

The test suite contains each check that the specification defines:

- the 14 domain vectors (Table 9) and the 5 block and chunk boundary vectors (Table 10),
- the WOTS-MT unranking vector (Section 6.1),
- the 3 end-to-end vectors, with all intermediate values (Tables 11 and 12),
- the 87 negative cases (Section 6.3), extended to each bit of each listed byte,
- the exact compression counts of `KeyGen`, `Sign` and `Verify` for each cache layout (Table 6).

[`docs/spec-notes.md`] lists each point where the specification gives a choice
to the implementer, and the choice that this crate made.

## Usage

```rust
# #[cfg(feature = "getrandom")] {
use blincs_ref::{Signature, SigningKey, VerifyingKey};
use blincs_ref::signature::{Keypair, Signer, Verifier};

// Key generation computes 2^14 one-time public keys. This is slow.
let signing_key = SigningKey::generate()?;
let verifying_key: VerifyingKey = signing_key.verifying_key();

let signature: Signature = signing_key.try_sign(b"message")?;
verifying_key.verify(b"message", &signature)?;

// Keys and signatures are fixed-length byte strings.
let key_bytes: [u8; 48] = verifying_key.to_bytes();
let signature_bytes: [u8; 6656] = signature.into();
# }
# Ok::<(), Box<dyn core::error::Error>>(())
```

Signing is always randomized (hedged). On a target with no system random
number generator, use [`signature::RandomizedSigner`] with your generator.

### Layer-2 cache

A key with no cache computes the top tree again for each signature. A cache of
public Merkle nodes makes signing approximately 20 times faster:

```rust
# #[cfg(feature = "alloc")] {
use blincs_ref::{HMin, Layer2Cache, SigningKey};

# let seed = [7; 64];
// `h_min = 0`: a cache of 512 KiB. `h_min = 7`: a cache of 4 KiB.
let signing_key = SigningKey::from_keypair_seed_with_cache(&seed, HMin::try_from(7)?);
let bytes = signing_key.layer2_cache().map(Layer2Cache::as_bytes);
# }
# Ok::<(), blincs_ref::Error>(())
```

## Features

| Feature     | Default | Function                                                          |
|-------------|---------|-------------------------------------------------------------------|
| `alloc`     | yes     | The layer-2 cache [`Layer2Cache`].                                |
| `getrandom` | no      | `SigningKey::generate` and [`signature::Signer`], with the system generator. |
| `hazmat`    | no      | The module `hazmat`: `keygen`, `sign` and `verify` on byte arrays. |

The crate is `no_std`. With no features, it uses no heap.

### Two API levels

The key types [`SigningKey`] and [`VerifyingKey`] are the API for applications.
They implement the [`signature`] traits, get the randomizer from a generator, and erase the seed.

The module `hazmat` is the low level. Its three functions operate on byte arrays
and are the algorithms `KeyGen_internal`, `Sign_internal` and `Verify` of the specification.
The key types call these functions. Use the module for test vectors and for formal verification.

## Security properties

- `#![forbid(unsafe_code)]`.
- Secret keys and derived secrets are erased after use ([`zeroize`]).
- Control flow and memory indices depend only on public data. The final root
  comparison is constant-time ([`subtle`]).
- Each new signature is verified before release. An error releases no signature bytes.
  The check stops invalid signatures. [`SECURITY.md`] gives its limit for faults.
- You must keep the limit of 10^9 signatures for each key. The crate does not count signatures.

Refer to [`SECURITY.md`] for the limits of these properties.

## Formal verification

The functions `hazmat::keygen`, `hazmat::sign` and `hazmat::verify` and the key types are proved
equal to an executable Lean specification. The security reduction of SLINCS-128 is proved for
that specification and for the three Rust functions. The reduction bounds the forgery
probability by terms that are assumptions about the BLAKE3 primitives.

The proofs about the Rust code take the hypothesis that the module `hash` computes the BLAKE3
primitives. They also trust the tools and the Lean models of external crates.

- `lean/`: the Lean specification, with a runner for the vectors of the specification.
- `lean-extracted/`: the translation of the Rust code by Aeneas, and the equality proofs.
- `lean-security/`: the link from the Lean specification to the security proof.
- `lean-chain/`: the security bound stated for the three Rust functions.

[`docs/formal-verification.md`] gives the statements, the status and the limits of the claim.
Bounded model checking harnesses for [Kani] are in `src/proofs.rs`.

## Minimum supported Rust version

Rust 1.88.

## License

Licensed under one of these licenses, at your option:

- MIT license ([`LICENSE-MIT`](LICENSE-MIT))
- Apache License, Version 2.0 ([`LICENSE-APACHE`](LICENSE-APACHE))
- Transitive Grace Period Public Licence 1.0 ([`LICENSE-TGPPL`](LICENSE-TGPPL))
- Bootstrap Open Source Licence 1.0 ([`LICENSE-BOSL.txt`](LICENSE-BOSL.txt))

These are the licenses of the BLINCS implementation.

[BLINCS specification]: https://github.com/servil-software-factory/blincs-paper/blob/main/BLINCS_SPEC.pdf
[`docs/spec-notes.md`]: https://github.com/hu55a1n1/blincs-ref/blob/main/docs/spec-notes.md
[`docs/formal-verification.md`]: https://github.com/hu55a1n1/blincs-ref/blob/main/docs/formal-verification.md
[`SECURITY.md`]: https://github.com/hu55a1n1/blincs-ref/blob/main/SECURITY.md
[`zeroize`]: https://docs.rs/zeroize
[`subtle`]: https://docs.rs/subtle
[Kani]: https://model-checking.github.io/kani/
