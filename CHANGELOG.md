# Changelog

All notable changes to this project are documented in this file.
The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).
This project follows [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## Unreleased

### Added

- `KeyGen`, `Sign` and `Verify` of BLINCS, specification revision 2026-12-10-r2.
- Optional layer-2 cache for each cutoff height `h_min` in `0..=14`.
- Implementations of the RustCrypto `signature` traits.
- Conformance tests for each vector and count of the specification.
- Kani harnesses for tweak packing and selector parsing.
- The module `hazmat` (feature `hazmat`): `keygen`, `sign` and `verify` on byte arrays.
  The key types call these functions.
- The type `HMin` for the cutoff height of a layer-2 cache.

### Changed

- `SigningKey::from_keypair_seed_with_cache` takes an `HMin` and always succeeds.

### Removed

- `SigningKey::sign_internal`. Use `hazmat::sign`.
