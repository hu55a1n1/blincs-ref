# BLINCS executable specification in Lean 4

This directory holds a byte-level, executable Lean 4 specification of BLINCS
(SLINCS-128[BLAKE3]), normative revision 2026-12-10-r2. The specification text is the only
source of the algorithms. A compiled runner checks the definitions against the conformance
values of section 6 of the specification.

Status: executable specification with known-answer tests. This package holds definitions only.
The proofs about these definitions are in `../lean-extracted`, `../lean-security` and
`../lean-chain`.

## Design

The scheme algorithms take the hash primitives as a parameter, `Blincs.Prims`:

- `H K B t` is the short tweakable primitive (`B3Xof_32(K, B, t)`). `xof16` is its first 16 bytes.
- `D K M` is the keyed message hash (`B3Keyed(K, M)`).

`Blincs.blake3Prims` gives the BLAKE3 value of `Prims`. Only the runner uses it.

Byte strings are `ByteArray`. Indices and tweaks are `Nat`. The abort result `⊥` is `none`.
The layer-2 cache uses the compact layout of section 4.2 (slot `s` at byte offset `16 (s - 1)`).

## Build and run

Install `elan`. The file `lean-toolchain` selects Lean v4.36.0. The project has zero dependencies.

    lake build
    lake exe kat             # all checks, about 20 s
    lake exe kat --quick     # the checks that do not use the layer-2 tree, about 2 s
    lake exe kat --uncached  # all checks, and one Sign_internal call with no cache, about 32 s

The runner prints one `PASS` or `FAIL` line for each check. The exit code is 1 when a check fails.

## Files

| File | Spec section | Content |
|---|---|---|
| `Blincs/Prims.lean` | 1 | `Prims` (`H`, `D`), `xof32`, `xof16`, byte helpers |
| `Blincs/Tweak.lean` | 2, Table 2 | Counter tweaks of the twelve domains |
| `Blincs/Message.lean` | 3.1 | `sk_prf`, salt `R`, `D_msg`, `X`, `Parse` |
| `Blincs/Merkle.lean` | 3.1, 3.4 | Tree levels, authentication path, root from a path |
| `Blincs/QuadFold.lean` | 3.2 | `QuadFold16`, `QuadFold64` |
| `Blincs/Fors.lean` | 3.1, Algorithms 3 and 4 | FORS secrets, trees, sign and verify |
| `Blincs/WotsMT.lean` | 3.3, Algorithm 1 | `Comb`, `UnrankComb`, `WOTS_MT_Unrank` |
| `Blincs/Wots.lean` | 3.3 | Chains, `WOTS_PK`, `WOTS_Sign`, `WOTS_SignCapture`, `WOTS_VerifyPK` |
| `Blincs/Hypertree.lean` | 3.4, 4.2, Table 5 | Layers `[8, 8, 14]`, layer-2 cache, rule C2 |
| `Blincs/Scheme.lean` | 4.1, 4.3, Algorithms 2 to 4 | `keyGenInternal`, `signInternal`, `verifyCore`, `verify` |
| `Blincs/Blake3Instance.lean` | 1, Table 3 | `b3Xof32`, `b3Keyed`, `blake3Prims` |
| `Blake3.lean` | BLAKE3 | The BLAKE3 definition (see below) |
| `Kat.lean` | 6 | The KAT runner |

## Checks

The runner checks these values from the specification:

- Table 9: the tweak integer and the output of each of the twelve domains, and the two raw
  keyed hashes.
- Table 10: the five block and chunk boundary values of `B3Keyed`.
- Section 6.1: the WOTS-MT unranking vector.
- Tables 11 and 12, for the three vectors: `Parse`, `R`, `D_msg`, `X`, `J`, `x_0..15`,
  `val_0`, `val_1`, `val_2`, the public key, layer-2 leaves 0 and 1, and the BLAKE3 digest of
  the signature.
- `Verify` accepts each signature.
- Section 6.3: `Verify` rejects the 29 negative cases of each vector. Each bit flip changes
  bit 0 of the byte.

The runner also checks that `Sign_internal` gives the same signature with caches of
`hmin = 0, 1, 5, 7` and with no cache, and that it gives `⊥` for a cache with a wrong length,
a cache with a wrong root, and a `PK` with a different `P`.

## BLAKE3

`Blake3.lean` is a copy of `c2sp/BLAKE3/Blake3.lean`, with a source note at its top, from
`servil-software-factory/BLAKE3` at commit `efe34a81b93132c9a216b909f19cb9defbebd3db`.
That project is available under the MIT license and the Apache License 2.0, among others.
`b3Xof32` calls its `BLAKE3_COMPRESS` one time with the flags `0x1B`, as Table 3 specifies.
`b3Keyed` is its `keyed_hash`.
