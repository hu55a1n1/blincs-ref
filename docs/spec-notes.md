# Specification notes

This crate implements the BLINCS specification, normative revision
2026-12-10-r2 (PDF SHA-256 `552816ed4ae72c1e38300b512ea7917e60672223564fe8d2b52efa1baaf7f03e`).
The PDF was the only source for the implementation.

## Result

The specification is sufficient to implement `KeyGen`, `Sign` and `Verify`.
The first build of this crate gave the correct bytes for each vector of
Section 6, and the exact compression counts of Table 6.

The tables below list each point where the specification gives a choice to the
implementer or is silent. For each point, this crate made a conservative choice.

## A. Points where the text is open

| # | Location | Open point | Choice of this crate |
|---|---|---|---|
| A1 | Algorithm 1, step 2(c) | `top <- x - 1` gives -1 in the last iteration if `p_0 = 0`. The text does not give the integer type of `top`. | `top` holds `x`, and the subtraction occurs at the start of the next iteration. The results are the same. |
| A2 | Algorithm 1, step 2 | `UnrankComb(n, k, r)` has the precondition `r < C(n, k)`. The text states it only through the slice capacities of Section 3.3. | The four call sites satisfy the precondition by construction. A test checks the capacities. |
| A3 | Section 6.3 | The suite flips a "single bit" at each listed byte offset. The bit position is open. The byte positions of the flips in `P`, in the root and in `M` are also open. | The tests flip each of the 8 bits of each listed byte, the first and last byte of `P` and of the root, and the first byte of `M`. |
| A4 | Section 6 | The format of `blincs_v2_kat.json` is outside the PDF. | The tests use only the values that the PDF prints (Tables 8 to 12). |
| A5 | Algorithm 3 | The text says "abort" but does not say what occurs with signature bytes that the signer already computed. Steps 3 to 7 say "emit". | The signer writes to a private buffer. It erases the buffer on each error. It returns the signature only after the self-check. |
| A6 | Algorithm 3, step 7 | For `h_min = 0`, the text uses `WOTS_Sign` and reads all siblings from the cache. Rule C2 applies only for `h_min > 0`. | Same as the text. The check of rule C3 (through `VerifyCore`) finds a cache that does not agree with the seed. |
| A7 | Algorithm 3, step 7 | The case of no cache and the case `h_min = 14` do the same computation. The text describes them separately. | One code path. A key with no cache is a key with `h_min = 14`, and its only cached node is the root of the verifying key. |
| A8 | Table 5, layout | Two cache encodings are permitted (compact, or with an unused slot 0). | The compact encoding only. |
| A9 | Section 5.2, R5 | The list of secret values does not include `opt_rand`. | `opt_rand` is erased after use. |
| A10 | Whole document | The text gives no rule for the erasure of secrets from memory. | Secrets are erased after use, best effort. |
| A11 | Section 4.2 | The text gives the byte encodings of keys and signatures only. It defines no ASN.1 structure, object identifier, or text encoding. | Raw byte encodings only. No `pkcs8`, `spki` or `serde` support. |
| A12 | Section 1 | The text defines no context string and no pre-hash mode. It recommends an application tag inside `M`. | Same as the text. The multipart API signs the concatenation of its parts. |

## B. Options of the specification and the selection of this crate

| # | Location | Option | Selection |
|---|---|---|---|
| B1 | Section 3.1 | A signer MAY keep `sk_prf` in memory. | Computed again for each signature. The key holds one secret only. |
| B2 | Algorithm 3, step 8 | The self-check `VerifyCore` is a SHOULD. | Always on. |
| B3 | Section 7.3 | Double execution against fault injection (informative). | Not implemented. |
| B4 | Section 4.2 | Layer-2 cache with a cutoff `h_min`. | Each `h_min` in `0..=14`, with the `alloc` feature. |
| B5 | Requirement R2 | A library MAY accept `opt_rand` or a generator from the platform. | `RandomizedSigner` accepts a generator. `sign_internal` (feature `hazmat`) accepts `opt_rand`, for test vectors. |
| B6 | Requirement R3 | Mechanisms to keep the message stable across the two passes. | The API borrows the message immutably for the full call. A reader-based streaming API is not provided. |
| B7 | Requirement R3 | `\|M\| < 2^64`. | A Rust slice has a length below `2^64`. |
| B8 | Requirement R1 | Limit of 10^9 signatures for each key. | Documented. The crate keeps no counter, because the scheme is stateless. |
| B9 | Section 4.3 | SIMD batching is permitted. | One compression at a time. |

## C. Deviations

None. The function `WOTS_MT_Unrank` reads the digest as one 128-bit
little-endian integer. This is equal to the two 64-bit words of Section 3.3.

## D. Dependence on BLAKE3

Each structured call uses the public API of the `blake3` crate: keyed mode, one
update, an XOF reader at the byte position `64t`, and a read of `m <= 32` bytes.
This is the definition of `B3Xof` in Section 1, word for word. The crate reads
none of the XOF bytes 32 to 63.
