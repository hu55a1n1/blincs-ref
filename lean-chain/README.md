# BLINCS: the security bound for the Rust functions

This Lake package composes two machine-checked results into one theorem.

- `../lean-extracted` proves that the Rust functions `hazmat::keygen`, `hazmat::sign` and
  `hazmat::verify` are equal to the Level 2 specification, with the hypothesis `HashRefines`.
- `../lean-security` proves the capped MU-SUF-CMA bound of the security proof for the Level 2
  specification with the BLAKE3 primitives.

The result is the same bound for a game in which key generation, signing and verification are
the Aeneas translations of the three Rust functions.

## Build

Install `elan`. The file `lean-toolchain` selects Lean v4.36.0.

1. Build `../lean-security` first. Its library `SlincsV2` compiles the Level 1 sources from its
   own package directory, and only a `lake` command in `../lean-security` fetches them there.

       (cd ../lean-security && lake build)

2. Build this package.

       lake build    # all theorems, zero `sorry`

`lake build` checks the axioms of the main theorems. `BlincsChain/Axioms.lean` runs
`#print axioms` in `#guard_msgs` with the expected list for each one. The build fails when a list
is different. Each theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

The file `lake-manifest.json` pins the revisions of Aeneas and Mathlib that `../lean-extracted`
uses. A first build fetches them into `.lake/packages` (several GB). To use the copies that
`../lean-extracted` already has, make these links before the first build:

    mkdir -p .lake/packages
    for p in ../lean-extracted/.lake/packages/*; do
      ln -s "$(cd "$p" && pwd)" ".lake/packages/$(basename "$p")"
    done

The two path dependencies build in their own directories, and Lake uses their existing build
products.

## Files

| File | Content |
|---|---|
| `BlincsChain/Rust.lean` | `rustVerify`, `rustSign`, `rustKeygen`, `rustPk`, and the theorems `rustVerify_eq`, `rustSign_eq`, `rustKeygen_eq` |
| `BlincsChain/Security.lean` | Byte conversions, `rustPkOf`, `rustSigOf`, `rustVerifyBytes`, `rustForgery`, `rustForgery_iff`, `rustForgeryEvent`, and the headline theorems |
| `BlincsChain/HashModel.lean` | `primsModel`, `hashRefinesFor_primsModel`, `hashRefinesFor_blake3_exists` |
| `BlincsChain/Axioms.lean` | The check of the axiom lists of the main theorems |
| `BlincsChain.lean` | The imports of the package |

## The Rust-side functions

The Aeneas translation gives each Rust function as a Lean function with a `Result` value. This
package defines one total function for each.

| Function | Definition |
|---|---|
| `rustVerify key parts sig : Bool` | `true` exactly when `hazmat.verify` returns `Ok(())` |
| `rustSign seed layer2 parts opt_rand : Option _` | `some sig` exactly when `hazmat.sign` returns `Ok(sig)` |
| `rustKeygen seed hmin : Option _` | `some layer2` exactly when `hazmat.keygen`, on a zero buffer of `2^(15 - hmin) - 1` nodes, returns `Ok(())` and writes `layer2` |
| `rustPk seed layer2` | The public key bytes: the bytes 32 to 63 of the seed, then the first node of `layer2` |

For `HashRefines p`:

- `rustVerify_eq`: for a message shorter than `2^64` bytes, `rustVerify` is equal to
  `Blincs.verify p` on the same key, the concatenation of the message parts and the same
  signature.
- `rustSign_eq`: for a valid layer-2 slice and a message shorter than `2^64` bytes, `rustSign`
  is equal to `Blincs.signInternal p` with the public key `rustPk seed layer2` and the cache
  bytes of the slice.
- `rustKeygen_eq`: for `hmin ≤ 14`, `rustKeygen` gives a valid slice `layer2`, and
  `Blincs.keyGenInternal p` gives the pair of `rustPk seed layer2` and the cache bytes of the
  slice.

## The game

`rustForgery` is the byte game of `BlincsSecurity.forgeryCache` with the Rust-side functions.

- The game samples the seed `sk ∥ P` of each user and the `opt_rand` of each signing query
  uniformly, as in Level 1. The adversary class is the Level 1 class `ByteAdv U Msg`.
- The public key of user `u` is `rustPk` of the seed and of the slice that `rustKeygen` gives
  for `hmin u`.
- The answer to a signing query is the signature that `rustSign` gives with that slice. The
  message is one message part.
- The adversary gives a pair `(M, sig)` of byte lists. `rustVerifyBytes` calls `rustVerify` when
  the signature has 6,656 bytes (the key has 48 bytes). A different length is outside the Rust
  array type, and the result is `false`.
- The adversary wins when `rustVerifyBytes` accepts the pair for the public key of one user, and
  that user did not get `sig` as the answer to a signing query on `M`.

`rustForgery_iff`: for `HashRefines p`, `WF p`, a 64-bit `usize` and `hmin u ≤ 14`, the event
`rustForgery` is equal to the Level 2 event `forgeryCache p`.

## The headline theorems

`rust_cache_capped_mu_suf_cma`: the bound of `BlincsSecurity.blincs_cache_capped_mu_suf_cma`
holds with the event `rustForgeryEvent hsz hmin` in the place of the Level 2 event. The right
side of the bound is the same expression.

    theorem rust_cache_capped_mu_suf_cma (hr : HashRefines Blincs.blake3Prims)
        (hsz : 2 ^ 64 - 1 ≤ Usize.max) (hmin : Fin U → Nat) (h : ∀ u, hmin u ≤ 14)
        (cap : Cap) (c : FinDist (Player U Msg n per)) (hu : U ≤ 10 ^ 15) (hc : 0 < totalW c) :
        let d := runs alphabet c
        let Pi := model Blincs.blake3Prims
        let T := totalW d; let G := mass d (good cap); let B := denominator cap
        0 < G ∧ mass d (rustForgeryEvent hsz hmin) * G * B ≤
          numerator U cap * T * G + prfs Pi d * G * B + post Pi d cap * T * B

`rust_capped_mu_suf_cma`: the same statement for a signer with no cache. Each user has
`hmin = 14`, and the layer-2 slice holds one node, the root.

### Hypotheses

| Hypothesis | Meaning |
|---|---|
| `hr : HashRefines Blincs.blake3Prims` | The four functions of the Rust module `hash` compute the BLAKE3 primitives of the specification. For `prf`, `thf32` and `thf16` it covers inputs of at most 64 bytes and tweaks below `2^58`. For `msg` it covers message parts with a total length below `2^64` bytes. This is an assumption. It enters each theorem as an explicit hypothesis only. |
| `hsz : 2 ^ 64 - 1 ≤ Usize.max` | A Rust slice can hold `2^64 - 1` elements: `usize` has 64 bits. The message type of the game holds each byte list shorter than `2^64` bytes, and the game gives a message to Rust as one slice. |
| `h : ∀ u, hmin u ≤ 14` | Each height is in the range of the Rust type `HMin`. The Level 2 theorem has the same hypothesis. |
| `hu`, `hc` | The hypotheses of the Level 2 theorem: at most `10^15` users, and a coin distribution with a positive weight. |

The Level 1 message type `Msg` already carries the message length limit `< 2^64`. Thus each
message of the game is in the range of `HashRefines`, `rustSign_eq` and `rustVerify_eq`.

### The hypothesis `HashRefines` has a model

`HashRefines p` is `HashRefinesFor hash.model p`. The constant `hash.model` is opaque: Lean knows
its type `hash.Model` only.

    theorem hashRefinesFor_blake3_exists :
        ∃ m : hash.Model, HashRefinesFor m Blincs.blake3Prims

The proof builds the model `primsModel Blincs.blake3Prims blake3Prims_wf`. Each of its four
functions returns `Ok` of the array that holds the bytes of `H` or `D`. The theorem shows that the
property is satisfiable: the hypothesis `hr` is consistent with the type of `hash.model`. The
theorem makes no statement about `hash.model`. The property of the real Rust module `hash` stays
the hypothesis `hr`.

## Limits of the statement

- The Rust code enters the game only through the translations of `hazmat::keygen`,
  `hazmat::sign` and `hazmat::verify`. The game does the sampling of seeds and of `opt_rand`.
- The terms `prfs` and `post` on the right side are the Level 1 reduction terms for the model of
  the BLAKE3 primitives of the specification.
- The assembly of the public key (`rustPk`), the zero buffer for key generation, and the
  conversions between byte lists and Rust arrays are Lean definitions of this package. In the
  Rust crate the key types do this work. `../lean-extracted/BlincsRef/Proofs/Api*.lean` proves
  the key types equal to the `hazmat` functions. The game of this package uses the `hazmat`
  functions directly.
- The signing oracle gives each message as one message part. `rustVerify_eq` and `rustSign_eq`
  hold for each list of parts with a total length below `2^64` bytes.
- The limits in `../docs/formal-verification.md` apply: the Lean models of external crates, the
  trusted tools, side channels and the compiled binary.
