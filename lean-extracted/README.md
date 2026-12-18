# Aeneas translation of the Rust code, with proofs against the specification

This directory is a Lake package. It holds the Lean translation of the Rust crate that
[Charon](https://github.com/AeneasVerif/charon) and [Aeneas](https://github.com/AeneasVerif/aeneas)
make, and proofs that the translated functions agree with the executable specification in
`../lean`.

Status: the translation compiles. Three proof files cover `digest::parse`, the functions of
`src/tweak.rs` and `merkle::is_sibling`. Three Rust functions of the signer and the module `hash` are opaque.
The verifier `hazmat.verify` is translated in full.

## Versions

| Item | Version |
|---|---|
| Aeneas (tool and Lean library) | commit `ab0f2177190919e93e9ad19ede397c239ab229eb` |
| Charon | 0.1.343, commit `bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9` (the Aeneas flake pins it) |
| Lean | `leanprover/lean4:v4.36.0` |
| Mathlib | `v4.36.0` (a dependency of the Aeneas library) |

`extract.sh` and `lakefile.toml` each name the Aeneas commit. Keep the two values equal.

## Build

Install `elan`. Then:

    lake exe cache get   # downloads the compiled Mathlib, about 7 GB on disk
    lake build           # about 15 s after the download

`lake build` also builds the specification package `../lean`, which is a path dependency.

## Regenerate

Install `nix`. Then:

    ./extract.sh

The script builds Charon and Aeneas from the pinned flake and writes four files to `BlincsRef/`:
`Types.lean`, `Funs.lean`, `TypesExternal_Template.lean` and `FunsExternal_Template.lean`.
Do not edit these files. After a change of the Rust code, compare the two template files with
`TypesExternal.lean` and `FunsExternal.lean` and update the hand-written files.

The extraction uses these settings:

- Cargo features: `--no-default-features --features hazmat`.
- Profile: debug. Each `debug_assert!` is a `massert` in the Lean code. The theorems take the
  asserted conditions as hypotheses.
- Roots: `hazmat::{keygen, sign, verify}` and all functions of the modules `tweak`, `merkle`,
  `fors`, `wots` and `hypertree`.
- Aeneas option `-filter-trait-methods`.

## Files

| File | Source | Content |
|---|---|---|
| `BlincsRef/Types.lean` | generated | Type definitions |
| `BlincsRef/Funs.lean` | generated | Function definitions |
| `BlincsRef/TypesExternal_Template.lean` | generated | Declarations of the external types |
| `BlincsRef/FunsExternal_Template.lean` | generated | Declarations of the external functions |
| `BlincsRef/TypesExternal.lean` | hand-written | Models of the external types |
| `BlincsRef/FunsExternal.lean` | hand-written | Models of the external functions, the hash seam, the axioms |
| `BlincsRef/Proofs/Parse.lean` | hand-written | `digest::parse` against `Blincs.parse` |
| `BlincsRef/Proofs/Tweak.lean` | hand-written | `src/tweak.rs` against `lean/Blincs/Tweak.lean` |
| `BlincsRef/Proofs/Merkle.lean` | hand-written | `merkle::is_sibling` |
| `extract.sh` | hand-written | Runs Charon and Aeneas |

## External items

### Models (definitions)

| Rust item | Model |
|---|---|
| `core::array::IntoIter<T, N>`, `into_iter`, `next` | The list of the remaining items |
| `RangeFrom<A>::next` | Gives `start`, then adds 1. Fails when the addition overflows |
| `usize::ilog2` | `Nat.log2`. Fails for 0 |
| `<[T]>::as_chunks` | Arrays of `N` items and the remainder. Fails for `N = 0` |
| `<[[T; N]]>::as_flattened` | The concatenation |
| `subtle::Choice`, `bool::from(Choice)` | `Bool` |
| `subtle::ConstantTimeEq` for `u8` and `[T]` | Equality. The model gives the result only |
| `zeroize::Zeroizing<Z>`, `new`, `deref`, `deref_mut` | The wrapped value |
| `zeroize::Zeroize` for `Z: DefaultIsZeroes` and `[Z; N]` | Writes the default value to each item |

### The hash seam

The Rust module `hash` is the only module that calls BLAKE3. Charon does not translate it.
`FunsExternal.lean` declares a structure `hash.Model` with the fields `prf`, `thf32`, `thf16`
and `msg`, and one opaque constant `hash.model : hash.Model`. The names `hash.prf`, `hash.thf32`,
`hash.thf16` and `hash.msg` are its fields. Lean knows the type of `hash.model` only. A theorem
about a function that hashes takes a hypothesis that relates `hash.model` to the `Prims` value of
the specification.

### Axioms

`FunsExternal.lean` has three axioms. Each one is a Rust function that is opaque in the extraction.
Aeneas at the pinned commit gives Lean code for these functions that does not type-check. The
functions give closures that capture mutable borrows to `treehash`.

| Axiom | Rust function | Used by |
|---|---|---|
| `fors.sign` | `fors::sign` | `hazmat.sign` |
| `hazmat.build_layer2` | `hazmat::build_layer2` | `hazmat.keygen` |
| `hypertree.sign_subtree` | `hypertree::sign_subtree` | `hazmat.sign` |

All other functions of the crate that the roots reach are translated.

## Theorems

Each theorem has the form `f args ⦃ r => P r ⦄`: the function returns a value, and the value
satisfies `P`. Each theorem depends on the axioms `propext`, `Classical.choice` and `Quot.sound`
only.

| Theorem | Statement |
|---|---|
| `digest.parse.spec` | For each `x : [u8; 32]`, `parse x` returns `s`. The values of `s.leaves` are `(Blincs.parse (bytesOf x)).1`. The value of `s.slot` is `(Blincs.parse (bytesOf x)).2` |
| `tweak.Tweak.new.spec` | `Tweak::new(domain, payload)` is `tDom domain ||| payload`, for `1 ≤ domain ≤ 12` and `payload < 2^54` |
| `tweak.K_MSG.spec`, `tweak.H_MSG_FIN.spec`, `tweak.KDF_SALT.spec`, `tweak.SK_PRF.spec` | The constant is `tKMsg`, `tHMsgFin`, `tKdfSalt`, `tSkPrf` |
| `tweak.fors_prf.spec` | The result is `tFprf slot tree pair` |
| `tweak.fors_leaf.spec` | The result is `tLeaf slot tree leaf` |
| `tweak.fors_node.spec` | The result is `tFnode slot tree height index` |
| `tweak.fors_quad.spec` | The result is `tFq slot level index` |
| `tweak.HtAddress.pack.spec` | The result is `layer <<< (s + 36) ||| tree <<< (s + 14) ||| leaf <<< s`, for `s ≤ 8` |
| `tweak.wots_prf.spec` | The result is `tWprf layer tree leaf pair` |
| `tweak.wots_chain.spec` | The result is `tWch layer tree leaf chain step` |
| `tweak.wots_quad.spec` | The result is `tWq layer tree leaf level index` |
| `tweak.ht_node.spec` | The result is `tHt layer tree height index` |
| `merkle.is_sibling.spec` | For `height < 32`, the result is `decide (index = (leaf >>> height) ^^^ 1)`. This is the index that `Blincs.authPath` reads |

The hypotheses of each tweak theorem are the conditions of the `debug_assert!` lines of the Rust
function. `bytesOf` converts a Rust byte array to a `ByteArray` of the specification.
