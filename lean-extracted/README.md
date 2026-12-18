# Aeneas translation of the Rust code, with proofs against the specification

This directory is a Lake package. It holds the Lean translation of the Rust crate that
[Charon](https://github.com/AeneasVerif/charon) and [Aeneas](https://github.com/AeneasVerif/aeneas)
make, and proofs that the translated functions agree with the executable specification in
`../lean`.

Status: `hazmat.keygen`, `hazmat.sign` and `hazmat.verify` are translated in full and proved
equal to `keyGenInternal`, `signInternal` and `verify` of the specification. The module `hash`
is opaque, and the proofs take the hypothesis `HashRefines` about it. The theorems about `sign`
and `verify` hold for a message below `2^64` bytes.

The public API is translated in full too: `Layer2::new`, `HMin`, `VerifyingKey`, `Signature`,
`SigningKey` and `Layer2Cache`. The key types are proved to be wrappers of the `hazmat`
functions. The proofs of the wrapper equations use no hypothesis about the hash functions.
Each constructor of `SigningKey` gives a key whose parts agree (`KeyOk`), and each signature of
such a key is accepted by `verify` for the verifying key of the key.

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
    lake build           # some minutes for a first build, after the download

`lake build` also builds the specification package `../lean`, which is a path dependency.

## Regenerate

Install `nix`. Then:

    ./extract.sh

The script builds Charon and Aeneas from the pinned flake. It writes `Types.lean` and `Funs.lean`
to `BlincsRef/`, and `TypesExternal_Template.lean` and `FunsExternal_Template.lean` to
`templates/`. Do not edit these files. After a change of the Rust code, run the script, compare
the two template files with `BlincsRef/TypesExternal.lean` and `BlincsRef/FunsExternal.lean`, and
update the hand-written files. CI runs the script and fails if the committed files differ.

Rules for Rust code that the script translates:

- Use index loops (`for i in 0..n`). Aeneas has no model of `zip`, `enumerate` or `rev` on
  mutable items.
- Give a closure only shared captures. Use a step function for a loop with mutable state
  (`merkle::treehash_step`).
- Keep a mutable borrow out of an `Option` or a tuple.
- Give a local a name that is different from each module name of the crate.

The extraction uses these settings:

- Cargo features: `--no-default-features --features alloc,hazmat`. The module `hazmat` has the
  same code with and without `alloc`. With `alloc`, a `SigningKey` has the field `cache`. A key
  with `cache = none` is the key of a build with no `alloc`.
- Profile: debug. Each `debug_assert!` is a `massert` in the Lean code. The theorems take the
  asserted conditions as hypotheses.
- Roots: each public item of the crate (`--start-from-pub`) and all functions of the modules
  `hazmat`, `tweak`, `merkle`, `fors`, `wots` and `hypertree`.
- Excluded: the `Debug`, `Display` and `Hash` impls.
- Aeneas option `-filter-trait-methods`.

## Files

| File | Source | Content |
|---|---|---|
| `BlincsRef/Types.lean` | generated | Type definitions |
| `BlincsRef/Funs.lean` | generated | Function definitions |
| `templates/TypesExternal_Template.lean` | generated | Declarations of the external types |
| `templates/FunsExternal_Template.lean` | generated | Declarations of the external functions |
| `BlincsRef/TypesExternal.lean` | hand-written | Models of the external types |
| `BlincsRef/FunsExternal.lean` | hand-written | Models of the external functions, the hash seam |
| `BlincsRef/Proofs/Parse.lean` | hand-written | `digest::parse` against `Blincs.parse` |
| `BlincsRef/Proofs/Tweak.lean` | hand-written | `src/tweak.rs` against `lean/Blincs/Tweak.lean` |
| `BlincsRef/Proofs/Merkle.lean` | hand-written | `merkle::is_sibling` |
| `BlincsRef/Proofs/HashSeam.lean` | hand-written | The predicate `HashRefinesFor` on a model of the module `hash`, and the hypothesis `HashRefines` |
| `BlincsRef/Proofs/Merkle*.lean`, `QuadFold.lean`, `Treehash.lean` | hand-written | `src/merkle.rs` |
| `BlincsRef/Proofs/Fors.lean` | hand-written | `src/fors.rs` |
| `BlincsRef/Proofs/Wots*.lean`, `SignLen.lean` | hand-written | `src/wots.rs` |
| `BlincsRef/Proofs/Digest.lean`, `HypertreeVerify.lean`, `Verify.lean` | hand-written | The verifier, up to `hazmat::verify` |
| `BlincsRef/Proofs/Layer2.lean`, `Keygen.lean` | hand-written | `hazmat::keygen` and the layer-2 types |
| `BlincsRef/Proofs/HypertreeSign.lean`, `SignTop.lean`, `Sign.lean` | hand-written | The signer, up to `hazmat::sign` |
| `BlincsRef/Proofs/Layer2New.lean` | hand-written | `Layer2::new`, `HMin::try_from`, `u8::from(HMin)` |
| `BlincsRef/Proofs/ApiVerifyingKey.lean` | hand-written | `src/verifying_key.rs` against `hazmat::verify` |
| `BlincsRef/Proofs/ApiSignature.lean` | hand-written | `src/sig.rs` |
| `BlincsRef/Proofs/ApiSigningKey.lean` | hand-written | `src/signing_key.rs` against `hazmat::sign` and `build_layer2` |
| `BlincsRef/Proofs/ApiCache.lean` | hand-written | `src/cache.rs`, and the keys with a cache |
| `BlincsRef/Proofs/ApiRng.lean` | hand-written | The methods that take a random number generator |
| `BlincsRef/Proofs/ApiKeyOk.lean` | hand-written | `KeyOk`, and `sign_parts` against `verify` for the verifying key of the key |
| `BlincsRef/Axioms.lean` | hand-written | The check of the axiom lists of the headline theorems |
| `extract.sh` | hand-written | Runs Charon and Aeneas |

## External items

### Models (definitions)

| Rust item | Model |
|---|---|
| `core::array::IntoIter<T, N>`, `into_iter`, `next` | The list of the remaining items |
| `RangeFrom<A>::next` | Gives `start`, then adds 1. Fails when the addition overflows. Only `wots::unrank` uses it, for 4 items |
| `bool::then_some` | `some t` for `true`, `none` for `false` |
| `RangeInclusive<Idx>::contains` | `start ≤ item`, then `item ≤ end` (`item < end` for an exhausted range) |
| `Option<T>::as_ref` | The same option |
| `panic_const_shl_overflow` | Fails |
| `signature::Error`, `signature::Error::new` | A type with one value |
| `usize::ilog2` | `Nat.log2`. Fails for 0 |
| `<[T]>::as_chunks` | Arrays of `N` items and the remainder. Fails for `N = 0` |
| `<[[T; N]]>::as_flattened` | The concatenation |
| `subtle::Choice`, `bool::from(Choice)` | `Bool` |
| `subtle::ConstantTimeEq` for `u8` and `[T]` | Equality. The model gives the result only |
| `zeroize::Zeroizing<Z>`, `new`, `deref`, `deref_mut`, `clone`, `as_mut` | The wrapped value |
| `zeroize::Zeroize` for `Z: DefaultIsZeroes` and `[Z; N]` | Writes the default value to each item |

### The hash seam

The Rust module `hash` is the only module that calls BLAKE3. Charon does not translate it.
`FunsExternal.lean` declares a structure `hash.Model` with the fields `prf`, `thf32`, `thf16`
and `msg`, and one opaque constant `hash.model : hash.Model`. The names `hash.prf`, `hash.thf32`,
`hash.thf16` and `hash.msg` are its fields. Lean knows the type of `hash.model` only. A theorem
about a function that hashes takes a hypothesis that relates `hash.model` to the `Prims` value of
the specification.

`HashRefinesFor m p` says that the four functions of a model `m : hash.Model` compute the
primitives `p`. The hypothesis is `HashRefines p`, which is `HashRefinesFor hash.model p`. For
`prf`, `thf32` and `thf16` it covers each input of at most 64 bytes and each tweak below `2^58`.
For `msg` it covers each key and each list of message parts with a total length below `2^64`
bytes. This is the input range of the `blake3` crate. Each tweak of the crate is below `2^58`: the
tweak theorems below prove this bound.

The theorem `hashRefinesFor_blake3_exists` in `../lean-chain` proves that a model `m` with
`HashRefinesFor m Blincs.blake3Prims` exists. The property of `hash.model` stays a hypothesis.

### Axioms

The package has zero axioms of its own. Each theorem of the tables below depends on the axioms
`propext`, `Classical.choice` and `Quot.sound` only.

`BlincsRef/Axioms.lean` checks this for the headline theorems. For each one it runs
`#print axioms` in `#guard_msgs` with the expected list. `lake build` fails when a list is
different, for example when a proof uses `sorry` or a new axiom. The headline theorems are
`hazmat.verify.spec`, `hazmat.sign.spec`, `hazmat.keygen.spec`, the API theorems with a
`HashRefines` hypothesis, `digest.parse.spec` and `wots.unrank.spec`.
All functions of the crate that the roots reach are translated.

### Names in the Rust code

In the Lean translation, a local variable hides a module or a crate of the same name. Thus the
Rust code uses the local names `layer2_cache` (module `cache`) and `candidate` (crate
`signature`) in the translated functions.

## Theorems

Each theorem has the form `f args ⦃ r => P r ⦄`: the function returns a value, and the value
satisfies `P`. Each theorem depends on the axioms `propext`, `Classical.choice` and `Quot.sound`
only.

| Theorem | Statement |
|---|---|
| `hazmat.verify.spec` | `hazmat::verify` returns `Ok(())` exactly when `Blincs.verify` accepts. Hypotheses: `HashRefines p`, a message below `2^64` bytes |
| `hazmat.sign.spec` | `hazmat::sign` returns `Ok(sig)` exactly when `Blincs.signInternal` gives `sig`, and an error exactly when it gives no signature. Hypotheses: `HashRefines p`, a valid layer-2 slice, a message below `2^64` bytes |
| `hazmat.keygen.spec` | `hazmat::keygen` writes the cache of `Blincs.keyGenInternal`, or gives the length error and changes nothing. Hypotheses: `HashRefines p`, `h_min ≤ 14` |
| `fors.sign.spec`, `fors.root_from_signature.spec` | The FORS functions equal `forsSign` and `forsVerify` |
| `wots.unrank.spec` | `wots::unrank` is total, equals `wotsMtUnrank`, and each digit is at most 4 |
| `wots.public_key.spec`, `wots.sign.spec`, `wots.public_key_from_signature.spec` | The WOTS-MT functions equal `wotsPk`, `wotsSign` and `wotsVerifyPk` |
| `merkle.root_from_path.spec`, `merkle.treehash_step.spec`, `PassInv.final_levels` | The Merkle functions equal `rootFromPath`, `merkleLevels` and `authPath`. `root_from_path` takes the hypothesis that the number of siblings is a `u32`. `root_from_path` and `treehash_step` take the hypothesis that the tweak closure returns tweaks below `2^58` |
| `digest.message_digest.spec` | The message digest equals `hMsg`. Hypotheses: `HashRefines p`, a message below `2^64` bytes |
| `digest.parse.spec` | For each `x : [u8; 32]`, `parse x` returns `s`. The values of `s.leaves` are `(Blincs.parse (bytesOf x)).1`. The value of `s.slot` is `(Blincs.parse (bytesOf x)).2` |
| `tweak.Tweak.new.spec` | `Tweak::new(domain, payload)` is `tDom domain ||| payload` and is below `2^58`, for `1 ≤ domain ≤ 12` and `payload < 2^54` |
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
function. Each theorem about a tweak function or a tweak constant also says that the result is
below `2^58`. `bytesOf` converts a Rust byte array to a `ByteArray` of the specification.

## Theorems about the public API

`KeyBytes k b` says that the 48 bytes `b` are the encoding `P || root` of the verifying key `k`.
`CacheValid c hmin` says that the cache `c` holds the `2^(15 - hmin) - 1` nodes of the heights
`hmin ..= 14`. A theorem with the suffix `_eq` is an equation between two Rust functions. It
takes no hypothesis about the hash functions.

`KeyOk k` says that the parts of the signing key `k` agree. The public seed of `k.verifying_key`
is the second half of `k.seed`. When `k.cache` is `some c`, the cache `c` is valid
(`CacheValid c hmin` for one `hmin`) and its root node is `k.verifying_key.root`.

| Theorem | Statement |
|---|---|
| `hazmat.Layer2.new.spec` | `Layer2::new(nodes)` returns `Some(nodes)` when `Layer2Valid nodes hmin` holds for one `hmin`: the slice has `2^(15 - hmin) - 1` nodes and `hmin ≤ 14`. In all other cases it returns `None`. Hypothesis: the slice has less than `usize::MAX` nodes |
| `hazmat.HMin.try_from.spec`, `hazmat.HMin.into_u8.spec` | `HMin::try_from(h)` is `Ok(h)` for `h ≤ 14` and `Err(InvalidCache)` for a larger value. `u8::from` returns the value |
| `verifying_key.VerifyingKey.to_bytes.spec`, `from.spec`, `try_from.spec` | The conversions agree with `KeyBytes`. `try_from` gives `Err(InvalidLength)` for a length that is not 48 |
| `KeyBytes.key_eq` | Two keys with the same encoding are equal |
| `verifying_key.VerifyingKey.multipart_verify_eq`, `verify_eq` | For `KeyBytes k key`: `multipart_verify` and `verify` on `k` are equal to `hazmat::verify` on `key` |
| `verifying_key.VerifyingKey.multipart_verify.spec`, `verify.spec` | The result is `Ok(())` exactly when `Blincs.verify` accepts. Hypotheses: `HashRefines p`, a message below `2^64` bytes |
| `sig.Signature.as_bytes_eq`, `from_eq`, `into_eq`, `as_ref_eq`, `try_from.spec` | Each conversion returns the same bytes. `try_from` gives `Err(InvalidLength)` for a length that is not 6,656 |
| `signing_key.SigningKey.sign_parts_eq_no_cache` | For a key with no cache: `sign_parts` is `hazmat::sign` with the slice of one node, the root of the verifying key. `Layer2Mismatch` becomes `KeyMismatch`, and `SelfCheck` stays `SelfCheck` |
| `signing_key.SigningKey.sign_parts_eq_cache` | For a key with a cache: `sign_parts` is `hazmat::sign` with the nodes of the cache. `Layer2Mismatch` becomes `InvalidCache`, and `SelfCheck` stays `SelfCheck` |
| `signing_key.SigningKey.sign_parts.spec_no_cache`, `spec_cache` | `sign_parts` returns `Ok(sig)` exactly when `Blincs.signInternal` gives `sig`, and an error exactly when it gives no signature. Hypotheses: `HashRefines p`, a message below `2^64` bytes, and `CacheValid` for the cache |
| `signing_key.SigningKey.from_keypair_seed.spec` | The key has the seed, no cache, and the verifying key of `Blincs.keyGenInternal`. Hypothesis: `HashRefines p` |
| `signing_key.SigningKey.from_keypair_seed_with_cache.spec` | The key has the seed, a valid cache, and the verifying key and the cache bytes of `Blincs.keyGenInternal`. Hypotheses: `HashRefines p`, `h_min ≤ 14` |
| `signing_key.SigningKey.from_keypair_seed_and_verifying_key.spec` | The result is the key with the given seed and verifying key when the public seeds agree. In the other case it is `Err(KeyMismatch)` |
| `signing_key.SigningKey.to_keypair_seed.spec`, `verifying_key_eq`, `layer2_cache_eq` | The accessors return the fields of the key |
| `signing_key.SigningKey.with_layer2_cache.spec` | Rule C1: the result is the key with the cache when the first node of the cache is the root of the verifying key. In the other case it is `Err(InvalidCache)`. Hypothesis: `CacheValid` |
| `cache.Layer2Cache.new.spec`, `from_bytes.spec`, `as_bytes.spec`, `h_min.spec`, `node.spec` | `new` and `from_bytes` give valid caches. `from_bytes` gives `Err(InvalidCache)` for each length that is not `16 * (2^(15 - hmin) - 1)` with `hmin ≤ 14`. `as_bytes` gives the bytes of the nodes |
| `signing_key.SigningKey.try_multipart_sign_with_rng_eq` | For each generator: when `try_fill_bytes` on 32 zero bytes gives `Ok`, the result is `sign_parts` with the 32 bytes of the buffer as `opt_rand`. When it gives an error, the result is an error |
| `signing_key.SigningKey.try_sign_with_rng_eq` | `try_sign_with_rng` is `try_multipart_sign_with_rng` with the message as one part |
| `signing_key.SigningKey.try_generate_from_rng_eq` | For each generator: when `try_fill_bytes` on 64 zero bytes gives `Ok`, the result is `from_keypair_seed` on the 64 bytes. When it gives an error, the result is `Err(Rng)` |
| `signing_key.SigningKey.from_keypair_seed.keyOk`, `from_keypair_seed_with_cache.keyOk` | The key has `KeyOk`. Hypotheses: `HashRefines p`, and `h_min ≤ 14` for the key with a cache |
| `signing_key.SigningKey.from_keypair_seed_and_verifying_key.keyOk` | Each key of an `Ok` result has `KeyOk` |
| `signing_key.SigningKey.with_layer2_cache.keyOk` | Each key of an `Ok` result has `KeyOk`. Hypotheses: `KeyOk` for the input key, `CacheValid` for the cache |
| `signing_key.SigningKey.try_generate_from_rng.keyOk` | Each key of an `Ok` result has `KeyOk`. Hypotheses: `HashRefines p`, and the hypotheses of `try_generate_from_rng_eq` about the generator |
| `signInternal_verify` | Level 2: when `Blincs.signInternal` gives `sig`, the salt has 32 bytes and `sig` has 6,656 bytes, `Blincs.verify` accepts `sig` for the same public key and message |
| `signing_key.SigningKey.sign_parts.verify_ok` | When `sign_parts` returns `Ok(sig)`, `Blincs.verify` accepts `sig` for the encoding `P ∥ root` of the verifying key of the key and the same message. Hypotheses: `HashRefines p`, `KeyOk`, a message below `2^64` bytes |
| `signing_key.SigningKey.sign_parts.multipart_verify_ok` | With the same hypotheses: when `sign_parts` returns `Ok(sig)`, `multipart_verify` on the verifying key of the key, the same message and `sig` returns `Ok(())` |

Limits of these theorems:

- The theorems about a generator take the result of `try_fill_bytes` as a hypothesis. They make
  no statement about the quality of the random bytes.
- The Lean models of `signature::Error` and `hazmat::VerifyError` have one value each.
- The methods of the feature `getrandom` are outside the translation.
- The translation has the feature `alloc`. A build with no `alloc` has the same source with the
  lines of the cache removed. This is equal to a key with `cache = none`.
