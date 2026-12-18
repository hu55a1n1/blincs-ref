# Formal verification plan

Goal: one machine-checked chain from the security theorem of SLINCS-128 down
to the Rust source of this crate.

## Status

| Link | Statement | Status |
|---|---|---|
| 1 | Security: MU-SUF-CMA of the scheme over two arbitrary functions `H` and `D` | Proved in `blincs-paper/lean` (Lean 4, with a HOL Light mirror) |
| 2 | BLAKE3: one keyed compression at counter `t` is the keyed XOF at byte `64t` | Proved in the BLAKE3-Servil repository (`OneBlock.window`) |
| 3 | Byte-level specification (Level 2) is equal to the structural model (Level 1) | To do |
| 4 | Level 2 gives the vectors of the specification | To do |
| 5 | This crate is equal to Level 2, function by function | To do |
| 6 | Tweak packing and selector parsing of this crate | Proved for the Rust code with Kani (`src/proofs.rs`) |
| 7 | Arithmetic of WOTS-MT unranking stays below `2^62` | Exhaustive test over all reachable states (`wots::tests`) |

## Design: cut the proof at the hash boundary

The specification defines the scheme as `SLINCS-128[PRF, THF, MSG]`: the scheme
logic is generic in its three primitives. The existing security proof uses the
same cut. It holds for each pair of functions `H` (short tweakable hash) and
`D` (message hash).

The refinement proof uses this cut too. Each proof about the scheme logic
treats `H` and `D` as opaque functions. BLAKE3 is proved one time, and no
other proof opens it. No proof step computes a hash.

In this crate, the cut is the module `hash`. The other modules call only the
four functions `prf`, `thf32`, `thf16` and `msg`.

```mermaid
flowchart TD
  A["Security theorem<br/>for all H, D (exists)"] --> B["Level 1: structural model (exists)"]
  B -->|"link 3: Level 2 = Level 1, hash-free"| C["Level 2: byte-level algorithms of the specification, over H, D"]
  C -->|"link 5: Aeneas, one theorem for each function"| D["blincs-ref: scheme modules"]
  E["BLAKE3 Lean specification (exists)"] -->|"link 2: OneBlock.window"| F["H = keyed XOF at 64t, D = keyed hash"]
  F -->|"instantiate"| A
  C -->|"link 4: compiled Lean"| K["Vectors of Section 6"]
  D -.->|"link 6, 7: Kani and tests, independent"| D
```

## Work packages

1. **Level 2 specification in Lean 4.** Byte-level `verify`, `verifyCore`,
   `signInternal`, `keyGenInternal`, `parse`, iterative `unrankComb` and 64-bit
   tweak packing, over the parameters `H` and `D`. Compile it and run the
   vectors of Section 6.
2. **Level 2 = Level 1.** Reuse the existing lemmas for tweak injectivity,
   unranking, Merkle paths, codecs and the lazy signer.
3. **Verifier first.** Extract `hazmat::verify` and its callees in `fors`,
   `hypertree`, `merkle`, `wots` and `digest` with Charon and Aeneas. Prove equality with Level 2.
   The verifier has 560 hash calls and no secret, and each user depends on it.
4. **Signer and key generation.** Same method. Loop invariants replace
   unrolling: the proof size is independent of the 5,079,039 compressions.
5. **BLAKE3.** Bind the `hash` module to the BLAKE3 Lean specification.

## Why the signer self-check matters

The signer runs the verifier on each new signature before release. After work
package 3, each released signature is accepted by a verified verifier, also if
the signer has a defect. Work package 4 then adds the proof that the signer
uses its secrets as specified.

## Trusted base of the final claim

The Rust compiler, Charon, Aeneas, the Lean kernel, and the fidelity of two
Lean transcriptions (BLINCS and BLAKE3). Side channels, the random number
generator and the compiled binary are outside the claim.

## Run the checks

```sh
cargo kani --all-features   # 10 harnesses
cargo test --all-features   # vectors, counts, exhaustive arithmetic check
```
