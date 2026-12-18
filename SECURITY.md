# Security

## Report a vulnerability

Report a vulnerability in private. Use the "Report a vulnerability" function
of the GitHub Security tab of this repository. Do not open a public issue.

## Status

This crate is a reference implementation. It had no independent security audit.

## Properties and their limits

| Property | How the crate gives it | Limit |
|---|---|---|
| Memory safety | `#![forbid(unsafe_code)]` in this crate. | The `blake3` dependency contains `unsafe` code. |
| Secret erasure | `zeroize` erases `sk_seed`, `sk_prf`, `K_salt`, `opt_rand`, the PRF outputs and the hasher states. | The compiler can keep copies of secret nodes in registers or on the stack. Erasure is best effort. |
| Constant time | Branches and indices use only public data (Requirement R5). The root comparison uses `subtle`. | No tool checked the compiled code. The property depends on the compiler and on the `blake3` crate. |
| Fault detection | Each new signature passes `VerifyCore` before release (Requirement R4). | The crate does not do the optional double execution of Section 7.3. |
| Signature budget | Documented limit of 10^9 signatures for each key (Requirement R1). | The crate keeps no counter. The operator must keep the limit. |
| Randomness | Signing is hedged. A generator error stops key generation and signing (Requirement R2). | The security of key generation depends fully on the generator. |
