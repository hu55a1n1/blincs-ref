//! Benchmarks of key generation, signing and verification.

#![allow(missing_docs, clippy::unwrap_used)]

use blincs_ref::{SigningKey, signature::Verifier};
use criterion::{Criterion, criterion_group, criterion_main};
use signature::Keypair;
use std::hint::black_box;

const SEED: [u8; 64] = [0x42; 64];
const OPT_RAND: [u8; 32] = [0x17; 32];
const MESSAGE: &[u8] = b"benchmark message of 32 bytes ..";

fn benchmarks(c: &mut Criterion) {
    let mut group = c.benchmark_group("blincs");
    group.sample_size(10);

    group.bench_function("keygen", |b| b.iter(|| SigningKey::from_keypair_seed(black_box(&SEED))));

    let cached = SigningKey::from_keypair_seed_with_cache(&SEED, 0).unwrap();
    let verifying_key = cached.verifying_key();
    let layouts = [("512KiB", Some(0)), ("4KiB", Some(7)), ("no-cache", None)];
    for (name, h_min) in layouts {
        let key = match h_min {
            Some(h_min) => SigningKey::from_keypair_seed_with_cache(&SEED, h_min).unwrap(),
            None => SigningKey::from_keypair_seed_and_verifying_key(&SEED, &verifying_key).unwrap(),
        };
        group.bench_function(format!("sign/{name}"), |b| {
            b.iter(|| key.sign_internal(black_box(MESSAGE), &OPT_RAND).unwrap());
        });
    }

    let signature = cached.sign_internal(MESSAGE, &OPT_RAND).unwrap();
    group.sample_size(100);
    group.bench_function("verify", |b| {
        b.iter(|| verifying_key.verify(black_box(MESSAGE), black_box(&signature)).unwrap());
    });
    group.finish();
}

criterion_group!(benches, benchmarks);
criterion_main!(benches);
