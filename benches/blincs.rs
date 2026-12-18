//! Benchmarks of key generation, signing and verification.

#![allow(missing_docs, clippy::unwrap_used)]

use blincs_ref::{
    HMin, Signature, SigningKey,
    hazmat::{self, Layer2},
    signature::Verifier,
};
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

    let cached = SigningKey::from_keypair_seed_with_cache(&SEED, HMin::MIN);
    let verifying_key = cached.verifying_key();
    let nodes = cached.layer2_cache().unwrap().as_bytes().as_chunks::<16>().0;
    // A node set for `h_min` is a prefix of the full node set.
    let mut signature = [0; 6656];
    for (name, count) in [("512KiB", 32_767), ("4KiB", 255), ("no-cache", 1)] {
        let layer2 = Layer2::new(&nodes[..count]).unwrap();
        group.bench_function(format!("sign/{name}"), |b| {
            b.iter(|| {
                signature = hazmat::sign(&SEED, layer2, &[black_box(MESSAGE)], &OPT_RAND).unwrap();
            });
        });
    }

    let signature = Signature::from(signature);
    group.sample_size(100);
    group.bench_function("verify", |b| {
        b.iter(|| verifying_key.verify(black_box(MESSAGE), black_box(&signature)).unwrap());
    });
    group.finish();
}

criterion_group!(benches, benchmarks);
criterion_main!(benches);
