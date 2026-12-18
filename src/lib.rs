#![no_std]
#![doc = include_str!("../README.md")]
#![cfg_attr(docsrs, feature(doc_cfg))]
// The README and some items link to `Layer2Cache`, which exists with `alloc`.
#![cfg_attr(not(feature = "alloc"), allow(rustdoc::broken_intra_doc_links))]

#[cfg(feature = "alloc")]
extern crate alloc;
#[cfg(test)]
extern crate std;

#[cfg(feature = "alloc")]
mod cache;
mod digest;
mod error;
mod fors;
mod hash;
#[cfg(feature = "hazmat")]
pub mod hazmat;
// The key types use a part of this module. The other items are public only with `hazmat`.
#[cfg(not(feature = "hazmat"))]
#[allow(dead_code)]
mod hazmat;
mod hypertree;
mod merkle;
mod params;
mod sig;
mod signing_key;
mod tweak;
mod verifying_key;
mod wots;

#[cfg(all(test, feature = "alloc"))]
mod kat;
#[cfg(kani)]
mod proofs;

#[cfg(feature = "alloc")]
pub use crate::cache::Layer2Cache;
pub use crate::{
    error::Error,
    hazmat::HMin,
    params::{KEYPAIR_SEED_LEN, SIGNATURE_LEN, VERIFYING_KEY_LEN},
    sig::Signature,
    signing_key::SigningKey,
    verifying_key::VerifyingKey,
};
pub use ::signature;
pub use zeroize;
