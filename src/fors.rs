//! The FORS forest: 16 binary Merkle trees of height 11 (Sections 3.1 and 3.2).
//!
//! This module is in the subset of Rust that Aeneas translates: index loops,
//! and no closure with mutable state. Keep this form, because the Lean proofs
//! in `lean-extracted/` are about the translation of this code.

use crate::{
    digest::Selectors,
    hash::{Bytes32, prf, thf16},
    merkle::{copy_auth, quad_fold, root_from_path, treehash_step},
    params::{FORS_HEIGHT, FORS_RECORD_LEN, FORS_TREES, N, Node, TOP_HEIGHT},
    tweak,
};

/// `QuadFold16`: folds the 16 tree roots to the FORS root `val_0`.
fn fold(public_seed: &Bytes32, slot: u32, roots: &mut [Node; FORS_TREES]) -> Node {
    quad_fold(public_seed, roots, |level, q| tweak::fors_quad(slot, level, q))
}

/// Signs the selected leaves and returns the FORS root `val_0`.
///
/// Writes the 16 records to `records`. Each record is the selected leaf
/// secret and its authentication path.
pub(crate) fn sign(
    sk_seed: &Bytes32,
    public_seed: &Bytes32,
    selectors: &Selectors,
    records: &mut [u8],
) -> Node {
    debug_assert_eq!(records.len(), FORS_TREES * FORS_RECORD_LEN);
    let slot = selectors.slot();
    let mut roots = [[0; N]; FORS_TREES];
    for tree in 0..FORS_TREES {
        let (i, selected) = (tree as u32, selectors.leaves()[tree]);
        let record = &mut records[FORS_RECORD_LEN * tree..FORS_RECORD_LEN * (tree + 1)];
        let (secret_out, auth) = record.split_at_mut(N);
        // One PRF call gives the secrets of the two leaves `2 * pair` and `2 * pair + 1`.
        let mut pair_secrets = prf(sk_seed, &[], tweak::fors_prf(slot, i, 0));
        let mut pending = [[0; N]; TOP_HEIGHT as usize + 1];
        for g in 0..1 << FORS_HEIGHT {
            if g > 0 && g & 1 == 0 {
                pair_secrets = prf(sk_seed, &[], tweak::fors_prf(slot, i, g >> 1));
            }
            let r = g as usize & 1;
            let secret = &pair_secrets[N * r..N * (r + 1)];
            if g == selected {
                secret_out.copy_from_slice(secret);
            }
            let leaf = thf16(public_seed, secret, tweak::fors_leaf(slot, i, g));
            let top = treehash_step(public_seed, &mut pending, FORS_HEIGHT, g, &leaf, |h, u| {
                tweak::fors_node(slot, i, h, u)
            });
            copy_auth(&pending, top, g, selected, auth);
        }
        roots[tree] = pending[FORS_HEIGHT as usize];
    }
    fold(public_seed, slot, &mut roots)
}

/// Computes the FORS root `val_0` that the 16 records give.
pub(crate) fn root_from_signature(
    public_seed: &Bytes32,
    selectors: &Selectors,
    records: &[u8],
) -> Node {
    debug_assert_eq!(records.len(), FORS_TREES * FORS_RECORD_LEN);
    let slot = selectors.slot();
    let mut roots = [[0; N]; FORS_TREES];
    for tree in 0..FORS_TREES {
        let (i, selected) = (tree as u32, selectors.leaves()[tree]);
        let record = &records[FORS_RECORD_LEN * tree..FORS_RECORD_LEN * (tree + 1)];
        let (secret, auth) = record.split_at(N);
        let leaf = thf16(public_seed, secret, tweak::fors_leaf(slot, i, selected));
        roots[tree] = root_from_path(public_seed, leaf, selected, auth, |h, u| {
            tweak::fors_node(slot, i, h, u)
        });
    }
    fold(public_seed, slot, &mut roots)
}
