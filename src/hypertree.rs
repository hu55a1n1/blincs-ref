//! The three-layer hypertree with heights `[8, 8, 14]` (Section 3.4).
//!
//! This module is in the subset of Rust that Aeneas translates: index loops,
//! and no closure with mutable state. Keep this form, because the Lean proofs
//! in `lean-extracted/` are about the translation of this code.

use crate::{
    hash::Bytes32,
    merkle::{copy_auth, root_from_path, treehash_step},
    params::{HT_HEIGHTS, N, Node, TOP_HEIGHT, WOTS_SIG_LEN},
    tweak::{self, HtAddress},
    wots,
};

/// Signs `digest` with the WOTS-MT key pair at `address` and returns the
/// node `(height, address.leaf >> height)` of the subtree.
///
/// Writes the WOTS-MT signature to `wots_signature`. Writes the
/// authentication path nodes of the heights `0..height` to `auth`.
pub(crate) fn sign_subtree(
    sk_seed: &Bytes32,
    public_seed: &Bytes32,
    address: HtAddress,
    height: u32,
    digest: &Node,
    wots_signature: &mut [u8],
    auth: &mut [u8],
) -> Node {
    debug_assert!(wots_signature.len() == WOTS_SIG_LEN && auth.len() == N * height as usize);
    let digits = wots::unrank(digest);
    let mut pending = [[0; N]; TOP_HEIGHT as usize + 1];
    let first_leaf = (address.leaf >> height) << height;
    for offset in 0..1 << height {
        let leaf = first_leaf + offset;
        let leaf_address = HtAddress { leaf, ..address };
        let leaf_node = if leaf == address.leaf {
            let digits = Some(&digits);
            wots::public_key_capture(sk_seed, public_seed, leaf_address, digits, wots_signature)
        } else {
            wots::public_key(sk_seed, public_seed, leaf_address)
        };
        let top = treehash_step(public_seed, &mut pending, height, leaf, &leaf_node, |h, u| {
            tweak::ht_node(address.layer, address.tree, h, u)
        });
        copy_auth(&pending, top, leaf, address.leaf, auth);
    }
    pending[height as usize]
}

/// Computes the roots of the three layers that the hypertree section of a signature gives.
///
/// `fors_root` is `val_0`. The result is `[val_1, val_2, root]`.
pub(crate) fn roots_from_signature(
    public_seed: &Bytes32,
    slot: u32,
    fors_root: Node,
    section: &[u8],
) -> [Node; 3] {
    let mut roots = [fors_root; 3];
    let mut node = fors_root;
    let mut rem = slot;
    let mut offset = 0;
    // An index loop: Aeneas models a range loop, and it does not model `zip` on mutable items.
    #[allow(clippy::needless_range_loop)]
    for layer in 0..3 {
        let height = HT_HEIGHTS[layer];
        let layer = layer as u32;
        let address = HtAddress { layer, tree: rem >> height, leaf: rem & ((1 << height) - 1) };
        let auth_offset = offset + WOTS_SIG_LEN;
        let end = auth_offset + N * height as usize;
        let wots_signature = &section[offset..auth_offset];
        let auth = &section[auth_offset..end];

        let digits = wots::unrank(&node);
        let leaf = wots::public_key_from_signature(public_seed, address, &digits, wots_signature);
        node = root_from_path(public_seed, leaf, address.leaf, auth, |h, u| {
            tweak::ht_node(layer, address.tree, h, u)
        });
        roots[layer as usize] = node;
        rem = address.tree;
        offset = end;
    }
    debug_assert_eq!(offset, section.len());
    roots
}
