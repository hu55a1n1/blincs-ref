//! Binary Merkle trees and the 4-ary fold (Sections 3.1, 3.2 and 3.4).
//!
//! This module is in the subset of Rust that Aeneas translates: index loops,
//! and no closure with mutable state. Keep this form, because the Lean proofs
//! in `lean-extracted/` are about the translation of this code.

use crate::{
    hash::{Bytes32, thf16},
    params::{N, Node, TOP_HEIGHT},
    tweak::Tweak,
};

/// The pending nodes of a treehash pass: one node for each height `0..=14`.
pub(crate) type Pending = [Node; TOP_HEIGHT as usize + 1];

/// One step of the treehash of a binary Merkle tree: adds the leaf with index `leaf`.
///
/// To compute the node `(height, index)`, call this function for the
/// `2^height` leaves below the node, from left to right, with one `pending`
/// array. The node is then `pending[height]`. The pass uses no heap.
///
/// The step computes the nodes `(h, leaf >> h)` for the heights `0..=top`
/// and stores them in `pending[0..=top]`. It returns `top`.
/// `tweak(h, u)` returns the tweak of the internal node `(h, u)`.
pub(crate) fn treehash_step(
    public_seed: &Bytes32,
    pending: &mut Pending,
    height: u32,
    leaf: u32,
    leaf_node: &Node,
    tweak: impl Fn(u32, u32) -> Tweak,
) -> u32 {
    debug_assert!(height <= TOP_HEIGHT);
    let (mut h, mut u, mut node) = (0, leaf, *leaf_node);
    // A node with an odd index is a right child. Its left sibling is pending.
    while h < height && u & 1 == 1 {
        let block = [pending[h as usize], node];
        pending[h as usize] = node;
        (h, u) = (h + 1, u >> 1);
        node = thf16(public_seed, block.as_flattened(), tweak(h, u));
    }
    pending[h as usize] = node;
    h
}

/// Copies the nodes of one treehash step that are on the authentication path of `target`.
///
/// `top` is the result of [`treehash_step`] for the leaf `leaf`. The node
/// of the height `h` goes to `auth[16 * h..]`.
///
/// `auth` has `16 * height` bytes. `leaf` and `target` must be in the same
/// subtree of that height: the node of the height `height` is then an
/// ancestor of `target`, thus `is_sibling` is false for it and the writes stay in `auth`.
pub(crate) fn copy_auth(pending: &Pending, top: u32, leaf: u32, target: u32, auth: &mut [u8]) {
    for h in 0..=top {
        if is_sibling(target, h, leaf >> h) {
            auth[N * h as usize..N * (h as usize + 1)].copy_from_slice(&pending[h as usize]);
        }
    }
}

/// Returns `true` if the node `(height, index)` is on the authentication path of `leaf`.
pub(crate) const fn is_sibling(leaf: u32, height: u32, index: u32) -> bool {
    index == (leaf >> height) ^ 1
}

/// Computes a root from a leaf node and its authentication path.
///
/// `auth` holds one sibling node for each height, from the sibling of the
/// leaf to the child of the root. `tweak(h, u)` returns the tweak of the
/// internal node `(h, u)`.
pub(crate) fn root_from_path(
    public_seed: &Bytes32,
    mut node: Node,
    mut index: u32,
    auth: &[u8],
    tweak: impl Fn(u32, u32) -> Tweak,
) -> Node {
    debug_assert!(auth.len().is_multiple_of(N));
    // An index loop: Aeneas models a range loop.
    for i in 0..auth.len() / N {
        let sibling = &auth[N * i..N * (i + 1)];
        let mut block = [0; 2 * N];
        let (left, right) = block.split_at_mut(N);
        if index & 1 == 1 {
            left.copy_from_slice(sibling);
            right.copy_from_slice(&node);
        } else {
            left.copy_from_slice(&node);
            right.copy_from_slice(sibling);
        }
        index >>= 1;
        node = thf16(public_seed, &block, tweak(i as u32 + 1, index));
    }
    node
}

/// `QuadFold`: folds `4^d` nodes to one node with a complete 4-ary tree.
///
/// `tweak(lvl, q)` returns the tweak of the fold node `q` at level `lvl`.
/// The function overwrites `nodes`.
pub(crate) fn quad_fold(
    public_seed: &Bytes32,
    nodes: &mut [Node],
    tweak: impl Fn(u32, u32) -> Tweak,
) -> Node {
    debug_assert!(nodes.len() == 16 || nodes.len() == 64);
    let mut len = nodes.len();
    let mut level = 0;
    while len > 1 {
        len /= 4;
        for q in 0..len {
            let group = nodes[4 * q..4 * q + 4].as_flattened();
            nodes[q] = thf16(public_seed, group, tweak(level, q as u32));
        }
        level += 1;
    }
    nodes[0]
}
