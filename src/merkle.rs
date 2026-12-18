//! Binary Merkle trees and the 4-ary fold (Sections 3.1, 3.2 and 3.4).

use crate::{
    hash::{Bytes32, thf16},
    params::{N, Node, TOP_HEIGHT},
    tweak::Tweak,
};

/// Computes the node `(height, index)` of a binary Merkle tree.
///
/// The function visits the `2^height` leaves below the node from left to
/// right. It keeps one pending node for each height, thus it uses no heap.
///
/// - `leaf(g)` returns the leaf with index `g`.
/// - `tweak(h, u)` returns the tweak of the internal node `(h, u)`.
/// - `visit(h, u, node)` receives each computed node, the leaves included.
pub(crate) fn treehash(
    public_seed: &Bytes32,
    height: u32,
    index: u32,
    mut leaf: impl FnMut(u32) -> Node,
    tweak: impl Fn(u32, u32) -> Tweak,
    mut visit: impl FnMut(u32, u32, &Node),
) -> Node {
    debug_assert!(height <= TOP_HEIGHT);
    // `pending[h]` holds the last computed node at height `h`.
    let mut pending = [[0; N]; TOP_HEIGHT as usize + 1];
    let first_leaf = index << height;
    for offset in 0..1 << height {
        let (mut h, mut u) = (0, first_leaf + offset);
        let mut node = leaf(u);
        visit(h, u, &node);
        // A node with an odd index is a right child. Its left sibling is pending.
        while h < height && u & 1 == 1 {
            let block = [pending[h as usize], node];
            (h, u) = (h + 1, u >> 1);
            node = thf16(public_seed, block.as_flattened(), tweak(h, u));
            visit(h, u, &node);
        }
        pending[h as usize] = node;
    }
    pending[height as usize]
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
    for (h, sibling) in (1..).zip(auth.as_chunks::<N>().0) {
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
        node = thf16(public_seed, &block, tweak(h, index));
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
