//! The three-layer hypertree with heights `[8, 8, 14]` (Section 3.4).

use crate::{
    hash::Bytes32,
    merkle::{is_sibling, root_from_path, treehash},
    params::{HT_HEIGHTS, N, Node, TOP_HEIGHT, WOTS_SIG_LEN},
    tweak::{self, HtAddress},
    wots,
};

/// Computes the layer-2 root and gives each node of layer 2 to `visit(h, u, node)`.
///
/// This is the tree build of `KeyGen_internal`.
pub(crate) fn top_root(
    sk_seed: &Bytes32,
    public_seed: &Bytes32,
    visit: impl FnMut(u32, u32, &Node),
) -> Node {
    treehash(
        public_seed,
        TOP_HEIGHT,
        0,
        |leaf| wots::public_key(sk_seed, public_seed, HtAddress { layer: 2, tree: 0, leaf }),
        |h, u| tweak::ht_node(2, 0, h, u),
        visit,
    )
}

/// Signs `digest` with the WOTS-MT key pair at `address` and returns the
/// node `(height, address.leaf >> height)` of the subtree.
///
/// Writes the WOTS-MT signature to `wots_signature`. Writes the
/// authentication path nodes of the heights `1..=height` to `auth`.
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
    treehash(
        public_seed,
        height,
        address.leaf >> height,
        |leaf| {
            let leaf_address = HtAddress { leaf, ..address };
            if leaf == address.leaf {
                let digits = Some(&digits);
                wots::public_key_capture(sk_seed, public_seed, leaf_address, digits, wots_signature)
            } else {
                wots::public_key(sk_seed, public_seed, leaf_address)
            }
        },
        |h, u| tweak::ht_node(address.layer, address.tree, h, u),
        |h, u, node| {
            if is_sibling(address.leaf, h, u) {
                auth[N * h as usize..][..N].copy_from_slice(node);
            }
        },
    )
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
