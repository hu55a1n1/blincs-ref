//! The low-level functions `KeyGen_internal`, `Sign_internal` and `Verify` (Algorithms 2, 3 and 4).
//!
//! The functions operate on byte arrays. They use no key types, no traits,
//! no random number generator and no heap. The types [`SigningKey`] and
//! [`VerifyingKey`] call these functions.
//!
//! <div class="warning">
//!
//! Use [`SigningKey`] and [`VerifyingKey`] unless you make test vectors, do
//! formal verification, or build a different key store. A different key store
//! must give [`sign`] 32 new random bytes for each signature.
//! These functions erase only their own buffers.
//! You must keep the keypair seed secret and erase your copies of it.
//!
//! </div>
//!
//! [`SigningKey`]: crate::SigningKey
//! [`VerifyingKey`]: crate::VerifyingKey

use crate::{
    Error,
    digest::{message_digest, parse},
    fors,
    hash::{self, Bytes32, prf},
    hypertree,
    merkle::treehash_step,
    params::{
        FORS_OFFSET, HT_HEIGHTS, HT_OFFSET, KEYPAIR_SEED_LEN, N, Node, SIGNATURE_LEN, TOP_HEIGHT,
        VERIFYING_KEY_LEN, WOTS_SIG_LEN,
    },
    tweak::{self, HtAddress},
    wots,
};
use core::fmt;
use subtle::ConstantTimeEq;
use zeroize::Zeroizing;

/// The lowest layer-2 height that a cache covers: an integer in `0..=14`.
///
/// A cache for `h_min` holds the nodes of the heights `h_min..=14`, which is
/// `2^(15 - h_min) - 1` nodes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct HMin(u8);

impl HMin {
    /// `h_min = 0`: each node of layer 2. The cache has a size of 512 KiB.
    pub const MIN: Self = Self(0);
    /// `h_min = 14`: only the root. This is a key with no cache.
    pub const MAX: Self = Self(14);

    /// Returns the number of nodes of a cache for this height.
    #[must_use]
    pub const fn node_count(self) -> usize {
        (1 << (TOP_HEIGHT + 1 - self.0 as u32)) - 1
    }
}

const _: () = assert!(HMin::MAX.0 as u32 == TOP_HEIGHT);

impl TryFrom<u8> for HMin {
    type Error = Error;

    /// Returns [`Error::InvalidCache`] if `h_min` is more than 14.
    fn try_from(h_min: u8) -> Result<Self, Error> {
        if h_min <= Self::MAX.0 { Ok(Self(h_min)) } else { Err(Error::InvalidCache) }
    }
}

impl From<HMin> for u8 {
    fn from(h_min: HMin) -> Self {
        h_min.0
    }
}

/// The nodes of hypertree layer 2 for the heights `h_min..=14`.
///
/// The layout is the compact layout of the specification: the root is first,
/// and the node `(h, u)` is at the index `2^(14 - h) + u - 1`. A slice of one
/// node, the root, is a key with no cache.
///
/// The nodes are public data. [`sign`] treats them as untrusted input.
#[derive(Clone, Copy, Debug)]
pub struct Layer2<'a>(pub(crate) &'a [Node]);

impl<'a> Layer2<'a> {
    /// Returns the view of `nodes`, or `None` if no `h_min` in `0..=14` has this number of nodes.
    #[must_use]
    pub fn new(nodes: &'a [[u8; 16]]) -> Option<Self> {
        let slots = nodes.len() + 1;
        (slots.is_power_of_two() && (2..=1 << (TOP_HEIGHT + 1)).contains(&slots))
            .then_some(Self(nodes))
    }

    /// Returns the layer-2 root, which is the last 16 bytes of the verifying key.
    #[must_use]
    pub fn root(&self) -> &'a [u8; 16] {
        &self.0[0]
    }

    /// Returns the lowest height that the nodes cover.
    #[must_use]
    pub fn h_min(&self) -> HMin {
        HMin((TOP_HEIGHT + 1 - (self.0.len() + 1).ilog2()) as u8)
    }

    /// Returns the node `(height, index)`. The height must be `h_min` or more.
    pub(crate) fn node(&self, height: u32, index: u32) -> &'a Node {
        debug_assert!(height >= self.h_min().0.into() && index < 1 << (TOP_HEIGHT - height));
        &self.0[slot(height, index)]
    }
}

/// The index of the node `(height, index)` in the compact layout.
const fn slot(height: u32, index: u32) -> usize {
    (1 << (TOP_HEIGHT - height)) + index as usize - 1
}

/// The node buffer does not have the length that `h_min` requires.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LengthError;

impl fmt::Display for LengthError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("invalid length of the layer-2 node buffer")
    }
}

impl core::error::Error for LengthError {}

/// Errors of [`sign`]. An error releases no signature bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum SignError {
    /// A layer-2 node does not agree with the keypair seed (rule C2).
    Layer2Mismatch,
    /// The new signature failed the self-check (rule C3). The signature was erased.
    SelfCheck,
}

impl fmt::Display for SignError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Layer2Mismatch => "layer-2 nodes and keypair seed do not agree",
            Self::SelfCheck => "signature self-check failure",
        })
    }
}

impl core::error::Error for SignError {}

/// The signature is not valid for the key and the message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifyError;

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("signature verification failure")
    }
}

impl core::error::Error for VerifyError {}

/// Splits the keypair seed `sk_seed || P`.
fn split_seed(seed: &[u8; KEYPAIR_SEED_LEN]) -> (&Bytes32, &Bytes32) {
    let (halves, _) = seed.as_chunks();
    (&halves[0], &halves[1])
}

/// `KeyGen_internal`: computes the layer-2 nodes of a keypair seed.
///
/// Writes the nodes of the heights `h_min..=14` to `layer2`, in the layout of
/// [`Layer2`]. The verifying key is the last 32 bytes of `seed`, then `layer2[0]`.
/// This function computes the full layer-2 tree, which is slow.
///
/// # Errors
///
/// Returns [`LengthError`] if the length of `layer2` is not
/// [`h_min.node_count()`](HMin::node_count). The function then does not change `layer2`.
pub fn keygen(
    seed: &[u8; KEYPAIR_SEED_LEN],
    h_min: HMin,
    layer2: &mut [[u8; 16]],
) -> Result<(), LengthError> {
    if layer2.len() != h_min.node_count() {
        return Err(LengthError);
    }
    build_layer2(seed, h_min, layer2);
    Ok(())
}

/// [`keygen`] for a buffer that has the correct length.
pub(crate) fn build_layer2(seed: &[u8; KEYPAIR_SEED_LEN], h_min: HMin, nodes: &mut [Node]) {
    debug_assert_eq!(nodes.len(), h_min.node_count());
    let (sk_seed, public_seed) = split_seed(seed);
    let mut pending = [[0; N]; TOP_HEIGHT as usize + 1];
    for leaf in 0..1 << TOP_HEIGHT {
        let address = HtAddress { layer: 2, tree: 0, leaf };
        let leaf_node = wots::public_key(sk_seed, public_seed, address);
        let top = treehash_step(public_seed, &mut pending, TOP_HEIGHT, leaf, &leaf_node, |h, u| {
            tweak::ht_node(2, 0, h, u)
        });
        for h in u32::from(h_min.0)..=top {
            nodes[slot(h, leaf >> h)] = pending[h as usize];
        }
    }
}

/// `Sign_internal`: signs the concatenation of `message` with the given randomizer `opt_rand`.
///
/// `layer2` holds the layer-2 nodes of the key. The function takes no
/// verifying key: the public key of the signature is `P`, from `seed`, then
/// the root of `layer2`. The self-check is against that root. The caller
/// must know that the root of `layer2` is the root of the verifying key
/// (rule C1). [`SigningKey`](crate::SigningKey) does this check.
///
/// <div class="warning">
///
/// `opt_rand` must be 32 new random bytes for each signature. A fixed
/// `opt_rand` is for test vectors only. For other uses, sign with
/// [`RandomizedSigner`](signature::RandomizedSigner) or [`Signer`](signature::Signer).
///
/// </div>
///
/// # Errors
///
/// - [`SignError::Layer2Mismatch`]: the node of height `h_min` above the
///   signing leaf does not agree with `seed`. For `h_min = 0` the function
///   does not do this check.
/// - [`SignError::SelfCheck`]: the new signature is not valid for the root of `layer2`.
pub fn sign(
    seed: &[u8; KEYPAIR_SEED_LEN],
    layer2: Layer2<'_>,
    message: &[&[u8]],
    opt_rand: &[u8; 32],
) -> Result<[u8; SIGNATURE_LEN], SignError> {
    let (sk_seed, public_seed) = split_seed(seed);

    // The salt `R`. The message is read here for the first time.
    let sk_prf = prf(sk_seed, public_seed, tweak::SK_PRF);
    let k_salt = prf(&sk_prf, opt_rand, tweak::KDF_SALT);
    let salt = hash::msg(&k_salt, message);

    // The digest `X`. The message is read here for the second time.
    // `message` is an immutable borrow, thus the two passes read the same bytes.
    let x = message_digest(public_seed, &salt, message);
    let selectors = parse(&x);

    // The buffer is erased on each return path. An error releases no signature bytes.
    let mut signature = Zeroizing::new([0; SIGNATURE_LEN]);
    signature[..FORS_OFFSET].copy_from_slice(&salt);
    let mut node =
        fors::sign(sk_seed, public_seed, &selectors, &mut signature[FORS_OFFSET..HT_OFFSET]);

    // Hypertree layers 0 and 1: build the full subtree of 256 leaves.
    // Layer 2: build the subtree that `layer2` does not cover.
    let slot = selectors.slot();
    let (out_0, rest) = signature[HT_OFFSET..].split_at_mut(LOWER_LAYER_LEN);
    let (out_1, out_top) = rest.split_at_mut(LOWER_LAYER_LEN);
    node = sign_lower_layer(sk_seed, public_seed, 0, slot, &node, out_0);
    node = sign_lower_layer(sk_seed, public_seed, 1, slot >> LOWER_HEIGHT, &node, out_1);
    let leaf = slot >> (2 * LOWER_HEIGHT);
    sign_top_layer(sk_seed, public_seed, layer2, leaf, &node, out_top)?;

    // The self-check before release. It also does the check of rule C3.
    if !verify_core(public_seed, layer2.root(), &x, &signature) {
        return Err(SignError::SelfCheck);
    }
    Ok(*signature)
}

/// The height of the hypertree layers 0 and 1.
const LOWER_HEIGHT: u32 = HT_HEIGHTS[0];
const _: () = assert!(HT_HEIGHTS[1] == LOWER_HEIGHT);

/// Length in bytes of the signature section of layer 0 or layer 1.
const LOWER_LAYER_LEN: usize = WOTS_SIG_LEN + N * LOWER_HEIGHT as usize;

/// Signs `digest` with hypertree layer `layer`, which is 0 or 1, and returns the root of the tree.
///
/// `rem` is the slot `J` with the bits of the lower layers removed. The
/// function builds the full tree of 256 leaves and writes the WOTS-MT
/// signature and the authentication path to `out`.
fn sign_lower_layer(
    sk_seed: &Bytes32,
    public_seed: &Bytes32,
    layer: u32,
    rem: u32,
    digest: &Node,
    out: &mut [u8],
) -> Node {
    let address =
        HtAddress { layer, tree: rem >> LOWER_HEIGHT, leaf: rem & ((1 << LOWER_HEIGHT) - 1) };
    let (wots_out, auth_out) = out.split_at_mut(WOTS_SIG_LEN);
    hypertree::sign_subtree(sk_seed, public_seed, address, LOWER_HEIGHT, digest, wots_out, auth_out)
}

/// Signs `digest` with the leaf `leaf` of hypertree layer 2.
///
/// The function builds the subtree of `2^h_min` leaves that contains `leaf`.
/// It reads the other authentication path nodes from `layer2`.
fn sign_top_layer(
    sk_seed: &Bytes32,
    public_seed: &Bytes32,
    layer2: Layer2<'_>,
    leaf: u32,
    digest: &Node,
    out: &mut [u8],
) -> Result<(), SignError> {
    let address = HtAddress { layer: 2, tree: 0, leaf };
    let (wots_out, auth_out) = out.split_at_mut(WOTS_SIG_LEN);

    let h_min = u32::from(layer2.h_min().0);
    if h_min == 0 {
        wots::sign(sk_seed, public_seed, address, &wots::unrank(digest), wots_out);
    } else {
        let lower = &mut auth_out[..N * h_min as usize];
        let node =
            hypertree::sign_subtree(sk_seed, public_seed, address, h_min, digest, wots_out, lower);
        // Rule C2. For a slice of one node, this is the check of the root of the verifying key.
        if !bool::from(node.ct_eq(layer2.node(h_min, leaf >> h_min))) {
            return Err(SignError::Layer2Mismatch);
        }
    }
    for h in h_min + 1..=TOP_HEIGHT {
        let sibling = layer2.node(h - 1, (leaf >> (h - 1)) ^ 1);
        auth_out[N * (h as usize - 1)..][..N].copy_from_slice(sibling);
    }
    Ok(())
}

/// `Verify`: verifies `signature` for the concatenation of `message`.
///
/// `key` is the verifying key `P || root`.
///
/// # Errors
///
/// Returns [`VerifyError`] if the signature is not valid.
pub fn verify(
    key: &[u8; VERIFYING_KEY_LEN],
    message: &[&[u8]],
    signature: &[u8; SIGNATURE_LEN],
) -> Result<(), VerifyError> {
    let (mut public_seed, mut root) = ([0; 32], [0; N]);
    public_seed.copy_from_slice(&key[..32]);
    root.copy_from_slice(&key[32..]);
    if verify_parts(&public_seed, &root, message, signature) { Ok(()) } else { Err(VerifyError) }
}

/// [`verify`] for a verifying key in two parts.
pub(crate) fn verify_parts(
    public_seed: &Bytes32,
    root: &Node,
    message: &[&[u8]],
    signature: &[u8; SIGNATURE_LEN],
) -> bool {
    let mut salt = [0; 32];
    salt.copy_from_slice(&signature[..FORS_OFFSET]);
    let x = message_digest(public_seed, &salt, message);
    verify_core(public_seed, root, &x, signature)
}

/// `VerifyCore`: verifies `signature` for the message digest `x`.
fn verify_core(
    public_seed: &Bytes32,
    root: &Node,
    x: &Bytes32,
    signature: &[u8; SIGNATURE_LEN],
) -> bool {
    reconstruct(public_seed, x, signature)[3].ct_eq(root).into()
}

/// Computes `[val_0, val_1, val_2, root]` from the message digest `x` and a signature.
pub(crate) fn reconstruct(
    public_seed: &Bytes32,
    x: &Bytes32,
    signature: &[u8; SIGNATURE_LEN],
) -> [Node; 4] {
    let selectors = parse(x);
    let val_0 =
        fors::root_from_signature(public_seed, &selectors, &signature[FORS_OFFSET..HT_OFFSET]);
    let [val_1, val_2, root] = hypertree::roots_from_signature(
        public_seed,
        selectors.slot(),
        val_0,
        &signature[HT_OFFSET..],
    );
    [val_0, val_1, val_2, root]
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The node counts of Section 4.2 and the rejection of other counts.
    #[test]
    fn node_counts() {
        for (h_min, count) in [(0, 32_767), (1, 16_383), (5, 1_023), (7, 255), (14, 1)] {
            let h_min = HMin::try_from(h_min).unwrap();
            assert_eq!(h_min.node_count(), count);
            assert_eq!(Layer2::new(&std::vec![[0; N]; count]).unwrap().h_min(), h_min);
        }
        assert_eq!(HMin::try_from(15), Err(Error::InvalidCache));
        for count in [0, 2, 4, 254, 256, 32_768, 65_535] {
            assert!(Layer2::new(&std::vec![[0; N]; count]).is_none(), "count {count}");
        }
    }

    /// The root is first, and the node `(h, u)` is at the index `2^(14-h) + u - 1`.
    #[test]
    fn compact_layout() {
        let mut nodes = [[0; N]; 255];
        nodes[0] = [1; N];
        nodes[254] = [2; N];
        nodes[2] = [3; N];
        let layer2 = Layer2::new(&nodes).unwrap();
        assert_eq!(layer2.root(), &[1; N]);
        assert_eq!(layer2.node(14, 0), &[1; N]);
        assert_eq!(layer2.node(7, 127), &[2; N]);
        assert_eq!(layer2.node(13, 1), &[3; N]);
    }

    /// `keygen` does the length check before it writes.
    #[test]
    fn keygen_length_error() {
        let mut nodes = [[0x5a; N]; 2];
        assert_eq!(keygen(&[7; 64], HMin::MAX, &mut nodes), Err(LengthError));
        assert_eq!(nodes, [[0x5a; N]; 2]);
    }
}
