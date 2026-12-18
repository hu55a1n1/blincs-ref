//! The optional layer-2 cache (Section 4.2, Table 5).

use crate::{
    Error,
    hazmat::{HMin, Layer2},
    params::{N, Node},
};
use alloc::{vec, vec::Vec};

/// A cache of the upper nodes of hypertree layer 2.
///
/// The cache holds the nodes of the heights `h_min..=14`. A signer with a
/// cache builds only the `2^h_min` leaves below one node of height `h_min`.
/// The cache holds only public Merkle nodes.
///
/// The byte encoding is the compact layout of the specification: node
/// `(h, u)` is at the byte offset `16 * (2^(14-h) + u - 1)`, and the root is first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layer2Cache {
    /// The nodes in the compact layout. The length is valid for one `h_min`.
    pub(crate) nodes: Vec<Node>,
}

impl Layer2Cache {
    /// Makes a cache of zero nodes for the heights `h_min..=14`.
    pub(crate) fn new(h_min: HMin) -> Self {
        Self { nodes: vec![[0; N]; h_min.node_count()] }
    }

    /// Returns the nodes as the layer-2 input of [`hazmat::sign`](crate::hazmat::sign).
    #[cfg(feature = "hazmat")]
    #[must_use]
    pub fn as_layer2(&self) -> Layer2<'_> {
        Layer2(&self.nodes)
    }

    /// Returns the nodes as the layer-2 input of the low-level signing function.
    #[cfg(not(feature = "hazmat"))]
    pub(crate) fn as_layer2(&self) -> Layer2<'_> {
        Layer2(&self.nodes)
    }

    /// Returns the node `(height, index)`. The height must be `h_min` or more.
    pub(crate) fn node(&self, height: u32, index: u32) -> Node {
        *self.as_layer2().node(height, index)
    }

    /// Returns the lowest height that the cache covers.
    #[must_use]
    pub fn h_min(&self) -> u8 {
        self.as_layer2().h_min().into()
    }

    /// Returns the compact byte encoding.
    #[must_use]
    pub fn as_bytes(&self) -> &[u8] {
        self.nodes.as_flattened()
    }

    /// Decodes a cache from the compact byte encoding.
    ///
    /// The byte length gives `h_min`.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidCache`] if no `h_min` in `0..=14` has this byte length.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        // An `if`: Aeneas does not translate a slice pattern.
        let (nodes, rest) = bytes.as_chunks::<N>();
        if !rest.is_empty() {
            return Err(Error::InvalidCache);
        }
        Layer2::new(nodes).ok_or(Error::InvalidCache)?;
        Ok(Self { nodes: nodes.to_vec() })
    }
}

impl TryFrom<&[u8]> for Layer2Cache {
    type Error = Error;

    fn try_from(bytes: &[u8]) -> Result<Self, Error> {
        Self::from_bytes(bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The canonical cache sizes of Section 4.2 and the rejection of other lengths.
    #[test]
    fn byte_lengths() {
        for (h_min, len) in [(0, 524_272), (1, 262_128), (5, 16_368), (7, 4_080), (14, 16)] {
            let cache = Layer2Cache::new(HMin::try_from(h_min).unwrap());
            assert_eq!(cache.as_bytes().len(), len);
            let decoded = Layer2Cache::from_bytes(cache.as_bytes()).unwrap();
            assert_eq!(decoded.h_min(), h_min);
        }
        for len in [0, 15, 17, 32, 4_096, 524_288, 1_048_560] {
            assert_eq!(
                Layer2Cache::from_bytes(&vec![0; len]),
                Err(Error::InvalidCache),
                "length {len}"
            );
        }
    }
}
