//! The optional layer-2 cache (Section 4.2, Table 5).

use crate::{
    Error,
    params::{N, Node, TOP_HEIGHT},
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
    h_min: u32,
    /// Node `(h, u)` is at the index `top_heap_slot(h, u) - 1`.
    nodes: Vec<Node>,
}

impl Layer2Cache {
    /// Makes a cache of zero nodes for the heights `h_min..=14`.
    pub(crate) fn new(h_min: u32) -> Result<Self, Error> {
        if h_min > TOP_HEIGHT {
            return Err(Error::InvalidCache);
        }
        Ok(Self { h_min, nodes: vec![[0; N]; (1 << (TOP_HEIGHT + 1 - h_min)) - 1] })
    }

    /// `top_heap_slot(h, u) - 1`.
    fn index(&self, height: u32, index: u32) -> usize {
        debug_assert!(
            height >= self.h_min && height <= TOP_HEIGHT && index < 1 << (TOP_HEIGHT - height)
        );
        (1 << (TOP_HEIGHT - height)) + index as usize - 1
    }

    /// Returns the node `(height, index)`. The height must be `h_min` or more.
    pub(crate) fn node(&self, height: u32, index: u32) -> Node {
        self.nodes[self.index(height, index)]
    }

    /// Stores the node `(height, index)` if the cache covers `height`.
    pub(crate) fn store(&mut self, height: u32, index: u32, node: &Node) {
        if height >= self.h_min {
            let i = self.index(height, index);
            self.nodes[i] = *node;
        }
    }

    /// Returns the lowest height that the cache covers.
    #[must_use]
    pub fn h_min(&self) -> u8 {
        self.h_min as u8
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
        let (nodes, []) = bytes.as_chunks::<N>() else {
            return Err(Error::InvalidCache);
        };
        // A cache for `h_min` has `2^(15-h_min) - 1` nodes.
        let slots = nodes.len() + 1;
        if !slots.is_power_of_two() || !(2..=1 << (TOP_HEIGHT + 1)).contains(&slots) {
            return Err(Error::InvalidCache);
        }
        Ok(Self { h_min: TOP_HEIGHT + 1 - slots.ilog2(), nodes: nodes.to_vec() })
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
            let cache = Layer2Cache::new(h_min).unwrap();
            assert_eq!(cache.as_bytes().len(), len);
            let decoded = Layer2Cache::from_bytes(cache.as_bytes()).unwrap();
            assert_eq!(u32::from(decoded.h_min()), h_min);
        }
        assert!(Layer2Cache::new(15).is_err());
        for len in [0, 15, 17, 32, 4_096, 524_288, 1_048_560] {
            assert_eq!(
                Layer2Cache::from_bytes(&vec![0; len]),
                Err(Error::InvalidCache),
                "length {len}"
            );
        }
    }

    /// The root is at the slot 1, and the heap order is `2^(14-h) + u`.
    #[test]
    fn heap_layout() {
        let mut cache = Layer2Cache::new(7).unwrap();
        cache.store(14, 0, &[1; N]);
        cache.store(7, 127, &[2; N]);
        cache.store(6, 0, &[3; N]);
        assert_eq!(cache.as_bytes()[..N], [1; N]);
        assert_eq!(cache.as_bytes()[4_080 - N..], [2; N]);
        assert_eq!(cache.node(14, 0), [1; N]);
        assert!(!cache.as_bytes().contains(&3));
    }
}
