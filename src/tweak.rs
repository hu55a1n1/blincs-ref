//! Counter tweaks of the twelve structured domains (Section 2, Table 2).
//!
//! A tweak is the 64-bit BLAKE3 output block counter `t`. Bits `[57:54]` hold
//! the domain tag. Bits `[53:0]` hold the fields of the domain. Bits `[63:58]`
//! are zero.

/// A counter tweak `t` in the range `[2^54, 2^58)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Tweak(u64);

impl Tweak {
    const fn new(domain: u64, payload: u64) -> Self {
        debug_assert!(domain >= 0x1 && domain <= 0xC);
        debug_assert!(payload < 1 << 54);
        Self(domain << 54 | payload)
    }

    /// Returns the counter value `t`.
    pub(crate) const fn get(self) -> u64 {
        self.0
    }
}

/// Position of a WOTS-MT key pair in the hypertree.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HtAddress {
    /// Hypertree layer, `0..=2`.
    pub(crate) layer: u32,
    /// Index of the subtree in the layer, below `2^22`.
    pub(crate) tree: u32,
    /// Index of the leaf in the subtree, below `2^14`.
    pub(crate) leaf: u32,
}

impl HtAddress {
    /// Packs `layer` and `tree` and `leaf` with the given field widths below `leaf`.
    const fn pack(self, leaf_shift: u32) -> u64 {
        debug_assert!(self.layer < 3 && self.tree < 1 << 22 && self.leaf < 1 << 14);
        (self.layer as u64) << (leaf_shift + 36)
            | (self.tree as u64) << (leaf_shift + 14)
            | (self.leaf as u64) << leaf_shift
    }
}

/// Domain `0x1`, `K_MSG`.
pub(crate) const K_MSG: Tweak = Tweak::new(0x1, 0);
/// Domain `0x2`, `H_MSG_FIN`.
pub(crate) const H_MSG_FIN: Tweak = Tweak::new(0x2, 0);
/// Domain `0x3`, `KDF_SALT`.
pub(crate) const KDF_SALT: Tweak = Tweak::new(0x3, 0);
/// Domain `0xC`, `SK_PRF`.
pub(crate) const SK_PRF: Tweak = Tweak::new(0xC, 0);

/// Domain `0x4`, `FORS_PRF`: `t_fprf(J, i, pair)`.
pub(crate) const fn fors_prf(slot: u32, tree: u32, pair: u32) -> Tweak {
    debug_assert!(slot < 1 << 30 && tree < 16 && pair < 1 << 10);
    Tweak::new(0x4, (slot as u64) << 14 | (tree as u64) << 10 | pair as u64)
}

/// Domain `0x5`, `FORS_LEAF`: `t_leaf(J, i, g)`.
pub(crate) const fn fors_leaf(slot: u32, tree: u32, leaf: u32) -> Tweak {
    debug_assert!(slot < 1 << 30 && tree < 16 && leaf < 1 << 11);
    Tweak::new(0x5, (slot as u64) << 15 | (tree as u64) << 11 | leaf as u64)
}

/// Domain `0x6`, `FORS_NODE`: `t_fnode(J, i, h, u)`.
pub(crate) const fn fors_node(slot: u32, tree: u32, height: u32, index: u32) -> Tweak {
    debug_assert!(slot < 1 << 30 && tree < 16);
    debug_assert!(height >= 1 && height <= 11 && index < 1 << (11 - height));
    Tweak::new(
        0x6,
        (slot as u64) << 19 | (tree as u64) << 15 | (height as u64) << 11 | index as u64,
    )
}

/// Domain `0x7`, `FORS_QUAD`: `t_fq(J, lvl, q)`.
pub(crate) const fn fors_quad(slot: u32, level: u32, index: u32) -> Tweak {
    debug_assert!(slot < 1 << 30 && level < 2 && index < 4 >> (2 * level));
    Tweak::new(0x7, (slot as u64) << 4 | (level as u64) << 2 | index as u64)
}

/// Domain `0x8`, `WOTS_PRF`: `t_wprf(l, tree, leaf, pair)`.
pub(crate) const fn wots_prf(address: HtAddress, pair: u32) -> Tweak {
    debug_assert!(pair < 32);
    Tweak::new(0x8, address.pack(5) | pair as u64)
}

/// Domain `0x9`, `WOTS_CHAIN`: `t_wch(l, tree, leaf, c, step)`.
pub(crate) const fn wots_chain(address: HtAddress, chain: u32, step: u32) -> Tweak {
    debug_assert!(chain < 64 && step < 4);
    Tweak::new(0x9, address.pack(8) | (chain as u64) << 2 | step as u64)
}

/// Domain `0xA`, `WOTS_QUAD`: `t_wq(l, tree, leaf, lvl, q)`.
pub(crate) const fn wots_quad(address: HtAddress, level: u32, index: u32) -> Tweak {
    debug_assert!(level < 3 && index < 16 >> (2 * level));
    Tweak::new(0xA, address.pack(6) | (level as u64) << 4 | index as u64)
}

/// Domain `0xB`, `HT_NODE`: `t_ht(l, tree, h, u)`.
pub(crate) const fn ht_node(layer: u32, tree: u32, height: u32, index: u32) -> Tweak {
    debug_assert!(layer < 3 && tree < 1 << 22);
    debug_assert!(height >= 1 && height <= 14 && index < 1 << (14 - height));
    Tweak::new(
        0xB,
        (layer as u64) << 40 | (tree as u64) << 18 | (height as u64) << 14 | index as u64,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Counter values of Table 9.
    #[test]
    fn table_9_counters() {
        let j = 0x1234_5678;
        let a = HtAddress { layer: 1, tree: 1000, leaf: 123 };
        assert_eq!(K_MSG.get(), 0x040_0000_0000_0000);
        assert_eq!(H_MSG_FIN.get(), 0x080_0000_0000_0000);
        assert_eq!(KDF_SALT.get(), 0x0c0_0000_0000_0000);
        assert_eq!(fors_prf(j, 5, 600).get(), 0x100_048d_159e_1658);
        assert_eq!(fors_leaf(j, 5, 1234).get(), 0x140_091a_2b3c_2cd2);
        assert_eq!(fors_node(j, 5, 3, 77).get(), 0x180_91a2_b3c2_984d);
        assert_eq!(fors_quad(j, 0, 2).get(), 0x1c0_0001_2345_6782);
        assert_eq!(wots_prf(a, 23).get(), 0x200_0200_1f40_0f77);
        assert_eq!(wots_chain(a, 42, 2).get(), 0x240_1000_fa00_7baa);
        assert_eq!(wots_quad(a, 1, 3).get(), 0x280_0400_3e80_1ed3);
        assert_eq!(ht_node(2, 0, 4, 500).get(), 0x2c0_0200_0001_01f4);
        assert_eq!(SK_PRF.get(), 0x300_0000_0000_0000);
    }
}
