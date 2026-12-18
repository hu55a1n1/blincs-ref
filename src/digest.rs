//! The three-call message digest and the selector parsing (Section 3.1).

use crate::{
    hash::{self, Bytes32, thf32},
    params::FORS_TREES,
    tweak,
};

/// The indices that the message digest `X` selects. Only [`parse`] makes this type.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Selectors {
    /// The selected leaf `x_i` of each FORS tree, below `2^11`.
    leaves: [u32; FORS_TREES],
    /// The FORS slot `J`, below `2^30`.
    slot: u32,
}

impl Selectors {
    /// Returns the selected leaf `x_i` of each FORS tree. Each leaf is below `2^11`.
    pub(crate) const fn leaves(&self) -> &[u32; FORS_TREES] {
        &self.leaves
    }

    /// Returns the FORS slot `J`, which is below `2^30`.
    pub(crate) const fn slot(&self) -> u32 {
        self.slot
    }
}

/// Computes the message digest `X` from the public seed `P`, the salt `R` and the message.
pub(crate) fn message_digest(public_seed: &Bytes32, salt: &Bytes32, message: &[&[u8]]) -> Bytes32 {
    let k_msg = thf32(public_seed, salt, tweak::K_MSG);
    let d_msg = hash::msg(&k_msg, message);
    thf32(public_seed, &d_msg, tweak::H_MSG_FIN)
}

/// `Parse(X)`: reads the selectors from the low 206 bits of the little-endian integer `X`.
pub(crate) fn parse(x: &Bytes32) -> Selectors {
    let leaves = core::array::from_fn(|i| {
        let bit = 11 * i;
        let byte = bit / 8;
        let window = u32::from_le_bytes([x[byte], x[byte + 1], x[byte + 2], 0]);
        (window >> (bit % 8)) & 0x7ff
    });
    // `J` is the bits `[205:176]`: the low 30 bits of the little-endian word `X[22..26]`.
    let slot = u32::from_le_bytes([x[22], x[23], x[24], x[25]]) & 0x3fff_ffff;
    Selectors { leaves, slot }
}

#[cfg(test)]
mod tests {
    use super::*;
    use hex_literal::hex;

    /// The digests `X` and the parsed indices of Tables 11 and 12.
    #[test]
    fn parse_kat() {
        #[rustfmt::skip]
        let cases = [
            (hex!("e1eb74ff280ac6b718881dff4363bf6f9f9ac02b0782e5267f4dc31ec431e209"), 0x0d7f_26e5,
             [993, 1693, 1021, 1300, 1120, 367, 518, 236, 1023, 1128, 1789, 1975, 425, 1921, 458, 1040]),
            (hex!("348307556197c9ef6631ac0d78f609fc048b029eea30d1ea4a8d207bd1c7a754"), 0x0d4a_ead1,
             [820, 240, 1364, 944, 1177, 1503, 1113, 1377, 13, 1743, 39, 638, 176, 1029, 679, 391]),
            (hex!("5ba442035f918edc05b96917ffdc784c84a12f1851a0305e9d4c5178ad87cb0c"), 0x0c9d_5e30,
             [1115, 84, 1037, 175, 233, 953, 1601, 845, 1815, 927, 483, 550, 536, 95, 1094, 1282]),
        ];
        for (x, slot, leaves) in cases {
            assert_eq!(parse(&x), Selectors { leaves, slot });
        }
    }
}
