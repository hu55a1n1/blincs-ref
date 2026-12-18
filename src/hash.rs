//! The three keyed primitives of SLINCS-128, bound to BLAKE3 (Section 1).
//!
//! Each structured call is one keyed BLAKE3 XOF evaluation, read at byte
//! offset `64 * t`. Only bytes `0..32` of that output block are read.
//!
//! All proofs and tests treat this module as the boundary between the scheme
//! logic and the BLAKE3 compression function.

use crate::{params::Node, tweak::Tweak};
use zeroize::{Zeroize, Zeroizing};

/// A 32-byte key, salt or digest.
pub(crate) type Bytes32 = [u8; 32];

/// `B3Xof_m(K, B, t)`: the first `M` bytes of the keyed BLAKE3 XOF output on
/// `(K, B)` at byte offset `64 * t`.
fn b3_xof<const M: usize>(key: &Bytes32, input: &[u8], tweak: Tweak) -> [u8; M] {
    const { assert!(M <= 32) };
    debug_assert!(input.len() <= 64);
    #[cfg(test)]
    counters::add_structured();

    let mut hasher = blake3::Hasher::new_keyed(key);
    hasher.update(input);
    let mut reader = hasher.finalize_xof();
    reader.set_position(tweak.get() << 6);
    let mut output = [0; M];
    reader.fill(&mut output);
    // The states hold the key and the input. These can be secret.
    hasher.zeroize();
    reader.zeroize();
    output
}

/// `PRF(K, B, t)`: the tweakable PRF. The key is secret.
pub(crate) fn prf(key: &Bytes32, input: &[u8], tweak: Tweak) -> Zeroizing<Bytes32> {
    Zeroizing::new(b3_xof(key, input, tweak))
}

/// `THF_32(K, B, t)`: the tweakable hash with a 32-byte output.
pub(crate) fn thf32(key: &Bytes32, input: &Bytes32, tweak: Tweak) -> Bytes32 {
    b3_xof(key, input, tweak)
}

/// `THF_16(K, B, t)`: the tweakable hash with a 16-byte output.
pub(crate) fn thf16(key: &Bytes32, input: &[u8], tweak: Tweak) -> Node {
    b3_xof(key, input, tweak)
}

/// `MSG(K, M)`: standard keyed BLAKE3 of the message `M`.
///
/// The message is the concatenation of `message`.
pub(crate) fn msg(key: &Bytes32, message: &[&[u8]]) -> Bytes32 {
    #[cfg(test)]
    counters::add_message_pass();

    let mut hasher = blake3::Hasher::new_keyed(key);
    for part in message {
        hasher.update(part);
    }
    let output = *hasher.finalize().as_bytes();
    // The state holds the key. The key is secret in `H_SALT`.
    hasher.zeroize();
    output
}

/// Counters of primitive calls, to check the counts of Table 6.
#[cfg(test)]
pub(crate) mod counters {
    use core::cell::Cell;

    std::thread_local! {
        static STRUCTURED: Cell<u64> = const { Cell::new(0) };
        static MESSAGE_PASSES: Cell<u64> = const { Cell::new(0) };
    }

    pub(super) fn add_structured() {
        STRUCTURED.set(STRUCTURED.get() + 1);
    }

    pub(super) fn add_message_pass() {
        MESSAGE_PASSES.set(MESSAGE_PASSES.get() + 1);
    }

    /// Returns `(structured calls, message passes)` of this thread and sets them to zero.
    #[cfg(feature = "alloc")]
    pub(crate) fn take() -> (u64, u64) {
        (STRUCTURED.replace(0), MESSAGE_PASSES.replace(0))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tweak::{self, HtAddress};
    use hex_literal::hex;

    const K_DOM: Bytes32 = hex!("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f");
    const K_MSG: Bytes32 = hex!("808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f");
    const B16: [u8; 16] = hex!("101112131415161718191a1b1c1d1e1f");
    const B32: Bytes32 = hex!("202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f");
    const B64: [u8; 64] = hex!(
        "404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f"
        "606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f"
    );

    /// The fourteen domain KATs of Table 9.
    #[test]
    fn table_9_domains() {
        let j = 0x1234_5678;
        let a = HtAddress { layer: 1, tree: 1000, leaf: 123 };
        assert_eq!(
            thf32(&K_DOM, &B32, tweak::K_MSG),
            hex!("bc866d89dfd71cad0307095927a3854ec716c3f9ff4ce48db1fb760736bf9dae")
        );
        assert_eq!(
            thf32(&K_DOM, &B32, tweak::H_MSG_FIN),
            hex!("8e571ff302a8c4a8491649ba71e0584bc4128da5c90810382d809a20026ae6de")
        );
        assert_eq!(
            *prf(&K_DOM, &B32, tweak::KDF_SALT),
            hex!("99ea67658adaee14afcb9c372963a1f63ed278dbc3b3a94f76e5248338153e17")
        );
        assert_eq!(
            *prf(&K_DOM, &[], tweak::fors_prf(j, 5, 600)),
            hex!("731f6d23bfc8b03f1bf46e0f7f036f46ea8ebb2ffab29e63ec15cfd5d8ad714b")
        );
        assert_eq!(
            thf16(&K_DOM, &B16, tweak::fors_leaf(j, 5, 1234)),
            hex!("cd38e1a52ba3d95a64e7746f1b6c1e12")
        );
        assert_eq!(
            thf16(&K_DOM, &B32, tweak::fors_node(j, 5, 3, 77)),
            hex!("70fff0e0a07a8043902abae6070376da")
        );
        assert_eq!(
            thf16(&K_DOM, &B64, tweak::fors_quad(j, 0, 2)),
            hex!("ef14ca06c1e3f1775689b9ca9f72f295")
        );
        assert_eq!(
            *prf(&K_DOM, &[], tweak::wots_prf(a, 23)),
            hex!("d164957d3a9be6515a2eeeafbaf9fbfb11b6dfb63dd2c977dc86315550b06031")
        );
        assert_eq!(
            thf16(&K_DOM, &B16, tweak::wots_chain(a, 42, 2)),
            hex!("4b2812f5b3353c02498d36d1fce930a9")
        );
        assert_eq!(
            thf16(&K_DOM, &B64, tweak::wots_quad(a, 1, 3)),
            hex!("f0bfdd11ab4513e2783c5162bd481d97")
        );
        assert_eq!(
            thf16(&K_DOM, &B32, tweak::ht_node(2, 0, 4, 500)),
            hex!("adb5e018c375c84bea22ee61cdff95c5")
        );
        assert_eq!(
            *prf(&K_DOM, &B32, tweak::SK_PRF),
            hex!("7635fb6835c3ecc3608e18ddd3e0ce667d260f9d8ee5172e04b87e93ac076a44")
        );
        let m3 = hex!("0080ff");
        assert_eq!(
            msg(&K_DOM, &[&m3]),
            hex!("48c200b12b14e46f77a8782ba8e544dced3be3451dc9156c03e2a2771b68590f")
        );
        assert_eq!(
            msg(&K_MSG, &[&m3]),
            hex!("19202c8b034aceebce1725c1838708c69c5159d341fd22c74b9a8170bf059536")
        );
    }

    /// The five block and chunk boundary KATs of Table 10.
    #[test]
    fn table_10_boundaries() {
        let message: std::vec::Vec<u8> = (0..1025u32).map(|i| (i % 251) as u8).collect();
        let cases: [(usize, Bytes32); 5] = [
            (0, hex!("73492b19995d71cdb1e9d74decc09809eb732f1b00bc95c27cb15f9dd4d6478f")),
            (64, hex!("cfaf838ff320e0d87301dcba02b1a4bb397d65119f57403df2817a51d4025f9b")),
            (65, hex!("d8a45528bfa93a0d9b7bf4c840b68f64af0b9ad3d0bbd6c1421c2a4cf1cdf3b4")),
            (1024, hex!("f45a9249a627fdf1fcf13c0e6376f6a9a9b2056d6e1b5693a4b119a3453665f9")),
            (1025, hex!("82223147a9b804a0c3f9a921b8d8aee250d1a51bb76be72152e6d5e8f27349b3")),
        ];
        for (len, digest) in cases {
            assert_eq!(msg(&K_DOM, &[&message[..len]]), digest, "length {len}");
            // A message in two parts gives the same digest.
            let (head, tail) = message[..len].split_at(len / 3);
            assert_eq!(msg(&K_DOM, &[head, tail]), digest, "length {len}, two parts");
        }
    }
}
