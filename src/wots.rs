//! Fixed-type multinomial Winternitz one-time signatures, WOTS-MT (Section 3.3).
//!
//! This module is in the subset of Rust that Aeneas translates: index loops,
//! and no closure with mutable state. Keep this form, because the Lean proofs
//! in `lean-extracted/` are about the translation of this code.

use crate::{
    hash::{Bytes32, prf, thf16},
    merkle::quad_fold,
    params::{N, Node, WOTS_CHAINS, WOTS_SIG_LEN, WOTS_STEPS},
    tweak::{self, HtAddress},
};

/// The digit vector `v` of a 16-byte digest. Only [`unrank`] makes this type.
///
/// The digit `v[c]` is the number of chain steps that the verifier does on chain `c`.
/// Each digit is in `0..=4`, and the digit counts are `(23, 14, 12, 9, 6)`.
/// This is the postcondition of [`unrank`]. The chain functions depend on the digit range.
pub(crate) struct Digits([u8; WOTS_CHAINS]);

/// Number of chains with the digit `0`, `1`, `2` and `3`. The other six chains have the digit `4`.
const BUCKETS: [usize; 4] = [23, 14, 12, 9];

/// `Comb(x, m)`: the binomial coefficient, computed with no table.
fn comb(x: u64, m: u64) -> u64 {
    if m > x {
        return 0;
    }
    let m = m.min(x - m);
    let mut result = 1;
    for i in 1..=m {
        result = result * (x - m + i) / i;
    }
    result
}

/// `UnrankComb(n, k, r)` with `k = positions.len()`. The names are those of Algorithm 1.
///
/// Writes the `k`-subset of `0..n` that has the rank `r` in the combinatorial
/// number system. The positions are in ascending order.
#[allow(clippy::many_single_char_names)]
fn unrank_comb(n: u64, mut r: u64, positions: &mut [usize]) {
    let mut top = n;
    for j in (0..positions.len()).rev() {
        let m = j as u64 + 1;
        let mut x = top - 1;
        let mut c = comb(x, m);
        while c > r {
            c = c * (x - m) / x;
            x -= 1;
        }
        positions[j] = x as usize;
        r -= c;
        top = x;
    }
}

/// `WOTS_MT_Unrank(d)`: maps a 16-byte digest to its digit vector.
pub(crate) fn unrank(digest: &Node) -> Digits {
    // The specification reads two little-endian 64-bit words `lo` and `hi`.
    // That is the same as one little-endian 128-bit integer `lo + 2^64 * hi`.
    let d = u128::from_le_bytes(*digest);
    // Bit slices of widths 57, 35, 24 and 12.
    let ranks = [
        d as u64 & ((1 << 57) - 1),
        (d >> 57) as u64 & ((1 << 35) - 1),
        (d >> 92) as u64 & ((1 << 24) - 1),
        (d >> 116) as u64,
    ];

    let mut digits = [WOTS_STEPS; WOTS_CHAINS];
    let mut avail: [u8; WOTS_CHAINS] = core::array::from_fn(|c| c as u8);
    let mut avail_len = WOTS_CHAINS;
    for (digit, (k, rank)) in (0..).zip(BUCKETS.into_iter().zip(ranks)) {
        let mut positions = [0; BUCKETS[0]];
        let positions = &mut positions[..k];
        unrank_comb(avail_len as u64, rank, positions);
        for &p in positions.iter() {
            digits[usize::from(avail[p])] = digit;
        }
        // Delete the positions from `avail`. Keep the order of the other chains.
        let mut deleted = 0;
        for read in 0..avail_len {
            if deleted < k && positions[deleted] == read {
                deleted += 1;
            } else {
                avail[read - deleted] = avail[read];
            }
        }
        avail_len -= k;
    }
    Digits(digits)
}

/// One chain step: `z_{c,step+1}` from `z_{c,step}`.
fn chain_step(
    public_seed: &Bytes32,
    node: &Node,
    address: HtAddress,
    chain: usize,
    step: u8,
) -> Node {
    let tweak = tweak::wots_chain(address, chain as u32, u32::from(step));
    thf16(public_seed, node, tweak)
}

/// Returns the secret chain start `z_{c,0}` of the chain `c = 2 * pair + r`.
///
/// One PRF call gives the 32 bytes `secrets`, which are the chain starts of one pair.
fn chain_start(secrets: &Bytes32, r: usize) -> Node {
    let mut start = [0; N];
    start.copy_from_slice(&secrets[N * r..N * (r + 1)]);
    start
}

/// `QuadFold64`: folds the 64 chain ends to the WOTS-MT public key.
fn fold(public_seed: &Bytes32, ends: &mut [Node; WOTS_CHAINS], address: HtAddress) -> Node {
    quad_fold(public_seed, ends, |level, q| tweak::wots_quad(address, level, q))
}

/// `WOTS_PK`: computes the public key at `address`.
pub(crate) fn public_key(sk_seed: &Bytes32, public_seed: &Bytes32, address: HtAddress) -> Node {
    let mut unused = [0; 0];
    public_key_capture(sk_seed, public_seed, address, None, &mut unused)
}

/// `WOTS_PK` and `WOTS_SignCapture`: computes the public key at `address`.
///
/// If `digits` is `Some`, the function also writes the signature of the
/// digits to `signature` in the same pass. If `digits` is `None`, the
/// function does not use `signature`.
///
/// With `Some`, `signature` must have 1,024 bytes. The two parameters are
/// separate because Aeneas does not translate a mutable borrow in an `Option`.
pub(crate) fn public_key_capture(
    sk_seed: &Bytes32,
    public_seed: &Bytes32,
    address: HtAddress,
    digits: Option<&Digits>,
    signature: &mut [u8],
) -> Node {
    let mut ends = [[0; N]; WOTS_CHAINS];
    for pair in 0..WOTS_CHAINS / 2 {
        let secrets = prf(sk_seed, &[], tweak::wots_prf(address, pair as u32));
        for r in 0..2 {
            let c = 2 * pair + r;
            let mut node = chain_start(&secrets, r);
            for step in 0..=WOTS_STEPS {
                if let Some(digits) = digits
                    && step == WOTS_STEPS - digits.0[c]
                {
                    signature[N * c..N * (c + 1)].copy_from_slice(&node);
                }
                if step < WOTS_STEPS {
                    node = chain_step(public_seed, &node, address, c, step);
                }
            }
            ends[c] = node;
        }
    }
    fold(public_seed, &mut ends, address)
}

/// `WOTS_Sign`: writes the signature of `digits` at `address` to `signature`.
pub(crate) fn sign(
    sk_seed: &Bytes32,
    public_seed: &Bytes32,
    address: HtAddress,
    digits: &Digits,
    signature: &mut [u8],
) {
    for pair in 0..WOTS_CHAINS / 2 {
        let secrets = prf(sk_seed, &[], tweak::wots_prf(address, pair as u32));
        for r in 0..2 {
            let c = 2 * pair + r;
            let mut node = chain_start(&secrets, r);
            for step in 0..WOTS_STEPS - digits.0[c] {
                node = chain_step(public_seed, &node, address, c, step);
            }
            signature[N * c..N * (c + 1)].copy_from_slice(&node);
        }
    }
}

/// `WOTS_VerifyPK`: computes the public key that `signature` gives for `digits`.
pub(crate) fn public_key_from_signature(
    public_seed: &Bytes32,
    address: HtAddress,
    digits: &Digits,
    signature: &[u8],
) -> Node {
    debug_assert_eq!(signature.len(), WOTS_SIG_LEN);
    let mut ends = [[0; N]; WOTS_CHAINS];
    for c in 0..WOTS_CHAINS {
        let mut end = [0; N];
        end.copy_from_slice(&signature[N * c..N * (c + 1)]);
        for step in WOTS_STEPS - digits.0[c]..WOTS_STEPS {
            end = chain_step(public_seed, &end, address, c, step);
        }
        ends[c] = end;
    }
    fold(public_seed, &mut ends, address)
}

#[cfg(test)]
mod tests {
    use super::*;
    use hex_literal::hex;

    /// The WOTS-MT CNS unranking KAT of Section 6.1.
    #[test]
    fn unrank_kat() {
        let digits = unrank(&hex!("00112233445566778899aabbccddeeff"));
        #[rustfmt::skip]
        let expected = [
            1,0,0,0,1,0,2,0,3,3,1,3,3,1,1,2, 1,4,4,0,3,0,2,1,0,0,1,3,2,4,1,2,
            0,0,0,2,1,0,2,4,1,2,0,0,4,0,0,0, 4,3,2,1,0,3,0,0,1,2,0,3,2,2,1,0,
        ];
        assert_eq!(digits.0, expected);
    }

    /// Each digit vector has the fixed digit counts `(23, 14, 12, 9, 6)`.
    #[test]
    fn unrank_fixed_type() {
        for digest in [[0x00; N], [0xff; N], hex!("0123456789abcdeffedcba9876543210")] {
            let digits = unrank(&digest);
            let count = |d| digits.0.iter().filter(|&&v| v == d).map(|_| 1).sum::<usize>();
            assert_eq!([count(0), count(1), count(2), count(3), count(4)], [23, 14, 12, 9, 6]);
        }
    }

    /// The slice capacities of Section 3.3 and the binomial function.
    #[test]
    fn comb_capacities() {
        assert_eq!(comb(5, 6), 0);
        assert_eq!(comb(10, 3), 120);
        assert!(1 << 57 < comb(64, 23));
        assert!(1 << 35 < comb(41, 14));
        assert!(1 << 24 < comb(27, 12));
        assert!(1 << 12 < comb(15, 9));
    }

    /// Each product of Algorithm 1 is below `2^62`, and `comb` is exact.
    ///
    /// In `UnrankComb`, the value `c` is always a binomial coefficient
    /// `C(x, m)` with `m <= k` and `x < n`. Thus the set of reachable states
    /// is finite, and this test visits each state.
    #[test]
    #[allow(clippy::large_stack_arrays)]
    fn products_are_below_2_62() {
        // Pascal's triangle is the reference.
        let mut pascal = [[0u128; 65]; 65];
        for x in 0..65 {
            pascal[x][0] = 1;
            for m in 1..=x {
                pascal[x][m] = pascal[x - 1][m - 1] + pascal[x - 1][m];
            }
        }
        let mut max = 0;
        for (n, k) in [(64, 23), (41, 14), (27, 12), (15, 9)] {
            for m in 1..=k {
                for x in 0..n {
                    assert_eq!(u128::from(comb(x as u64, m as u64)), pascal[x][m]);
                    if x < m {
                        continue;
                    }
                    // The products `res * (x - m' + i)` of `Comb`.
                    let short = m.min(x - m);
                    for i in 1..=short {
                        max = max.max(pascal[x - short + i - 1][i - 1] * (x - short + i) as u128);
                    }
                    // The product `c * (x - m)` of `UnrankComb`.
                    max = max.max(pascal[x][m] * (x - m) as u128);
                }
            }
        }
        assert_eq!(max, 3_759_736_582_044_991_800);
        assert!(max < 1 << 62);
    }

    /// `WOTS_Sign`, `WOTS_SignCapture`, `WOTS_PK` and `WOTS_VerifyPK` agree.
    #[test]
    fn sign_and_verify_agree() {
        let (sk_seed, public_seed) = ([7; 32], [9; 32]);
        let address = HtAddress { layer: 2, tree: 0, leaf: 16_383 };
        let digits = unrank(&[0x5a; N]);

        let public_key_only = public_key(&sk_seed, &public_seed, address);
        let mut captured = [0; WOTS_SIG_LEN];
        let with_capture =
            public_key_capture(&sk_seed, &public_seed, address, Some(&digits), &mut captured);
        assert_eq!(public_key_only, with_capture);
        assert_eq!(
            public_key_from_signature(&public_seed, address, &digits, &captured),
            public_key_only
        );

        let mut signed = [0; WOTS_SIG_LEN];
        sign(&sk_seed, &public_seed, address, &digits, &mut signed);
        assert_eq!(signed, captured);
    }
}
