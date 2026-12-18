//! Bounded model checking harnesses for [Kani](https://model-checking.github.io/kani/).
//!
//! Run them with `cargo kani`. Each harness is a proof for all inputs in the
//! stated ranges, at the level of the compiled Rust code.
//!
//! The tweak harnesses prove the invariant (iv) of Section 2 of the
//! specification: each field packing is injective, and each tweak has its
//! domain tag in the bits `[57:54]` and zero in the bits `[63:58]`. Different
//! domain tags then give disjoint domains.

use crate::{
    digest::parse,
    tweak::{self, HtAddress, Tweak},
};

/// Asserts that `t` is in the domain `domain`.
fn assert_domain(t: Tweak, domain: u64) {
    assert!(t.get() >> 54 == domain);
}

fn any_below(bound: u32) -> u32 {
    let value = kani::any();
    kani::assume(value < bound);
    value
}

fn any_address() -> HtAddress {
    HtAddress { layer: any_below(3), tree: any_below(1 << 22), leaf: any_below(1 << 14) }
}

fn same_address(a: HtAddress, b: HtAddress) -> bool {
    (a.layer, a.tree, a.leaf) == (b.layer, b.tree, b.leaf)
}

#[kani::proof]
fn fors_prf_is_injective() {
    let a = (any_below(1 << 30), any_below(16), any_below(1 << 10));
    let b = (any_below(1 << 30), any_below(16), any_below(1 << 10));
    let (ta, tb) = (tweak::fors_prf(a.0, a.1, a.2), tweak::fors_prf(b.0, b.1, b.2));
    assert_domain(ta, 0x4);
    assert!(ta != tb || a == b);
}

#[kani::proof]
fn fors_leaf_is_injective() {
    let a = (any_below(1 << 30), any_below(16), any_below(1 << 11));
    let b = (any_below(1 << 30), any_below(16), any_below(1 << 11));
    let (ta, tb) = (tweak::fors_leaf(a.0, a.1, a.2), tweak::fors_leaf(b.0, b.1, b.2));
    assert_domain(ta, 0x5);
    assert!(ta != tb || a == b);
}

#[kani::proof]
fn fors_node_is_injective() {
    let any = || {
        let height = any_below(12);
        kani::assume(height >= 1);
        (any_below(1 << 30), any_below(16), height, any_below(1 << (11 - height)))
    };
    let (a, b) = (any(), any());
    let (ta, tb) = (tweak::fors_node(a.0, a.1, a.2, a.3), tweak::fors_node(b.0, b.1, b.2, b.3));
    assert_domain(ta, 0x6);
    assert!(ta != tb || a == b);
}

#[kani::proof]
fn fors_quad_is_injective() {
    let any = || {
        let level = any_below(2);
        (any_below(1 << 30), level, any_below(4 >> (2 * level)))
    };
    let (a, b) = (any(), any());
    let (ta, tb) = (tweak::fors_quad(a.0, a.1, a.2), tweak::fors_quad(b.0, b.1, b.2));
    assert_domain(ta, 0x7);
    assert!(ta != tb || a == b);
}

#[kani::proof]
fn wots_prf_is_injective() {
    let (a, b) = ((any_address(), any_below(32)), (any_address(), any_below(32)));
    let (ta, tb) = (tweak::wots_prf(a.0, a.1), tweak::wots_prf(b.0, b.1));
    assert_domain(ta, 0x8);
    assert!(ta != tb || (same_address(a.0, b.0) && a.1 == b.1));
}

#[kani::proof]
fn wots_chain_is_injective() {
    let any = || (any_address(), any_below(64), any_below(4));
    let (a, b) = (any(), any());
    let (ta, tb) = (tweak::wots_chain(a.0, a.1, a.2), tweak::wots_chain(b.0, b.1, b.2));
    assert_domain(ta, 0x9);
    assert!(ta != tb || (same_address(a.0, b.0) && (a.1, a.2) == (b.1, b.2)));
}

#[kani::proof]
fn wots_quad_is_injective() {
    let any = || {
        let level = any_below(3);
        (any_address(), level, any_below(16 >> (2 * level)))
    };
    let (a, b) = (any(), any());
    let (ta, tb) = (tweak::wots_quad(a.0, a.1, a.2), tweak::wots_quad(b.0, b.1, b.2));
    assert_domain(ta, 0xA);
    assert!(ta != tb || (same_address(a.0, b.0) && (a.1, a.2) == (b.1, b.2)));
}

#[kani::proof]
fn ht_node_is_injective() {
    let any = || {
        let height = any_below(15);
        kani::assume(height >= 1);
        (any_below(3), any_below(1 << 22), height, any_below(1 << (14 - height)))
    };
    let (a, b) = (any(), any());
    let (ta, tb) = (tweak::ht_node(a.0, a.1, a.2, a.3), tweak::ht_node(b.0, b.1, b.2, b.3));
    assert_domain(ta, 0xB);
    assert!(ta != tb || a == b);
}

/// `Parse` does not panic, and its results are in range, for each digest `X`.
#[kani::proof]
#[kani::unwind(17)]
fn parse_is_total_and_in_range() {
    let x: [u8; 32] = kani::any();
    let selectors = parse(&x);
    assert!(selectors.slot() < 1 << 30);
    assert!(selectors.leaves().iter().all(|&leaf| leaf < 1 << 11));
}

/// `Parse` reads `x_i` from the bits `[11i, 11i + 11)` and `J` from the bits `[176, 206)`.
#[kani::proof]
fn parse_reads_the_specified_bits() {
    let x: [u8; 32] = kani::any();
    let bit = |n: usize| u32::from(x[n / 8] >> (n % 8) & 1);
    let selectors = parse(&x);
    let i: usize = kani::any();
    kani::assume(i < 16);
    let k: usize = kani::any();
    kani::assume(k < 11);
    assert!(selectors.leaves()[i] >> k & 1 == bit(11 * i + k));
    let k: usize = kani::any();
    kani::assume(k < 30);
    assert!(selectors.slot() >> k & 1 == bit(176 + k));
}
