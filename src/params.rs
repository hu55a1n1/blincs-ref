//! Parameters of BLINCS (Table 1 of the specification).

/// Length in bytes of a tree node or chain node (`n`).
pub(crate) const N: usize = 16;

/// A 16-byte tree node or chain node.
pub(crate) type Node = [u8; N];

/// Number of FORS trees (`k`).
pub(crate) const FORS_TREES: usize = 16;

/// Height of each FORS tree (`a`).
pub(crate) const FORS_HEIGHT: u32 = 11;

/// Length in bytes of one FORS record: a leaf secret and its authentication path.
pub(crate) const FORS_RECORD_LEN: usize = N * (1 + FORS_HEIGHT as usize);

/// Heights of the three hypertree layers (`h_0`, `h_1`, `h_2`).
pub(crate) const HT_HEIGHTS: [u32; 3] = [8, 8, 14];

/// Height of the top hypertree layer (`h_2`).
pub(crate) const TOP_HEIGHT: u32 = HT_HEIGHTS[2];

/// Number of WOTS-MT chains (`L`).
pub(crate) const WOTS_CHAINS: usize = 64;

/// Number of steps in a full WOTS-MT chain (`w - 1`).
pub(crate) const WOTS_STEPS: u8 = 4;

/// Length in bytes of a WOTS-MT signature.
pub(crate) const WOTS_SIG_LEN: usize = N * WOTS_CHAINS;

/// Byte offset of the FORS section in a signature.
pub(crate) const FORS_OFFSET: usize = 32;

/// Byte offset of the hypertree section in a signature.
pub(crate) const HT_OFFSET: usize = FORS_OFFSET + FORS_TREES * FORS_RECORD_LEN;

/// Length in bytes of the keypair seed `sk_seed || P`.
pub const KEYPAIR_SEED_LEN: usize = 64;

/// Length in bytes of a verifying key `P || root`.
pub const VERIFYING_KEY_LEN: usize = 48;

/// Length in bytes of a signature.
pub const SIGNATURE_LEN: usize = 6656;

const _: () = assert!(HT_OFFSET == 3104);
const _: () = assert!(HT_OFFSET + 3 * WOTS_SIG_LEN + (8 + 8 + 14) * N == SIGNATURE_LEN);
